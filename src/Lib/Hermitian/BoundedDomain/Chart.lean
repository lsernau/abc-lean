import Lib.Lie.Lattice.Basic
import Lib.Lie.ShortGrading.Basic

/-!
# The Harish-Chandra coordinate and charts: definitions

This file defines the complex structure of a hermitian symmetric domain by means of the
Harish-Chandra coordinate, which generalises the map from the upper half-plane to the unit disc. The
domain of the datum `D` lies in the real Lie algebra `𝔤_ℝ`, and each of its points `x` splits `𝔤_ℂ`
into the eigenspaces `𝔭⁺_x`, `𝔨_x`, `𝔭⁻_x` of `ad x` for `i`, `0`, `-i`.

For points `x`, `y` of the domain there is exactly one `Z ∈ 𝔭⁻_x` with `exp (ad Z) x ∈ 𝔨_y ⊕ 𝔭⁺_y`
(`IsTransversal.harishChandraCoord_eq_iff`), the coordinate of `y` centred at `x`
(`harishChandraCoord`). It satisfies `𝔭⁺_y = exp (ad Z) 𝔭⁺_x`, as `BoundedDomain.Translate` shows.
Written in a basis of `𝔭⁻` at the base point, it identifies the domain with a bounded convex open
subset of `ℂ^d` (`Chart`); this is proved in `BoundedDomain.Cayley` and `BoundedDomain.Holomorphic`.

Reference: Viviani, A tour on Hermitian symmetric manifolds, 2013, Thm 2.22.
-/

open Matrix Complex

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n)

/-- The real linear map `y ↦ -i y` from `𝔤_ℝ` to `𝔤_ℂ`. For a point `y` of the domain, `-i y` is the
derivative of its Hodge cocharacter. Its adjoint action is by `1`, `0`, `-1` on the eigenspaces
`𝔭⁺_y`, `𝔨_y`, `𝔭⁻_y` of `ad y`. -/
def _root_.HermitianDatum.hodgeCocharacter : (Fin n → ℝ) →L[ℝ] Fin n → ℂ :=
  -I • .piMap fun _ ↦ ofRealCLM

theorem _root_.HermitianDatum.hodgeCocharacter_apply (y : Fin n → ℝ) :
    HermitianDatum.hodgeCocharacter y = -I • ofReal ∘ y := rfl

open HermitianDatum (hodgeCocharacter)

/-- The `-i`-eigenspace `𝔭⁻_y` of `ad y` in `𝔤_ℂ`, that is, the part of degree `-1` for `-i y`. It
is the holomorphic tangent space of the domain at `y`. -/
abbrev pMinus (y : Fin n → ℝ) : Submodule ℂ (Fin n → ℂ) := Cocharacter.tangent (hodgeCocharacter y)

/-- The step `F⁰_y = 𝔨_y ⊕ 𝔭⁺_y` of the Hodge filtration, the isotropy algebra of `y` in `𝔤_ℂ`. -/
abbrev hodgeFiltration (y : Fin n → ℝ) : Submodule ℂ (Fin n → ℂ) :=
  Cocharacter.filtrationZero (hodgeCocharacter y)

/-- The *Hodge projection* `ad μ (ad μ - 1) / 2`, for `μ` with entries in a commutative complex
algebra `R`. If `R = ℂ` and `ad μ` is diagonalisable with eigenvalues among `-1`, `0`, `1`, it is
the projection of `𝔤_ℂ` onto the eigenspace for `-1` along the other two, the matrix of
`Cocharacter.tangentProj μ`. -/
def hodgeProj {R : Type} [CommRing R] [Algebra ℂ R] (μ : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  (2⁻¹ : ℂ) • (L.ad R μ * (L.ad R μ - 1))

/-- For a period point `y`, the projection of `𝔤_ℂ` onto `𝔭⁻_y` along the other eigenspaces of
`ad y`. -/
def projMinus (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := L.hodgeProj (hodgeCocharacter y)

/-- The Harish-Chandra coordinate of `y` centred at `x`: for points of the domain, the unique
`Z ∈ 𝔭⁻_x` such that the vector `exp (ad Z) x`, which equals `x + i Z`, lies in `𝔨_y ⊕ 𝔭⁺_y`. For
this `Z`, `exp (ad Z)` maps `𝔭⁺_x` onto `𝔭⁺_y` (`isTranslate_harishChandraCoord`). It is the case of
the gradings `-i x` and `-i y` of `Cocharacter.harishChandraCoord`. -/
def harishChandraCoord (x y : Fin n → ℝ) : Fin n → ℂ :=
  Cocharacter.harishChandraCoord (hodgeCocharacter x) (hodgeCocharacter y)

end LieLattice

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The `i`-eigenspace `𝔭⁺_y` of `ad y` in `𝔤_ℂ`, written as the eigenspace of `ad (i y)` for `-1`.
It determines the point `y` of the domain. So `y ↦ 𝔭⁺_y` embeds the domain in its compact dual, the
variety of the subspaces conjugate to `𝔭⁺_y` under `G_ℂ`; for the upper half-plane this is `ℙ¹`. -/
def pPlus (y : Fin n → ℝ) : Submodule ℂ (Fin n → ℂ) := Cocharacter.tangent (-hodgeCocharacter y)

/-- `x` and `y` are points of the domain, and the complex matrix `g` maps `𝔭⁺_x` onto `𝔭⁺_y`. For
an automorphism `g` of `𝔤_ℂ` this says `y = g · x` in the compact dual, as for a Möbius
transformation that takes a point of the upper half-plane to another one. -/
structure IsTranslate (g : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℝ) : Prop where
  mem_right : y ∈ D.domain
  pPlus_eq : D.pPlus y = (D.pPlus x).map g.mulVecLin
  mem_left : x ∈ D.domain

/-- `β` is a holomorphic map from `s` to the domain: it is real analytic, and complex analytic in
the Harish-Chandra coordinate centred at each of its values. -/
abbrev IsHolomorphicMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : E → Fin n → ℝ) (s : Set E) : Prop :=
  ChartedSet.IsHolomorphicMap D.domain D.harishChandraCoord β s

/-- `f` is a holomorphic function on the domain: it is complex analytic along every holomorphic
map from a subset of a complex normed space to the domain. -/
abbrev IsHolomorphic (f : (Fin n → ℝ) → ℂ) :
    Prop := ChartedSet.IsHolomorphic D.domain D.harishChandraCoord f

/-- A global holomorphic chart of the domain: the Harish-Chandra coordinate centred at the base
point, written in a basis of `𝔭⁻`. The maps `coord` and `point` identify the domain with `target`, a
convex open subset of `ℂ^d`, where `d = D.dim`. -/
structure Chart extends ChartedSet.Chart D.domain D.harishChandraCoord D.dim where
  /-- The matrix whose columns are the basis. -/
  basis : Matrix (Fin n) (Fin D.dim) ℂ
  /-- The columns are linearly independent. -/
  injective : Function.Injective basis.mulVec
  /-- The columns span `𝔭⁻` at the base point. -/
  range_basis : basis.mulVecLin.range = D.pMinus D.base
  /-- `coord x` lists the coefficients in the basis of the Harish-Chandra coordinate of `x`. -/
  basis_mulVec_harishChandraCoord {x} : x ∈ D.domain →
    basis *ᵥ coord x = D.harishChandraCoord D.base x

end HermitianDatum

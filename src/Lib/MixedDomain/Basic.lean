import Lib.Hermitian.SymmetricSpace.Geodesic
import Lib.Lie.ShortGrading.Basic
import Lib.LinearAlgebra.Small.Span
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.MixedDomain.Representation

/-!
# Mixed Shimura data: Lie algebra, domain and automorphisms

This file defines the Lie algebra, the domain, the automorphisms and the special subdomains of a
mixed Shimura datum in integral coordinates. Such a datum `M` has a pure part, a Lie algebra
`𝔢 = ℤⁿ` with a hermitian symmetric domain `X`; a polarised representation `V = ℤ^α ⊕ ℤ^α` of Hodge
type `{(-1, 0), (0, -1)}`; and an invariant alternating map `ψ : V × V → W = ℤ^β`. Its Lie algebra
is `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, where `ad w` is `0, 0, 1, 2` on the summands. Its domain is
`X × V_ℝ × W_ℂ`; the arithmetic quotients of neat level are torsors under tori over abelian schemes
over pure Shimura varieties.

A point `p` has a Hodge cocharacter `μ p ∈ P_ℂ`. A rational subalgebra `U` defines the special
subdomain `μ p ∈ U_ℂ` and the weakly special subdomains `μ q - μ p ∈ U_ℂ`, called slices. The
integral automorphisms form a group that acts on the domain, by the Campbell–Hausdorff formula in
`V ⊕ W`. Each is a translation along the fibres over `X` times a linear part
(`Aut.eq_intTranslation_mul_linearPart`). `Lib.MixedDomain.RationalSubalgebra` and the later files
of the folder build on this one.

Reference: Gao, *Towards the André-Oort conjecture for mixed Shimura varieties*, 2017 (arXiv
1310.1302), Def. 2.1, §2.2, (4.1), (4.2), Def. 5.1–5.2; Pink, *Arithmetical compactification of
mixed Shimura varieties*, 1990, Ch. 1–2.
-/

open Matrix Complex
open scoped Pointwise

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (M : PolarizedMixedDatum n α β)

/-! ### The Lie algebra -/

/-- The index set of the standard basis of `P`: one index for `w`, then those of `𝔢`, `V` and
`W`. -/
abbrev Index (_ : PolarizedMixedDatum n α β) : Type := Unit ⊕ Fin n ⊕ (α ⊕ α) ⊕ β

/-- A shortcut for `DecidableEq M.Index`: for a product of data the search exceeds its size
limit. -/
instance : DecidableEq (Unit ⊕ Fin n ⊕ (α ⊕ α) ⊕ β) := inferInstance

/-- The Lie algebra `P_R = R w ⊕ 𝔢_R ⊕ V_R ⊕ W_R` over a ring `R`, in coordinates. The element `w`
acts by `0` on `𝔢`, by `1` on `V` and by `2` on `W`; `𝔢` acts on `V` by `rep` and trivially on `W`;
and the bracket of two vectors of `V` is their `pairing` in `W`. -/
abbrev LieAlg (R : Type) : Type := M.Index → R

namespace LieAlg

variable {M} {R S : Type}

/-- The element `t w + x + v + s` of `P_R`, with `x ∈ 𝔢_R`, `v ∈ V_R` and `s ∈ W_R`. -/
def mk (t : R) (x : Fin n → R) (v : α ⊕ α → R) (s : β → R) : M.LieAlg R :=
  Sum.elim (fun _ => t) (Sum.elim x (Sum.elim v s))

variable [CommRing R] [CommRing S]

/-- The coefficient of the element `w`, whose adjoint action grades `P` by weight. -/
def t : M.LieAlg R →ₗ[R] R := .proj (.inl ())

/-- The component in the pure part `𝔢`, of degree `0` for `ad w`. -/
def x : M.LieAlg R →ₗ[R] Fin n → R := .funLeft R R (.inr ∘ .inl)

/-- The component in the abelian part `V`, of degree `1` for `ad w`. -/
def v : M.LieAlg R →ₗ[R] α ⊕ α → R := .funLeft R R (.inr ∘ .inr ∘ .inl)

/-- The component in the toric part `W`, of degree `2` for `ad w`. -/
def s : M.LieAlg R →ₗ[R] β → R := .funLeft R R (.inr ∘ .inr ∘ .inr)

section Components

variable (a : M.LieAlg R)

@[simp] theorem t_mk (t : R) (x v s) : (mk t x v s : M.LieAlg R).t = t := (rfl)
@[simp] theorem x_mk (t : R) (x v s) : (mk t x v s : M.LieAlg R).x = x := (rfl)
@[simp] theorem v_mk (t : R) (x v s) : (mk t x v s : M.LieAlg R).v = v := (rfl)
@[simp] theorem s_mk (t : R) (x v s) : (mk t x v s : M.LieAlg R).s = s := (rfl)
@[simp] theorem t_comp (f : R → S) : t (f ∘ a) = f a.t := rfl
@[simp] theorem x_comp (f : R → S) : x (f ∘ a) = f ∘ a.x := rfl
@[simp] theorem v_comp (f : R → S) : v (f ∘ a) = f ∘ a.v := rfl
@[simp] theorem s_comp (f : R → S) : s (f ∘ a) = f ∘ a.s := rfl

@[ext high] theorem ext {a b : M.LieAlg R} (t : a.t = b.t) (x : a.x = b.x) (v : a.v = b.v)
    (s : a.s = b.s) : a = b :=
  funext (Sum.rec (fun _ => t) (Sum.rec (congrFun x) (Sum.rec (congrFun v) (congrFun s))))

@[simp] theorem eta : mk a.t a.x a.v a.s = a := ext rfl rfl rfl rfl
@[simp] theorem mk_zero : (mk 0 0 0 0 : M.LieAlg R) = 0 := ext rfl rfl rfl rfl

omit [CommRing R] in
@[simp] theorem comp_mk (f : R → S) (t x v s) :
    f ∘ (mk t x v s : M.LieAlg R) = mk (f t) (f ∘ x) (f ∘ v) (f ∘ s) := ext rfl rfl rfl rfl

end Components

/-- The bracket of `a = t w + x + v + s` and `a' = t' w + x' + v' + s'`, where `x, x' ∈ 𝔢`,
`v, v' ∈ V` and `s, s' ∈ W`. It has no component along `w`; its component in `𝔢` is `[x, x']`, in
`V` it is `t v' - t' v + ρ(x) v' - ρ(x') v`, and in `W` it is `2 t s' - 2 t' s + ψ(v, v')`. Here `ρ`
is the action `rep` of `𝔢` on `V` and `ψ` is the `pairing`; the factors `1` and `2` of `t` are the
degrees of `V` and `W` for `ad w`. -/
instance : LieRing (M.LieAlg R) where
  bracket a b := mk (t := 0) (x := ⁅a.x, b.x⁆)
    (v := a.t • b.v - b.t • a.v + M.rep R a.x *ᵥ b.v - M.rep R b.x *ᵥ a.v)
    (s := (2 * a.t) • b.s - (2 * b.t) • a.s + M.pairing R a.v b.v)
  add_lie a b c := by ext1 <;> simp [add_mulVec, mulVec_add] <;> module
  lie_add a b c := by ext1 <;> simp [add_mulVec, mulVec_add] <;> module
  lie_self a := by ext1 <;> simp
  leibniz_lie a b c := by
    ext1
    case t => simp
    case x => exact leibniz_lie a.x b.x c.x
    case v =>
      simp only [map_add, t_mk, x_mk, v_mk, rep_lie_eq_commutator, sub_mulVec, ← mulVec_mulVec,
        mulVec_add, mulVec_sub, mulVec_smul]
      module
    case s =>
      simp only [map_add, t_mk, v_mk, s_mk, LinearMap.add_apply, LinearMap.sub_apply, map_sub,
        LinearMap.smul_apply, _root_.map_smul, pairing_rep_mulVec, M.pairing_swap a.v b.v,
        M.pairing_rep_mulVec_comm c.x b.v a.v]
      module

instance : LieAlgebra R (M.LieAlg R) where
  lie_smul r a b := by
    dsimp only [Bracket.bracket]
    ext1 <;> simp [smul_mulVec, mulVec_smul] <;> module

section Bracket

variable (a b : M.LieAlg R)

@[simp] theorem t_lie : ⁅a, b⁆.t = 0 := (rfl)

@[simp] theorem x_lie : ⁅a, b⁆.x = ⁅a.x, b.x⁆ := (rfl)

@[simp] theorem v_lie :
    ⁅a, b⁆.v = a.t • b.v - b.t • a.v + M.rep R a.x *ᵥ b.v - M.rep R b.x *ᵥ a.v := (rfl)

@[simp] theorem s_lie :
    ⁅a, b⁆.s = (2 * a.t) • b.s - (2 * b.t) • a.s + M.pairing R a.v b.v := (rfl)

end Bracket

end LieAlg

/-! ### The exponential of `V ⊕ W` -/

section Exponential

variable {K : Type} [Field K] (l l' : α ⊕ α → K) (m m' : β → K) (b : M.LieAlg K)

/-- The adjoint action of an element of the nilpotent radical `V ⊕ W` has cube zero. -/
theorem ad_pow_three_eq_zero :
    (LieDerivation.ad K (M.LieAlg K) (.mk 0 0 l m)).toLinearMap ^ 3 = 0 := by
  refine LinearMap.ext fun b ↦ ?_
  ext1 <;> simp [pow_three]

variable [CharZero K]

/-- The automorphism `exp (ad z)` of `P` for `z = (l, m)` in the nilpotent radical `V ⊕ W`. -/
@[irreducible] def expAd : M.LieAlg K ≃ₗ⁅K⁆ M.LieAlg K :=
  (LieDerivation.ad K (M.LieAlg K) (.mk 0 0 l m)).exp
    (IsNilpotent.mk _ 3 (M.ad_pow_three_eq_zero l m))

/-- For `z = (l, m)` in `V ⊕ W`, the map `expAd l m` is `1 + ad z + (ad z)² / 2`. -/
theorem expAd_eq_add_lie_add_half_lie_lie {z : M.LieAlg K} (hz : z = .mk 0 0 l m) :
    M.expAd l m b = b + ⁅z, b⁆ + (1 / 2 : K) • ⁅z, ⁅z, b⁆⁆ := by
  rw [expAd, LieDerivation.exp_map_apply, IsNilpotent.exp_eq_sum (M.ad_pow_three_eq_zero l m)]
  simp [hz, Finset.sum_range_succ, pow_two, ← Rat.cast_smul_eq_qsmul K]

/-- The exponential of `(l, m)` in components. -/
@[simp] theorem expAd_apply : M.expAd l m b = .mk b.t b.x (b.v - b.t • l - M.rep K b.x *ᵥ l)
    (b.s - (2 * b.t) • m + M.pairing K l (b.v - (1 / 2 : K) • M.rep K b.x *ᵥ l)) := by
  rw [M.expAd_eq_add_lie_add_half_lie_lie l m b rfl]
  ext1 <;> simp <;> module

/-- The Campbell–Hausdorff formula in `V ⊕ W`: the product of the exponentials of `z` and `z'` is
the exponential of `z + z' + [z, z'] / 2`. -/
theorem expAd_expAd : M.expAd l m (M.expAd l' m' b) =
    M.expAd (l + l') (m + m' + (1 / 2 : K) • M.pairing K l l') b := by
  ext1 <;> simp [mulVec_add, M.pairing_rep_mulVec_comm b.x l' l] <;> module

end Exponential

/-! ### The domain -/

/-- The real vector space `𝔢_ℝ × V_ℝ × W_ℂ` of triples `(y, v, s)`. It contains the mixed domain as
the subset where `y` lies in the pure domain. -/
def Point (_ : PolarizedMixedDatum n α β) : Type := (Fin n → ℝ) × (α ⊕ α → ℝ) × (β → ℂ)
deriving NormedAddCommGroup, NormedSpace ℝ

namespace Point

variable {M}

/-- The point with components `y ∈ 𝔢_ℝ`, `v ∈ V_ℝ` and `s ∈ W_ℂ`. -/
def mk (y : Fin n → ℝ) (v : α ⊕ α → ℝ) (s : β → ℂ) : M.Point := (y, v, s)

/-- The component in `𝔢_ℝ`. On the mixed domain it is the projection to the pure domain. -/
def y : M.Point →L[ℝ] Fin n → ℝ := .fst ℝ _ _

/-- The component in `V_ℝ`: the real coordinate along the abelian fibre. -/
def v : M.Point →L[ℝ] α ⊕ α → ℝ := .fst ℝ _ (β → ℂ) ∘L .snd ℝ (Fin n → ℝ) _

/-- The component in `W_ℂ`: the coordinate along the torus fibre. -/
def s : M.Point →L[ℝ] β → ℂ := .snd ℝ (α ⊕ α → ℝ) _ ∘L .snd ℝ (Fin n → ℝ) _

variable {p q : M.Point} in
@[ext] theorem ext (y : p.y = q.y) (v : p.v = q.v) (s : p.s = q.s) : p = q :=
  Prod.ext y (Prod.ext v s)

@[simp] theorem y_mk (y v s) : (mk y v s : M.Point).y = y := rfl
@[simp] theorem v_mk (y v s) : (mk y v s : M.Point).v = v := rfl
@[simp] theorem s_mk (y v s) : (mk y v s : M.Point).s = s := rfl

/-- The Hodge cocharacter of `p = (y, v, s)`, as an element of `P_ℂ`. It is
`exp (ad s) exp (ad v) (-i y - w / 2)` written in components (`μ_eq_expAd`). For `p` in the domain,
`ad (μ p)` has its eigenvalues among `-1`, `0` and `1`. -/
def μ (p : M.Point) : M.LieAlg ℂ :=
  .mk (-1 / 2) (-I • ofReal ∘ p.y) ((1 / 2 : ℂ) • ofReal ∘ p.v + I • ofReal ∘ (M.rep ℝ p.y *ᵥ p.v))
    (p.s + (I / 2) • ofReal ∘ M.pairing ℝ p.v (M.rep ℝ p.y *ᵥ p.v))

/-- The cocharacter of `(y, v, s)` is the image of `-i y - w / 2` under the exponential of
`(v, s)`. -/
theorem μ_eq_expAd (p : M.Point) :
    p.μ = M.expAd (ofReal ∘ p.v) p.s (.mk (-1 / 2) (-I • ofReal ∘ p.y) 0 0) := by
  ext1 <;> simp [μ, smul_mulVec, ofReal_comp_pairing, ofReal_comp_rep_mulVec, -neg_smul] <;> module

/-- The translate `(y, l + v, m + s + ψ(l, v) / 2)` of `p = (y, v, s)` by `l ∈ V_ℝ` and `m ∈ W_ℂ`:
the product of `(l, m)` and `(v, s)` in the Heisenberg group `V_ℝ × W_ℂ`, the fibre over `y`. -/
def translate (p : M.Point) (l : α ⊕ α → ℝ) (m : β → ℂ) : M.Point :=
  .mk p.y (l + p.v) (m + p.s + (1 / 2 : ℂ) • ofReal ∘ M.pairing ℝ l p.v)

/-- Translation by `(l, m)` moves the cocharacter by the exponential of `(l, m)`. -/
theorem μ_translate (p : M.Point) (l m) : (p.translate l m).μ = M.expAd (ofReal ∘ l) m p.μ := by
  simp [μ_eq_expAd, expAd_expAd, translate, ofReal_comp_pairing, -expAd_apply]

end Point

/-- The mixed domain `X × V_ℝ × W_ℂ`, where `X` is the hermitian symmetric domain of the pure part.
It uniformises a connected mixed Shimura variety. -/
def domain : Set M.Point := {p | p.y ∈ M.pure.domain}

variable {M}

/-- The special subdomain of a rational subalgebra `U`: the points of the domain whose Hodge
cocharacter lies in `U_ℂ`. If it is nonempty, it covers a special subvariety. -/
def specialSubdomain (U : LieSubalgebra ℚ (M.LieAlg ℚ)) : Set M.Point :=
  {p ∈ M.domain | p.μ ∈ U.complexSpan}

/-- The point `p` lies in the domain, and its Hodge cocharacter normalises `U_ℂ`, so that `U` is a
Hodge subalgebra at `p`. Under this condition `slice U p` is a weakly special subdomain. -/
abbrev IsNormalizedBy (U : LieSubalgebra ℚ (M.LieAlg ℚ)) (p : M.Point) : Prop :=
  Cocharacter.IsStableAt (L := M.LieAlg ℂ) M.domain Point.μ U.complexSpan p

/-- The slice through `p` in the direction of `U`: the points of the domain whose Hodge cocharacter
differs from that of `p` by an element of `U_ℂ`. If `p` normalises `U`, it is a weakly special
subdomain. For example, `U = V ⊕ W` gives the fibre through `p` over the pure domain. -/
abbrev slice (U : LieSubalgebra ℚ (M.LieAlg ℚ)) (p : M.Point) : Set M.Point :=
  Cocharacter.sliceOf (L := M.LieAlg ℂ) M.domain Point.μ U.complexSpan p

/-- The *Mumford–Tate algebra* of `p`: the smallest rational subalgebra of `P` whose complex span
contains the Hodge cocharacter of `p`. -/
def mumfordTateAlgebra (p : M.Point) :
    LieSubalgebra ℚ (M.LieAlg ℚ) := sInf {U | p.μ ∈ U.complexSpan}

/-! ### Automorphisms -/

variable (M) in
/-- An integral automorphism of a mixed datum: a linear part `(γ, g)`, which acts on `𝔢` and `V`,
fixes `w` and `W` and preserves the pure domain and the polarisation, followed by the translation by
`(4 l, m) ∈ 4 V_ℤ × W_ℤ`. The factor `4` makes the term `ψ / 2` of the group law integral, and the
translations are periods of the theta functions of level four. The arithmetic groups by which
the domain is divided are subgroups of this group. -/
@[ext]
structure Aut where
  /-- The action of the linear part on `𝔢`, an integral automorphism of the pure domain. -/
  γ : M.pure.aut
  /-- The action of the linear part on `V`, which preserves the polarisation. -/
  g : symplecticGroup α ℤ
  /-- A quarter of the translation in `V`. -/
  l : α ⊕ α → ℤ
  /-- The translation in `W`. -/
  m : β → ℤ
  /-- `g` intertwines the action of `x` on `V` with that of `γ x`. -/
  mul_rep : ∀ x, g.1 * M.rep ℤ x = M.rep ℤ (γ.1.1 *ᵥ x) * g.1
  /-- `g` commutes with the endomorphisms of the datum. -/
  commute_ε : ∀ o, Commute g.1 (M.ε o)

namespace Aut

-- The components of a product, an inverse and `1` are the lemmas `γ_mul`, `l_inv`, `g_one`, ….
initialize_simps_projections Aut (as_prefix γ, as_prefix g, as_prefix l, as_prefix m)

section Linear

variable (a : M.Aut) {R : Type} [CommRing R]

/-- The matrix `γ` is an automorphism of `𝔢_ℝ` that maps the pure domain into itself. -/
theorem isRealAut : M.pure.IsRealAut (a.γ.1.1.map (↑)) := HermitianDatum.isRealAut_coe a.γ

/-- The identity `g (x · v) = (γ x) · (g v)` holds over every ring. -/
theorem map_mul_rep (x : Fin n → R) :
    a.g.1.map (↑) * M.rep R x = M.rep R (a.γ.1.1.map (↑) *ᵥ x) * a.g.1.map (↑) := by
  -- Both sides are linear in `x`, and the basis vectors are integral.
  have on_basis (i : Fin n) : a.g.1.map (↑) * M.rep R (Pi.single i 1) =
      M.rep R (a.γ.1.1.map (↑) *ᵥ Pi.single i 1) * a.g.1.map (↑) := by
    have image := congrArg (·.map (Int.castRingHom R)) (a.mul_rep (Pi.single i 1))
    simp only [Matrix.map_mul, map_rep] at image
    convert image using 3 <;> ext <;> simp [Pi.single_apply]
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, on_basis]

/-- The matrix `g` preserves the polarisation over every ring. -/
theorem transpose_mul_J_mul : (a.g.1.map (↑))ᵀ * J α R * a.g.1.map (↑) = J α R :=
  SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem a.g.2 (Int.castRingHom R))

/-- The linear part of an automorphism preserves the bracket `V × V → W` over every ring. -/
theorem pairing_mulVec (v v' : α ⊕ α → R) :
    M.pairing R (a.g.1.map (↑) *ᵥ v) (a.g.1.map (↑) *ᵥ v') = M.pairing R v v' := by
  simpa using M.pairing_mulVec_of_commute v v' (c := 1) (by simp [a.transpose_mul_J_mul])
    fun o ↦ (a.commute_ε o).map (Int.castRingHom R).mapMatrix

/-- The map `g` is an isometry from the Hodge form of `V_ℝ` at `y` to the Hodge form at `γ y`. -/
theorem fibreHodgeForm_equivariant (y : Fin n → ℝ) :
    (a.g.1.map (↑))ᵀ * M.fibreHodgeForm (a.γ.1.1.map (↑) *ᵥ y) * a.g.1.map (↑) =
      M.fibreHodgeForm y := by
  rw [fibreHodgeForm, mul_assoc, mul_assoc, ← a.map_mul_rep]
  simp [fibreHodgeForm, ← mul_assoc, a.transpose_mul_J_mul]

end Linear

/-- Automorphisms multiply as in a semidirect product of the linear parts with the translations.
The term `ψ (4 l, 4 g l') / 2` is the Campbell–Hausdorff correction in `V ⊕ W`. -/
@[simps -isSimp -fullyApplied]
instance : Mul M.Aut where
  mul a b :=
    { γ := a.γ * b.γ
      g := a.g * b.g
      l := a.l + a.g.1 *ᵥ b.l
      m := a.m + b.m + 8 • M.pairing ℤ a.l (a.g.1 *ᵥ b.l)
      mul_rep x := by
        simpa only [Subgroup.coe_mul, Submonoid.coe_mul, Units.val_mul, ← mulVec_mulVec] using!
          SemiconjBy.mul_left (a.mul_rep _) (b.mul_rep x)
      commute_ε o := (a.commute_ε o).mul_left (b.commute_ε o) }

@[simps -fullyApplied]
instance : One M.Aut where
  one :=
    { γ := 1
      g := 1
      l := 0
      m := 0
      mul_rep x := by simp
      commute_ε o := .one_left _ }

@[simps -isSimp -fullyApplied]
instance : Inv M.Aut where
  inv a :=
    { γ := a.γ⁻¹
      g := a.g⁻¹
      l := -(a.g⁻¹.1 *ᵥ a.l)
      m := -a.m
      mul_rep x := by
        have semiconj : SemiconjBy a.g.1 (M.rep ℤ (a.γ⁻¹.1.1 *ᵥ x)) (M.rep ℤ x) := by
          rw [SemiconjBy, a.mul_rep, mulVec_mulVec, Subgroup.coe_inv, Units.mul_inv, one_mulVec]
        exact semiconj.units_inv_symm_left (a := (symplecticGroup α ℤ).subtype.toHomUnits a.g)
      commute_ε o :=
        (a.commute_ε o).units_inv_left (u := (symplecticGroup α ℤ).subtype.toHomUnits a.g) }

/-- An automorphism acts on a point `(y, v, s)` by its linear part, followed by its translation. -/
instance : SMul M.Aut M.Point where
  smul a p := (Point.mk (a.γ.1.1.map (↑) *ᵥ p.y) (a.g.1.map (↑) *ᵥ p.v) p.s).translate
    ((4 : ℝ) • (↑) ∘ a.l) ((↑) ∘ a.m)

section Components

variable (a : M.Aut) (p : M.Point)

@[simp] theorem y_smul : (a • p).y = a.γ.1.1.map (↑) *ᵥ p.y := rfl

@[simp] theorem v_smul : (a • p).v = (4 : ℝ) • (↑) ∘ a.l + a.g.1.map (↑) *ᵥ p.v := rfl

@[simp] theorem s_smul : (a • p).s = (↑) ∘ a.m + p.s +
    (1 / 2 : ℂ) • ofReal ∘ M.pairing ℝ ((4 : ℝ) • (↑) ∘ a.l) (a.g.1.map (↑) *ᵥ p.v) := rfl

end Components

instance : Group M.Aut := .ofLeftAxioms
  (assoc := fun a b c => by
    -- Expand both products. The term `ψ (g l', g g' l'')` is `ψ (l', g' l'')`.
    have invariant (v v') : M.pairing ℤ (a.g.1 *ᵥ v) (a.g.1 *ᵥ v') = M.pairing ℤ v v' :=
      a.pairing_mulVec v v'
    refine Aut.ext (mul_assoc ..) (mul_assoc ..) ?_ ?_ <;>
      simp [l_mul, m_mul, g_mul, mulVec_add, ← mulVec_mulVec, invariant, -nsmul_eq_mul] <;> module)
  (one_mul := fun a => Aut.ext (one_mul _) (one_mul _) (by simp [l_mul]) (by simp [m_mul]))
  (inv_mul_cancel := fun a => Aut.ext (inv_mul_cancel _) (inv_mul_cancel _) (neg_add_cancel _)
    (by simp [m_mul, l_inv, g_inv, m_inv]))

instance : MulAction M.Aut M.Point where
  one_smul p := by ext1 <;> simp
  mul_smul a b p := by
    -- Read the translation of `a * b` over `ℝ` and `ℂ`, and compare the three components.
    have l_eq : (↑) ∘ (a * b).l = (↑) ∘ a.l + a.g.1.map ((↑) : ℤ → ℝ) *ᵥ (↑) ∘ b.l := by
      simp [l_mul, funext_iff, ← intCast_comp_mulVec]
    have m_eq (k) : ((a * b).m k : ℂ) =
        a.m k + b.m k + 8 * M.pairing ℝ ((↑) ∘ a.l) (a.g.1.map (↑) *ᵥ (↑) ∘ b.l) k := by
      simp [m_mul, ← intCast_comp_mulVec, ← intCast_comp_pairing]
    ext <;> simp [γ_mul, g_mul, l_eq, m_eq, map_mul_intCast, ← mulVec_mulVec, mulVec_add,
      mulVec_smul, pairing_mulVec] <;> ring

/-- An automorphism maps the mixed domain onto itself. -/
theorem smul_mem_domain_iff (a : M.Aut) (p : M.Point) : a • p ∈ M.domain ↔ p ∈ M.domain :=
  ⟨fun mem ↦ inv_smul_smul a p ▸ a⁻¹.isRealAut.mapsTo mem, (a.isRealAut.mapsTo ·)⟩

/-- The automorphisms act on the mixed domain, a stable subset of the space of points. -/
instance : MulAction M.Aut M.domain :=
  SubMulAction.mulAction ⟨M.domain, fun a {p} => (a.smul_mem_domain_iff p).2⟩

/-- The linear part, or Levi component, of an automorphism: it has the same action `(γ, g)` on `𝔢`
and `V`, and no translation. -/
def linearPart : M.Aut →* M.Aut where
  toFun a := { a with l := 0, m := 0 }
  map_one' := rfl
  map_mul' a b := Aut.ext rfl rfl (by simp [l_mul]) (by simp [m_mul])

/-! ### The action on the Lie algebra -/

variable (a : M.Aut) {R : Type} [CommRing R]

variable (R) in
/-- The matrix on `P_R` of the linear part of an automorphism `a`, that is, of `a` without its
translation. It is block diagonal: the matrix `a.γ` on `𝔢`, the matrix `a.g` on `V`, and the
identity on the grading element and on `W`. These matrices form a representation of the automorphism
group, its action on the associated graded of `P_R`. -/
def linearMatrix : M.Aut →* Matrix M.Index M.Index R where
  toFun a := fromBlocks 1 0 0 (fromBlocks (a.γ.1.1.map (↑)) 0 0 (fromBlocks (a.g.1.map (↑)) 0 0 1))
  map_one' := by simp
  map_mul' a b := by simp [fromBlocks_multiply, γ_mul, g_mul, map_mul_intCast]

theorem linearMatrix_mulVec (b : M.LieAlg R) :
    a.linearMatrix R *ᵥ b = LieAlg.mk b.t (a.γ.1.1.map (↑) *ᵥ b.x) (a.g.1.map (↑) *ᵥ b.v) b.s := by
  simp [linearMatrix, LieAlg.mk, fromBlocks_mulVec]
  rfl

/-- The linear part of an automorphism preserves the bracket. -/
theorem linearMatrix_mulVec_lie (b c : M.LieAlg R) :
    a.linearMatrix R *ᵥ ⁅b, c⁆ = ⁅a.linearMatrix R *ᵥ b, a.linearMatrix R *ᵥ c⁆ := by
  simp only [linearMatrix_mulVec]
  ext1
  case t => simp
  case x => exact (HermitianDatum.isEndomorphism_of_mem_aut a.γ.2 R).mulVec_lie b.x c.x
  case v => simp [mulVec_add, mulVec_sub, mulVec_smul, map_mul_rep]
  case s => simp [pairing_mulVec]

/-- The linear part `(γ, g)` conjugates the exponential of `(l, m)` to that of `(g l, m)`. -/
theorem linearMatrix_mulVec_expAd {K : Type} [Field K] [CharZero K] (l m) (c : M.LieAlg K) :
    a.linearMatrix K *ᵥ M.expAd l m c = M.expAd (a.g.1.map (↑) *ᵥ l) m (a.linearMatrix K *ᵥ c) := by
  ext1 <;> simp [linearMatrix_mulVec, mulVec_sub, mulVec_smul, map_mul_rep, ← a.pairing_mulVec l]

/-- The linear part of `a` followed by its translation, composed with the exponential of the
components `(v, s)` of `p`, is the exponential of those of `a • p` composed with the linear
part. -/
theorem expAd_linearMatrix_mulVec_expAd (p : M.Point) (c : M.LieAlg ℂ) :
    M.expAd ((4 : ℂ) • (↑) ∘ a.l) ((↑) ∘ a.m) (a.linearMatrix ℂ *ᵥ M.expAd (ofReal ∘ p.v) p.s c) =
      M.expAd (ofReal ∘ (a • p).v) (a • p).s (a.linearMatrix ℂ *ᵥ c) := by
  have cast : ofReal ∘ ((4 : ℝ) • (↑) ∘ a.l) = (4 : ℂ) • (↑) ∘ a.l := funext (by simp)
  rw [linearMatrix_mulVec_expAd, expAd_expAd, v_smul, s_smul, ofReal_comp_add, ofReal_comp_pairing,
    ofReal_comp_intCast_mulVec, cast]

end Aut

/-! ### Translations -/

variable (M) in
/-- The translation by `4 l ∈ 4 V_ℤ` and `m ∈ W_ℤ`, an automorphism with trivial linear part. It
moves points along the fibres of the mixed domain over `X`. -/
def intTranslation (l : α ⊕ α → ℤ) (m : β → ℤ) : M.Aut := { (1 : M.Aut) with l, m }

theorem intTranslation_smul (l m) (p : M.Point) :
    M.intTranslation l m • p = p.translate ((4 : ℝ) • (↑) ∘ l) ((↑) ∘ m) := by
  ext1 <;> simp [intTranslation, Point.translate]

/-- An automorphism is a translation times its linear part. -/
theorem Aut.eq_intTranslation_mul_linearPart (a : M.Aut) :
    a = M.intTranslation a.l a.m * a.linearPart := by
  refine Aut.ext (one_mul a.γ).symm (one_mul a.g).symm ?_ ?_ <;>
    simp [intTranslation, linearPart, l_mul, m_mul]

/-! ### Special sets and the size of a datum -/

/-- The set `S` is the `Γ`-orbit of a nonempty special subdomain, that is, the preimage in the
domain of a special subvariety of the quotient by `Γ`. -/
def IsSpecial (Γ : Subgroup M.Aut) (S : Set M.Point) : Prop :=
  ∃ U, (specialSubdomain U).Nonempty ∧ S = Zariski.orbit Γ (specialSubdomain U)

/-- The set `S` is the `Γ`-orbit of a nonempty special subdomain whose subalgebra is spanned by
integer vectors with entries of absolute value at most `B`. -/
def IsSpecialOfComplexityLE (Γ : Subgroup M.Aut) (S : Set M.Point) (B : ℕ) : Prop :=
  ∃ U, (specialSubdomain U).Nonempty ∧ U.SpanSizeLE B ∧ S = Zariski.orbit Γ (specialSubdomain U)

/-- The `Γ`-orbit of the special subdomain of the Mumford–Tate algebra of `p`: the preimage in the
domain of the smallest special subvariety through the image of `p`. -/
def specialClosure (Γ : Subgroup M.Aut) (p : M.Point) : Set M.Point :=
  Zariski.orbit Γ (specialSubdomain (mumfordTateAlgebra p))

variable (M) in
/-- The datum has size at most `B`: the ranks of `𝔢`, `V` and `W`, the absolute values of the
structure constants of `𝔢` and of its action on `V`, and the norm of the base point of the hermitian
domain are at most `B`. -/
structure SizeLE (B : ℕ) : Prop where
  /-- The bound for the rank and the structure constants of `𝔢` and for the base point. -/
  pure : M.pure.SizeLE B
  /-- The bound for the rank of `V`. -/
  card_α : Fintype.card α + Fintype.card α ≤ B
  /-- The bound for the rank of `W`. -/
  card_β : Fintype.card β ≤ B
  /-- The bound for the entries of the action of `𝔢` on `V`. -/
  ρ : ∀ i j j', (M.ρ i j j').natAbs ≤ B

/-- If the datum has size at most `B`, the abelian fibres have dimension at most `B`. -/
theorem SizeLE.genus_le {B : ℕ} (size : M.SizeLE B) : Fintype.card α ≤ B :=
  le_self_add.trans size.card_α

theorem SizeLE.card_sum {B : ℕ} (size : M.SizeLE B) : Fintype.card (α ⊕ α) ≤ B :=
  Fintype.card_sum.trans_le size.card_α

end PolarizedMixedDatum

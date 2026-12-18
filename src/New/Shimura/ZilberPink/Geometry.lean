import Lib.Optimal.FormModel.Quotient
import Lib.Optimal.PilaZannier.LargeOrbits
import Lib.Hermitian.SliceConjugation.SpecialDim
import New.Shimura.CanonicalTower.Graph
import New.Shimura.CanonicalTower.Small
import New.Shimura.CanonicalTower.Existence
import New.Shimura.CanonicalTower.QuasiSplit
import New.Shimura.ZilberPink.Counting.TameOnSiegelSet

/-!
# The special subvarieties of a small model

This file shows that the special subvarieties of a pure Shimura variety (`Model.specialGeometry`)
have the properties on which `OptimalPoints` and `Main` run the Pila–Zannier argument. Let
`X ⊆ 𝔤_ℝ` be the domain of a datum `D` (a Lie algebra over `ℤ` with a base point), and `P` a
projective model of `Γ \ X` whose data are bounded by `σ s` (`Model.SizeLE`), for a growth scale
`σ` that absorbs the Ackermann row `ack 8`; *small* means at most `σ (s + c)`, with `c` absolute.
The special subvarieties are the nonempty sets `Γ (X ∩ U_ℝ)` for rational subalgebras `U`. The
*hull* of a point is the least special subvariety through it, and the *complexity* of a special
subvariety is the least denominator (`HermitianDatum.den`) of a subalgebra `U` that defines it.

Main result (`Model.SizeLE.isDefinedOver`): an automorphism `τ` of `ℂ` that fixes the algebraic
numbers of small degree and height carries each point to one whose hull has no larger dimension.
This is known; the bound is the effective part. It takes three steps. Map `D` to a quasi-split
datum, keeping the dimensions of hulls, since canonical towers (`CongruenceTower`, a weak form of
canonical models) are constructed for such data. In the tower `τ` does not raise the dimension of a
hull. Finally the graph of the map has small equations, so `τ` preserves it, and the statement comes
back to `P`.

Reference: conjugation of arithmetic varieties: Milne, Kazhdan's theorem on arithmetic varieties,
2001, Thm 0.1; special subvarieties: Daw, Ren, Applications of the hyperbolic Ax-Schanuel
conjecture, 2017, §2.
-/

open IntermediateField Matrix Set

noncomputable section

namespace HermitianDatum.Model

variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s : ℕ} (P : D.Model)

/-- The complexity of the special subvarieties of a model: `S` has complexity at most `N` if
`S = Γ (X ∩ U_ℝ)` for a subalgebra `U` such that the Killing-orthogonal projection onto `U` has
denominator at most `N`. There are finitely many such `S`, since each is also defined by a
subalgebra spanned by integral vectors of bounded size. -/
def specialComplexity : P.specialGeometry.Complexity where
  AtMost S N := ∃ U, D.den U ≤ N ∧ U.IsSubalgebra ∧ (D.subdomain U).Nonempty ∧
    S = Zariski.orbit P.Γ (D.subdomain U)
  mono _ _ _ le := .imp fun _ => .imp_left le.trans'
  finite N := by
    -- Take a level of some scale that bounds `N` and the rank and at which the translates of the
    -- Siegel set cover `X`.
    let σ := GrowthScale.slowest
    obtain ⟨s, reduces, size, N_le⟩ := ((eventually_siegelSetCovers P.Γ σ).and
      ((D.eventually_sizeLE σ).and (σ.eventually_le N))).exists
    have few : {V : Submodule ℚ (Fin n → ℚ) | V.SpanSizeLE (σ (s + 30))}.Finite :=
      Set.finite_of_encard_le_coe (Submodule.encard_spanSizeLE_le (by small [size.dim_le]))
    refine (few.image fun U => Zariski.orbit P.Γ (D.subdomain U)).subset ?_
    rintro _ ⟨-, U, den, hU, ⟨x, hx⟩, rfl⟩
    obtain ⟨γ, hγ, reduced⟩ := reduces hx.1
    obtain ⟨V, -, -, spanned, eq⟩ := exists_spanSizeLE_orbit_eq size.dim_le hU
      (den.trans (mod_cast N_le)) ⟨γ, hγ, x, hx, rfl⟩ reduced
    exact ⟨V, spanned, eq.symm⟩

namespace SizeLE

variable {P} (R : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 8))
include R hσ

/-- **Conjugation over the small numbers does not raise the dimension of hulls.** Let the field `K`
contain the roots of the nonzero integer polynomials of degree at most `g` and `ℓ¹`-norm at most
`2 ^ g`, where `g = σ (s + 10 ^ 9)` (`Size.smallPolyRoots g ∅`). Then the model and the family of
its special subvarieties are defined over `K` in the sense of `IsDefinedOver`: under each
automorphism of `ℂ` over `K`, each point `y` has a conjugate `y'`, and the least special subvariety
through `y'` has dimension at most that through `y`. The margin `10 ^ 9` and the hypothesis that one
step of `σ` outgrows the Ackermann function `ack 8` leave room for the construction of canonical
towers. -/
theorem isDefinedOver {K : Subfield ℂ}
    (small : Size.smallPolyRoots (σ (s + 10 ^ 9)) ∅ ⊆ (K : Set ℂ)) :
    P.specialGeometry.IsDefinedOver K := fun τ y hy => by
  -- Map `D` by a small morphism `α` to a datum with a small tower `T`. The kernel of `α` fixes all
  -- points, so `α` keeps the dimensions of hulls.
  obtain ⟨_, D', T, α, hT, hα, den, kernel⟩ :=
    exists_isMorphism_congruenceTower_isSmall R.sizeLE.toSizeLE (hσ.of_ack_le (by norm_num))
  have keeps {x} (hx) :
      T.baseModel.specialGeometry.hullDim (α.map (↑) *ᵥ x) = P.specialGeometry.hullDim x :=
    hα.hullDim_mulVec P T.baseModel hx (kernel x hx)
  -- The graph of `α` has small equations, so `τ` preserves it: some `y'` is conjugate to `y` in
  -- `P`, with `α y'` conjugate to `α y` in the base of the tower.
  have fixes {t} (le : t ≤ s + 10 ^ 9) (a) (ha : a ∈ Size.smallPolyRoots (σ t) ∅) :
      (τ : ℂ ≃+* ℂ) a = a :=
    τ.commutes ⟨a, small (Size.mem_smallPolyRoots_of_le ha le)⟩
  obtain ⟨y', hy', same : Proportional (P.θ y') (τ ∘ P.θ y),
      image : Proportional (T.θ (α.map (↑) *ᵥ y')) (τ ∘ T.θ (α.map (↑) *ᵥ y))⟩ :=
    (R.of_le (by omega)).exists_proportional_comp hT.absorbs_ack_four
      hT.sizeLE_baseModel hα (by small [den]) hy (fixes (by omega))
  -- In the tower this conjugation comes with a marking, so does not raise the dimension of hulls.
  obtain ⟨u, marking⟩ := CongruenceTower.exists_marking_of_proportional
    (fixes (by omega) _ hT.ζ_mem_smallPolyRoots) (hα.mapsTo hy) (hα.mapsTo hy') image.symm
  refine ⟨y', ⟨hy, hy', same.symm⟩, ?_⟩
  rw [← keeps hy, ← keeps hy']
  exact CongruenceTower.hullDim_le_of_marking marking

end SizeLE

end HermitianDatum.Model

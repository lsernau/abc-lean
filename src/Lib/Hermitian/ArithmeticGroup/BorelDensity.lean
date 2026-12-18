import Lib.Automorphic.BailyBorel.Embedding
import Lib.Hermitian.PeriodMap.Branch

/-!
# Borel density

This file proves the Borel density theorem, in a linear form, for an arithmetic group `Λ` of
automorphisms of a hermitian symmetric domain with Lie algebra `𝔤`. Let `U` be the direction of a
weakly special subdomain, a slice (`IsSliceDirection`); for the whole domain it is the sum of the
noncompact `ℚ`-simple factors of `𝔤`. For `a` in `U` and any vector `ξ`, `[a, ξ]` is a linear
combination of the `γ ξ - ξ`, where `γ ∈ Λ` maps the slice onto itself (`borel_density`). The slice
of `U` through a point `y` that normalises `U` is the part of the domain `X` in `y + U_ℝ`.

By a linear substitute for the monodromy theorem for subvarieties (`Lib.Hermitian.PeriodMap.Branch`)
the slice is a branch of its image in the quotient by a subgroup of level three. The result is used
for strong approximation, for automorphic forms and for the rigidity of projective models.

Reference: Milne, Introduction to Shimura varieties, 2017, Thm 3.19; Witte Morris, Introduction to
arithmetic groups, 2015, Thm 4.5.1 (Borel 1960).
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Λ : Subgroup D.aut}
  {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}
  {R : Type} [CommRing R] [Algebra ℚ R] {z : Fin n → R}

/-- **Borel density on a slice.** Let `Λ` be an arithmetic group, `U` the direction of its slice `S`
through `y`, and `R` a `ℚ`-algebra. An `R`-module that contains `γ ξ - ξ` for all `γ ∈ Λ` with
`γ S = S` contains `[z, ξ]` for all `z ∈ U ⊗ R`. -/
theorem borel_density [Λ.FiniteIndex] (hU : D.IsSliceDirection U y)
    (hz : z ∈ U.piBaseChange R) {ξ : Fin n → R} {W : Submodule R (Fin n → R)}
    (mem : ∀ γ ∈ Λ, γ • D.slice U y = D.slice U y → γ.1.1.map (↑) *ᵥ ξ - ξ ∈ W) : ⁅z, ξ⁆ ∈ W := by
  -- The quotient by the elements of `Λ` of level three has an algebraic model `P`. There the slice
  -- is a branch of its image.
  obtain ⟨P, eq⟩ := exists_model (Γ := Λ ⊓ D.congruenceSubgroup 3) inf_le_right
  exact (P.isBranch_slice hU).lie_mem (fun γ ⟨hγ, keeps⟩ ↦ mem γ (eq.le hγ).1 keeps)
    (by rwa [hU.rationalDirection_eq])

end HermitianDatum

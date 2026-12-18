import Lib.CommAlg.Etale.Away
import Lib.Valuation.Derivation.Coordinates
import Lib.CommAlg.Affine.JacobianCriterion
import Lib.PowerSeries.Adic
import Lib.CommAlg.IntegralExtension.Basic

/-!
# Integrality of expansions in power series

This file shows that integrality of power series expansions passes from coordinates to all
functions. Let `V` be a subring of `K`. An expansion is a ring homomorphism from `E` to the power
series over `K` whose constant terms lie in `V`.

Let the `d tᵢ` generate the differentials of `E` over `A`. If the members of `A` and the `tᵢ` have
expansions with coefficients in `V`, so have all members of `E`
(`mem_withCoeffsIn_of_span_eq_top`): once the lower coefficients lie in `V`, the next one is a
derivation modulo `V`. This serves étale coordinates (`Lib.Abelian.Semistable.SmoothValuation`,
`Lib.Hermitian.IntegralModel.WronskianChart`) and unramified extensions
(`Lib.LaurentSeries.Eisenstein`).
-/

open Finset KaehlerDifferential

namespace MvPowerSeries

variable {A E K ι σ : Type*} [CommRing A] [CommRing E] [Algebra A E] [CommRing K]

/-- The subring of the power series in the variables `σ` all of whose coefficients lie in the
subring `V`. For a valuation ring `V` these are the integral series. -/
noncomputable def withCoeffsIn (V : Subring K) (σ : Type*) : Subring (MvPowerSeries σ K) :=
  (map (σ := σ) V.subtype).range

theorem mem_withCoeffsIn {V : Subring K} {F : MvPowerSeries σ K} :
    F ∈ withCoeffsIn V σ ↔ ∀ α, coeff α F ∈ V :=
  ⟨fun ⟨G, eq⟩ α ↦ eq ▸ (coeff α G).2, fun mem ↦ ⟨fun α ↦ ⟨_, mem α⟩, rfl⟩⟩

/-- **Integrality of expansions.** Let the `d tᵢ` generate the differentials of `E` over `A`. Let
`Φ` be a homomorphism from `E` to power series with constant terms in `V`. If the `Φ r` for `r` in
`A` and the `Φ tᵢ` have coefficients in `V`, so have all `Φ b`. -/
theorem mem_withCoeffsIn_of_span_eq_top {t : ι → E}
    (span : Submodule.span E (.range fun i ↦ D A E (t i)) = ⊤) {V : Subring K}
    {Φ : E →+* MvPowerSeries σ K} (origin : ∀ b, constantCoeff (Φ b) ∈ V)
    (base : ∀ r, Φ (algebraMap A E r) ∈ withCoeffsIn V σ)
    (coords : ∀ i, Φ (t i) ∈ withCoeffsIn V σ) (b : E) : Φ b ∈ withCoeffsIn V σ := by
  -- Induct on the exponent `α`. It suffices that its coefficient is a derivation modulo `V`.
  classical
  simp only [mem_withCoeffsIn] at base coords ⊢
  intro α
  induction α using WellFoundedLT.induction generalizing b with | ind α ih
  obtain rfl | ne := eq_or_ne α 0
  · exact origin b
  refine apply_mem_of_leibniz span (constantCoeff.comp Φ) (fun b _ ↦ mul_mem (origin b))
    (δ := (coeff α <| Φ ·)) (by simp) (fun b b' ↦ ?_) (base · α) (coords · α) b
  -- In the coefficient of a product, the terms without a constant term lie in `V`.
  have inner : ∑ p ∈ HasAntidiagonal.antidiagonal α \ {(0, α), (α, 0)},
      coeff p.1 (Φ b) * coeff p.2 (Φ b') ∈ V := by
    refine sum_mem fun ⟨β, γ⟩ mem ↦ ?_
    obtain ⟨rfl, β_ne, γ_ne⟩ : β + γ = α ∧ (β, γ) ≠ (0, α) ∧ (β, γ) ≠ (α, 0) := by simpa using mem
    have β_lt : β < β + γ := by simpa [pos_iff_ne_zero] using γ_ne
    have γ_lt : γ < β + γ := by simpa [pos_iff_ne_zero] using β_ne
    exact mul_mem (ih β β_lt b) (ih γ γ_lt b')
  rw [sum_sdiff_eq_sub (by simp [insert_subset_iff]), sum_pair (by simp [ne])] at inner
  simpa [coeff_mul, mul_comm] using inner

end MvPowerSeries

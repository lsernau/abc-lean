import Mathlib

/-!
# Summable families as measures

This file treats an absolutely summable family of reals `μ ∈ ℓ¹(ι, ℝ)` as a finite signed measure on
the index set `ι`, so that measures form a Banach space. The integral of a family `κ` in the unit
ball of a Banach space is the sum `∑ μ i • κ i`. It is a continuous linear function of `μ`
(`lp.integrate`), of norm at most one (`lp.norm_integrate_le`). A *probability* is a nonnegative
family of sum one (`lp.IsProbability`). These notions are used for the area of a polygon with
infinitely many edges (`Lib.Analysis.Sequence.Isoperimetric`) and for the probability attached to a
vector of `ℓ²` (`Lib.Analysis.Sequence.ProbabilityDistribution`).
-/

open ContinuousLinearMap
open scoped ENNReal lp

namespace lp

variable {ι : Type*}

/-! ### Integration -/

section Integrate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {κ : ι → E}

/-- The integral `∑ μ i • κ i` of a family `κ` in the unit ball against a summable real family `μ`,
as a continuous linear map in `μ`. -/
noncomputable def integrate (κ : ι → E) (hκ : ∀ i, ‖κ i‖ ≤ 1) : ℓ¹(ι, ℝ) →L[ℝ] E :=
  (dualPairing 1 ∞ (fun _ ↦ .lsmul ℝ ℝ) (K := 1) fun _ ↦ opNorm_lsmul_le).flip
    ⟨κ, memℓp_infty ⟨1, Set.forall_mem_range.2 hκ⟩⟩

/-- The series `∑ μ i • κ i` converges to `integrate κ hκ μ`. -/
theorem hasSum_integrate (hκ : ∀ i, ‖κ i‖ ≤ 1) (μ : ℓ¹(ι, ℝ)) :
    HasSum (fun i ↦ μ i • κ i) (integrate κ hκ μ) :=
  (Summable.of_norm_bounded (lp.memℓp μ).norm.summable_of_one fun i ↦ by
    grw [norm_smul, hκ i, mul_one]).hasSum

/-- The integral of `κ` against the mass `a` at the point `i` is `a • κ i`. -/
@[simp] theorem integrate_single [DecidableEq ι] (hκ : ∀ i, ‖κ i‖ ≤ 1) (i : ι) (a : ℝ) :
    integrate κ hκ (lp.single 1 i a) = a • κ i :=
  (hasSum_integrate hκ _).tsum_eq.symm.trans (by simp [Pi.single_apply])

/-- Integration of a family in the unit ball has operator norm at most one. -/
theorem norm_integrate_le (hκ : ∀ i, ‖κ i‖ ≤ 1) : ‖integrate κ hκ‖ ≤ 1 := by
  -- The family `κ` has norm at most one in `ℓ^∞`, and so has the pairing of `ℓ¹` with `ℓ^∞`.
  grw [integrate, le_opNorm, opNorm_flip, norm_le_of_forall_le zero_le_one hκ, mul_one]
  exact norm_dualPairing (K := 1) ..

end Integrate

/-! ### Probabilities -/

/-- The summable family `μ` is a probability on its index set: its terms are nonnegative and add up
to one. -/
structure IsProbability (μ : ℓ¹(ι, ℝ)) : Prop where
  nonneg (i : ι) : 0 ≤ μ i
  hasSum_one : HasSum μ 1

end lp

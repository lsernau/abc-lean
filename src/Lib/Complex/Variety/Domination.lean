import Lib.Complex.Variety.Finite
import Lib.Polynomial.Divisibility.Relations
import Lib.Field.PointSpecialization
import Lib.Valuation.IntegralClosure.Domination

/-!
# From valuations to bounds on complex points

This file turns inequalities at all valuations of a field into an inequality between absolute values
on complex points. Here `k` is a subfield of `ℂ`, `K` is an extension field of `k`, and `A` is a
`k`-algebra inside `K`. An element `a` is *valuatively dominated* by a finite family `b` if, for
every valuation ring `O` of `K` that contains `k`, it lies in some `b j * O`
(`IsValuativelyDominated`).

If this holds for elements of `A`, then `a = O(max ‖b j‖)` on the complex points of `A`
(`ComplexPoint.isBigO_of_isValuativelyDominated`). Indeed, if `a ≠ 0`, then `P (b / a) = 1` for a
polynomial `P` without constant term, so the values of `b / a` stay away from `0`
(`IsValuativelyDominated.exists_pos_le_norm`). The bound is used in `Lib.BDivisor.Metric` and in
`New.Curves.SharpMordell.MilnorWood.Variety`.
-/

open Asymptotics MvPolynomial Topology Filter

variable {k K A ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι] [CommRing A] [Algebra k A]
  [Algebra A K] [IsScalarTower k A K] [FaithfulSMul A K]

/-- The supremum norm commutes with coordinatewise powers. -/
theorem pi_norm_pow [Nonempty ι] (z : ι → ℂ) (n : ℕ) : ‖fun i ↦ z i ^ n‖ = ‖z‖ ^ n := by
  simp [Pi.norm_def, ← NNReal.coe_pow, Function.comp_def,
    Finset.apply_sup_eq_sup_comp_of_nonempty (pow_left_mono n) Finset.univ_nonempty]

variable [Algebra k ℂ]

/-- If `a ≠ 0` is valuatively dominated by the finite family `b`, then the complex values of the
tuple `b / a` stay away from `0`: they have supremum norm at least some `δ > 0`. -/
theorem IsValuativelyDominated.exists_pos_le_norm {a : K} {b : ι → K}
    (h : IsValuativelyDominated k a b) (ha : a ≠ 0) :
    ∃ δ > 0, ∀ w : ι → ℂ, SpecializesOver k (b · / a) w → δ ≤ ‖w‖ := by
  -- `P(b / a) = 1`, so `P(w) = 1`. But `P(0) = 0` and `P` is continuous.
  obtain ⟨P, hP0, hP⟩ := h.exists_aeval_div_eq_one ha
  obtain ⟨δ, hδ, small⟩ : ∃ δ > 0, ∀ ⦃w : ι → ℂ⦄, ‖w‖ < δ → aeval w P ≠ 1 :=
    NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1
      ((ComplexPoint.continuous_aeval P).continuousAt.eventually_ne (by simp [hP0]))
  refine ⟨δ, hδ, fun w hw ↦ not_lt.1 fun lt ↦ small lt ?_⟩
  simpa [hP, sub_eq_zero] using hw (P - 1)

namespace ComplexPoint

/-- **From domination to a bound.** If `a` is valuatively dominated by the finite family `b` in `K`,
then `‖a‖` is at most a constant times `max ‖b j‖` at all complex points of `A`. -/
theorem isBigO_of_isValuativelyDominated {a : A} {b : ι → A}
    (h : IsValuativelyDominated k (algebraMap A K a) fun j ↦ algebraMap A K (b j)) :
    (fun x : ComplexPoint k A ↦ x a) =O[⊤] fun x j ↦ x (b j) := by
  -- The values of `b / a` stay away from `0` where `a ≠ 0`.
  obtain rfl | ha := eq_or_ne a 0
  · simpa only [map_zero] using isBigO_zero _ _
  obtain ⟨δ, hδ, large⟩ := h.exists_pos_le_norm (by simpa using ha)
  refine isBigO_iff''.2 ⟨δ, hδ, .of_forall fun x ↦ ?_⟩
  obtain zero | ne := eq_or_ne (x a) 0
  · simp [zero]
  -- The elements of `A` specialize to their values at `x`, and so do the quotients `b / a`.
  have specializes : SpecializesOver k (algebraMap A K) x :=
    .comp_of_injective id (IsScalarTower.toAlgHom k A K) (FaithfulSMul.algebraMap_injective A K) x
  have quotients : δ ≤ ‖fun j ↦ x (b j) / x a‖ :=
    large _ (by simpa using specializes.aeval_div (X ∘ b) (fun _ ↦ X a) (by simp [ne]))
  calc δ * ‖x a‖ ≤ ‖x a • fun j ↦ x (b j) / x a‖ := by grw [norm_smul, ← quotients, mul_comm]
    _ = ‖fun j ↦ x (b j)‖ := by simp [Pi.smul_def, mul_div_cancel₀, ne]

end ComplexPoint

import Lib.Pluricanonical.Transport

/-!
# The projective line minus three points

Let `K = k(t)` in characteristic zero. The line minus `0`, `1`, `∞` is of logarithmic general type
(`isLogGeneralType_three_points`): the forms `dt / (t (t - 1)) = dlog (t - 1) - dlog t` and
`dt / (t - 1) = dlog (t - 1)` have the ratio `t`, and `t`, `t - 1` are units off the three points.
-/

namespace FunctionField

open MvPolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}

/-- Off the points `0`, `1`, `∞`, the functions `t` and `t - 1` are units. -/
theorem valuation_eq_one_of_notMem_three_points {O : ValuationSubring K}
    (off : O ∉ commonZeroValuations ![1, t]
      (fun _ : Unit ↦ (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) k)) fun _ ↦ 3) :
    O.valuation t = 1 ∧ O.valuation (t - 1) = 1 := by
  set v := O.valuation
  obtain ⟨one_le, cube_le⟩ : 1 ≤ v t * v (t - 1) ∧ v t ^ 3 ≤ v t * v (t - 1) := by
    simpa [commonZeroValuations] using off
  -- At a pole of `t` the product `t (t - 1)` would be smaller than `t ^ 3`.
  have le_one : v t ≤ 1 := by
    by_contra! pole
    rw [v.map_sub_eq_of_lt_left (by simpa using pole), ← sq] at cube_le
    exact cube_le.not_gt (pow_lt_pow_right₀ pole (by omega))
  have sub_le_one : v (t - 1) ≤ 1 := v.map_sub_le le_one v.map_one.le
  exact ⟨le_one.antisymm (one_le.trans (mul_le_of_le_one_right' sub_le_one)),
    sub_le_one.antisymm (one_le.trans (mul_le_of_le_one_left' le_one))⟩

/-- The projective line minus `0`, `1`, `∞` is of logarithmic general type. -/
theorem isLogGeneralType_three_points [CharZero k] (transcendental : Transcendental k t)
    (generates : IntermediateField.adjoin k {t} = ⊤) :
    IsLogGeneralType k K (commonZeroValuations ![1, t]
      (fun _ : Unit ↦ (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) k)) fun _ ↦ 3) := by
  have basis : IsTranscendenceBasis k fun _ : Fin 1 ↦ t :=
    (algebraicIndependent_unique_type_iff.2 transcendental).isTranscendenceBasis_iff_isAlgebraic.2
      (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top (by simpa))
  have ne_zero : t ≠ 0 := fun zero ↦ transcendental (zero ▸ isAlgebraic_zero)
  have ne_one : t - 1 ≠ 0 := sub_ne_zero.2 fun one ↦ transcendental (one ▸ isAlgebraic_one)
  -- The form `dt = d (t - 1)` is not zero.
  let d (u : K) : PluriForm k K 1 1 := PiTensorProduct.tprod K fun _ ↦ topWedge k fun _ ↦ u
  have shift : d (t - 1) = d t := by simp [d, topWedge]
  have d_ne : d t ≠ 0 := fun zero ↦ by
    obtain ⟨coeff, values⟩ := basis.exists_linearEquiv_pluriForm 1
    have value : coeff (d t) = 1 := by simpa [basis.jacobian_self] using values fun _ _ ↦ t
    exact one_ne_zero (value.symm.trans (coeff.map_eq_zero_iff.2 zero))
  refine ⟨.of_adjoin_eq_top (Set.finite_singleton t) generates, 1, 1, _, (t * (t - 1))⁻¹ • d t,
    basis, by simp [ne_zero, ne_one, d_ne], fun O _ ↦ ⟨?_, fun _ ↦ ?_⟩⟩
  · -- `dt / (t (t - 1)) = dlog (t - 1) - dlog t`
    refine ⟨2, ![1, -1], fun a _ _ ↦ ![t - 1, t] a, by simp, Fin.forall_fin_two.2
      ⟨fun _ _ ↦ ⟨ne_one, fun off ↦ (valuation_eq_one_of_notMem_three_points off).2⟩,
        fun _ _ ↦ ⟨ne_zero, fun off ↦ (valuation_eq_one_of_notMem_three_points off).1⟩⟩, ?_⟩
    have split : (t * (t - 1))⁻¹ = 1 / (t - 1) + -1 / t := by grind
    rw [split, add_smul]
    nth_rw 1 [← shift]
    simp [d]
  · -- `dt / (t - 1) = dlog (t - 1)`
    refine ⟨1, fun _ ↦ 1, fun _ _ _ ↦ t - 1, by simp,
      fun _ _ _ ↦ ⟨ne_one, fun off ↦ (valuation_eq_one_of_notMem_three_points off).2⟩, ?_⟩
    have cancel : t * (t * (t - 1))⁻¹ = 1 / (t - 1) := by grind
    rw [smul_smul, cancel, ← shift]
    simp [d]

end FunctionField

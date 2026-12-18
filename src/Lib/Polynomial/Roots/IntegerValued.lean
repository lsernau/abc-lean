import Mathlib

/-!
# The linear coefficient of an integer-valued polynomial

This file bounds the denominator of the linear coefficient of a polynomial with integral values. Let
`P` be a polynomial of degree at most `d` over a commutative ring and `S` an additive subgroup, for
example `ℤ` in `ℚ`, that contains `P m - P 0` for all natural numbers `m`. Then `d!` times the
coefficient of `X` in `P` lies in `S` (`Polynomial.factorial_mul_coeff_one_mem_of_eval_sub_mem`).

The proof takes the `d`-th finite difference of `d! (P - P(0)) / X`, which is zero. The result is
used for exponentials in `l`-adic Lie algebras (`Lib.Lie.Padic.Exponential`) and for degrees of
isogenies (`New.Abelian.FaltingsHeight.IsogenyDegrees`).
-/

open Polynomial Finset
open scoped Nat

/-- If a polynomial `P` of degree at most `d` has `P m - P 0` in an additive subgroup `S` for all
natural `m`, then `d!` times its coefficient of `X` lies in `S`. -/
theorem Polynomial.factorial_mul_coeff_one_mem_of_eval_sub_mem {R : Type*} [CommRing R]
    (S : AddSubgroup R) {P : R[X]} {d : ℕ} (degree_le : P.natDegree ≤ d)
    (mem : ∀ m : ℕ, P.eval (m : R) - P.eval 0 ∈ S) : d ! * P.coeff 1 ∈ S := by
  -- The `d`-th difference of `Q = d! (P - P 0) / X` vanishes. So `Q 0` is an integral combination
  -- of `Q 1, …, Q d`, and these lie in the group.
  obtain rfl | pos := d.eq_zero_or_pos
  · simp [coeff_eq_zero_of_natDegree_lt (degree_le.trans_lt one_pos)]
  let Q := d ! • P.divX
  have value_mem {m : ℕ} (lt : m < d) : Q.eval (m + 1 : R) ∈ S := by
    obtain ⟨r, hr⟩ := Nat.dvd_factorial m.succ_pos lt
    have quotient : Q.eval (m + 1 : R) = r • (P.eval (m + 1 : R) - P.eval 0) := by
      rw [← divX_mul_X_add P]
      simp [Q, hr]
      ring
    exact quotient ▸ nsmul_mem (mod_cast mem (m + 1)) r
  have degree_lt : Q.natDegree < d :=
    (natDegree_smul_le _ _).trans_lt (by grind [natDegree_divX_eq_natDegree_tsub_one])
  have difference : (fwdDiff 1)^[d] (Q.eval ·) 0 ∈ S := by
    simp [fwdDiff_iter_eq_zero_of_degree_lt degree_lt]
  -- Write it out, and drop the terms with `Q 1, …, Q d`; there remains `± Q 0`.
  rw [fwdDiff_iter_eq_sum_shift, sum_range_succ', add_mem_cancel_left
    (sum_mem fun m hm ↦ zsmul_mem (by simpa using value_mem (mem_range.1 hm)) _)] at difference
  obtain sign | sign := neg_one_pow_eq_or R d <;>
    simpa [sign, Q, ← coeff_zero_eq_eval_zero] using difference

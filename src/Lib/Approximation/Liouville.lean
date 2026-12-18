import Lib.Polynomial.Norm.RootBound

/-!
# The two halves of Liouville's inequality

This file bounds the value of an integer polynomial `f` of degree `d` from below at a fraction and
from above near a real root. If `f` is irreducible and `d ≥ 2`, then `|f(r)| ≥ 1 / den(r) ^ d` for
every fraction `r` (`Polynomial.one_le_den_pow_mul_abs_aeval`). Let `α` be a real root of `f ≠ 0`,
and let `L = f.length` be the *length* of `f`, the sum of the absolute values of its
coefficients. A number `x` near `α` has `|x| ≤ 2 L`, by Cauchy's bound for `α`, and
`|f(x)| ≤ (2 L) ^ (2 d + 1) |α - x|`, by a Lipschitz bound for `f`
(`Polynomial.max_abs_le_and_abs_aeval_le`).
`New.Corollaries.Subspace.RothRidout` uses both bounds.
-/

namespace Polynomial

variable {f : ℤ[X]}

/-- **The lower half of Liouville's inequality.** If `f ∈ ℤ[X]` is irreducible over `ℚ` of degree
`d ≥ 2`, then `den(r) ^ d |f(r)| ≥ 1` for every fraction `r`. -/
theorem one_le_den_pow_mul_abs_aeval (irreducible : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree) (r : ℚ) : 1 ≤ (r.den : ℚ) ^ f.natDegree * |aeval r f| := by
  have not_root : ¬(f.map (Int.castRingHom ℚ)).IsRoot r :=
    irreducible.not_isRoot_of_natDegree_ne_one <| by
      linarith [f.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
  simpa [r.num_div_den, eval_map, aeval_def] using one_le_pow_mul_abs_eval_div (K := ℚ) (f := f)
    (a := r.num) (b := r.den) (mod_cast r.pos) (by simpa [r.num_div_den] using not_root)

variable {α x : ℝ}

/-- The *length* of an integer polynomial: the sum of the absolute values of its coefficients. -/
noncomputable def length (f : ℤ[X]) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

/-- Each coefficient of an integer polynomial is at most its length in absolute value. -/
theorem abs_coeff_le_length (f : ℤ[X]) (i : ℕ) : |(f.coeff i : ℝ)| ≤ f.length :=
  f.coeff.single_eval_le_sum (g := fun z : ℤ ↦ |(z : ℝ)|) (by simp) (fun _ ↦ abs_nonneg _) i

/-- A nonzero integer polynomial has length at least `1`. -/
theorem one_le_length (hf : f ≠ 0) : 1 ≤ f.length :=
  (f.abs_coeff_le_length f.natDegree).trans' (mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hf))

/-- **A form of Cauchy's bound.** A real root of a nonzero integer polynomial is at most its length
in absolute value. -/
theorem abs_root_le_length (hf : f ≠ 0) (hα : aeval α f = 0) : |α| ≤ f.length := by
  have one_le : 1 ≤ |(f.leadingCoeff : ℝ)| := mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  rw [length, Finset.sum_subset supp_subset_range_natDegree_succ (by simp +contextual)]
  simpa using norm_le_sum_norm_coeff (algebraMap ℤ ℝ) one_le hα

/-- **A Lipschitz bound.** On `[-R, R]`, where `R ≥ 1`, an integer polynomial of degree `d` and
length `L` has the Lipschitz constant `L d R ^ d`. -/
theorem abs_aeval_sub_aeval_le {y R : ℝ} (one_le : 1 ≤ R) (le : max |x| |y| ≤ R) :
    |aeval x f - aeval y f| ≤ f.length * (f.natDegree * R ^ f.natDegree * |x - y|) := by
  -- Compare the values term by term.
  set d := f.natDegree
  have term_le (i) (hi : i ∈ f.support) : |x ^ i - y ^ i| ≤ d * R ^ d * |x - y| := by
    have degree := le_natDegree_of_mem_supp i hi
    grw [abs_pow_sub_pow_le, le, mul_assoc, mul_comm]
    gcongr
    omega
  calc _ = |∑ i ∈ f.support, f.coeff i * (x ^ i - y ^ i)| := by
        simp [aeval_def, eval₂_eq_sum, sum_def, mul_sub]
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |x - y|) := by
        grw [Finset.abs_sum_le_sum_abs]
        exact Finset.sum_le_sum fun i hi ↦ by grw [abs_mul, term_le i hi]
    _ = _ := (Finset.sum_mul ..).symm

/-- Let `α` be a real root of an integer polynomial `f ≠ 0` of degree `d` and length `L`, and let
`|α - x| ≤ max |x| 1 / 2`. Then `max |x| 1 ≤ 2 L` and `|f(x)| ≤ (2 L) ^ (2 d + 1) |α - x|`. -/
theorem max_abs_le_and_abs_aeval_le (hf : f ≠ 0) (hα : aeval α f = 0)
    (near : |α - x| ≤ max |x| 1 / 2) :
    max |x| 1 ≤ 2 * f.length ∧
      |aeval x f| ≤ (2 * f.length) ^ (2 * f.natDegree + 1) * |α - x| := by
  -- If `|x| ≥ 1`, then `|x| - |α| ≤ |x| / 2`. So both points have absolute value at most `2 L`.
  have one_le := one_le_length hf
  have α_le := abs_root_le_length hf hα
  set L := f.length
  have x_le : max |x| 1 ≤ 2 * L := by grind [abs_sub_abs_le_abs_sub x α]
  have both_le : max |α| |x| ≤ 2 * L := max_le (by linarith) (le_of_max_le_left x_le)
  -- Apply the Lipschitz bound, and use `d ≤ 2 ^ d`.
  set d := f.natDegree
  have d_le : (d : ℝ) ≤ 2 ^ d := mod_cast d.lt_two_pow_self.le
  refine ⟨x_le, ?_⟩
  calc |aeval x f| = |aeval α f - aeval x f| := by rw [hα, zero_sub, abs_neg]
    _ ≤ L * (d * (2 * L) ^ d * |α - x|) := abs_aeval_sub_aeval_le (by linarith) both_le
    _ ≤ 2 * L * ((2 * L) ^ d * (2 * L) ^ d * |α - x|) := by
        grw [d_le]
        gcongr <;> linarith
    _ = _ := by ring

end Polynomial

import New.Vojta.RelativeAbc

/-!
# The `abc` inequality for heights relative to the field

Let `K` be a number field of degree `d`. The case `k = ℚ` of `Abc.absLogHeight₁_le_relative` bounds
the absolute height of `x ≠ 0, 1` in `K` with an error that depends on `d` and `ε` alone
(`absLogHeight₁_le`). Multiplied by `d`, it bounds the height relative to `K` by a sum over any
finite set of primes that contains those at which `x` reduces to `0`, `1` or `∞`
(`logHeight₁_le_sum`). `Theorems.AbcNumberField` uses both.
-/

open NumberField IsDedekindDomain Height Module Real

namespace Theorems.Bridge

variable {K : Type} [Field K] [NumberField K] {x : K}

/-- The `abc` inequality relative to the subfield `ℚ`, whose degree and discriminant are `1`. -/
theorem absLogHeight₁_le (n : ℕ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (n + 1)) * (logRadical x + log (rootDiscr K)) +
      2 ^ 2 ^ ((finrank ℚ K + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  simpa only [degreeDiscrError_rat, mul_one] using Abc.absLogHeight₁_le_relative n ℚ hx₀ hx₁

/-- The same inequality multiplied by the degree, for `ε ≥ 1 / (n + 1)` and a finite set `S` of
primes outside which `x` and `1 - x` are units. -/
theorem logHeight₁_le_sum {n : ℕ} {ε : ℝ} (hn : 1 / (n + 1) ≤ ε) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v ∉ S, v.valuation K x = 1 ∧ v.valuation K (1 - x) = 1) :
    logHeight₁ x ≤ (1 + ε) * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal) + log |(discr K : ℝ)|) +
      finrank ℚ K * 2 ^ 2 ^ ((finrank ℚ K + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  -- The primes counted by the radical lie in `S`, and all three terms are divided by the degree.
  have bound := absLogHeight₁_le n hx₀ hx₁
  have d_pos : 0 < finrank ℚ K := finrank_pos
  set C : ℝ := 2 ^ 2 ^ ((finrank ℚ K + 3).factorial ^ 160 * (n + 2) ^ 2)
  set R := ∑ v ∈ S, log (Ideal.absNorm v.asIdeal)
  have radical_le : logRadical x ≤ R / finrank ℚ K := by
    classical
    rw [logRadical, truncatedCount, finsum_cond_eq_sum_of_cond_iff _
      (t := {v ∈ S | v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1})
      (by grind [Valuation.map_sub_swap])]
    gcongr
    exact Finset.sum_le_sum_of_subset_of_nonneg (S.filter_subset _) fun v _ _ ↦ v.logNorm_pos.le
  have discr_nonneg := log_rootDiscr_nonneg K
  calc logHeight₁ x = finrank ℚ K * absLogHeight₁ x := by
        rw [absLogHeight₁_eq_logHeight₁_div_finrank]
        field_simp
    _ ≤ finrank ℚ K * ((1 + ε) * (R / finrank ℚ K + log (rootDiscr K)) + C) := by
        grw [bound, radical_le, hn]
    _ = (1 + ε) * (R + log |(discr K : ℝ)|) + finrank ℚ K * C := by
        rw [log_rootDiscr]
        field_simp

end Theorems.Bridge

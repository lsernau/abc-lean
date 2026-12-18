import Definitions.NumberField.Radical
import New.Corollaries.ManyTermAbc.Main

/-!
# The `abc` inequality for many terms

Let `x₀ + ⋯ + xₙ = 0` be a sum of `n + 1` terms with no vanishing proper subsum. The height of the
point `(x₀ : ⋯ : xₙ)` is at most `n (n - 1) / 2 + ε` times the logarithm of the radical, up to a
constant. This is stated for integers (`abc_many_terms`), over a number field
(`abc_many_terms_numberField`) and with an explicit error (`abc_many_terms_explicit`). The exponent
`n (n - 1) / 2` is that of Brownawell–Masser and Voloch for function fields. For three terms it is
the exponent `1` of the `abc` conjecture, and for four terms it is the exponent `3` conjectured by
Browkin and Brzeziński. The absolute height of a projective point is Mathlib's relative height
`Height.logHeight` divided by the degree of the field.
-/

open NumberField IsDedekindDomain Height Module Real UniqueFactorizationMonoid

namespace Theorems

/-- **An `abc` inequality for many terms.** Let `n ≥ 1` and `ε > 0`. There is a constant `K` such
that all integers `x₀, …, xₙ` without common factor, with sum zero and no vanishing proper subsum,
are at most `K * rad (x₀ ⋯ xₙ) ^ (n (n - 1) / 2 + ε)` in absolute value. The terms need not be
coprime in pairs. The conjecture of Browkin and Brzeziński (1994) has the exponent `2 n - 3 + ε` for
`n + 1` terms. The two exponents agree for three and four terms; from five terms on the conjectured
one is smaller and is not claimed. -/
theorem abc_many_terms {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ x : Fin (n + 1) → ℤ, Finset.univ.gcd x = 1 → ∑ i, x i = 0 →
      (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0) →
      ∀ i, |(x i : ℝ)| ≤ K * (radical (∏ j, x j) : ℤ) ^ (n.choose 2 + ε) := by
  -- Over `ℚ` the height is the logarithm of the largest `|x i|`, and a prime at which two terms
  -- differ in order divides their product.
  obtain ⟨C, hC⟩ := ManyTermAbc.exists_absLogHeight_le ℚ hn hε
  refine ⟨exp C, fun x coprime sum_eq subsum i ↦ ?_⟩
  have hx (j) : x j ≠ 0 := by
    simpa using subsum {j}
      (by simp) fun eq ↦ by simpa [Nat.ne_of_gt hn] using congr(($eq).card).symm
  have prod_ne : (∏ j, x j).natAbs ≠ 0 := by simp [Finset.prod_eq_zero_iff, hx]
  have height_le : log |(x i : ℝ)| ≤ absLogHeight (Int.cast ∘ x : _ → ℚ) := by
    rw [absLogHeight_eq_logHeight_div_finrank, Rat.logHeight_eq_max_abs_of_gcd_eq_one coprime,
      finrank_self, Nat.cast_one, div_one]
    exact log_le_log (by simp [hx]) (mod_cast Finite.le_ciSup (fun j ↦ |x j|) i)
  have count_le : truncatedCount {v : HeightOneSpectrum (𝓞 ℚ) |
      ∃ j l, v.valuation ℚ (x j) ≠ v.valuation ℚ (x l)} ≤ log (radical (∏ j, x j).natAbs : ℕ) := by
    refine truncatedCount_le_log_of_p_dvd radical_ne_zero fun v ⟨j, l, ne⟩ ↦
      (dvd_radical_iff_of_irreducible v.prime_p prod_ne).2 ?_
    by_contra not_dvd
    have unit (m) : v.valuation ℚ (x m) = 1 := by
      have abs_unit : v.valuation ℚ (x m).natAbs = 1 := v.valuation_natCast_eq_one_iff.2 fun dvd ↦
        not_dvd (dvd.trans (Int.natAbs_dvd_natAbs.2 (Finset.dvd_prod_of_mem x (by simp))))
      obtain eq | eq := abs_choice (x m : ℚ) <;> simpa [eq] using abs_unit
    exact ne ((unit j).trans (unit l).symm)
  have bound := hC (Int.cast ∘ x) (by simpa using congr(($sum_eq : ℚ)))
    fun I nonempty proper ↦ by simpa using Int.cast_ne_zero (α := ℚ).2 (subsum I nonempty proper)
  simp only [Function.comp_apply] at bound
  grw [← height_le, count_le] at bound
  rw [← Int.radical_natAbs_eq_radical, Int.cast_natCast, rpow_def_of_pos (by positivity),
    ← exp_add, ← log_le_iff_le_exp (by simp [hx])]
  linarith

/-- **The `abc` inequality for many terms over a number field.** Let `x₀ + ⋯ + xₙ = 0` in `K`, with
`n ≥ 1` and no vanishing proper subsum. The absolute height of `(x₀ : ⋯ : xₙ)` is at most
`n (n - 1) / 2 + ε` times the sum of `log N v / [K : ℚ]` over the primes `v` at which two terms
differ in order, up to a constant that depends on `K`, `n` and `ε`. -/
theorem abc_many_terms_numberField (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0) →
      logHeight x / finrank ℚ K ≤ (n.choose 2 + ε) * truncatedCount
        {v : HeightOneSpectrum (𝓞 K) | ∃ i j, v.valuation K (x i) ≠ v.valuation K (x j)} + C := by
  simpa only [absLogHeight_eq_logHeight_div_finrank] using
    ManyTermAbc.exists_absLogHeight_le K hn hε

/-- **The `abc` inequality for many terms, with an explicit error.** Let `n ≥ 1`,
`g ≥ (n + 5) ^ (n + 5)`, `ε = 1 / g` and `κ ≥ 2 ^ (2 ^ 160 g ^ 19)`. Let `x₀ + ⋯ + xₙ = 0` in a
number field `K` of degree `d`, with no vanishing proper subsum. Then `1 - ε` times the absolute
height of `(x₀ : ⋯ : xₙ)` is at most `n (n - 1) / 2 + ε` times the sum of `log N v / d` over the
primes `v` at which two terms differ in order, plus
`g * 2 ^ κ * ((1 + log d) ^ κ + log |discr K| / d)`. The last term is the logarithm of the root
discriminant `rootDiscr K`. Its coefficient is large, so the bound is not uniform in the field in
the sense of Vojta. -/
theorem abc_many_terms_explicit {K : Type} [Field K] [NumberField K] {n g κ : ℕ} (hn : 1 ≤ n)
    (hg : (n + 5) ^ (n + 5) ≤ g) (hκ : 2 ^ (2 ^ 160 * g ^ 19) ≤ κ) {x : Fin (n + 1) → K}
    (sum_eq : ∑ i, x i = 0)
    (subsum_ne : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0) :
    (1 - 1 / g) * (logHeight x / finrank ℚ K) ≤
      (n.choose 2 + 1 / g) * truncatedCount
          {v : HeightOneSpectrum (𝓞 K) | ∃ i j, v.valuation K (x i) ≠ v.valuation K (x j)} +
        g * 2 ^ κ * ((1 + log (finrank ℚ K)) ^ κ + log (rootDiscr K)) := by
  rw [log_rootDiscr, mul_assoc (g : ℝ)]
  exact ManyTermAbc.logHeight_le_of_sum_eq_zero hg hκ sum_eq subsum_ne hn

end Theorems

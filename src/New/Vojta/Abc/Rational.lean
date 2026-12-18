import New.Vojta.Abc.SlopeOne

/-!
# The `abc` inequality over `ℚ`

This file deduces the classical `abc` inequality from `Abc.abc_inequality_slope_one`. For coprime
positive integers with `a + b = c` and `ε = 1 / (n + 1)` we have `c ≤ K rad(a b c) ^ (1 + ε)`, where
`log K = 2 ^ 2 ^ (12 n + 89)` (`le_exp_mul_radical_rpow`). The field `ℚ` has degree and discriminant
`1`, so the error term of the general inequality is `log K` (`absLogHeight₁_le_logRadical_rat`).
For `x = a / c` the height is `log c`, and the primes at which `x` reduces to `0`, `1` or `∞` divide
`a b c`. `Theorems.abc` and Szpiro's inequality over `ℚ` use the file.
-/

open Real NumberField UniqueFactorizationMonoid

namespace Abc

/-- Over `ℚ` the height of `x ≠ 0, 1` is at most `1 + 1 / (n + 1)` times its logarithmic radical,
plus `2 ^ 2 ^ (12 n + 89)`: the degree and the discriminant are `1`. -/
theorem absLogHeight₁_le_logRadical_rat (n : ℕ) (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (n + 1)) * logRadical x + 2 ^ 2 ^ (12 * n + 89) := by
  simpa only [log_rootDiscr_rat, Module.finrank_self, Nat.cast_one, log_one, add_zero, one_pow,
    mul_zero, mul_one] using abc_inequality_slope_one n hx₀ hx₁

/-- The `abc` inequality in logarithmic form: for coprime positive integers with `a + b = c`,
`log c` is at most `(1 + 1 / (n + 1)) log rad(a b c) + 2 ^ 2 ^ (12 n + 89)`. -/
theorem log_le_of_add_eq (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    log c ≤ (1 + 1 / (n + 1)) * log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ (12 * n + 89) := by
  -- The height of `a / c` is at least `log c`, and its radical is at most that of `a b c`.
  have hc : 0 < c := by omega
  have coprime_sum : a.Coprime c := add_eq ▸ Nat.coprime_self_add_right.2 coprime
  let x : ℚ := (a : ℤ) / (c : ℤ)
  have den_eq : (x.den : ℤ) = c := Rat.den_div_eq_of_coprime (mod_cast hc) coprime_sum
  have hx₀ : x ≠ 0 := by positivity
  have hx₁ : x ≠ 1 := ((div_lt_one (mod_cast hc)).2 (mod_cast by omega)).ne
  have height_le : log c ≤ absLogHeight₁ x := by
    grw [← Rat.cast_id x, absLogHeight₁_ratCast, ← le_max_right, Int.ofNat_inj.1 den_eq]
  have radical_le : logRadical x ≤ log (radical (a * b * c) : ℕ) := by
    refine truncatedCount_le_log_of_p_dvd radical_ne_zero fun v meets =>
      (dvd_radical_iff_of_irreducible v.prime_p (by positivity)).2 ?_
    -- At a prime that does not divide `a b c`, both `x` and `x - 1` are units.
    by_contra not_dvd
    simp only [v.prime_p.dvd_mul, not_or, ← v.valuation_natCast_eq_one_iff] at not_dvd
    have sub_one_eq : x - 1 = -b / c := by simp [x, ← add_eq, field]
    rw [Set.mem_ofPred_eq, sub_one_eq] at meets
    simp [x, not_dvd] at meets
  grw [height_le, ← radical_le]
  exact absLogHeight₁_le_logRadical_rat n x hx₀ hx₁

/-- The `abc` inequality: for coprime positive integers with `a + b = c`, the number `c` is at most
`exp (2 ^ 2 ^ (12 n + 89)) rad(a b c) ^ (1 + 1 / (n + 1))`. -/
theorem le_exp_mul_radical_rpow (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← log_le_log_iff hc (by positivity), log_mul (exp_ne_zero _) (by positivity), log_exp,
    log_rpow (by positivity), add_comm]
  exact log_le_of_add_eq n ha hb coprime add_eq

end Abc

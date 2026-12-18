import Mathlib

/-!
# Elementary facts on the equation `A x ^ p + B y ^ q = C z ^ r`

These facts prepare the equation for the `abc` conjecture in `Theorems.Fermat`. Fermat's equation
need only be considered for coprime `x` and `y`. In the general equation, if `x`, `y`, `z` have no
common factor, a common divisor of the terms divides `A B C`. A sum `1 / p + 1 / q + 1 / r` that is
less than `1` is at most `41 / 42`, the value at `(2, 3, 7)`, so `x y z` is at most that power of
the largest of `x ^ p`, `y ^ q`, `z ^ r`.
-/

namespace Theorems.Bridge

/-- It suffices to prove Fermat's last theorem for coprime `x` and `y`. -/
theorem fermatLastTheoremFor_of_coprime {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x y z : ℕ, 0 < x → 0 < y → x.Coprime y → x ^ n + y ^ n ≠ z ^ n) :
    FermatLastTheoremFor n := by
  -- The greatest common divisor `d` of `x` and `y` divides `z`, and can be cancelled.
  intro x y z hx hy _ add_eq
  obtain ⟨d, x, y, hd, coprime, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hx))
  rw [mul_pow, mul_pow, ← add_mul] at add_eq
  obtain ⟨z, rfl⟩ : d ∣ z := (Nat.pow_dvd_pow_iff hn).1 (Dvd.intro_left _ add_eq)
  rw [mul_comm d z, mul_pow] at add_eq
  exact h x y z (by grind) (by grind) coprime (Nat.eq_of_mul_eq_mul_right (pow_pos hd n) add_eq)

/-- If `A x ^ p + B y ^ q = C z ^ r` and `x`, `y`, `z` have no common factor, then the greatest
common divisor of the terms divides `A B C`. -/
theorem gcd_dvd_mul_mul_of_add_eq {A B C x y z p q r : ℕ} (coprime : x.gcd (y.gcd z) = 1)
    (add_eq : A * x ^ p + B * y ^ q = C * z ^ r) : (A * x ^ p).gcd (B * y ^ q) ∣ A * B * C := by
  set g := (A * x ^ p).gcd (B * y ^ q)
  have dvd_x : g ∣ A * x ^ p := Nat.gcd_dvd_left ..
  have dvd_y : g ∣ B * y ^ q := Nat.gcd_dvd_right ..
  have dvd_z : g ∣ C * z ^ r := add_eq ▸ dvd_x.add dvd_y
  set n := p + q + r
  calc g ∣ (A * B * C * x ^ n).gcd ((A * B * C * y ^ n).gcd (A * B * C * z ^ n)) :=
        Nat.dvd_gcd (dvd_x.trans ⟨B * C * x ^ (q + r), by ring⟩) <|
          Nat.dvd_gcd (dvd_y.trans ⟨A * C * y ^ (p + r), by ring⟩)
            (dvd_z.trans ⟨A * B * z ^ (p + q), by ring⟩)
    _ = A * B * C := by simp [Nat.gcd_mul_left, Nat.pow_gcd_pow, coprime]

/-- A sum of three unit fractions that is less than `1` is at most `41 / 42`. -/
theorem one_div_add_one_div_add_one_div_le {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (sum_lt : (1 / p + 1 / q + 1 / r : ℚ) < 1) : (1 / p + 1 / q + 1 / r : ℚ) ≤ 41 / 42 := by
  -- Order the denominators. Unless `q ≥ 5` or `r ≥ 7` there are finitely many cases.
  wlog sorted : p ≤ q ∧ q ≤ r generalizing p q r
  · grind
  obtain ⟨hpq, hqr⟩ := sorted
  have q_pos : (0 : ℚ) < 1 / q := by positivity
  have r_pos : (0 : ℚ) < 1 / r := by positivity
  have two_le : 2 ≤ p := by
    by_contra
    obtain rfl : p = 1 := by omega
    linarith
  obtain five_le | q_lt := le_or_gt 5 q
  · calc (1 / p + 1 / q + 1 / r : ℚ) ≤ 1 / 2 + 1 / 5 + 1 / 5 := by
          gcongr <;> norm_cast
          omega
      _ ≤ 41 / 42 := by norm_num
  obtain seven_le | r_lt := le_or_gt 7 r
  · have r_small : (1 / r : ℚ) ≤ 1 / 7 := by
      gcongr
      exact_mod_cast seven_le
    interval_cases q <;> interval_cases p <;> linarith
  · interval_cases r <;> interval_cases q <;> interval_cases p <;> linarith

/-- If `x ^ p`, `y ^ q` and `z ^ r` are at most `M` and `1 / p + 1 / q + 1 / r < 1`, then
`x y z ≤ M ^ (41 / 42)`. -/
theorem mul_mul_pow_le_pow {x y z p q r M : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (sum_lt : (1 / p + 1 / q + 1 / r : ℚ) < 1) (hM : 0 < M) (hx : x ^ p ≤ M) (hy : y ^ q ≤ M)
    (hz : z ^ r ≤ M) : (x * y * z) ^ 42 ≤ M ^ 41 := by
  have le_root {w k : ℕ} (hk : 0 < k) (pow_le : w ^ k ≤ M) : (w : ℝ) ≤ M ^ (1 / k : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity)]
    exact_mod_cast pow_le
  have sum_le : (1 / p + 1 / q + 1 / r : ℝ) ≤ 41 / 42 := by
    simpa using (Rat.cast_le (K := ℝ)).2 (one_div_add_one_div_add_one_div_le hp hq hr sum_lt)
  have mul_le : (x * y * z : ℝ) ≤ M ^ (41 / 42 : ℝ) :=
    calc (x * y * z : ℝ)
        ≤ M ^ (1 / p : ℝ) * M ^ (1 / q : ℝ) * M ^ (1 / r : ℝ) := by
          grw [le_root hp hx, le_root hq hy, le_root hr hz]
      _ = M ^ (1 / p + 1 / q + 1 / r : ℝ) := by simp only [Real.rpow_add (Nat.cast_pos.2 hM)]
      _ ≤ M ^ (41 / 42 : ℝ) := Real.rpow_le_rpow_of_exponent_le (mod_cast hM) sum_le
  rify
  grw [mul_le, ← Real.rpow_mul_natCast M.cast_nonneg]
  norm_num

end Theorems.Bridge

import Theorems.Bridge.CubeSubSquare
import Theorems.Bridge.Radical
import Theorems.Bridge.SmallRadical
import Theorems.Fermat

/-!
# Differences of perfect powers

Classical consequences of the `abc` conjecture. Pillai's conjecture says that a positive integer is
a difference of two perfect powers in finitely many ways; it follows from
`Theorems.generalized_fermat`. Hall's conjecture, in its usual form with `ε`, bounds
`|x ^ 3 - y ^ 2|` from below, and so bounds the integral points on `y ^ 2 = x ^ 3 + k`. A result
of Mahler keeps `3 ^ k` from lying just below a multiple of `2 ^ k`. No explicit bounds are stated.
-/

open UniqueFactorizationMonoid

namespace Theorems

/-- **Pillai's conjecture.** For positive `A`, `B`, `C` the equation `A x ^ m - B y ^ n = C` has
finitely many solutions with `x, y, m, n > 1` and `(m, n) ≠ (2, 2)`. -/
theorem pillai {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    {(x, y, m, n) : ℕ × ℕ × ℕ × ℕ | 1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      A * x ^ m = B * y ^ n + C}.Finite := by
  -- This is the generalized Fermat equation `B y ^ n + C 1 ^ 7 = A x ^ m`, where
  -- `1 / n + 1 / 7 + 1 / m ≤ 41 / 42`. So `x ^ m` and `y ^ n` are bounded, and with them `x`, `y`,
  -- `m` and `n`.
  obtain ⟨⟨Y, Z, X⟩, bound⟩ := (generalized_fermat hB hC hA).bddAbove
  refine (Set.finite_Iic (X, Y, X, Y)).subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hmn, equation⟩
  have sum_lt : (1 / n + 1 / (7 : ℕ) + 1 / m : ℚ) < 1 := by
    have le_inv {j k : ℕ} (hj : 0 < j) (hk : j ≤ k) : (1 / k : ℚ) ≤ 1 / j := by gcongr
    obtain three_le | three_le : 3 ≤ m ∨ 3 ≤ n := by grind
    all_goals linarith [le_inv two_pos hm, le_inv two_pos hn, le_inv three_pos three_le]
  obtain ⟨y_le, -, x_le⟩ : (y ^ n, 1 ^ 7, x ^ m) ≤ (Y, Z, X) :=
    bound ⟨y, 1, x, n, 7, m, by omega, one_pos, by omega, by simp, by omega, by omega, by omega,
      sum_lt, rfl, rfl, rfl, by omega⟩
  exact ⟨(Nat.le_self_pow (by omega) x).trans x_le, (Nat.le_self_pow (by omega) y).trans y_le,
    (Nat.lt_pow_self hx).le.trans x_le, (Nat.lt_pow_self hy).le.trans y_le⟩

/-- **Pillai's conjecture for perfect powers.** A positive integer `k` is a difference
`x ^ m - y ^ n` with `x, y, m, n > 1` in finitely many ways. The case `k = 1` is the finiteness in
Tijdeman's theorem (1976) on Catalan's equation; that `3 ^ 2 - 2 ^ 3` is the only solution
(Mihăilescu) is not proved here. -/
theorem pillai_perfect_powers {k : ℕ} (hk : 0 < k) :
    {(x, y, m, n) : ℕ × ℕ × ℕ × ℕ | 1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧
      x ^ m = y ^ n + k}.Finite := by
  -- Only `m = n = 2` is not covered by `pillai`, and `(x - y) (x + y) = k` gives `x, y ≤ k`.
  refine ((pillai one_pos one_pos hk).union (Set.finite_Iic (k, k, 2, 2))).subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, equation⟩
  by_cases hmn : (m, n) = (2, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmn
    have y_lt : y < x := lt_of_pow_lt_pow_left₀ 2 x.zero_le (by omega)
    have x_le : x ≤ k := by nlinarith
    exact .inr ⟨x_le, y_lt.le.trans x_le, le_rfl⟩
  · exact .inl ⟨hx, hy, hm, hn, hmn, by simpa using equation⟩

/-- **The weak Hall conjecture.** For every `ε > 0` there is `c > 0` such that
`|x ^ 3 - y ^ 2| ≥ c |x| ^ (1 / 2 - ε)` for all integers with `x ^ 3 ≠ y ^ 2`. Hall's original form
(1971), without `ε`, is not proved. -/
theorem hall {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
      c * |(x : ℝ)| ^ (1 / 2 - ε) ≤ |(x ^ 3 - y ^ 2 : ℝ)| := by
  -- Write `x ^ 3 - y ^ 2 = g k` with `g = gcd (x ^ 3) (y ^ 2)`. By `abc`, the larger of the two
  -- terms to the power `1 / 6 - δ` is at most a constant times `g rad k ≤ |x ^ 3 - y ^ 2|`.
  obtain ⟨δ, δ_pos, δ_le, δ_le_ε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 6 ∧ δ ≤ ε / 3 :=
    ⟨min (1 / 6) (ε / 3), by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨K, K_pos, bound⟩ := Bridge.max_cube_sq_rpow_le δ_pos
  refine ⟨K⁻¹, by positivity, fun x y hxy ↦ (inv_mul_le_iff₀ K_pos).2 ?_⟩
  set g := (x ^ 3).gcd (y ^ 2)
  set M : ℤ := max |x ^ 3| |y ^ 2|
  obtain ⟨k, hk⟩ : (g : ℤ) ∣ x ^ 3 - y ^ 2 := (Int.gcd_dvd_left ..).sub (Int.gcd_dvd_right ..)
  have le_M : |(x : ℝ)| ^ (1 / 2 - ε) ≤ (M : ℝ) ^ (1 / 6 - δ) := by
    obtain rfl | hx := eq_or_ne x 0
    · grw [Int.cast_zero, abs_zero, Real.zero_rpow_le_one]
      exact Real.one_le_rpow (mod_cast by grind) (by linarith)
    calc |(x : ℝ)| ^ (1 / 2 - ε) ≤ |(x : ℝ)| ^ (3 * (1 / 6 - δ)) :=
          Real.rpow_le_rpow_of_exponent_le (mod_cast Int.one_le_abs hx) (by linarith)
      _ = ((|x ^ 3| : ℤ) : ℝ) ^ (1 / 6 - δ) := by simp [Real.rpow_mul]
      _ ≤ (M : ℝ) ^ (1 / 6 - δ) := by
          gcongr
          exact le_max_left ..
  have le_sub : g * radical k ≤ |x ^ 3 - y ^ 2| :=
    Int.le_abs_of_dvd (sub_ne_zero.2 hxy) (by grw [radical_dvd_self, hk])
  grw [le_M, bound x y k hxy hk]
  gcongr
  exact mod_cast le_sub

/-- **Mordell's equation** `y ^ 2 = x ^ 3 + k` with `k ≠ 0` has finitely many integer solutions
(Mordell, 1920). -/
theorem mordell_equation_finite {k : ℤ} (hk : k ≠ 0) :
    {(x, y) : ℤ × ℤ | y ^ 2 = x ^ 3 + k}.Finite := by
  -- As in Hall's conjecture, `x` and `y` are bounded in terms of `g rad (k / g) ≤ |k|`, where `g`
  -- is the greatest common divisor of `x ^ 3` and `y ^ 2`.
  refine (Bridge.finite_gcd_mul_radical_le |k|).subset ?_
  rintro ⟨x, y⟩ (eq : y ^ 2 = x ^ 3 + k)
  obtain ⟨m, hm⟩ := (Int.gcd_dvd_left (x ^ 3) (y ^ 2)).sub (Int.gcd_dvd_right ..)
  refine ⟨by omega, m, hm, Int.le_abs_of_dvd hk ?_⟩
  grw [radical_dvd_self, ← hm]
  simp [eq]

/-- **A consequence of Mahler's theorem on the powers of `3 / 2`** (1957). For all large `k`, the
quotient and the remainder of `3 ^ k` on division by `2 ^ k` have sum at most `2 ^ k`. In Waring's
problem this condition gives `g(k) = 2 ^ k + ⌊(3 / 2) ^ k⌋ - 2` for the least number `g(k)` of
`k`-th powers whose sums give every natural number; that formula is not proved here. This is not
Mahler's `3 / 2` problem on Z-numbers (1968). -/
theorem mahler_waring :
    ∀ᶠ k : ℕ in Filter.atTop, (3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k : ℕ) ≤ 2 ^ k := by
  -- Otherwise `3 ^ k + s = (q + 1) 2 ^ k` with `0 < s < q`, where `q` is the quotient. The radical,
  -- even times the common divisor, is at most `6 q ^ 2`, and `q ^ 2 ≤ (9 / 4) ^ k` is at most the
  -- power `3 / 4` of `3 ^ k`, since `3 ^ 5 ≤ 2 ^ 8`. So `abc` bounds `3 ^ k`.
  obtain ⟨N, hN⟩ := Bridge.exists_le_of_gcd_mul_radical_pow_le 3 (6 ^ 4)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  by_contra! sum_gt
  set q := 3 ^ k / 2 ^ k
  obtain ⟨s, s_pos, s_lt, add_eq⟩ : ∃ s, 0 < s ∧ s < q ∧ 3 ^ k + s = (q + 1) * 2 ^ k := by
    have mod_lt : 3 ^ k % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have division : q * 2 ^ k + 3 ^ k % 2 ^ k = 3 ^ k := Nat.div_add_mod' ..
    rw [add_one_mul]
    exact ⟨2 ^ k - 3 ^ k % 2 ^ k, by omega⟩
  have q_le : q ^ 8 ≤ (3 ^ k) ^ 3 := by
    refine Nat.le_of_mul_le_mul_right (c := (2 ^ 8) ^ k) ?_ (by positivity)
    calc q ^ 8 * (2 ^ 8) ^ k = (q * 2 ^ k) ^ 8 := by rw [mul_pow, pow_right_comm]
      _ ≤ (3 ^ k) ^ 8 := by grw [Nat.div_mul_le_self]
      _ = (3 ^ k) ^ 3 * (3 ^ 5) ^ k := by rw [pow_right_comm 3 5, ← pow_add]
      _ ≤ (3 ^ k) ^ 3 * (2 ^ 8) ^ k := by grw [show 3 ^ 5 ≤ 2 ^ 8 by norm_num]
  have sum_le : (q + 1) * 2 ^ k ≤ N := by
    refine hN _ _ _ add_eq ?_
    calc ((3 ^ k).gcd s * radical (3 ^ k * s * ((q + 1) * 2 ^ k))) ^ 4
        ≤ (3 * 2 * (s * (q + 1))) ^ 4 := by
          grw [Bridge.gcd_mul_radical_le three_pos two_pos s_pos q.add_one_pos]
      _ ≤ (3 * 2 * q ^ 2) ^ 4 := by grw [show s * (q + 1) ≤ q ^ 2 by nlinarith]
      _ = 6 ^ 4 * q ^ 8 := by ring
      _ ≤ 6 ^ 4 * ((q + 1) * 2 ^ k) ^ 3 := by grw [q_le, ← add_eq, ← Nat.le_add_right (3 ^ k) s]
  have k_lt : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
  omega

end Theorems

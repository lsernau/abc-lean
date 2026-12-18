import Theorems.Bridge.FermatEquation

/-!
# Fermat's last theorem for large exponents and the Fermat–Catalan conjecture

These are classical consequences of the `abc` conjecture. The radical of `x ^ p * y ^ q * z ^ r` is
at most `x y z`, which is below a small power of `z ^ r` when the exponents are large. The constant
in `abc_explicit` is far too large to reach small exponents, so Fermat's last theorem is obtained
only for `n > 2 ^ 2 ^ 84 + 6`. With coefficients, and with varying exponents that satisfy
`1 / p + 1 / q + 1 / r < 1`, the same argument leaves finitely many triples `(x ^ p, y ^ q, z ^ r)`
where `x`, `y`, `z` have no common factor (`fermat_catalan`, `generalized_fermat`). The proof of
`beal_finite` also uses Mathlib's `fermatLastTheoremThree`.
-/

namespace Theorems

/-- **The asymptotic Fermat theorem.** Fermat's last theorem holds for all sufficiently large
exponents. The theorem for all `n ≥ 3` (Mathlib's `FermatLastTheorem`) is not claimed. -/
theorem eventually_fermatLastTheoremFor : ∀ᶠ n in Filter.atTop, FermatLastTheoremFor n :=
  (Filter.eventually_gt_atTop _).mono fun _ ↦ Bridge.fermatLastTheoremFor_of_lt

/-- **Fermat's last theorem for large exponents.** For `n > 2 ^ 2 ^ 84 + 6` the equation
`x ^ n + y ^ n = z ^ n` has no solution in positive integers. Wiles and Taylor–Wiles proved this for
all `n ≥ 3` in 1995; here it comes from `abc_explicit` with `ε = 1`. -/
theorem fermatLastTheoremFor_of_lt {n : ℕ} (hn : 2 ^ 2 ^ 84 + 6 < n) : FermatLastTheoremFor n :=
  Bridge.fermatLastTheoremFor_of_lt hn

/-- **The Fermat–Catalan conjecture.** There are finitely many triples `(x ^ p, y ^ q, z ^ r)` of
coprime positive integers with `x ^ p + y ^ q = z ^ r` and `1 / p + 1 / q + 1 / r < 1`. The
exponents vary. This was conjectured by Darmon and Granville (1995), who proved it for fixed
exponents. -/
theorem fermat_catalan :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ∃ x y z p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧ (1 / p + 1 / q + 1 / r : ℚ) < 1 ∧
        a = x ^ p ∧ b = y ^ q ∧ c = z ^ r}.Finite := by
  -- This is the case `A = B = C = 1` of the generalized Fermat equation.
  refine (Bridge.generalized_fermat one_pos one_pos one_pos).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, coprime, add_eq, x, y, z, p, q, r, hp, hq, hr, sum_lt, rfl, rfl, rfl⟩
  obtain ⟨hx, hy, hz⟩ : 0 < x ∧ 0 < y ∧ 0 < z := by grind [zero_pow]
  have coprime_bases : x.Coprime y := by simpa [hp, hq] using coprime
  exact ⟨x, y, z, p, q, r, hx, hy, hz, coprime_bases.coprime_dvd_right (y.gcd_dvd_left z),
    hp, hq, hr, sum_lt, rfl, rfl, rfl, by simpa using add_eq⟩

/-- **The generalized Fermat equation.** For positive `A`, `B`, `C` there are finitely many triples
`(x ^ p, y ^ q, z ^ r)` with `A x ^ p + B y ^ q = C z ^ r`, where `x`, `y`, `z` are positive
integers without a common factor and `1 / p + 1 / q + 1 / r < 1`. The exponents vary; Darmon and
Granville (1995) proved this for fixed exponents. Over the integers, moving terms across the sign
turns any solution with nonzero terms into one of this form with `A`, `B`, `C` permuted. -/
theorem generalized_fermat {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    {(a, b, c) : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      Nat.gcd x (Nat.gcd y z) = 1 ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ (1 / p + 1 / q + 1 / r : ℚ) < 1 ∧
      a = x ^ p ∧ b = y ^ q ∧ c = z ^ r ∧ A * a + B * b = C * c}.Finite :=
  Bridge.generalized_fermat hA hB hC

/-- **The Beal (Tijdeman–Zagier) conjecture has at most finitely many counterexamples.** There are
finitely many triples `(x ^ p, y ^ q, z ^ r)` of coprime positive integers with
`x ^ p + y ^ q = z ^ r` and `p, q, r ≥ 3`. The conjecture itself, that there is none, is not
proved. -/
theorem beal_finite :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ∃ x y z p q r : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ a = x ^ p ∧ b = y ^ q ∧ c = z ^ r}.Finite := by
  -- By Euler the exponents are not all `3`, so the sum of their reciprocals is less than `1`.
  refine fermat_catalan.subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, coprime, add_eq, x, y, z, p, q, r, hp, hq, hr, powers⟩
  refine ⟨ha, hb, coprime, add_eq, x, y, z, p, q, r, by omega, by omega, by omega, ?_, powers⟩
  have not_cubes : ¬(p = 3 ∧ q = 3 ∧ r = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := powers
    exact fermatLastTheoremThree x y z (by grind) (by grind) (by grind) add_eq
  have le_third {k : ℕ} (hk : 3 ≤ k) : (1 / k : ℚ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le three_pos (mod_cast hk)
  have lt_third {k : ℕ} (hk : 3 < k) : (1 / k : ℚ) < 1 / 3 :=
    one_div_lt_one_div_of_lt three_pos (mod_cast hk)
  obtain large | large | large : 3 < p ∨ 3 < q ∨ 3 < r := by omega
  all_goals linarith [le_third hp, le_third hq, le_third hr, lt_third large]

end Theorems

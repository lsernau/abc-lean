import New.Vojta.Abc.Rational

/-!
# The `abc` conjecture

For coprime positive integers with `a + b = c`, the number `c` is not much larger than the product
of the primes dividing `a b c`. That product is Mathlib's `radical (a * b * c)`. The conjecture is
stated in its usual form (`abc`), with an explicit constant (`abc_explicit`), as a finiteness
statement (`abc_finite`) and for integers of either sign (`abc_int`).
-/

open UniqueFactorizationMonoid

namespace Theorems

/-- **The `abc` conjecture** (Masser and Oesterlé, 1985). For every `ε > 0` there is a constant `K`
such that `c ≤ K * rad (a b c) ^ (1 + ε)` for all coprime positive integers with `a + b = c`. -/
theorem abc {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) := by
  -- Take `n` with `1 / (n + 1) < ε` in the explicit form.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨Real.exp (2 ^ 2 ^ (23 * n / 2 + 84)), fun a b c ha hb coprime add_eq ↦ ?_⟩
  refine (Abc.le_exp_mul_radical_rpow n ha hb coprime add_eq).trans ?_
  gcongr
  exact mod_cast Nat.radical_pos _

/-- **The `abc` conjecture with an explicit constant.** For coprime positive integers with
`a + b = c` and `ε = 1 / (n + 1)`, we have `c ≤ K * rad (a b c) ^ (1 + ε)` with
`K = exp (2 ^ 2 ^ (⌊23 n / 2⌋ + 84))`. The sharper explicit forms conjectured by Baker are not claimed. -/
theorem abc_explicit (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    c ≤ Real.exp (2 ^ 2 ^ (23 * n / 2 + 84)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) :=
  Abc.le_exp_mul_radical_rpow n ha hb coprime add_eq

/-- **The `abc` conjecture, as a finiteness statement.** For every `ε > 0` only finitely many
triples of coprime positive integers with `a + b = c` have `c > rad (a b c) ^ (1 + ε)`. -/
theorem abc_finite {ε : ℝ} (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c}.Finite := by
  -- Comparison with the inequality for `ε / 2` bounds the radical, and hence bounds `c`.
  obtain ⟨K, hK⟩ := abc (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_ge (K * (K ^ (ε / 2)⁻¹) ^ (1 + ε / 2))
  refine (Set.finite_Iic (M, M, M)).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, coprime, add_eq, lt_c⟩
  have c_le := hK a b c ha hb coprime add_eq
  set r := ((radical (a * b * c) : ℕ) : ℝ)
  have r_pos : 0 < r := by positivity
  have lt_K : r ^ (ε / 2) < K := by
    refine lt_of_mul_lt_mul_right (a := r ^ (1 + ε / 2)) ?_ (by positivity)
    calc r ^ (ε / 2) * r ^ (1 + ε / 2) = r ^ (1 + ε) := by
          rw [← Real.rpow_add r_pos]
          ring_nf
      _ < K * r ^ (1 + ε / 2) := lt_c.trans_le c_le
  have K_pos : 0 < K := lt_trans (by positivity) lt_K
  have r_le : r ≤ K ^ (ε / 2)⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos r_pos.le K_pos.le (half_pos hε)).2 lt_K.le
  have c_le_M : c ≤ M := by
    grw [r_le, hM] at c_le
    exact mod_cast c_le
  simp only [Set.mem_Iic, Prod.mk_le_mk]
  omega

/-- **The `abc` conjecture for integers.** For nonzero coprime integers with `a + b = c`, each of
`|a|`, `|b|`, `|c|` is at most `K * rad (a b c) ^ (1 + ε)`, where `K` depends only on `ε > 0`. -/
theorem abc_int {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
      (max |a| (max |b| |c|) : ℤ) ≤ K * (radical (a * b * c) : ℤ) ^ (1 + ε) := by
  -- The largest of `|a|`, `|b|`, `|c|` is the sum of the other two.
  obtain ⟨K, hK⟩ := abc hε
  refine ⟨K, fun a b c ha hb hc coprime add_eq ↦ ?_⟩
  have hab : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.1 coprime
  have hac : a.natAbs.Coprime c.natAbs :=
    Int.isCoprime_iff_nat_coprime.1 (by simpa [← add_eq] using coprime.mul_add_left_right 1)
  have hbc : b.natAbs.Coprime c.natAbs :=
    Int.isCoprime_iff_nat_coprime.1 (by simpa [← add_eq] using coprime.symm.add_mul_left_right 1)
  suffices (max a.natAbs (max b.natAbs c.natAbs) : ℕ) ≤
      K * (radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) ^ (1 + ε) by
    simpa [← Int.radical_natAbs_eq_radical, Int.natAbs_mul] using this
  obtain sum | sum | sum : a.natAbs + b.natAbs = c.natAbs ∨ a.natAbs + c.natAbs = b.natAbs ∨
      b.natAbs + c.natAbs = a.natAbs := by omega
  · rw [show max a.natAbs (max b.natAbs c.natAbs) = c.natAbs by omega]
    exact hK _ _ _ (by omega) (by omega) hab sum
  · rw [show max a.natAbs (max b.natAbs c.natAbs) = b.natAbs by omega, mul_right_comm]
    exact hK _ _ _ (by omega) (by omega) hac sum
  · rw [show max a.natAbs (max b.natAbs c.natAbs) = a.natAbs by omega, mul_rotate]
    exact hK _ _ _ (by omega) (by omega) hbc sum

end Theorems

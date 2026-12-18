import Theorems.Abc

/-!
# Sums with a small radical

By the `abc` conjecture, for each `ε > 0` the largest term of a sum `a + b = c` is at most
`K (gcd a b * rad (a b c)) ^ (1 + ε)`, with `K` depending only on `ε` and no condition on `a` and
`b` (`exists_max_abs_le_gcd_mul_radical_rpow`). This file also gives a form with natural exponents
(`exists_le_of_gcd_mul_radical_pow_le`) and applies it to consecutive integers
(`finite_radical_pow_le`, `finite_primeFactors_eq`).
-/

open UniqueFactorizationMonoid

namespace Theorems.Bridge

/-- The `abc` inequality for arbitrary integers: without coprimality, the radical is multiplied by
`gcd a b`. -/
theorem exists_max_abs_le_gcd_mul_radical_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∀ a b c : ℤ, a + b = c →
      (max |a| (max |b| |c|) : ℤ) ≤ K * (a.gcd b * radical (a * b * c) : ℤ) ^ (1 + ε) := by
  -- Divide the equation by `g = gcd a b`. If a term vanishes, the other two are `±g`.
  obtain ⟨K₀, abc⟩ := abc_int hε
  obtain ⟨K, one_le_K, le_K⟩ : ∃ K, 1 ≤ K ∧ K₀ ≤ K := exists_ge_ge 1 K₀
  refine ⟨K, one_le_K, fun a b c add_eq ↦ ?_⟩
  have R_pos := Int.radical_pos (a * b * c)
  have one_le_R : (1 : ℝ) ≤ (radical (a * b * c) : ℤ) ^ (1 + ε) :=
    Real.one_le_rpow (mod_cast R_pos) (by positivity)
  have g_le : (a.gcd b : ℝ) ≤ a.gcd b ^ (1 + ε) := by
    obtain zero | pos := (a.gcd b).eq_zero_or_pos
    · rw [zero, Nat.cast_zero]
      positivity
    · exact Real.self_le_rpow_of_one_le (mod_cast pos) (by linarith)
  rw [Int.cast_mul, Int.cast_natCast, Real.mul_rpow (by positivity) (by positivity)]
  grw [← g_le]
  by_cases! zero : a = 0 ∨ b = 0 ∨ c = 0
  · have max_eq : max |a| (max |b| |c|) = a.gcd b := by
      obtain rfl | rfl | rfl := zero
      · simp [← add_eq]
      · simp [← add_eq]
      · simp [eq_neg_of_add_eq_zero_left add_eq]
    grw [max_eq, ← one_le_R, ← one_le_K]
    simp
  obtain ⟨ha, hb, hc⟩ := zero
  obtain ⟨a', b', coprime, a_eq, b_eq⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left b ha)
  generalize a.gcd b = g at a_eq b_eq ⊢
  have c_eq : c = (a' + b') * g := by rw [← add_eq, a_eq, b_eq, add_mul]
  have radical_le : radical (a' * b' * (a' + b')) ≤ radical (a * b * c) :=
    Int.le_of_dvd R_pos <|
      radical_dvd_radical ⟨g ^ 3, by rw [a_eq, b_eq, c_eq]; ring⟩ (by positivity)
  have radical_pos := Int.radical_pos (a' * b' * (a' + b'))
  calc ((max |a| (max |b| |c|) : ℤ) : ℝ) = (max |a'| (max |b'| |a' + b'|) : ℤ) * g := by
        simp [a_eq, b_eq, c_eq, max_mul_of_nonneg]
    _ ≤ K₀ * (radical (a' * b' * (a' + b')) : ℤ) ^ (1 + ε) * g := by
        grw [abc a' b' _ (by grind) (by grind) (by grind)
          (Int.isCoprime_iff_gcd_eq_one.2 coprime) rfl]
    _ ≤ K * (radical (a * b * c) : ℤ) ^ (1 + ε) * g := by gcongr
    _ = K * (g * (radical (a * b * c) : ℤ) ^ (1 + ε)) := by ring

/-- The sums `a + b = c` of natural numbers with `(gcd a b * rad (a b c)) ^ (k + 1) ≤ C c ^ k` are
bounded. -/
theorem exists_le_of_gcd_mul_radical_pow_le (k C : ℕ) :
    ∃ N : ℕ, ∀ a b c : ℕ, a + b = c →
      (a.gcd b * radical (a * b * c)) ^ (k + 1) ≤ C * c ^ k → c ≤ N := by
  -- For `ε = 1 / (2 k + 1)`, `abc` bounds `c ^ (2 k + 1)` by a multiple of `c ^ (2 k)`.
  obtain ⟨K, one_le_K, hK⟩ :=
    exists_max_abs_le_gcd_mul_radical_rpow (ε := 1 / (2 * k + 1)) (by positivity)
  refine ⟨⌈K ^ (2 * k + 1) * C ^ 2⌉₊, fun a b c add_eq small ↦ ?_⟩
  obtain rfl | c_pos := c.eq_zero_or_pos
  · exact Nat.zero_le _
  have abc_bound : c ≤ K * (a.gcd b * radical (a * b * c) : ℕ) ^ (1 + 1 / (2 * k + 1) : ℝ) := by
    have bound := hK a b c (mod_cast add_eq)
    rw [← Int.radical_natAbs_eq_radical] at bound
    simpa [Int.natAbs_mul, show a ≤ c by omega, show b ≤ c by omega] using bound
  generalize a.gcd b * radical (a * b * c) = r at abc_bound small
  have radical_small : (r : ℝ) ^ (k + 1) ≤ C * c ^ k := mod_cast small
  have pow_le : (c : ℝ) * c ^ (2 * k) ≤ K ^ (2 * k + 1) * C ^ 2 * c ^ (2 * k) :=
    calc (c : ℝ) * c ^ (2 * k)
        = c ^ (2 * k + 1) := by ring
      _ ≤ (K * r ^ (1 + 1 / (2 * k + 1) : ℝ)) ^ (2 * k + 1) := by gcongr
      _ = K ^ (2 * k + 1) * (r ^ (k + 1)) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast r.cast_nonneg, ← Real.rpow_natCast r]
        congr 2
        push_cast
        field
      _ ≤ K ^ (2 * k + 1) * (C * c ^ k) ^ 2 := by gcongr
      _ = K ^ (2 * k + 1) * C ^ 2 * c ^ (2 * k) := by ring
  exact_mod_cast (le_of_mul_le_mul_right pow_le (by positivity)).trans (Nat.le_ceil _)

/-- Only finitely many `n` have `rad (n (n + 1)) ^ (k + 1) ≤ C (n + 1) ^ k`. -/
theorem finite_radical_pow_le (k C : ℕ) :
    {n : ℕ | radical (n * (n + 1)) ^ (k + 1) ≤ C * (n + 1) ^ k}.Finite := by
  obtain ⟨N, hN⟩ := exists_le_of_gcd_mul_radical_pow_le k C
  refine (Set.finite_Iic N).subset fun n hn ↦ ?_
  exact Nat.le_of_succ_le (hN n 1 (n + 1) rfl (by simpa using hn))

/-- Only finitely many `n` have `rad (n (n + 1) (n + 2)) ^ 2 ≤ (n + 2) ^ 3`. -/
theorem finite_radical_consecutive_sq_le :
    {n : ℕ | radical (n * (n + 1) * (n + 2)) ^ 2 ≤ (n + 2) ^ 3}.Finite := by
  -- The numbers `n (n + 2)` and `(n + 1) ^ 2` are consecutive; apply the last theorem to them.
  have increasing : StrictMono fun n : ℕ ↦ n * (n + 2) := fun m n lt ↦
    Nat.mul_lt_mul'' lt (by omega)
  refine ((finite_radical_pow_le 3 64).preimage increasing.injective.injOn).subset fun n hn ↦ ?_
  have succ_dvd : n + 1 ∣ n * (n + 1) * (n + 2) := (dvd_mul_left _ _).mul_right _
  calc radical (n * (n + 2) * (n * (n + 2) + 1)) ^ 4
      = radical ((n + 1) * (n * (n + 1) * (n + 2))) ^ 4 := by ring_nf
    _ = (radical (n * (n + 1) * (n + 2)) ^ 2) ^ 2 := by rw [radical_mul_of_dvd succ_dvd, ← pow_mul]
    _ ≤ ((n + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left hn 2
    _ ≤ ((2 * n + 2) ^ 3) ^ 2 := by
      gcongr
      omega
    _ = 64 * (n * (n + 2) + 1) ^ 3 := by ring

/-- For finitely many pairs `x ≠ y`, the numbers `x + i` and `y + i` have the same prime factors for
`i = 0, 1, 2`. -/
theorem finite_primeFactors_eq :
    {(x, y) : ℕ × ℕ | 0 < x ∧ 0 < y ∧ x ≠ y ∧
      ∀ i ≤ 2, (x + i).primeFactors = (y + i).primeFactors}.Finite := by
  -- If `x < y`, every prime factor of `y (y + 1) (y + 2)` divides `y - x`, so the radical is less
  -- than `y`.
  obtain ⟨N, hN⟩ := finite_radical_consecutive_sq_le.bddAbove
  have le_of_lt {x y : ℕ} (hxy : x < y)
      (same : ∀ i ≤ 2, (x + i).primeFactors = (y + i).primeFactors) : y ≤ N := by
    have dvd_sub {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : i ≤ 2) (dvd_y : p ∣ y + i) : p ∣ y - x := by
      have mem : p ∈ (x + i).primeFactors := same i hi ▸ hp.mem_primeFactors dvd_y (by omega)
      simpa only [Nat.add_sub_add_right] using Nat.dvd_sub dvd_y (Nat.dvd_of_mem_primeFactors mem)
    have radical_dvd : radical (y * (y + 1) * (y + 2)) ∣ y - x := by
      refine (Nat.radical_dvd_iff (by omega)).mpr fun p mem ↦ ?_
      obtain ⟨hp, p_dvd, -⟩ := Nat.mem_primeFactors.mp mem
      refine hp.mem_primeFactors ?_ (by omega)
      obtain (h | h) | h : (p ∣ y ∨ p ∣ y + 1) ∨ p ∣ y + 2 := by simpa only [hp.dvd_mul] using p_dvd
      · exact dvd_sub hp 0 (by norm_num) h
      · exact dvd_sub hp 1 (by norm_num) h
      · exact dvd_sub hp 2 le_rfl h
    have radical_le : radical (y * (y + 1) * (y + 2)) ≤ y - x :=
      Nat.le_of_dvd (by omega) radical_dvd
    exact hN (show radical (y * (y + 1) * (y + 2)) ^ 2 ≤ (y + 2) ^ 3 by gcongr <;> omega)
  refine (Set.finite_Iic (N, N)).subset ?_
  rintro ⟨x, y⟩ ⟨-, -, ne, same⟩
  obtain hxy | hyx := ne.lt_or_gt
  · have hy : y ≤ N := le_of_lt hxy same
    exact ⟨hxy.le.trans hy, hy⟩
  · have hx : x ≤ N := le_of_lt hyx fun i hi ↦ (same i hi).symm
    exact ⟨hx, hyx.le.trans hx⟩

end Theorems.Bridge

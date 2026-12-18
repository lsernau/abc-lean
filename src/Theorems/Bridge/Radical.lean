import Mathlib

/-!
# Upper bounds for the radical

The radical of an integer is the product of its distinct prime factors (that of `0` is `1`). A
factor `a ^ n` with `a ≠ 0` multiplies it by at most `a` (`radical_mul_pow_le`), so products of
perfect powers have a small radical. So have factorials. If a Wieferich prime to the base `a`
divides `a ^ n - 1`, so does its square, so the part of `a ^ n - 1` made of such primes has a small
radical too. These bounds are compared with the lower bounds of `Theorems.Bridge.SmallRadical`.
-/

open UniqueFactorizationMonoid

namespace Theorems.Bridge

/-- For `a ≠ 0`, the radical of `b a ^ n` is at most `a` times the radical of `b`. -/
theorem radical_mul_pow_le (b : ℕ) {a : ℕ} (ha : a ≠ 0) (n : ℕ) :
    radical (b * a ^ n) ≤ radical b * a :=
  Nat.le_of_dvd (by positivity [Nat.radical_pos b]) <|
    radical_mul_dvd.trans (mul_dvd_mul_left _ (radical_pow_dvd.trans radical_dvd_self))

/-- For positive `x`, `y`, `z`, the radical of `x ^ p * y ^ q * z ^ r` is at most `x y z`. -/
theorem radical_pow_mul_pow_mul_pow_le {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (p q r : ℕ) : radical (x ^ p * y ^ q * z ^ r) ≤ x * y * z := by
  grw [radical_mul_pow_le _ hz.ne', radical_mul_pow_le _ hy.ne',
    Nat.le_of_dvd hx (radical_pow_dvd.trans radical_dvd_self)]

/-- For the terms `u ^ k`, `s` and `t v ^ k` with `u`, `v`, `s`, `t` positive, the radical of the
product is at most `u v s t`, even after multiplication by the greatest common divisor of the first
two. -/
theorem gcd_mul_radical_le {u v s t : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t)
    (k : ℕ) : (u ^ k).gcd s * radical (u ^ k * s * (t * v ^ k)) ≤ u * v * (s * t) := by
  -- The common divisor `g` has no primes but those of `u`, so only `s / g` counts in the radical.
  set g := (u ^ k).gcd s
  obtain ⟨s', s_eq⟩ : g ∣ s := Nat.gcd_dvd_right ..
  have s'_pos : 0 < s' := Nat.pos_of_mul_pos_left (hs.trans_eq s_eq)
  have dvd : u ^ k * s * (t * v ^ k) ∣ s' * t * u ^ (2 * k) * v ^ k :=
    calc u ^ k * s * (t * v ^ k) = g * (s' * t * u ^ k * v ^ k) := by rw [s_eq]; ring
      _ ∣ u ^ k * (s' * t * u ^ k * v ^ k) := mul_dvd_mul_right (Nat.gcd_dvd_left ..) _
      _ = s' * t * u ^ (2 * k) * v ^ k := by ring
  calc g * radical (u ^ k * s * (t * v ^ k)) ≤ g * radical (s' * t * u ^ (2 * k) * v ^ k) := by
        grw [Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical dvd (by positivity))]
    _ ≤ g * (s' * t * u * v) := by
        grw [radical_mul_pow_le _ hv.ne', radical_mul_pow_le _ hu.ne',
          Nat.radical_le_self_iff.2 (by positivity)]
    _ = u * v * (s * t) := by rw [s_eq]; ring

/-- For `n ≠ 0` and `M > 0`, the radical of an `n`-th power of absolute value at most `M` is at
most the `n`-th root of `M`. -/
theorem radical_pow_le_rpow_inv {x M : ℤ} {n : ℕ} (hn : n ≠ 0) (hM : 0 < M) (le_M : |x ^ n| ≤ M) :
    ((radical (x ^ n) : ℤ) : ℝ) ≤ (M : ℝ) ^ (n : ℝ)⁻¹ := by
  have radical_pos := Int.radical_pos x
  have pow_le : radical x ^ n ≤ M := by
    obtain rfl | hx := eq_or_ne x 0
    · simpa using! hM
    · exact (Int.le_abs_of_dvd (by positivity) (pow_dvd_pow_of_dvd radical_dvd_self n)).trans le_M
  rw [radical_pow x hn, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity)]
  exact mod_cast pow_le

/-- The radical of `n!`, the product of the primes up to `n`, is at most `4 ^ n`. -/
theorem radical_factorial_le (n : ℕ) : radical n.factorial ≤ 4 ^ n := by
  refine (Nat.le_of_dvd (primorial_pos n) ?_).trans (primorial_le_four_pow n)
  rw [Nat.radical_dvd_iff (primorial_ne_zero n), primeFactors_primorial]
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primesLE.mpr ⟨prime.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp), prime⟩

/-- If the square of each prime factor of `m` divides `n`, so does the square of the radical. -/
theorem radical_sq_dvd {m n : ℕ} (sq_dvd : ∀ p, p.Prime → p ∣ m → p ^ 2 ∣ n) :
    radical m ^ 2 ∣ n := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq ne ↦ ?_) fun p hp ↦ ?_
  · exact Nat.coprime_iff_isRelPrime.mp <| Nat.coprime_pow_primes 2 2
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) ne
  · exact sq_dvd p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- If a Wieferich prime to the base `a` divides `a ^ n - 1`, then so does its square. -/
theorem pow_modEq_one_of_wieferich {p a n : ℕ} (hp : p.Prime)
    (wieferich : a ^ (p - 1) ≡ 1 [MOD p ^ 2]) (modEq : a ^ n ≡ 1 [MOD p]) :
    a ^ n ≡ 1 [MOD p ^ 2] :=
  calc a ^ n
      = 1 ^ n * a ^ n := by simp
    _ ≡ (a ^ (p - 1)) ^ n * a ^ n [MOD p ^ 2] := (wieferich.symm.pow n).mul_right _
    _ = (a ^ n) ^ p := by rw [pow_right_comm, pow_sub_one_mul hp.ne_zero]
    _ ≡ 1 [MOD p ^ 2] := by
      -- Numbers congruent modulo `p` have `p`-th powers congruent modulo `p ^ 2`.
      simpa [Nat.modEq_iff_dvd] using dvd_sub_pow_of_dvd_sub modEq.dvd 1

end Theorems.Bridge

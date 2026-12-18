import Theorems.Bridge.GeneralizedFermat
import Theorems.Bridge.Radical
import Theorems.Bridge.SmallRadical

/-!
# Fermat's equation and the generalized Fermat equation, from `abc`

This file has the two proofs behind `Theorems.Fermat`. The radical of `x ^ p * y ^ q * z ^ r` is
at most `x y z`. For equal exponents `n`, the explicit `abc` inequality with `ε = 1` bounds `n`
(`fermatLastTheoremFor_of_lt`). For `1 / p + 1 / q + 1 / r < 1`, the product `x y z` is at most the
power `41 / 42` of the largest term, so `abc` bounds the terms (`generalized_fermat`).
-/

open UniqueFactorizationMonoid

namespace Theorems.Bridge

/-- Fermat's equation has no positive solution for `n > 2 ^ 2 ^ 84 + 6`. -/
theorem fermatLastTheoremFor_of_lt {n : ℕ} (hn : 2 ^ 2 ^ 84 + 6 < n) : FermatLastTheoremFor n := by
  -- For a coprime solution, `z ^ n ≤ 3 ^ E * (x y z) ^ 2 ≤ z ^ (E + 6)` with `E = 2 ^ 2 ^ 84`.
  have abc_one := @abc_explicit 0
  rw [show 23 * 0 / 2 + 84 = 84 by norm_num] at abc_one
  -- The tower is replaced by a variable so that Lean does not try to evaluate it.
  obtain ⟨E, hE⟩ : ∃ E : ℕ, 2 ^ 2 ^ 84 = E := exists_eq'
  have cast_eq : (2 : ℝ) ^ 2 ^ 84 = E := by rw [← hE, Nat.cast_pow, Nat.cast_ofNat]
  rw [hE] at hn
  rw [cast_eq] at abc_one
  clear hE cast_eq
  have n_ne : n ≠ 0 := by omega
  refine fermatLastTheoremFor_of_coprime n_ne fun x y z hx hy coprime add_eq ↦ ?_
  have x_lt : x < z := lt_of_pow_lt_pow_left' n (by grind [pow_pos hy n])
  have y_lt : y < z := lt_of_pow_lt_pow_left' n (by grind [pow_pos hx n])
  have three_le : 3 ≤ z := by
    -- Otherwise `x = y = 1` and `z = 2`, but `2 ^ n > 2`.
    by_contra lt
    obtain ⟨rfl, rfl, rfl⟩ : x = 1 ∧ y = 1 ∧ z = 2 := by omega
    have lt_pow : 2 ^ 1 < 2 ^ n := Nat.pow_lt_pow_right one_lt_two (by omega)
    simp [← add_eq] at lt_pow
  have bound : z ^ n ≤ 3 ^ E * radical (x ^ n * y ^ n * z ^ n) ^ 2 := by
    have real_bound := abc_one (pow_pos hx n) (pow_pos hy n) (coprime.pow n n) add_eq
    grw [← Real.exp_one_pow, Real.exp_one_lt_three.le] at real_bound
    norm_num at real_bound
    exact_mod_cast real_bound
  refine bound.not_gt ?_
  calc 3 ^ E * radical (x ^ n * y ^ n * z ^ n) ^ 2
      ≤ z ^ E * (z * z * z) ^ 2 := by
        grw [radical_pow_mul_pow_mul_pow_le hx hy (by omega), x_lt, y_lt, three_le]
    _ = z ^ (E + 6) := by ring
    _ < z ^ n := Nat.pow_lt_pow_right (by omega) hn

/-- The equation `A x ^ p + B y ^ q = C z ^ r` has finitely many solutions `(x ^ p, y ^ q, z ^ r)`
with `gcd (x, y, z) = 1` and `1 / p + 1 / q + 1 / r < 1`. -/
theorem generalized_fermat {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    {(a, b, c) : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      Nat.gcd x (Nat.gcd y z) = 1 ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ (1 / p + 1 / q + 1 / r : ℚ) < 1 ∧
      a = x ^ p ∧ b = y ^ q ∧ c = z ^ r ∧ A * a + B * b = C * c}.Finite := by
  -- Put `M = C z ^ r`. The common divisor of the terms is bounded, and up to a constant the radical
  -- is at most `x y z ≤ M ^ (41 / 42)`. So `abc` bounds `M`.
  set D := A * B * C
  obtain ⟨N, hN⟩ := exists_le_of_gcd_mul_radical_pow_le 41 ((D * D) ^ 42)
  refine (Set.finite_Iic (N, N, N)).subset ?_
  rintro ⟨a, b, c⟩ ⟨x, y, z, p, q, r, hx, hy, hz, coprime, hp, hq, hr, sum_lt, powers⟩
  obtain ⟨rfl, rfl, rfl, add_eq⟩ := powers
  set M := C * z ^ r
  have x_le : x ^ p ≤ M := (Nat.le_mul_of_pos_left _ hA).trans (by omega)
  have y_le : y ^ q ≤ M := (Nat.le_mul_of_pos_left _ hB).trans (by omega)
  have z_le : z ^ r ≤ M := Nat.le_mul_of_pos_left _ hC
  suffices M_le : M ≤ N from ⟨x_le.trans M_le, y_le.trans M_le, z_le.trans M_le⟩
  have gcd_le : (A * x ^ p).gcd (B * y ^ q) ≤ D :=
    Nat.le_of_dvd (by positivity) (gcd_dvd_mul_mul_of_add_eq coprime add_eq)
  have radical_le : radical (A * x ^ p * (B * y ^ q) * M) ≤ D * (x * y * z) := by
    rw [show A * x ^ p * (B * y ^ q) * M = x ^ p * y ^ q * z ^ r * D ^ 1 by ring, mul_comm D]
    grw [radical_mul_pow_le _ (by positivity),
      radical_pow_mul_pow_mul_pow_le hx hy hz]
  have mul_le : (x * y * z) ^ 42 ≤ M ^ 41 :=
    mul_mul_pow_le_pow hp hq hr sum_lt (by positivity) x_le y_le z_le
  refine hN _ _ M add_eq ?_
  grw [gcd_le, radical_le, ← mul_assoc, mul_pow, mul_le]

end Theorems.Bridge

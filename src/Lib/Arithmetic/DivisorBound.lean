import Lib.Elimination.Tactic
import Lib.Growth.Ackermann

/-!
# The divisor bound

This file proves the classical bound `d(N) = O(N ^ ε)` for the number of divisors, with an explicit
constant (`Nat.card_divisors_pow_le`), by comparing the two sides at each prime. Hence a positive
integer `N` that is at most a fixed power of `d(N)` is bounded (`Nat.le_of_le_card_divisors_pow`),
and the same holds for `log N`. The last theorem says this for a *scale* (`GrowthScale`), a sequence
of bounds `τ s` in which each step allows raising to a bounded power, provided that these exponents
grow fast: each is at least Ackermann's `ack 4` of the one before. `New.Period` uses it to remove
factors `d(N)` and `log N` from its bounds for a number `N`, such as a denominator or a prime.

Reference: Hardy, Wright, An Introduction to the Theory of Numbers, 4th ed., 1960, §18.1, Thm 315;
cf. Wigert, Sur l'ordre de grandeur du nombre des diviseurs d'un entier, 1907.
-/

/-- **The divisor bound.** The number `d(N)` of divisors of `N > 0` satisfies
`d(N) ^ k ≤ (k ^ k) ^ 2 ^ k * N`; for `k > 0` this says `d(N) ≤ k ^ 2 ^ k * N ^ (1 / k)`. -/
theorem Nat.card_divisors_pow_le (k : ℕ) {N : ℕ} (pos : 0 < N) :
    N.divisors.card ^ k ≤ (k ^ k) ^ 2 ^ k * N := by
  -- `(v + 1) ^ k` is at most `p ^ v` for `p ≥ 2 ^ k`, and at most `k ^ k p ^ v` for every prime.
  have local_le (p v : ℕ) (hp : 2 ≤ p) :
      (v + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ v := by
    split_ifs with small
    · grw [Nat.add_one_pow_le_pow_self_mul_two_pow, hp]
    · calc (v + 1) ^ k ≤ (2 ^ v) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ ≤ 1 * p ^ v := by grw [pow_right_comm, not_lt.1 small, one_mul]
  have card_le : {p ∈ N.primeFactors | p < 2 ^ k}.card ≤ 2 ^ k :=
    (Finset.card_le_card (t := Finset.range (2 ^ k)) (by grind)).trans (by simp)
  calc N.divisors.card ^ k = ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ k := by
        rw [Nat.card_divisors pos.ne', Finset.prod_pow]
    _ ≤ ∏ p ∈ N.primeFactors, (if p < 2 ^ k then k ^ k else 1) * p ^ N.factorization p :=
        Finset.prod_le_prod fun p hp => local_le p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k ^ k) ^ {p ∈ N.primeFactors | p < 2 ^ k}.card * N := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization pos.ne']
    _ ≤ (k ^ k) ^ 2 ^ k * N := by
        gcongr
        exact Nat.pow_self_pos

/-- If `N ≤ X ^ k` with `k > 0` and `X ≥ 0`, then `N` has at most `k ^ 2 ^ k * X` divisors. -/
theorem Nat.card_divisors_le_mul_of_le_pow {k N : ℕ} (hk : k ≠ 0) {X : ℝ} (hX : 0 ≤ X)
    (le : N ≤ X ^ k) : N.divisors.card ≤ k ^ 2 ^ k * X := by
  obtain rfl | pos := N.eq_zero_or_pos
  · simpa using by positivity
  refine le_of_pow_le_pow_left₀ hk (by positivity) ?_
  grw [mul_pow _ X, pow_right_comm, ← le]
  exact_mod_cast Nat.card_divisors_pow_le k pos

/-- Only finitely many numbers `N` are at most a fixed power `e` of their number of divisors `d(N)`.
Explicitly, they satisfy `N ≤ (k ^ k) ^ 2 ^ k` with `k = 2 e`. -/
theorem Nat.le_of_le_card_divisors_pow {N e : ℕ} (le : N ≤ N.divisors.card ^ e) :
    N ≤ ((2 * e) ^ (2 * e)) ^ 2 ^ (2 * e) := by
  obtain rfl | pos := N.eq_zero_or_pos
  · exact Nat.zero_le _
  -- By the divisor bound `N² ≤ d(N) ^ (2 e) ≤ C N`.
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc N * N ≤ N.divisors.card ^ (2 * e) := by grw [pow_mul', sq, ← le]
    _ ≤ ((2 * e) ^ (2 * e)) ^ 2 ^ (2 * e) * N := Nat.card_divisors_pow_le _ pos

/-- A number `N` that is at most a polynomial in `log N` and its number of divisors `d(N)` is
bounded, because both are `O(N ^ ε)`. So these terms can be dropped from a bound for `N`. Bounds are
terms of a scale: sizes `τ s` and exponents `τ.dim s` with `τ s ^ τ.dim s ≤ τ (s + 1)`. In a
polynomial scale `ρ` (`polySameDim`) the bound `ρ (s + a)` is at most a power of `ρ s`, of a degree
that depends on the exponents only. Suppose that
`N ≤ ρ (s + a)` for every scale `ρ` with the exponents of `τ` whose size `ρ s` is at least `τ s`,
`log₂ N` and `d(N)`. Then `N ≤ τ (s + a + 100)`, where `100` is a generous margin. The hypothesis
`hτ` says that the exponents grow fast: each is at least Ackermann's `ack 4` of the one before. -/
theorem GrowthScale.le_of_forall_card_divisors_le_imp_le {τ : GrowthScale} {s a N : ℕ}
    (hτ : τ.DimAbsorbs (ack 4))
    (le : ∀ ρ : GrowthScale, ρ.dim = τ.dim → τ s ≤ ρ s → N ≤ 2 ^ ρ s → N.divisors.card ≤ ρ s →
      N ≤ ρ (s + a)) : N ≤ τ (s + a + 100) := by
  -- Let `X` be the largest of `τ s`, `log₂ N + 1` and `d(N)`. In the polynomial scale in `X` with
  -- the exponents of `τ` (`polySameDim`) the bound reads `N ≤ X ^ e`, where `e` is an exponent of
  -- `τ`.
  let X := max (τ s) (max (Nat.log 2 N + 1) N.divisors.card)
  have X_le : X ≤ τ.polySameDim X s := τ.le_polySameDim X s
  have le_two_pow : N ≤ 2 ^ τ.polySameDim X s := (Nat.lt_pow_of_log_lt one_lt_two (by omega)).le
  -- Returning from the polynomial scale costs five levels.
  set t := s + a + 5
  have le_pow : N ≤ X ^ τ.dim t := calc
    N ≤ τ.polySameDim X (s + a) := le _ rfl (by omega) le_two_pow (by omega)
    _ ≤ X ^ τ.dim t := hτ.polySameDim_le_pow_dim (le_max_left ..)
  -- In the last two cases below `N` is at most a constant built from `k`. Each operation in it
  -- costs a few levels, which `small` counts. There are `95` to spare, as `t + 95 = s + a + 100`.
  set k := 2 * τ.dim t
  have k_le : k ≤ τ.dim (t + 1) := τ.two_mul_dim_le t
  have exponent_le : 2 ^ k ≤ τ.dim (t + 2) := hτ.two_pow_of_ack _ _ k_le
  obtain le_pow | le_pow | le_pow : N ≤ τ s ^ τ.dim t ∨ N ≤ (Nat.log 2 N + 1) ^ τ.dim t ∨
      N ≤ N.divisors.card ^ τ.dim t := by
    simpa [X, max_pow] using le_pow
  · -- Raising `τ s` to such a power costs one level.
    exact le_pow.trans (by small)
  · calc N ≤ (k * 1) ^ k := Nat.le_of_le_mul_log_pow (by rwa [one_mul])
      _ ≤ τ (t + 95) := by small
  · calc N ≤ (k ^ k) ^ 2 ^ k := Nat.le_of_le_card_divisors_pow le_pow
      _ ≤ τ (t + 95) := by small

import Theorems.Bridge.Radical
import Theorems.Bridge.SmallRadical

/-!
# Prime factors of neighbouring integers

Classical consequences of the `abc` conjecture for numbers close to each other: there are infinitely
many non-Wieferich primes, finitely many triples of consecutive powerful numbers, and finitely many
solutions of `n! + 1 = m ^ 2`, and the Erdős–Woods conjecture holds. The proofs apply `abc` to
`(a ^ n - 1) + 1 = a ^ n`, to `n (n + 2) + 1 = (n + 1) ^ 2` or to `n! + 1 = m ^ 2`.
-/

open UniqueFactorizationMonoid

namespace Theorems

/-- **There are infinitely many non-Wieferich primes** to every base `a ≥ 2`: primes `p` not
dividing `a` with `a ^ (p - 1) ≢ 1` modulo `p ^ 2`. Silverman deduced this from `abc` in 1988, with
at least a constant times `log x` of them below `x`; no count is claimed here. -/
theorem infinite_non_wieferich {a : ℕ} (ha : 2 ≤ a) :
    {p : ℕ | p.Prime ∧ ¬p ∣ a ∧ ¬a ^ (p - 1) ≡ 1 [MOD p ^ 2]}.Infinite := by
  -- Otherwise let `P` be their product. The other primes divide `a ^ n - 1` twice if at all, so its
  -- radical is at most `√(P a ^ n)`, which is too small for `abc` at `(a ^ n - 1) + 1 = a ^ n`.
  intro finite
  let P := ∏ p ∈ finite.toFinset, p
  have P_pos : 0 < P := Finset.prod_pos fun p hp ↦ (finite.mem_toFinset.mp hp).1.pos
  obtain ⟨N, hN⟩ := (Bridge.finite_radical_pow_le 1 (P * a ^ 2)).bddAbove
  obtain ⟨b, N_lt, hb⟩ : ∃ b, N < b ∧ b + 1 = a ^ (N + 1) :=
    ⟨a ^ (N + 1) - 1, by have := (N + 1).lt_pow_self ha; omega⟩
  have radical_dvd : radical b ^ 2 ∣ P * b := by
    refine Bridge.radical_sq_dvd fun p hp dvd_b ↦ ?_
    by_cases wieferich : a ^ (p - 1) ≡ 1 [MOD p ^ 2]
    · have modEq : a ^ (N + 1) ≡ 1 [MOD p] := by simpa [← hb] using dvd_b
      have sq_dvd : p ^ 2 ∣ b := by
        simpa [← hb] using Bridge.pow_modEq_one_of_wieferich hp wieferich modEq
      exact sq_dvd.mul_left P
    · have not_dvd : ¬p ∣ a := by
        intro dvd_a
        have dvd_succ : p ∣ b + 1 := hb ▸ dvd_a.pow N.succ_ne_zero
        exact hp.not_dvd_one ((Nat.dvd_add_right dvd_b).mp dvd_succ)
      have dvd_P : p ∣ P :=
        Finset.dvd_prod_of_mem _ (finite.mem_toFinset.mpr ⟨hp, not_dvd, wieferich⟩)
      exact sq p ▸ mul_dvd_mul dvd_P dvd_b
  refine N_lt.not_ge (hN ?_)
  calc radical (b * (b + 1)) ^ 2
      ≤ (radical b * a) ^ 2 := by grw [hb, Bridge.radical_mul_pow_le b (by omega)]
    _ ≤ P * b * a ^ 2 := by grw [mul_pow, Nat.le_of_dvd (Nat.mul_pos P_pos (by omega)) radical_dvd]
    _ ≤ P * a ^ 2 * (b + 1) ^ 1 := by grind

/-- **Consecutive powerful numbers.** A number is powerful if it is divisible by the square of each
of its prime factors. There are finitely many `n` such that `n`, `n + 1`, `n + 2` are powerful.
Erdős, Mollin and Walsh conjectured that there is none; that is not proved. -/
theorem powerful_triples_finite :
    {n : ℕ | ∀ i ≤ 2, ∀ p : ℕ, p.Prime → p ∣ n + i → p ^ 2 ∣ n + i}.Finite := by
  -- The product `n (n + 1) (n + 2)` is powerful, so its radical is at most its square root.
  refine Bridge.finite_radical_consecutive_sq_le.subset fun n powerful ↦ ?_
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  have sq_dvd : radical (n * (n + 1) * (n + 2)) ^ 2 ∣ n * (n + 1) * (n + 2) := by
    refine Bridge.radical_sq_dvd fun p hp p_dvd ↦ ?_
    obtain (h | h) | h : (p ∣ n ∨ p ∣ n + 1) ∨ p ∣ n + 2 := by simpa only [hp.dvd_mul] using p_dvd
    · exact ((powerful 0 (by norm_num) p hp h).mul_right _).mul_right _
    · exact ((powerful 1 (by norm_num) p hp h).mul_left _).mul_right _
    · exact (powerful 2 le_rfl p hp h).mul_left _
  calc radical (n * (n + 1) * (n + 2)) ^ 2
      ≤ n * (n + 1) * (n + 2) := Nat.le_of_dvd (by positivity) sq_dvd
    _ ≤ (n + 2) * (n + 2) * (n + 2) := by gcongr <;> omega
    _ = (n + 2) ^ 3 := by ring

/-- **The Erdős–Woods conjecture.** There is a `k` such that a positive integer `x` is determined by
the sets of prime factors of `x, x + 1, …, x + k`. No value of `k` is given. It follows from
`erdos_woods_finite`, which says that `k = 2` tells apart all but finitely many pairs. -/
theorem erdos_woods :
    ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y →
      (∀ i ≤ k, (x + i).primeFactors = (y + i).primeFactors) → x = y := by
  -- Any `x ≠ y` are told apart at some `i`: make `y + i` a prime larger than `x` and `y`.
  have apart (x y : ℕ) (ne : x ≠ y) : ∃ i, (x + i).primeFactors ≠ (y + i).primeFactors := by
    obtain ⟨p, large, hp⟩ := Nat.exists_infinite_primes (x + y + 1)
    refine ⟨p - y, fun same ↦ ?_⟩
    rw [show y + (p - y) = p by omega, hp.primeFactors] at same
    have p_dvd : p ∣ x + (p - y) := Nat.dvd_of_mem_primeFactors (by simp [same])
    have eq_p : x + (p - y) = p := Nat.eq_of_dvd_of_lt_two_mul (by omega) p_dvd (by omega)
    omega
  -- Take `k ≥ 2` beyond these `i` for the finitely many pairs that `i = 0, 1, 2` do not tell apart.
  choose! i differ using apart
  obtain ⟨k, hk⟩ := (Bridge.finite_primeFactors_eq.image fun z ↦ i z.1 z.2).bddAbove
  refine ⟨max k 2, fun x y hx hy same ↦ by_contra fun ne ↦ ?_⟩
  have i_le : i x y ≤ k := hk ⟨(x, y), ⟨hx, hy, ne, fun j hj ↦ same j (by omega)⟩, rfl⟩
  exact differ x y ne (same _ (by omega))

/-- There are finitely many pairs `x ≠ y` of positive integers such that `x + i` and `y + i` have
the same prime factors for `i = 0, 1, 2`. Langevin deduced this from `abc`. -/
theorem erdos_woods_finite :
    {(x, y) : ℕ × ℕ | 0 < x ∧ 0 < y ∧ x ≠ y ∧
      ∀ i ≤ 2, (x + i).primeFactors = (y + i).primeFactors}.Finite :=
  Bridge.finite_primeFactors_eq

/-- **Brocard's problem.** The equation `n! + 1 = m ^ 2` has finitely many solutions. Overholt
deduced this in 1993 from a weak form of Szpiro's conjecture, which follows from `abc`. That
`n = 4, 5, 7` are the only ones is not proved. -/
theorem brocard_finite : {n : ℕ | IsSquare (n.factorial + 1)}.Finite := by
  -- The radical of `n! m ^ 2` is at most `4 ^ n m`. For large `n` this is below
  -- `(m ^ 2) ^ (3 / 4)`, which is too small for `abc` at `n! + 1 = m ^ 2`.
  obtain ⟨N, hN⟩ := (Bridge.finite_radical_pow_le 3 1).bddAbove
  obtain ⟨N', hN'⟩ := (Nat.eventually_pow_lt_factorial_sub (4 ^ 4) 0).exists_forall_of_atTop
  refine (Set.finite_Iic (max N N')).subset fun n square ↦ ?_
  obtain ⟨m, hm⟩ := (isSquare_iff_exists_sq _).mp square
  obtain small | large := le_total n N'
  · exact le_max_of_le_right small
  have pow_le : (4 ^ 4) ^ n ≤ m ^ 2 := by grind [hN' n large]
  refine le_max_of_le_left (n.self_le_factorial.trans (hN ?_))
  calc radical (n.factorial * (n.factorial + 1)) ^ 4
      ≤ (4 ^ n * m) ^ 4 := by
        grw [hm, Bridge.radical_mul_pow_le _ (by grind), Bridge.radical_factorial_le]
    _ ≤ m ^ 2 * m ^ 4 := by grw [mul_pow, pow_right_comm, pow_le]
    _ = 1 * (n.factorial + 1) ^ 3 := by grind

end Theorems

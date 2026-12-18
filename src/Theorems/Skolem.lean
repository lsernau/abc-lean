import New.Corollaries.PowerSum.Recurrence.Zeros

/-!
# The Skolem problem

There is an algorithm that decides whether an integer linear recurrence sequence has a zero. The
set of zeros is eventually periodic (Skolem–Mahler–Lech), with an explicit period and from an
explicit index on, so it can be computed. Recurrences are Mathlib's `LinearRecurrence`: a solution
`u` of `E` satisfies `u (n + k) = ∑ aᵢ u (n + i)`, with `k = E.order` and `aᵢ = E.coeffs i`. The
number `tower 4 x` is `2 ^ 2 ^ 2 ^ 2 ^ x`. Only integer coefficients and terms are treated; the
classical Skolem–Mahler–Lech theorem holds over any field of characteristic zero. The proofs are in
`New.Corollaries.PowerSum.Recurrence.Zeros`; signs are treated in `Theorems.Positivity`.
-/

open Growth

namespace Theorems

/-- **The Skolem problem is decidable.** Given the coefficients `z.1` and the initial values `z.2`
(missing ones are read as zero, extra ones are ignored) of an integer linear recurrence, it is
decidable whether the sequence has a zero term. The coefficient `z.1[i]` multiplies `u (n + i)`.
Orders at most four are classical
(Mignotte–Shorey–Tijdeman, Vereshchagin). -/
theorem skolem_decidable :
    ComputablePred fun z : List ℤ × List ℤ ↦
      ∃ n, (LinearRecurrence.mk z.1.length z.1.get).mkSol (fun i ↦ z.2.getD i 0) n = 0 := by
  -- There is no zero exactly if the two lists that describe the zero set are empty.
  obtain ⟨Z, computable, zero_iff⟩ := Recurrence.exists_computable_zeros
  have input : Primrec fun z : List ℤ × List ℤ ↦
      (z.1, (List.range z.1.length).map (z.2.getD · 0)) := by fun_prop
  refine (Primrec.eq.decide.to_comp.comp (computable.comp input.to_comp)
    (.const ([], []))).computablePred.not.of_eq fun z ↦ ?_
  simp only [zero_iff _ _ (LinearRecurrence.is_sol_mkSol _ _), Recurrence.toLists_mkSol,
    Prod.ext_iff, not_and_or, ← ne_eq, ← List.length_pos_iff, List.length_pos_iff_exists_mem,
    exists_or]
  exact or_congr_right ⟨fun ⟨j, mem⟩ ↦ ⟨j, j, mem, le_rfl, rfl⟩, fun ⟨_, j, mem, _⟩ ↦ ⟨j, mem⟩⟩

/-- **An explicit bound for the first zero.** Let `u` solve an integer recurrence of order `k` whose
coefficients and initial values are at most `H` in absolute value. If `u` has a zero, it has one at
an index at most `C (H + 1) ^ (2 k (2 k⁴)!)`, with `C = tower 4 (k + 121)`. For fixed order the
bound is polynomial in `H`. -/
theorem skolem_explicit (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u) {H : ℕ}
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H)
    (zero : ∃ n, u n = 0) :
    ∃ n ≤ tower 4 (E.order + 121) * (H + 1) ^ (2 * E.order * (2 * E.order ^ 4).factorial),
      u n = 0 := by
  obtain ⟨n, zero⟩ := zero
  obtain ⟨B, periodic, B_le⟩ := Recurrence.exists_zerosPeriodicFrom solution coeffs_le initial_le
  obtain ⟨n_le, -⟩ | ⟨j, j_le, -, hj, -⟩ := (periodic.eq_zero_iff (Nat.factorial_pos _) n).1 zero
  · exact ⟨n, n_le.trans B_le, zero⟩
  · exact ⟨j, j_le.trans B_le, hj⟩

/-- **The Skolem–Mahler–Lech theorem** for integer sequences. The set of zeros of a linear
recurrence sequence is eventually periodic, that is, the union of a finite set and finitely many
arithmetic progressions (Skolem, Mahler, Lech). The classical p-adic proofs give no bound for where
the periodicity starts; `Theorems.skolem_mahler_lech_explicit` gives one. -/
theorem skolem_mahler_lech (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u) :
    ∃ period : ℕ, 0 < period ∧ ∀ᶠ n in Filter.atTop, (u (n + period) = 0 ↔ u n = 0) := by
  obtain ⟨B, periodic, -⟩ := Recurrence.exists_zerosPeriodicFrom solution
    Recurrence.abs_coeffs_le_listSize fun _ ↦ Recurrence.abs_initial_le_listSize
  exact ⟨_, Nat.factorial_pos _, (Filter.eventually_gt_atTop B).mono fun n large ↦
    periodic _ n (Nat.lt_add_right _ large) large (Nat.add_mod_right ..)⟩

/-- **The Skolem–Mahler–Lech theorem, explicit form.** Let `u` solve an integer recurrence of order
`k` whose coefficients and initial values are at most `H` in absolute value. From the index
`tower 4 (k + 121) (H + 1) ^ (2 k (2 k⁴)!)` on, the zeros of `u` have the period `(2 k⁴)!`. -/
theorem skolem_mahler_lech_explicit (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) {H : ℕ} (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) {n : ℕ}
    (large : tower 4 (E.order + 121) * (H + 1) ^ (2 * E.order * (2 * E.order ^ 4).factorial) ≤ n) :
    u (n + (2 * E.order ^ 4).factorial) = 0 ↔ u n = 0 := by
  obtain ⟨B, periodic, B_le⟩ := Recurrence.exists_zerosPeriodicFrom solution coeffs_le initial_le
  have lt : B < n := (Nat.lt_add_of_pos_right (Nat.factorial_pos _)).trans_le (B_le.trans large)
  exact periodic _ n (Nat.lt_add_right _ lt) lt (Nat.add_mod_right ..)

/-- **The Skolem–Mahler–Lech theorem, computable form.** An algorithm computes, from the
coefficients and initial values of an integer recurrence of order `k`, two finite lists that
describe the set of zeros: it consists of the entries of the first list and of the arithmetic
progressions of difference `(2 k⁴)!` that start at the entries of the second. -/
theorem skolem_mahler_lech_computable :
    ∃ zeros : List ℤ × List ℤ → List ℕ × List ℕ, Computable zeros ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → ∀ n, u n = 0 ↔
        n ∈ (zeros (E.toLists u)).1 ∨
          ∃ j ∈ (zeros (E.toLists u)).2, j ≤ n ∧ n ≡ j [MOD (2 * E.order ^ 4).factorial] :=
  Recurrence.exists_computable_zeros

end Theorems

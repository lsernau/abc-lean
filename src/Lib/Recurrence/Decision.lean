import Lib.Recurrence.Computable

/-!
# Finitely many terms decide zeros and signs

This file reduces questions on all terms of an integer sequence `u` to finitely many terms. If the
zeros are periodic modulo `L` past an index `B` (`ZerosPeriodicFrom`), the terms up to `B + L` give
the zero set. For signs, let every *class* `m ↦ u (L m + r)`, `r < L`, satisfy the *dichotomy*
`SignDichotomy` with bounds `M`, `M'`: it is non-negative for all `m ≥ M`, or else negative both for
some `m` between `M` and `M'` and for infinitely many `m`. Then a negative term at or beyond `L M`
forces one at a bounded index, and infinitely many (`frequently_neg_of_neg`). So the terms below
`L (M + M' + 1)` decide positivity (all terms are non-negative) and ultimate positivity (all but
finitely many are). The hypotheses are proved for recurrence sequences in the files `Zeros` and
`Dichotomy` of `New.Corollaries.PowerSum.Recurrence`.
-/

open Filter

namespace Recurrence

variable {u : ℕ → ℤ} {L B M M' : ℕ}

/-! ### Zeros -/

/-- The zeros of `u` past `B` are periodic modulo `L`: of two congruent indices, both or neither are
zeros. -/
def ZerosPeriodicFrom (u : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ n n', B < n → B < n' → n ≡ n' [MOD L] → (u n = 0 ↔ u n' = 0)

/-- Let the zeros of `u` be periodic modulo `L` past `B`. Then `n` is a zero if and only if it is a
zero up to `B + L`, or is congruent modulo `L` to a zero `j ≤ n` in `(B, B + L]`. -/
theorem ZerosPeriodicFrom.eq_zero_iff (h : ZerosPeriodicFrom u L B) (hL : 0 < L) (n : ℕ) :
    u n = 0 ↔ (n ≤ B + L ∧ u n = 0) ∨ ∃ j ≤ B + L, B < j ∧ u j = 0 ∧ j ≤ n ∧ n ≡ j [MOD L] := by
  refine ⟨fun zero => (le_or_gt n (B + L)).imp (⟨·, zero⟩) fun lt_n => ?_, ?_⟩
  · -- The window `(B, B + L]` meets each class modulo `L`, and it lies below `n`.
    obtain ⟨j, ⟨lt_j, j_lt⟩, congruent⟩ : ∃ j, (B < j ∧ j < B + 1 + L) ∧ j % L = n % L := by
      simpa only [Finset.mem_image, Finset.mem_Ico] using!
        (Nat.image_Ico_mod (B + 1) L).superset (Finset.mem_range.2 (n.mod_lt hL))
    exact ⟨j, by omega, lt_j, (h j n lt_j (by omega) congruent).2 zero, by omega, congruent.symm⟩
  · rintro (⟨-, zero⟩ | ⟨j, -, lt_j, zero, j_le, congruent⟩)
    · exact zero
    · exact (h n j (lt_j.trans_le j_le) lt_j congruent).2 zero

/-! ### Signs -/

/-- The sequence `v` is non-negative from `M` on, or else it is negative at some index between `M`
and `M'` and at infinitely many indices. -/
def SignDichotomy (v : ℕ → ℤ) (M M' : ℕ) : Prop :=
  (∀ m, M ≤ m → 0 ≤ v m) ∨ (∃ m, M ≤ m ∧ m ≤ M' ∧ v m < 0) ∧ ∃ᶠ m in atTop, v m < 0

section Dichotomy

variable (pos : 0 < L) (dichotomy : ∀ r < L, SignDichotomy (fun m => u (L * m + r)) M M')
include pos dichotomy

/-- **A late negative term forces many.** Let every class `m ↦ u (L m + r)` satisfy the dichotomy
with bounds `M`, `M'`. If `u n < 0` for some `n ≥ L M`, then `u j < 0` for some `j` with
`L M ≤ j < L (M + M' + 1)`, and for infinitely many `j`. -/
theorem frequently_neg_of_neg {n : ℕ} (hn : L * M ≤ n) (neg : u n < 0) :
    (∃ j < L * (M + M' + 1), L * M ≤ j ∧ u j < 0) ∧ ∃ᶠ j in atTop, u j < 0 := by
  -- Write `n = L m + r`. The second case of the dichotomy holds for the class of `r`.
  obtain ⟨m, r, hr, le_m, rfl⟩ : ∃ m r, r < L ∧ M ≤ m ∧ L * m + r = n :=
    ⟨n / L, n % L, Nat.mod_lt n pos, (Nat.le_div_iff_mul_le pos).mpr (by linarith),
      Nat.div_add_mod n L⟩
  obtain nonneg | ⟨⟨m', le_m', m'_le, neg'⟩, often⟩ := dichotomy r hr
  · exact absurd (nonneg m le_m) neg.not_ge
  refine ⟨⟨L * m' + r, by nlinarith, by nlinarith, neg'⟩, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨j, le_j, neg_j⟩ := frequently_atTop.mp often N
  exact ⟨L * j + r, by nlinarith, neg_j⟩

/-- Under the dichotomy for all classes, `u` is ultimately non-negative if and only if it is
non-negative from `L M` on. -/
theorem eventually_nonneg_iff : (∀ᶠ n in atTop, 0 ≤ u n) ↔ ∀ n, L * M ≤ n → 0 ≤ u n :=
  ⟨fun eventually _ hn => not_lt.1 fun neg =>
      (frequently_neg_of_neg pos dichotomy hn neg).2 (eventually.mono fun _ => not_lt.2),
    fun nonneg => eventually_atTop.2 ⟨_, nonneg⟩⟩

/-- Under the dichotomy for all classes, and for `A ≤ L M`, the sequence `u` is non-negative from
`A` on if and only if this holds for the indices below `L (M + M' + 1)`. -/
theorem forall_nonneg_iff {A : ℕ} (le : A ≤ L * M) :
    (∀ n, A ≤ n → 0 ≤ u n) ↔ ∀ n < L * (M + M' + 1), A ≤ n → 0 ≤ u n := by
  refine ⟨fun nonneg n _ => nonneg n, fun initial n le_n => ?_⟩
  obtain early | late := lt_or_ge n (L * M)
  · exact initial n (early.trans_le (by gcongr; omega)) le_n
  by_contra! neg
  obtain ⟨⟨j, j_lt, le_j, neg_j⟩, -⟩ := frequently_neg_of_neg pos dichotomy late neg
  exact neg_j.not_ge (initial j j_lt (le.trans le_j))

end Dichotomy

/-- An algorithm decides whether the terms of a recurrence sequence with an index `A ≤ n < B` are
non-negative, if the recurrence, `A` and `B` are computable from the input. -/
theorem computable_forall_lt_nonneg {α : Type*} [Primcodable α] {p : α → List ℤ × List ℤ}
    {A B : α → ℕ} (hp : Computable p) (hA : Computable A) (hB : Computable B) :
    Computable fun x => decide (∀ n < B x, A x ≤ n → 0 ≤ listRecurrence (p x) n) := by
  -- Testing the indices in a list `l`, except those below a bound, is primitive recursive.
  have test : PrimrecRel fun (l : List ℕ) (q : (List ℤ × List ℤ) × ℕ) =>
      ∀ n ∈ l, n < q.2 ∨ 0 ≤ listRecurrence q.1 n :=
    .forall_mem_list ((Primrec.nat_lt.comp (by fun_prop) (by fun_prop)).or
      (Primrec.int_nonneg.comp (by fun_prop)))
  -- Apply this to the list of indices below `B x` and the bound `A x`.
  have below : Computable fun x =>
      decide (∀ n ∈ List.range (B x), n < A x ∨ 0 ≤ listRecurrence (p x) n) :=
    test.decide.to_comp.comp (Primrec.list_range.to_comp.comp hB) (.pair hp hA)
  simpa [or_iff_not_imp_left] using below

end Recurrence

import Definitions.Recurrence
import Lib.Computability.Arithmetic

/-!
# Computing the terms of a recurrence sequence

An integer recurrence sequence is given to an algorithm by the lists of its coefficients and of its
first terms (`LinearRecurrence.toLists`). The algorithm `listRecurrence` stores the last terms, and
at every step drops the oldest and appends the next. It computes the sequence
(`listRecurrence_toLists`), and it is primitive recursive in the lists and the index
(`primrec_listRecurrence`). The decision procedures for zeros and signs of recurrence sequences use
this.
-/

namespace Recurrence

variable {E : LinearRecurrence ℤ} {u : ℕ → ℤ}

/-- One step of the recurrence with coefficients `a` on the list `w` of the last terms: drop the
oldest term and append the next one. -/
def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

/-- The `m`-th term of the recurrence sequence with coefficients `p.1` and first terms `p.2`. -/
def listRecurrence (p : List ℤ × List ℤ) (m : ℕ) : ℤ := ((recurrenceStep p.1)^[m] p.2).headD 0

/-- The size of a recurrence given by its coefficients and first terms: the sum of the absolute
values of all entries. It is a computable bound for each of them. -/
def listSize (p : List ℤ × List ℤ) : ℕ := ((p.1 ++ p.2).map Int.natAbs).sum

theorem abs_le_listSize {p : List ℤ × List ℤ} {x : ℤ} (hx : x ∈ p.1 ++ p.2) :
    |x| ≤ listSize p := by
  rw [Int.abs_eq_natAbs, Nat.cast_le]
  exact List.le_sum_of_mem (List.mem_map_of_mem hx)

theorem abs_coeffs_le_listSize (i : Fin E.order) : |E.coeffs i| ≤ listSize (E.toLists u) :=
  abs_le_listSize (by simp [LinearRecurrence.toLists])

theorem abs_initial_le_listSize {i : ℕ} (hi : i < E.order) : |u i| ≤ listSize (E.toLists u) :=
  abs_le_listSize (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi)))

theorem length_toLists : (E.toLists u).1.length = E.order := List.length_ofFn

/-- The solution read from two lists has these lists, the second cut or padded with zeros. -/
theorem toLists_mkSol (a init : List ℤ) :
    (LinearRecurrence.mk a.length a.get).toLists
        ((LinearRecurrence.mk a.length a.get).mkSol fun i => init.getD i 0) =
      (a, (List.range a.length).map (init.getD · 0)) :=
  Prod.ext (List.ofFn_get a) <| List.map_congr_left fun i hi =>
    (LinearRecurrence.mk a.length a.get).mkSol_eq_init _ ⟨i, List.mem_range.1 hi⟩

@[fun_prop] theorem primrec_listSize : Primrec listSize := by
  unfold listSize
  fun_prop

/-- The scalar product of two lists is a sum over the positions of the first, where missing entries
of the second count as zero. -/
theorem sum_zipWith_mul_eq_sum_range (a w : List ℤ) : (List.zipWith (· * ·) a w).sum =
    ((List.range a.length).map fun i => a.getD i 0 * w.getD i 0).sum := by
  induction a generalizing w with
  | nil => simp
  | cons x a ih => cases w <;> simp [List.sum_range_succ', ih]

/-- The `m`-th term of a recurrence is primitive recursive in the lists of coefficients and first
terms and in `m`. -/
@[fun_prop] theorem primrec_listRecurrence {α : Type*} [Primcodable α] {p : α → List ℤ × List ℤ}
    {m : α → ℕ} (hp : Primrec p) (hm : Primrec m) :
    Primrec fun x => listRecurrence (p x) (m x) := by
  have step : Primrec fun (q : α × List ℤ) => recurrenceStep (p q.1).1 q.2 := by
    simp only [recurrenceStep, sum_zipWith_mul_eq_sum_range]
    fun_prop
  simp only [listRecurrence, List.headD_eq_getD]
  exact (Primrec.list_getD 0).comp (hm.nat_iterate (by fun_prop) step) (.const 0)

/-- The algorithm computes a solution of a recurrence from the coefficients and the first terms. -/
theorem listRecurrence_toLists (hu : E.IsSolution u) : listRecurrence (E.toLists u) = u := by
  obtain ⟨k, a⟩ := E
  have recurrence (n : ℕ) : u (n + k) = ∑ i : Fin k, a i * u (n + i) := hu n
  ext n
  obtain rfl | pos := k.eq_zero_or_pos
  · -- In order zero the list is `[]`, and `[0]` after the first step.
    have fixed (n : ℕ) : (recurrenceStep [])^[n] [0] = [0] := Function.iterate_fixed rfl n
    have vanishes : u n = 0 := by simpa using recurrence n
    cases n <;> simp [listRecurrence, LinearRecurrence.toLists, recurrenceStep, fixed, vanishes]
  -- After `n` steps the list holds `u n, …, u (n + k - 1)`.
  have window (n : ℕ) : (recurrenceStep (.ofFn a))^[n] ((List.range k).map u) =
      List.ofFn fun i : Fin k ↦ u (n + i) := by
    induction n with
    | zero => exact List.ext_getElem (by simp) (by simp)
    | succ n ih =>
      have products : List.zipWith (· * ·) (.ofFn a) (List.ofFn fun i : Fin k ↦ u (n + i)) =
          List.ofFn fun i ↦ a i * u (n + i) := List.ext_getElem (by simp) (by simp)
      rw [Function.iterate_succ_apply', ih, recurrenceStep, products, List.sum_ofFn, ← recurrence]
      exact List.ext_getElem (by grind) (by grind)
  simp [listRecurrence, LinearRecurrence.toLists, window, List.head?_eq_getElem?, pos]

end Recurrence

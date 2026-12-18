import Mathlib

/-!
# Computability of explicit formulas

This file lets the tactic `fun_prop` prove that an explicit formula defines a primitive recursive
or a computable function.

It registers Mathlib's predicates `Primrec` and `Computable` with the tactic. The arithmetic of
natural numbers and the usual operations on lists are primitive recursive, and the tactic concludes
by itself that they are computable. The Ackermann function is not primitive recursive, but it is
computable.

The lemmas are used to show that the constants of effective theorems are computable, and to compute
recurrence sequences in `Lib.Recurrence.Computable`.
-/

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

namespace Primrec

attribute [fun_prop] Primrec const comp pair fst snd list_length list_range list_tail list_reverse
  list_sum

@[fun_prop] theorem fun_id : Primrec fun a : α ↦ a := .id

@[fun_prop] theorem fun_add : Primrec fun p : ℕ × ℕ ↦ p.1 + p.2 := nat_add

@[fun_prop] theorem fun_mul : Primrec fun p : ℕ × ℕ ↦ p.1 * p.2 := nat_mul

@[fun_prop] theorem fun_pow : Primrec fun p : ℕ × ℕ ↦ p.1 ^ p.2 :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

@[fun_prop] theorem nat_factorial : Primrec Nat.factorial := by
  have step : Primrec₂ fun n p : ℕ ↦ (n + 1) * p := .mk (by fun_prop)
  exact (nat_rec₁ 1 step).of_eq fun n ↦ by induction n <;> simp [*, Nat.factorial]

@[fun_prop] theorem fun_cons : Primrec fun p : α × List α ↦ p.1 :: p.2 := list_cons

@[fun_prop] theorem fun_append : Primrec fun p : List α × List α ↦ p.1 ++ p.2 := list_append

@[fun_prop] theorem fun_getD (d : α) : Primrec fun p : List α × ℕ ↦ p.1.getD p.2 d := list_getD d

@[fun_prop] theorem fun_map {f : α → β → γ} {l : α → List β} (hf : Primrec f.uncurry)
    (hl : Primrec l) : Primrec fun a ↦ (l a).map (f a) :=
  list_map hl hf

end Primrec

namespace Computable

attribute [fun_prop] Computable const comp pair fst snd Primrec.to_comp

@[fun_prop] theorem fun_id : Computable fun a : α ↦ a := Computable.id

@[fun_prop] theorem nat_ack : Computable fun p : ℕ × ℕ ↦ ack p.1 p.2 := computable₂_ack

end Computable

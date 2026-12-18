import Lib.Computability.FunProp

/-!
# Primitive recursive arithmetic of integers

This file shows that the usual operations on integers are primitive recursive, in the sense of
Mathlib's `Primrec`, and registers them with the tactic `fun_prop`.

It treats the absolute value, sums, products and the sign test (`Primrec.int_natAbs`,
`Primrec.int_add`, `Primrec.int_mul`, `Primrec.int_nonneg`). An integer is handled through its
positive and negative parts, which are natural numbers (`Primrec.of_eq_sub`).

The results are used to compute with integer recurrence sequences (`Lib.Recurrence.Computable`).
-/

namespace Primrec

variable {α : Type*} [Primcodable α]

/-- A function `f` on the integers is primitive recursive if `n ↦ f n` and `n ↦ f (-(n + 1))` are
primitive recursive on the natural numbers. -/
theorem of_natCast_of_negSucc {f : ℤ → α}
    (nonneg : Primrec fun n : ℕ => f n) (neg : Primrec fun n => f (Int.negSucc n)) : Primrec f := by
  -- An integer has the same code as its image in `ℕ ⊕ ℕ`. Distinguish the two summands.
  have split : Primrec Equiv.intEquivNatSumNat :=
    encode_iff.1 (Primrec.encode.of_eq fun a => by cases a <;> rfl)
  have by_summand := sumCasesOn split (nonneg.comp snd).to₂ (neg.comp snd).to₂
  exact by_summand.of_eq fun a => by cases a <;> rfl

@[fun_prop] theorem int_toNat : Primrec Int.toNat := of_natCast_of_negSucc .id (const 0)

@[fun_prop] theorem int_natAbs : Primrec Int.natAbs := of_natCast_of_negSucc .id succ

/-- An integer function is primitive recursive if it is the difference of two primitive recursive
functions `p` and `n` with natural values. -/
theorem of_eq_sub {f : α → ℤ} (p n : α → ℕ) (eq : ∀ a, f a = p a - n a)
    (hp : Primrec p := by fun_prop) (hn : Primrec n := by fun_prop) : Primrec f := by
  -- The code of the difference is `2 (p - n)` if `n ≤ p`, and `2 (n - (p + 1)) + 1` otherwise.
  have by_order : Primrec fun a =>
      if n a ≤ p a then ((p a - n a : ℕ) : ℤ) else .negSucc (n a - (p a + 1)) :=
    ite (nat_le.comp hn hp) (encode_iff.mp (nat_double.comp (nat_sub.comp hp hn)))
      (encode_iff.mp (nat_double_succ.comp (nat_sub.comp hn (succ.comp hp))))
  exact by_order.of_eq fun a => by grind

@[fun_prop] theorem int_neg : Primrec fun a : ℤ => -a :=
  of_eq_sub Int.natAbs (2 * ·.toNat) (by omega)

/-- Addition of integers is primitive recursive: in terms of positive and negative parts,
`a + b = (a⁺ + b⁺) - (a⁻ + b⁻)`. -/
@[fun_prop] theorem int_add : Primrec fun p : ℤ × ℤ => p.1 + p.2 :=
  of_eq_sub (fun (a, b) => a.toNat + b.toNat) (fun (a, b) => (-a).toNat + (-b).toNat) (by grind)

/-- Multiplication of integers is primitive recursive: in terms of positive and negative parts,
`a b = (a⁺ b⁺ + a⁻ b⁻) - (a⁺ b⁻ + a⁻ b⁺)`. -/
@[fun_prop] theorem int_mul : Primrec fun p : ℤ × ℤ => p.1 * p.2 := by
  refine of_eq_sub (fun (a, b) => a.toNat * b.toNat + (-a).toNat * (-b).toNat)
    (fun (a, b) => a.toNat * (-b).toNat + (-a).toNat * b.toNat) fun (a, b) => ?_
  conv_lhs => rw [← a.toNat_sub_toNat_neg, ← b.toNat_sub_toNat_neg]
  push_cast
  ring

@[fun_prop] theorem int_list_sum : Primrec (List.sum : List ℤ → ℤ) :=
  list_foldr .id (const 0) (int_add.comp snd).to₂

/-- The condition `0 ≤ a` on an integer is primitive recursive. -/
theorem int_nonneg : PrimrecPred fun a : ℤ => 0 ≤ a :=
  (Primrec.eq.comp (int_toNat.comp int_neg) (const 0)).of_eq (by simp)

end Primrec

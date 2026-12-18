import Mathlib

/-!
# The attribute of the tactic `corresponds`

This file registers the attribute that labels the rules of the tactic `corresponds` of
`Lib.Definable.Correspond.Basic`. Given two families of numbers that satisfy the same integer
polynomial equations of bounded size, that tactic proves by recursion on an expression that its
values in the two families are the same fraction (`SameFraction`), or by recursion on a formula that
it holds in one family if and only if it holds in the other (`Agree`). The attribute has a file of
its own because an attribute cannot be used in the file that registers it.
-/

/-- A rule that derives a correspondence or an agreement from those of the parts. -/
register_label_attr corresponds

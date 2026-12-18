import Mathlib

/-!
# Roots of a product of linear factors

This file finds the set of roots of a polynomial from its factorisation. Let `E / F` be an extension
of fields and `p` a polynomial over `F`. If `p` is, over `E`, the product of finitely many factors
`X - aᵢ`, then its roots in `E` are exactly the `aᵢ` (`Polynomial.rootSet_eq_range_of_map_eq_prod`),
because a product in a field vanishes if and only if one of its factors does.

This is used in `New.Curves.SharpMordell.Pair.Disc` for the height of the differences of the roots
of a polynomial, and in `New.Curves.SharpMordell.MilnorWood.AlgebraicTower` for the splitting field
of a polynomial whose roots are meromorphic functions.
-/

open Polynomial

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

/-- If a polynomial `p` over `F` is the product of the linear factors `X - a i` over `E`, its roots
in `E` are the `a i`. -/
theorem Polynomial.rootSet_eq_range_of_map_eq_prod [Fintype ι] {p : F[X]} {a : ι → E}
    (factors : p.map (algebraMap F E) = ∏ i, (X - C (a i))) : p.rootSet E = .range a := by
  ext
  simp [mem_rootSet', ← eval_map_algebraMap, factors, eval_prod, Finset.prod_eq_zero_iff,
    sub_eq_zero, X_ne_C, eq_comm (a := a _)]

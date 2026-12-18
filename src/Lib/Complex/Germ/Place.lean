import Lib.Complex.Germ.Basic
import Lib.Curve.Differential.Expansion
import Lib.Valuation.Place.Chevalley

/-!
# The order of vanishing of a meromorphic germ

This file makes the order of vanishing at `0` into a place over `ℂ`, that is, a normalised discrete
valuation trivial on `ℂ`, of the field `meromorphicGerms` of germs at `0` of meromorphic functions
of one variable `s`. The valuation `place` is written multiplicatively: a germ of order `n` has the
value `exp (-n)`.

The valuation ring `holomorphic` consists of the germs without pole. The place gives the valuation
of an arc (`Lib.BDivisor.Arc`).
-/

open LaurentSeries WithZero

noncomputable section

namespace meromorphicGerms

variable {φ : meromorphicGerms}

/-- The order of vanishing at `0` as a place over `ℂ`: a germ of order `n` has the value
`exp (-n)`. -/
def place : Curve.Place ℂ meromorphicGerms :=
  (Curve.Place.exists_isExpansionAlong_of_startsWith (t := param) (j := meromorphicGerms.val)
    (startsWith_single 1 1)).choose

/-- The order of a germ at `place` is the order of its Laurent series. -/
theorem isExpansionAlong_val : place.IsExpansionAlong param meromorphicGerms.val :=
  Exists.choose_spec (p := (Curve.Place.IsExpansionAlong · param meromorphicGerms.val)) _

@[simp] theorem ord_param : place.ord param = 1 := isExpansionAlong_val.ord_eq

@[simp] theorem place_param : place.1 param = exp (-1) :=
  place.valuation_eq_exp_neg_one_of_ord_eq_one ord_param

/-- The valuation ring of holomorphic germs. -/
abbrev holomorphic : ValuationSubring meromorphicGerms := place.ring

/-- A germ is holomorphic if and only if its series has no negative powers. -/
theorem mem_holomorphic_iff : φ ∈ holomorphic ↔ 0 ≤ φ.val.orderTop :=
  isExpansionAlong_val.valuation_le_exp_iff_le_orderTop

end meromorphicGerms

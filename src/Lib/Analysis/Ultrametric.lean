import Mathlib

/-!
# Ultrametric inequalities

This file states the everyday consequences of the ultrametric inequality `‖x + y‖ ≤ max ‖x‖ ‖y‖` in
a seminormed group. A common bound for `‖x‖` and `‖y‖`, strict or not, is also a bound for `‖x + y‖`
and `‖x - y‖`. If `‖x - y‖ < ‖y‖`, then `x` and `y` have the same norm
(`IsUltrametricDist.norm_eq_of_norm_sub_lt`). A product of two ultrametric spaces is ultrametric.
These facts are used for congruences in ultrametric fields (`Lib.Padic.TwoAdicCongruence`) and for
Berkovich spaces (`Lib.Berkovich.Basic`).
-/

namespace IsUltrametricDist

variable {E : Type*} [SeminormedAddGroup E] [IsUltrametricDist E] {x y : E} {e : ℝ}

theorem norm_add_le_of_both_le (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x + y‖ ≤ e :=
  (norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_of_both_le (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x - y‖ ≤ e :=
  sub_eq_add_neg x y ▸ norm_add_le_of_both_le hx (by simpa)

theorem norm_add_lt_of_both_lt (hx : ‖x‖ < e) (hy : ‖y‖ < e) : ‖x + y‖ < e :=
  (norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem norm_sub_lt_of_both_lt (hx : ‖x‖ < e) (hy : ‖y‖ < e) : ‖x - y‖ < e :=
  sub_eq_add_neg x y ▸ norm_add_lt_of_both_lt hx (by simpa)

/-- An element at distance less than `‖y‖` from `y` has the same norm as `y`. -/
theorem norm_eq_of_norm_sub_lt (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

end IsUltrametricDist

instance {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [IsUltrametricDist X]
    [IsUltrametricDist Y] : IsUltrametricDist (X × Y) where
  dist_triangle_max x y z := by
    grw [Prod.dist_eq, dist_triangle_max x.1 y.1, dist_triangle_max x.2 y.2, max_max_max_comm]
    rfl

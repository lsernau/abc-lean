import Lib.Height.House
import Lib.NumberField.Approximation.Strong

/-!
# The order of a number at the nearer of `0` and `1`

This file treats the local term of Mason's argument for the abc inequality
and has the glossary of the folder; `SlopeOne` has the main theorem and the reading order. Let
`x ≠ 0, 1` lie in a number field `F`, and let `c` be the nearer of `0` and `1` to `x` at the place
`v`. The order `-log |x - c|_v` has the mean `h(1 - 1 / x) ≥ h(x) - 1`
(`placeAverage_orderAtCentre`). At a prime it is positive where `x` reduces to `0` or `1`, negative
where it reduces to `∞`, and zero elsewhere. In the first two cases `dx` would have this order less
that of a uniformiser. Main result: the mean order of `dx` is at least `h(x) - rad(x) - 1`
(`le_placeAverage_differentialOrder`). Absolute values extend those of `ℚ` (`Place.abs`), and means
have the weights `[F_v : ℚ_v] / [F : ℚ]` (`placeAverage`). `Chart` and `RelativeAbc` read the
file.

## Glossary

* order of `a ≠ 0` at `v`: the real number `-log |a|_v`. For a uniformiser it is `log p` over the
  ramification index (`Place.valueGroupStep`, `0` at infinity). A denominator of negative mean
  order is large on average. An order in the sense of a subring of `𝓞 F` (`OrderWithModulus`) is
  called a subring here.
* centre, order at the centre (`orderAtCentre`): `c` and `-log |x - c|_v` above.
* `rad(x)` (`logRadical` in `Lib.NumberField.Order`): `∑ log N𝔭 / [F : ℚ]` over the primes where `x`
  reduces to `0`, `1` or `∞`, that is, where the order at the centre is not zero.
* slope: the coefficient of `rad(x)`. Slope one has `1 + ε`, with a large coefficient of the
  logarithmic root discriminant `log |D_F| / [F : ℚ]`; slope two has `2 + ε` on both.

The rest is for the later files.

* the form `dx ^ D x ^ j`, read `(dx ^ D) (x ^ j)`: short for `f(x) (dx) ^ D` with a general
  polynomial `f` of degree `j`, so the second factor counts only for its pole at `∞`.
* the subring `R ⊆ 𝓞 F` and its modulus `I` (`OrderWithModulus`):
  numbers congruent to elements of `R` modulo `I` count as integral. For `ℚ`, `R = ℤ` and `I = 1`.
* chart (`Chart`): a change of coordinate `x = c + U ^ k w`. The scale `U` (`Chart.scale`) is `1` or
  a number `u` that serves all places. Example: `9 / 8 = 0 + 3 ^ 2 (1 / 8)` at the prime `3`.
* local integers (`Chart.localInteger`): the numbers that must be integral where the chart is used
  (`Chart.IsValidAt`); for `ℚ` they are `U`, `w` and `0`.
* pole order (`Chart.poleExponent`, for `ℚ`): the exponent of `U` that makes the form integral in
  the chart, `D (1 - k) + j k⁻` for `k ≠ 0` and `0` for `k = 0`.
* multiplier: a power of `U` that is a common denominator in a chart.
* auxiliary polynomial (`FormBounds.ImitatesDifferential`): a nonzero polynomial of degree at most
  `D + j` in the Witt coordinates of `x` whose poles along all charts are at most those of the form.
-/

open Function Real NumberField IsDedekindDomain

noncomputable section

namespace Abc

variable {F : Type*} [Field F] [NumberField F] (x : F)

/-- The order `-log |x - c|_v` of `x` at its centre `c`, the nearer of `0` and `1`: the larger of
the orders of `x` and `x - 1`. At a prime it is negative at a pole of `x`. For `x = 9 / 8` in `ℚ` it
is `2 log 3` at `3`, `-3 log 2` at `2` and `3 log 2` at `∞`; the sum is `log 9`. -/
def orderAtCentre (v : Place F) : ℝ := max (-log (v.abs x)) (-log (v.abs (x - 1)))

/-- The order is attained at one of the two centres. Charts at `v` expand `x` about this point. -/
theorem exists_orderAtCentre_eq (v : Place F) :
    ∃ c : Fin 2, orderAtCentre x v = -log (v.abs (x - (c : ℕ))) := by
  simpa [Fin.exists_fin_two, orderAtCentre] using le_total _ _

@[simp]
theorem orderAtCentre_mem_valueGroup (v : Place F) : orderAtCentre x v ∈ v.valueGroup :=
  max_rec' (· ∈ v.valueGroup) (by simp) (by simp)

@[fun_prop]
theorem hasFiniteSupport_orderAtCentre : HasFiniteSupport (orderAtCentre x) := by
  unfold orderAtCentre
  fun_prop

/-- Minus the order is at most the local height `log⁺ |x|_v`. -/
theorem neg_orderAtCentre_le (v : Place F) : -orderAtCentre x v ≤ log⁺ (v.abs x) := by
  grw [orderAtCentre, ← le_max_left, neg_neg]
  exact le_max_right ..

/-- The order that `dz` would have at `v` if `z` has the order `f v`: less by that of a uniformiser,
as in `d(π ^ k) = k π ^ (k - 1) dπ`, and `0` for a unit; for a divisor `D` this is `D - D_red`. For
the order of `x = 9 / 8` in `ℚ` at its centre it is `log 3` at `3`, `-4 log 2` at `2` and `3 log 2`
at `∞`. -/
def differentialOrder (f : Place F → ℝ) (v : Place F) : ℝ := f v - min |f v| v.valueGroupStep

theorem differentialOrder_le (f : Place F → ℝ) (v : Place F) : differentialOrder f v ≤ f v :=
  sub_le_self _ (le_min (abs_nonneg _) v.valueGroupStep_nonneg)

theorem differentialOrder_nonneg {f : Place F → ℝ} {v : Place F} (nonneg : 0 ≤ f v) :
    0 ≤ differentialOrder f v :=
  sub_nonneg.2 ((min_le_left ..).trans_eq (abs_of_nonneg nonneg))

@[fun_prop]
theorem hasFiniteSupport_differentialOrder {f : Place F → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (differentialOrder f) :=
  hf.subset fun v ↦ mt (by simp +contextual [differentialOrder, v.valueGroupStep_nonneg])

variable {x} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
include hx₀ hx₁

/-- **The average order** over the places is the height of `1 - 1 / x`, by the product formula. -/
theorem placeAverage_orderAtCentre : placeAverage (orderAtCentre x) = absLogHeight₁ (1 - x⁻¹) := by
  -- Subtracting the order of `x - 1` from both orders leaves the local height of `(x - 1) / x`.
  have local_eq (v : Place F) :
      orderAtCentre x v = log⁺ (v.abs ((x - 1) / x)) - log (v.abs (x - 1)) := by
    rw [map_div₀, posLog_apply, log_div (by simpa [sub_eq_zero]) (by simpa), ← max_sub_sub_right]
    simp [orderAtCentre, max_comm]
  rw [funext local_eq, placeAverage_sub, placeAverage_log_abs, sub_zero,
    ← absLogHeight₁_eq_placeAverage, inv_eq_one_div, one_sub_div hx₀]

/-- The average over the places of the absolute value of the order is at most `3 h(x) + 1`. -/
theorem placeAverage_abs_orderAtCentre_le :
    placeAverage (|orderAtCentre x ·|) ≤ 3 * absLogHeight₁ x + 1 := by
  have le (v : Place F) : |orderAtCentre x v| ≤ orderAtCentre x v + 2 * log⁺ (v.abs x) :=
    abs_le.2 ⟨by linarith [neg_orderAtCentre_le x v], by linarith [@posLog_nonneg (v.abs x)]⟩
  grw [placeAverage_mono le, placeAverage_add, placeAverage_const_mul,
    placeAverage_orderAtCentre hx₀ hx₁, ← absLogHeight₁_eq_placeAverage, absLogHeight₁_sub_le,
    absLogHeight₁_one, absLogHeight₁_inv]
  linarith [log_two_lt_d9]

/-- **The average order of `dx`** over the places of `F` is at least `h(x) - rad(x) - 1`. Here the
order of `dx` at `v` is that of `x` at its centre, less that of a uniformiser unless it is zero. -/
theorem le_placeAverage_differentialOrder :
    absLogHeight₁ x - logRadical x - 1 ≤ placeAverage (differentialOrder (orderAtCentre x)) := by
  -- Let `step` be the order of a uniformiser (`0` at infinity) at the finitely many places where
  -- `x` or `x - 1` is no unit, and `0` elsewhere. Its mean is the radical.
  let S := {v : Place F | v.abs x ≠ 1 ∨ v.abs (x - 1) ≠ 1}
  let step := S.indicator Place.valueGroupStep
  have few {y : F} (hy : y ≠ 0) : {v : Place F | v.abs y ≠ 1}.Finite :=
    (Place.hasFiniteSupport_log_abs y).subset fun v ↦ log_ne_zero_of_pos_of_ne_one (v.abs.pos hy)
  have finite : HasFiniteSupport step :=
    ((few hx₀).union (few (sub_ne_zero.2 hx₁))).subset Set.support_indicator_subset
  have mean_eq : placeAverage step = logRadical x := by
    simp [step, S, placeAverage_indicator_valueGroupStep, logRadical, Place.abs_finite_eq_one_iff]
  -- The order drops by at most a step, and not at all where `x` and `x - 1` are units.
  have drop_le (v) : min |orderAtCentre x v| v.valueGroupStep ≤ step v :=
    Set.le_indicator_apply (fun _ ↦ min_le_right ..) (by simp +contextual [S, orderAtCentre])
  have le_order (v) : orderAtCentre x v - step v ≤ differentialOrder (orderAtCentre x) v :=
    sub_le_sub_left (drop_le v) _
  -- The average order of `x` at its centre is the height of `1 - 1 / x`.
  have height_le : absLogHeight₁ x ≤ absLogHeight₁ (1 - x⁻¹) + log 2 := by
    simpa using absLogHeight₁_sub_le 1 (1 - x⁻¹)
  grw [← placeAverage_mono le_order, placeAverage_sub, placeAverage_orderAtCentre hx₀ hx₁, mean_eq]
  linarith [log_two_lt_d9]

omit hx₀ hx₁ in
/-- **The last step for slopes one and two.** To prove `h ≤ (s + 1 / (t + 1)) R + E` for `s > 0` and
`R, E ≥ 0`, one may assume that `h` is at least `E` and `s R`, and has to show that it exceeds `s R`
by at most the share `C / r` of itself, for some `C > 0` and `r ≥ C (s (t + 1) + 1)`. -/
theorem le_of_mul_sub_le (t : ℕ) {s h R E r C : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hC : 0 < C) (le_r : C * (s * (t + 1) + 1) ≤ r)
    (excess_le : E ≤ h → s * R ≤ h → r * (h - s * R) ≤ C * h) :
    h ≤ (s + 1 / (t + 1)) * R + E := by
  have nonneg : 0 ≤ R / (t + 1) := by positivity
  rw [add_mul, one_div_mul_eq_div]
  by_contra! lt
  have le : s * R ≤ h := by linarith
  -- For `A = h - s R` we have `C (s (t + 1) + 1) A ≤ r A ≤ C h = C A + C s R`.
  have sub_le : h - s * R ≤ R / (t + 1) := by
    rw [le_div_iff₀' (by positivity)]
    refine le_of_mul_le_mul_left (a := C * s) ?_ (by positivity)
    linear_combination mul_le_mul_of_nonneg_right le_r (sub_nonneg.2 le) +
      excess_le (by linarith [mul_nonneg hs.le hR]) le
  linarith

end Abc

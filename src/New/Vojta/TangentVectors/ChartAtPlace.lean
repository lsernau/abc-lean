import New.Vojta.TangentVectors.Box

/-!
# A monomial chart at each place

This file chooses, for the short tangent theorem, the chart of the tangent atlas (`Atlas`) that each
place uses, and bounds its multiplier from below. The Witt vanishing theorem allows finitely many
charts, given by polynomials. So one global number `u` must serve as local parameter at all places,
with bounded exponents: divide each `log |z l|` with remainder by `log |u|`. Let `z` be a point over
a number field `F` (later `z = (0, x)`), `r > 0`, and `q = b ^ r` a large integer above which each
`z l` is a unit or zero. At a place, the *order* of `a` is `-log |a|`, its *valuation* the integer
`ord a`. A coordinate `z l = 0` gets the order `|log |q||` (`coordinateOrder`). Put
`σ = |log |q|| + ∑ |log |z l||` (`localSize`). In Lean `w` is the place, so we write a chart
(`MonomialChart`) as `X = c + U ^ e X'`, with scale `U = u` or `1`.

Main results. `exists_forall_isChartAt`: there is a `u ∈ Fˣ` of controlled height such that at every
place the order of `z l` is `e l` times that of `U` plus a remainder between `0` and `2 σ / r`, with
integers `|e l| ≤ r`. Either the order of `U` is at most `2 σ / r` too, or the place is a prime with
`0 < ∑ |ord (z l)| < r` (*polar*), where `e = ord z` and the order of `U` exceeds that of a
uniformiser by at most `2 σ / r`. `IsChartAt.mul_localLogCovolume_le`: the multiplier
`λ`, the power of `U` that clears the poles of the auxiliary polynomial of degree `M`, has
`log |λ| ≥ M (∑ orders - order of U if polar) - error`, as for `(∏ dX l) ^ M`. `Minima` uses both.
-/

open MvPolynomial NumberField Real Fintype Function

noncomputable section

namespace LogTangent

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {r : ℕ} {q : ℕ+} {z : κ → F}
  {w : Place F} {u : Fˣ} {χ : MonomialChart κ r}

variable (q z w u χ) in
/-- The chart `X = c + U ^ e X'` suits the point `z` at the place `w`: the exponents `e l` are the
quotients of the orders of the coordinates by the order `-log |U|_w`, with remainders at most
`2 σ / r`, `σ = localSize`. So `U ^ (-e l) z l` has absolute value at most `1`, and at least
`exp (-2 σ / r)` if `z l ≠ 0`. Example: let `z = (π ^ k)`, `π` a uniformiser at a prime not dividing
`q`. For `0 < k < r` the prime is polar; take `U = π` and `e = k`, and let `U` vary along tangent
vectors. For `k ≥ r` take `U` of valuation about `k / r`, and keep it fixed. The scale `U` is
`χ.scale u`. -/
structure IsChartAt : Prop where
  /-- The centre `c` is `(f(x), 0)` (`centre`; the chart is `sheared`) at the places above `q` and
  the origin elsewhere. -/
  sheared_eq : χ.sheared = decide (w.abs q < 1)
  /-- `U` varies along tangent vectors at the polar places only. -/
  moving_iff : χ.moving ↔ w ∈ polarPlaces r q z
  /-- The remainder of each division lies between zero and `2 σ / r`. -/
  rest_mem : ∀ l, coordinateOrder q z w l - χ.e l * -log (w.abs (χ.scale u)) ∈
    Set.Icc 0 (2 * (localSize q z w / r))
  /-- The order of `U` is at least `poleSize`, which is that of a uniformiser at a polar place and
  zero elsewhere, and exceeds it by at most `2 σ / r`. -/
  order_mem : -log (w.abs (χ.scale u)) ∈
    Set.Icc (poleSize r q z w) (poleSize r q z w + 2 * (localSize q z w / r))
  /-- At a polar place the exponents are the valuations of the coordinates. -/
  exponent_eq : w ∈ polarPlaces r q z → ∀ l, χ.e l = w.ord (z l)

/-! ### Existence of charts -/

/-- **Off the polar places a step of the value group is small against the local size.** The order
`-log |u|` of a number can be prescribed up to an error: a step of the value group at a prime, `1`
at infinity. Let `q` be an `r`-th power with `log q ≥ r > 0`, and let the local size
`σ = |log |q|| + ∑ |log |z l||` be positive at `w`. Then the error is at most `σ / r` plus
`poleSize`. The latter is the step at a polar place, that is, at a prime off `q` where `σ` is less
than `r` steps, and `0` at all other places. -/
theorem valueGroupStep_add_le (hr : 0 < r) (hq : ∃ b, q = b ^ r) (large : r ≤ log q)
    (pos : 0 < localSize q z w) :
    w.valueGroupStep + w.arch ≤ poleSize r q z w + localSize q z w / r := by
  by_cases polar : w ∈ polarPlaces r q z
  · -- At a polar place the error is `poleSize` itself.
    obtain ⟨v, rfl⟩ := polar.1
    simpa [polar] using by positivity
  -- At the other places we show that `σ` is at least `r` times the error.
  rw [poleSize, Set.indicator_of_notMem polar, zero_add, le_div_iff₀' (mod_cast hr)]
  have log_le : |log (w.abs q)| ≤ localSize q z w := abs_log_le_torusLocalHeight _ w none
  obtain v | v := w
  · -- At infinity `σ ≥ log q ≥ r`.
    grw [← log_le, ← le_abs_self]
    simpa using large
  by_cases unit : (Place.finite v).abs q = 1
  · -- A prime off `q` is polar unless `σ` is zero or at least `r` steps.
    simpa [polarPlaces, unit, pos] using polar
  -- A prime that divides `q = b ^ r` does so to the power `r`.
  obtain ⟨b, hq⟩ := hq
  have step_le : (Place.finite v).valueGroupStep ≤ |log ((Place.finite v).abs b)| :=
    Place.valueGroupStep_le_abs_log _ (by simp) (mt (by simp +contextual [hq]) unit)
  grw [← log_le, step_le]
  simp [hq]

variable (z) in
/-- **One number is a local parameter at all places.** Let `q = b ^ r` with `r > 0` and
`log q ≥ r`. Put `σ = |log |q|| + ∑ |log |z l||` at each place (`localSize`). There is a `u ∈ Fˣ`
of height at most six times the mean of `σ`, plus `10 logDegreeRootDiscr F`, such that every place
has a chart with the scale `U = u` or `1` that suits `z` (`IsChartAt`): for some integers
`|e l| ≤ r` the order of `z l` is `e l` times that of `U`, up to a remainder between `0` and
`2 σ / r`. The bound for `log q` lets `σ / r` absorb the error `1` with which an order can be
prescribed at infinity. -/
theorem exists_forall_isChartAt (hr : 0 < r) (hq : ∃ b, q = b ^ r) (large : r ≤ log q) :
    ∃ u : Fˣ, absLogHeight₁ u.val ≤ 6 * placeAverage (localSize q z) + 10 * logDegreeRootDiscr F ∧
      ∀ w, ∃ χ : MonomialChart κ r, IsChartAt q z w u χ := by
  -- Where the size is not zero, let the order `y` of `u` be just above the share `1 / r` of it.
  classical
  have share_mem (w) : localSize q z w / r ∈ Set.Icc 0 (localSize q z w) :=
    have nonneg : 0 ≤ localSize q z w := torusLocalHeight_nonneg ..
    ⟨by positivity, div_le_self nonneg (mod_cast hr)⟩
  obtain ⟨u, height_le, order⟩ := exists_forall_neg_log_abs_sub_mem_Ioc (r := localSize q z)
    (by fun_prop) (fun _ ↦ localSize_mem) share_mem
  refine ⟨u, height_le, fun w ↦ ?_⟩
  obtain zero | pos : 0 = localSize q z w ∨ _ := (torusLocalHeight_nonneg ..).eq_or_lt
  · -- Where the size is zero, so are all orders. Take `U = 1` and `e = 0`.
    have order_eq (l) : coordinateOrder q z w l = 0 :=
      abs_nonpos_iff.1 ((abs_coordinateOrder_le l).trans_eq zero.symm)
    refine ⟨{ sheared := w.abs q < 1, scaled := false, moving := false, e _ := ⟨0, by simp⟩ }, ?_⟩
    constructor <;> simp [MonomialChart.scale, polarPlaces, order_eq, ← zero]
  -- Otherwise take `U = u`, and divide the orders by `y`. The remainders are at most `y - step`.
  let y := -log (w.abs u)
  let share := localSize q z w / r
  set step := w.valueGroupStep
  have share_pos : 0 < share := by positivity
  obtain ⟨lower, upper⟩ : y - share ∈ Set.Ioc 0 (step + w.arch) := order w share_pos.ne'
  have y_mem : y ∈ w.valueGroup := by simp [y]
  have y_pos : 0 < y := by linarith
  have size_le : localSize q z w ≤ r * y := (div_le_iff₀' (mod_cast hr)).1 (sub_pos.1 lower).le
  choose e rest using fun l ↦ w.exists_sub_mul_mem_Icc (coordinateOrder_mem l) y_mem y_pos
    ((abs_coordinateOrder_le l).trans size_le)
  -- We have `pole ≤ step ≤ y ≤ pole + 2 * share`.
  have pole_le : poleSize r q z w ≤ step := poleSize_le_valueGroupStep
  have step_le : step ≤ y := w.valueGroupStep_le y_mem y_pos
  have error_le : step + w.arch ≤ poleSize r q z w + share :=
    valueGroupStep_add_le hr hq large pos
  refine ⟨{ sheared := w.abs q < 1, scaled := true, moving := w ∈ polarPlaces r q z, e },
    { sheared_eq := rfl
      moving_iff := by simp
      rest_mem l := Set.Icc_subset_Icc_right (by linarith) (rest l)
      order_mem := show y ∈ _ from ⟨pole_le.trans step_le, by linarith⟩
      exponent_eq polar l := ?_ }⟩
  -- At a polar prime `y` is below two steps. So `u` is a uniformiser, and the division is exact.
  obtain ⟨⟨v, rfl⟩, unit, -, lt⟩ := polar
  have share_lt : share < step := (div_lt_iff₀' (mod_cast hr)).2 lt
  have y_lt : y < step + step := by linarith [show y - share ≤ step by simpa using upper]
  have y_eq : y = step := by
    linarith [Place.le_sub_valueGroupStep _ y_mem (by simp [step, add_mem]) y_lt]
  have order_eq : coordinateOrder q z (.finite v) l = v.ord (z l) * step := by
    by_cases zero : z l = 0 <;>
      simp [coordinateOrder, zero, unit, Place.log_abs_finite v (z l), step]
  symm
  simpa [order_eq, y_eq, step, sub_eq_zero, (Place.valueGroupStep_finite_pos v).ne'] using! rest l

/-- In a chart that suits `z` at `w`, dividing by `U ^ e l` removes at most the order of `z l`: if
`log |a|_w ≤ c - order`, then `log |U ^ (-e l) a|_w ≤ c`. This bounds the chart's coordinates. -/
theorem IsChartAt.abs_zpow_mul_le (chart : IsChartAt q z w u χ) {l : κ} {a : F} {c : ℝ}
    (le : w.abs a ≤ exp c * exp (-coordinateOrder q z w l)) :
    w.abs ((χ.scale u).val ^ (-χ.e l : ℤ) * a) ≤ exp c := by
  -- Compare logarithms: `e l` times the order of `U` is at most the order of `z l`.
  grw [map_mul, le, le_exp_log (w.abs (_ ^ _)), map_zpow₀, log_zpow, ← exp_add, ← exp_add,
    exp_le_exp]
  push_cast
  linarith [(chart.rest_mem l).1]

/-- The scale is integral, and a multiple of a uniformiser at a polar place. -/
theorem IsChartAt.abs_scale_le (chart : IsChartAt q z w u χ) :
    w.abs (χ.scale u) ≤ exp (-poleSize r q z w) :=
  le_exp_of_log_le (by linarith [chart.order_mem.1])

/-! ### The size of the multiplier

The auxiliary polynomial has degree between `θ = leastDegree` and `M` in each coordinate, and at
most `M' = degree s` after the centre is moved to the origin: `M' = M` for `c = 0` (`s = false`),
`M' = r C` after the shear (`s = true`). Its pole in `U` has order at most
`poleOrder = M' - ∑ min (θ e l) (M' e l)`, and the multiplier is `U ^ (C + poleOrder)`. Here
`C = degreeUnit = r ^ 2` and `M - θ = 2 g C` with `g = degreeGap`. -/

variable {P : ShortTangentParameters κ} {χ : MonomialChart κ P.exponentBound}

local notation "order" => -log (Place.abs w (MonomialChart.scale χ u))

/-- **The multiplier is large where the coordinates are small.** Let the chart suit `z` at `w`, and
let each `z l` be a unit or zero at the primes above `q` (`IsPrimeTo`). The multiplier
`λ = U ^ (C + a)`, with `C = degreeUnit` and `a = poleOrder`, clears the poles of the Taylor
coefficients of the auxiliary polynomial in the chart (`tangentChartFamily`). Up to the error
`(N + 1) (2 g + 2) C σ`, `log |λ|_w` is at least `M` times `localLogCovolume`, the sum of the orders
of the coordinates less the order of a uniformiser at a polar place, as for the `M`-th power of the
volume form. Here `σ = localSize`, `N` is the dimension and `g = degreeGap`; the error is small
against `M σ` (`mul_degreeGap_lt_M`). -/
theorem IsChartAt.mul_localLogCovolume_le (chart : IsChartAt q z w u χ)
    (coprime : ∀ l, IsPrimeTo (z l) q) :
    P.M * localLogCovolume P.exponentBound q z w ≤
      log (w.abs ((χ.scale u).val ^ (P.degreeUnit + P.poleOrder χ.sheared (χ.e ·) : ℤ))) +
        (card κ + 1) * ((2 * P.degreeGap + 2) * P.degreeUnit) * localSize q z w := by
  -- The order of the multiplier is at most `(C + M') * order - ∑ min (θ * o l) (M' * o l)`, up to
  -- rounding. Each of these `N + 1` terms is within `error` of its value for `M' = θ = M`, `C = 0`.
  set σ := localSize q z w
  set M' := P.degree χ.sheared
  set η := 2 * (σ / P.exponentBound)
  set o := coordinateOrder q z w
  set pole := poleSize P.exponentBound q z w
  set error := (2 * P.degreeGap + 2) * P.degreeUnit * σ
  obtain ⟨pole_nonneg, pole_le⟩ : pole ∈ Set.Icc 0 σ := poleSize_mem_Icc
  have size_nonneg : 0 ≤ σ := pole_nonneg.trans pole_le
  -- As `M' ≤ r C`, a remainder costs little.
  have rounding : M' * η ≤ 2 * P.degreeUnit * σ := by
    grw [show M' ≤ _ from P.degree_le_mul _]
    push_cast [η]
    exact le_of_eq (by field [P.exponentBound_pos.ne'])
  -- Let `t` be an order `o l` or `-pole`. After a shear `M'` is much larger than `M`, but then `w`
  -- is above `q`, where nothing has a pole.
  have greatest {t : ℝ} (nonneg : w.abs q < 1 → 0 ≤ t) : P.M * t ≤ M' * t := by
    by_cases above : w.abs q < 1
    · exact mul_le_mul_of_nonneg_right (mod_cast P.M_le_degree _) (nonneg above)
    · simp [M', chart.sheared_eq, above]
  have gap_nonneg : 0 ≤ 2 * P.degreeGap * P.degreeUnit * σ := by positivity
  have rows (l) : M' * η - min (P.leastDegree * o l) (M' * o l) ≤ error - P.M * o l := by
    have least : P.M * o l ≤ P.leastDegree * o l + 2 * P.degreeGap * P.degreeUnit * σ := by
      push_cast [← P.leastDegree_add_eq, add_mul]
      gcongr
      exact le_of_abs_le (abs_coordinateOrder_le l)
    have upper : P.M * o l ≤ M' * o l :=
      greatest (coordinateOrder_nonneg <| (coprime l).abs_le_one ·)
    have min_ge : P.M * o l - 2 * P.degreeGap * P.degreeUnit * σ ≤
        min (P.leastDegree * o l) (M' * o l) := le_min (by linarith) (by linarith)
    linarith [rounding]
  -- The factor `U ^ C` fits into the part `2 g C σ` of `error`, which its term does not need
  -- otherwise.
  have order_le : order ≤ pole + η := chart.order_mem.2
  have order_le_gap : order ≤ P.degreeGap * σ :=
    calc order ≤ pole + 2 * (σ / P.exponentBound) := order_le
      _ ≤ σ + 2 * σ := by grw [pole_le, div_le_self size_nonneg (mod_cast P.exponentBound_pos)]
      _ ≤ P.degreeGap * σ := by
          grw [← show 3 ≤ P.degreeGap by lia]
          exact le_of_eq (by ring)
  have pole_row : P.M * -pole ≤ M' * -pole :=
    greatest fun above ↦ by simp [pole, polarPlaces, above.ne]
  have scale_row : P.degreeUnit * order + M' * order ≤ error + P.M * pole :=
    calc _ ≤ P.degreeUnit * (P.degreeGap * σ) + M' * (pole + η) := by gcongr
      _ ≤ error + P.M * pole := by linarith [pole_row, rounding]
  have order_nonneg : 0 ≤ order := pole_nonneg.trans chart.order_mem.1
  have total := calc (P.degreeUnit + P.poleOrder χ.sheared (χ.e ·)) * order
    _ ≤ P.degreeUnit * order + M' * order +
          ∑ l, (M' * η - min (P.leastDegree * o l) (M' * o l)) := by
        grw [add_mul, WittJet.poleOrder_mul_le_add_sum (P.leastDegree_le_degree _) order_nonneg
          chart.rest_mem, add_assoc]
    _ ≤ error + P.M * pole + ∑ l, (error - P.M * o l) := by grw [scale_row, rows]
    _ = (card κ + 1) * error - P.M * (∑ l, o l - pole) := by
        simp [← Finset.mul_sum]
        ring
  -- The left side of `total` is `-log |λ|`.
  rw [map_zpow₀, log_zpow, localLogCovolume, Int.cast_add, Int.cast_natCast]
  linarith [total]

end LogTangent

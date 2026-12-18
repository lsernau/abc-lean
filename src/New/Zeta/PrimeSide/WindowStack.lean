import Lib.Analysis.Mellin.Window
import New.ModP.DigitProfile.Integral

/-!
# Stacks of windows: a step function close to the trapezoid

The Castelnuovo–Severi inequality (`Defs`) is proved by bounding the heights of points made from
digits of random integers (in the sense of `Defs`; no expansion is taken), with a test function as
the number of digits; this file replaces the trapezoid by a function with natural values. Fix a
ratio `q ≥ 2`. A *window* is an interval `(l, q l]`, and `Mellin.trapezoid q μ` is the proportion of
the `1 / l` between `1 / 2` and `1` whose window contains `μ`. The *count* `windowCount q n μ` is
`n` times a Riemann sum: the number of the `n` points `1 / l = k / (2 n)`, `n < k ≤ 2 n`, whose
window contains `μ`. For `n = 3` and `q > 2` it is `1, 2, 3, 2, 1` on the intervals between
`1, 6 / 5, 3 / 2` and `q` times these. The *stack* `windowStack` at a scale `s > 0` is the indicator
of the pairs `(j, μ)` with `j` below the count at `μ / s`, as a digit profile (`ModP.DigitProfile`,
weights for the digits `j` at a real parameter `μ`). A window has the mass `log q` for `dμ / μ`, the
entropy of a residue modulo `q`. So the stack has the mass `n log q`, and for prime `q` its digits
record a uniform residue modulo `q ^ n` after reduction at a prime over `q` (`IsPeriodSum`).

* `windowCount_eq`: the count is `n` times the trapezoid, rounded up or down. Its support, its limit
  for large `n` (`tendsto_windowCount_div`) and its growth with `n` (`interlaced_windowStack`, for
  the upper bound for heights in `HeightUpperBound.Tents`) are read off from this.
* `lebesgueWeight_windowStack_le`: its integral for `dμ` is at most that of `n` times the trapezoid
  at the same scale, as the Riemann sum takes the shortest window of each part.
-/

open Set Filter Topology MeasureTheory Mellin ModP
open scoped Finset

/-- The number of the `n` intervals `(l, q l]` with `l = 2 n / k`, `n < k ≤ 2 n`, that contain a
given point. For `q ≥ 2` it rises in steps from `0` to `n` as the point passes `[1, 2]`, and falls
back as it passes `[q, 2 q]`: a discrete `Mellin.trapezoid q`. -/
noncomputable def windowCount (q : ℝ) (n : ℕ) (μ : ℝ) : ℕ :=
  #{k ∈ Finset.Ioc n (2 * n) | μ ∈ Ioc (2 * n / (k : ℕ) : ℝ) (q * (2 * n / k))}

@[fun_prop]
theorem measurable_windowCount (q : ℝ) (n : ℕ) : Measurable (windowCount q n) := by
  unfold windowCount
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun _ _ => .ite measurableSet_Ioc measurable_const measurable_const

variable {q s μ : ℝ} {n : ℕ}

variable (q s n) in
/-- The stack of `n` windows of ratio `q` at the scale `s`: the digit profile with weight one on the
first `windowCount q n (μ / s)` digits at `μ`, and zero elsewhere. It is the indicator of the region
below the graph of the count (`ofCount`). -/
noncomputable abbrev windowStack : DigitProfile := .ofCount (windowCount q n <| · / s) (by fun_prop)

theorem windowCount_le (μ) : windowCount q n μ ≤ n := by
  grw [windowCount, Finset.card_filter_le, Nat.card_Ioc]
  omega

/-- The sum of the `1 / k` over `n < k ≤ 2 n` is at most `log 2`, the integral of `1 / x` over
`[n, 2 n]`. -/
theorem sum_Ioc_inv_le_log_two (n : ℕ) : ∑ k ∈ .Ioc n (2 * n), (k : ℝ)⁻¹ ≤ Real.log 2 := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simp [Real.log_nonneg]
  calc _ = ∑ k ∈ .Ico n (2 * n), ((k + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add']
    _ ≤ ∫ x in (n : ℝ)..(2 * n : ℕ), x⁻¹ :=
        (inv_antitoneOn_Icc_right (mod_cast pos)).sum_le_integral_Ico (by omega)
    _ = Real.log 2 := by simp [integral_inv_of_pos, pos, pos.ne']

variable (hq : 2 ≤ q)
include hq

/-- **The count is `n` times the trapezoid, rounded** up on the rising side `μ ≤ 2` and down beyond
it. The count, divided by `n`, is a Riemann sum with `n` terms for the mean of indicators of
windows that `Mellin.trapezoid q μ` gives in closed form. -/
theorem windowCount_eq (n : ℕ) (μ : ℝ) : windowCount q n μ =
    if μ ≤ 2 then ⌈n * trapezoid q μ⌉₊ else ⌊n * trapezoid q μ⌋₊ := by
  -- The count is the number of integers in an interval `(a, b]` within `(n, 2 n]`, and `n` times
  -- the trapezoid is the length of this interval. One of its ends is an integer.
  obtain nonpos | pos := le_or_gt μ 0
  · -- No window contains `μ ≤ 0`.
    have outside (k : ℕ) : μ ≤ 2 * n / k := nonpos.trans (by positivity)
    have zero : trapezoid q μ = 0 := by_contra fun ne => by
      linarith [(support_trapezoid_subset (by linarith) ne).1]
    simp [windowCount, zero, (outside _).not_gt]
  let x := 2 * n / μ
  have x_nonneg : 0 ≤ x := by positivity
  let a : ℝ := min (2 * n) (max n x)
  let b : ℝ := min (2 * n) (max n (q * x))
  have a_nonneg : 0 ≤ a := by positivity
  have count : windowCount q n μ = ⌊b⌋₊ - ⌊a⌋₊ := by
    rw [windowCount, ← Nat.card_Ioc]
    congr 1 with k
    obtain rfl | k_pos := k.eq_zero_or_pos
    · simp
    -- The window `k` contains `μ` iff `x < k ≤ q x`; with `n < k ≤ 2 n` this says `a < k ≤ b`.
    have window : μ ∈ Ioc (2 * n / k : ℝ) (q * (2 * n / k)) ↔ x < k ∧ k ≤ q * x := by
      simp [x, field, mul_comm]
    rw [Finset.mem_filter, window, ← Nat.cast_mem_Ioc_iff a_nonneg, Finset.mem_Ioc]
    rify [a, b, mem_Ioc, min_lt_iff, max_lt_iff, le_min_iff, le_max_iff]
    grind
  have double : 2 * x ≤ q * x := by gcongr
  have length : n * trapezoid q μ = b - a := by
    -- The left side is `max (min (2 n) (q x) - max n x) 0`; compare piece by piece.
    have nonneg : (0 : ℝ) ≤ n * 2 := by positivity
    simp only [trapezoid, ← mul_assoc, mul_sub, mul_max_of_nonneg, mul_min_of_nonneg, nonneg]
    grind
  rw [count, length]
  split_ifs with rising
  · -- For `μ ≤ 2` we have `n ≤ x`, so `b = 2 n`. Both sides have the same upper bounds `m`.
    have le_x : n ≤ x := by grw [le_div_iff₀ pos, rising, mul_comm]
    have upper : b = (2 * n : ℕ) := by grind
    refine eq_of_forall_ge_iff fun m => ?_
    calc ⌊b⌋₊ - ⌊a⌋₊ ≤ m ↔ 2 * n ≤ ⌊a + m⌋₊ := by
          rw [upper, Nat.floor_natCast, tsub_le_iff_left, Nat.floor_add_natCast a_nonneg]
      _ ↔ b ≤ a + m := by rw [upper, Nat.le_floor_iff (by positivity)]
      _ ↔ ⌈b - a⌉₊ ≤ m := by rw [Nat.ceil_le, tsub_le_iff_left]
  · -- For `μ > 2` we have `x ≤ n`, so `a = n`.
    have x_le : x ≤ n := by grw [div_le_iff₀ pos, ← not_le.1 rising, mul_comm]
    have lower : a = n := by grind
    rw [lower, Nat.floor_natCast, Nat.floor_sub_natCast]

/-- The count is within one of `n` times the trapezoid. -/
theorem abs_windowCount_sub_le (n : ℕ) (μ : ℝ) : |windowCount q n μ - n * trapezoid q μ| ≤ 1 := by
  have nonneg : 0 ≤ n * trapezoid q μ := by positivity [trapezoid_nonneg q μ]
  rw [windowCount_eq hq]
  split_ifs
  · exact Nat.abs_ceil_sub_le nonneg
  · exact Nat.abs_floor_sub_le nonneg

/-- One more window raises the count by at most one, so the two stacks are interlaced. -/
theorem interlaced_windowStack (n : ℕ) :
    (windowStack q s (n + 1)).Interlaced (windowStack q s n) := by
  -- The multiple of the trapezoid `φ` rises by `0 ≤ φ ≤ 1`, and both are rounded the same way.
  refine DigitProfile.interlaced_ofCount fun μ => ?_
  set φ := trapezoid q (μ / s)
  have nonneg : 0 ≤ φ := trapezoid_nonneg ..
  have lower : n * φ ≤ (n + 1 : ℕ) * φ := by gcongr; simp
  have upper : (n + 1 : ℕ) * φ ≤ n * φ + 1 := by
    simpa [add_mul] using trapezoid_le_one ..
  simp only [windowCount_eq hq]
  split_ifs
  · exact ⟨Nat.ceil_mono lower, (Nat.ceil_mono upper).trans_eq (Nat.ceil_add_one (by positivity))⟩
  · exact ⟨Nat.floor_mono lower,
      (Nat.floor_mono upper).trans_eq (Nat.floor_add_one (by positivity))⟩

/-- If `n H / H` tends to `h`, the count of `n H` windows, divided by `H`, tends to `h` times the
trapezoid. -/
theorem tendsto_windowCount_div {n : ℝ → ℕ} {h : ℝ}
    (limit : Tendsto (fun H => n H / H) atTop (𝓝 h)) (μ : ℝ) :
    Tendsto (fun H => windowCount q (n H) μ / H) atTop (𝓝 (h * trapezoid q μ)) := by
  have near (H) := abs_le.1 (abs_windowCount_sub_le hq (n H) μ)
  have error : Tendsto (fun H => (windowCount q (n H) μ - n H * trapezoid q μ) / H) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (.of_forall (near · |>.1)) (.of_forall (near · |>.2)) tendsto_id
  simpa [sub_div, mul_div_right_comm] using error.add (limit.mul_const (trapezoid q μ))

variable (hs : 0 < s)
include hs

/-- The count at the scale `s` vanishes off `(s, 2 q s]`, as the trapezoid does. -/
theorem support_windowCount : (windowCount q n <| · / s).support ⊆ Ioc s (2 * q * s) := by
  intro μ ne
  have : trapezoid q (μ / s) ≠ 0 := fun zero => ne (by simp [windowCount_eq hq, zero])
  simpa [one_lt_div hs, div_le_iff₀ hs] using support_trapezoid_subset (by linarith) this

/-- The stack vanishes off the first `n` digits and the interval `(s, 2 q s]`. -/
theorem isSupportedIn_windowStack : (windowStack q s n).IsSupportedIn (.window n s (2 * q * s)) :=
  DigitProfile.isSupportedIn_ofCount _ (fun _ => windowCount_le _) (support_windowCount hq hs)

omit hq in
/-- At the scale `s` the count is the sum of the indicators of the windows with
`l = 2 n / k * s`. -/
theorem windowCount_div : windowCount q n (μ / s) =
    ∑ k ∈ .Ioc n (2 * n), (Ioc (2 * n / k * s : ℝ) (q * (2 * n / k * s))).indicator 1 μ := by
  simp [windowCount, Finset.card_filter, indicator_apply, lt_div_iff₀ hs, div_le_iff₀ hs,
    mul_assoc, -Finset.sum_boole]

omit hq in
/-- The total length `∫ windowCount q n (μ / s) dμ` of the windows, written as the `lebesgueWeight`
of the region `windowStack` under the count, is at most `n s ∫ trapezoid q`, the integral of `n`
times the trapezoid at the scale `s > 0`. Here the ratio need only satisfy `1 < q`. -/
theorem lebesgueWeight_windowStack_le (hq : 1 < q) :
    lebesgueWeight (windowStack q s n) ≤ n * ((∫ μ in Ioi 0, trapezoid q μ) * s) := by
  -- The window `k` has the length `(q - 1) l k`, and the sum of the `1 / k` is at most `log 2`.
  let l (k : ℕ) := 2 * n / k * s
  have length {l : ℝ} (hl : 0 ≤ l) : ∫ μ in Ioi 0, (Ioc l (q * l)).indicator 1 μ = (q - 1) * l := by
    have le : l ≤ q * l := le_mul_of_one_le_left hl hq.le
    simp [integral_indicator_one, Ioc_inter_Ioi, hl, le, sub_mul]
  have integrable (a b : ℝ) : IntegrableOn ((Ioc a b).indicator (1 : ℝ → ℝ)) (Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  calc lebesgueWeight (windowStack q s n)
    _ = ∫ μ in Ioi 0, (windowCount q n (μ / s) : ℝ) := by
        simp [lebesgueWeight, DigitProfile.tsum_ofCount]
    _ = ∑ k ∈ .Ioc n (2 * n), ∫ μ in Ioi 0, (Ioc (l k) (q * l k)).indicator 1 μ := by
        rw [← integral_finsetSum _ fun k _ => integrable ..]
        simp [windowCount_div hs, indicator_apply, l]
    _ = ∑ k ∈ .Ioc n (2 * n), (q - 1) * l k := by simp (disch := positivity) only [length]
    _ = n * (2 * ((q - 1) * ∑ k ∈ .Ioc n (2 * n), (k : ℝ)⁻¹) * s) := by
        simp only [l, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ _ := by grw [sum_Ioc_inv_le_log_two, integral_trapezoid hq]

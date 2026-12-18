import New.Zeta.PrimeSide.Defs
import New.Zeta.PrimeSide.WindowStack

/-!
# Trapezoids replaced by step functions

This file reduces the Castelnuovo–Severi inequality (`PrimeSide.Defs`) to the same inequality for
step functions with natural values, which `HeightLowerBound.Main` reads as numbers of digits. Let
`G` be a finite group, `Λ σ m` real numbers for `σ ∈ G`, `m ∈ ℕ`, and `q ≥ 2`. For functions `f_τ`
on `ℝ₊`, `τ ∈ G`, the prime side is `∑_{m, σ, τ} Λ σ m ∫ f_τ(m μ) f_{σ τ}(μ) dμ`. A ladder `T`
(`Ladder`) gives scales `s i ≥ 1` with ratios at least `2 q`, each at an element of `G`,
its *sheet*. A *window* is an interval `(l, q l]`. At the scale `i` take `n i` windows with
`s i / l` equally spaced in `(1 / 2, 1]` (`WindowStack`). A number of windows is a function of `μ`,
and its *profile* is the indicator of the digits `j` below it:

* one scale: the function `windowCount`, the profile `windowStack`, and this profile placed on the
  sheet of the scale, `windowProfile`;
* all scales on the sheet `τ`: the function `f_τ = sheetWindowCount`, with the profile `ofCount`.

Main results: if the `n i`, divided by a large `H`, tend to amplitudes `h i`, then `f / H` tends to
the sum of the trapezoids, and so does its prime side (`tendsto_primeSide_sheetWindowCount`). So the
inequality for trapezoids follows from that for large counts (`primeSide_le_of_nat`). Besides, the
profile of `f` is the sum of the window profiles (`sum_windowProfile`); in `index_inequality` each
gives one digit point, and their heights are added.
-/

open Set Filter MeasureTheory Real Topology Mellin ModP FiltrationCone
open scoped Classical

noncomputable section

namespace ExplicitFormula

variable {G : Type}

/-- **Bounded convergence for the prime side.** Let the measurable functions `F H τ` vanish off
`(1, B]`, be bounded by `M` for large `H`, and tend to `f τ` at each point. Then their prime sides
tend to that of `f`. -/
theorem tendsto_primeSide [Group G] [Fintype G] (Λ : G → ℕ → ℝ) {F : ℝ → G → ℝ → ℝ}
    {f : G → ℝ → ℝ} {B : ℕ} {M : ℝ} (measurable : ∀ H τ, Measurable (F H τ))
    (subset : ∀ H τ, (F H τ).support ⊆ Ioc 1 (B : ℝ))
    (bounded : ∀ᶠ H in atTop, ∀ τ μ, |F H τ μ| ≤ M)
    (limit : ∀ τ μ, Tendsto (F · τ μ) atTop (𝓝 (f τ μ))) :
    Tendsto (fun H => primeSide Λ (F H)) atTop (𝓝 (primeSide Λ f)) := by
  -- The limit also vanishes off `(1, B]`, so all prime sides are sums over the same `σ`, `m`, `τ`.
  have limit_subset (τ) : (f τ).support ⊆ Ioc 1 (B : ℝ) := fun μ ne =>
    let ⟨H, ne⟩ := ((limit τ μ).eventually_ne ne).exists
    subset H τ ne
  -- Each term is an integral over `(1, B]`, with an integrand bounded by `M²`.
  have restrict {g g' : ℝ → ℝ} (subset : g'.support ⊆ Ioc 1 (B : ℝ)) (m) :
      correlation g g' m = ∫ μ in Ioc 1 (B : ℝ), g (m * μ) * g' μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ mem => one_pos.trans mem.1) fun μ mem =>
        mul_eq_zero_of_right _ (by_contra fun ne => mem.2 (subset ne))
  have integral (τ τ' m) : Tendsto (fun H => correlation (F H τ) (F H τ') m) atTop
      (𝓝 (correlation (f τ) (f τ') m)) := by
    simp only [restrict (subset _ τ'), restrict (limit_subset τ')]
    exact tendsto_integral_filter_of_norm_le_const (.of_forall fun H => by fun_prop)
      ⟨M * M, bounded.mono fun H le => .of_forall fun μ => norm_mul_le_of_le (le ..) (le ..)⟩
      (.of_forall fun μ => (limit ..).mul (limit ..))
  simp only [primeSide_eq_sum Λ (subset _), primeSide_eq_sum Λ limit_subset]
  exact tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun m _ =>
    (tendsto_finsetSum _ fun τ _ => integral ..).const_mul _

namespace Ladder

variable {N : ℕ} {q : ℝ} (T : Ladder G N q) (n : Fin N → ℕ)

/-- The step function `f_τ` whose value at `μ` is the number of windows `(l, q l]` that contain `μ`,
among the `n i` windows near `T.scale i` for all `i` placed at the element `τ` of `G`. It is
close to the sum of the trapezoids with the amplitudes `n i` (`Ladder.trapezoids`). -/
def sheetWindowCount (τ : G) (μ : ℝ) : ℕ :=
  ∑ i with T.sheet i = τ, windowCount q (n i) (μ / T.scale i)

/-- The *window profile* of the scale `i`, as weights for the digits of random integers
(`DigitProfile`). On the sheet `T.sheet i` it is `windowStack`: one at `(j, μ)` if more than `j` of
the `n i` windows `(l, q l]` near `T.scale i` contain `μ`, and zero otherwise. On the other sheets
it is zero. -/
def windowProfile (i : Fin N) (τ : G) : DigitProfile :=
  if T.sheet i = τ then windowStack q (T.scale i) (n i) else 0

/-- The integral `∑ⱼ ∫ aⱼ dμ` (`lebesgueWeight`) of `windowProfile i` over all sheets is that of one
stack. -/
theorem sum_lebesgueWeight_windowProfile [Fintype G] (i : Fin N) :
    ∑ τ, lebesgueWeight (T.windowProfile n i τ) =
      lebesgueWeight (windowStack q (T.scale i) (n i)) := by
  have zero : lebesgueWeight 0 = 0 := by simp [lebesgueWeight]
  simp [windowProfile, apply_ite lebesgueWeight, zero]

@[fun_prop]
theorem measurable_sheetWindowCount (τ : G) : Measurable (T.sheetWindowCount n τ) := by
  unfold sheetWindowCount
  fun_prop

/-- The indicator `windowProfile i` vanishes off the digits below `n i` and off the interval
`(s, 2 q s]`, where `s` is the scale of `i`. -/
theorem isSupportedIn_windowProfile (i : Fin N) (τ : G) :
    (T.windowProfile n i τ).IsSupportedIn (.window (n i) (T.scale i) (2 * q * T.scale i)) :=
  (isSupportedIn_windowStack T.two_le (T.scale_pos i)).of_le (by grind [windowProfile, zero_le])

/-- At each `τ ∈ G` the indicators `windowProfile i` add up to the indicator of the pairs `(j, μ)`
such that more than `j` of the windows placed at `τ`, of any scale, contain `μ`. The reason is that
windows of distinct scales are disjoint. -/
theorem sum_windowProfile (τ : G) : ∑ i, T.windowProfile n i τ =
    .ofCount (T.sheetWindowCount n τ) (T.measurable_sheetWindowCount n τ) := by
  -- Fix `j`, `μ`, and let `f i` count the windows of the scale `i` that contain `μ`. The claim
  -- is `∑ [j < f i] = [j < ∑ f i]`. It holds as at most one `f i` is nonzero.
  ext j μ : 2
  let S : Finset (Fin N) := {i | T.sheet i = τ}
  let f (i) := windowCount q (n i) (μ / T.scale i)
  have left : (∑ i, T.windowProfile n i τ) j μ = ∑ i ∈ S, if j < f i then 1 else 0 := by
    simp [S, f, windowProfile, ← Finset.sum_filter, DigitProfile.ofCount_apply, -Finset.sum_boole]
  have total : T.sheetWindowCount n τ μ = ∑ i ∈ S, f i := rfl
  rw [left, DigitProfile.ofCount_apply, total]
  -- The windows of the scale `s` lie in `(s, 2 q s]`, and the next scale is at least `2 q s`.
  have disjoint {i i'} (lt : i < i') (ne : f i ≠ 0) : f i' = 0 := by_contra fun ne' =>
    lt_irrefl μ <| calc
      μ ≤ 2 * q * T.scale i := (support_windowCount T.two_le (T.scale_pos i) ne).2
      _ ≤ T.scale i' := T.mul_scale_le lt
      _ < μ := (support_windowCount T.two_le (T.scale_pos i') ne').1
  by_cases! none : ∀ i ∈ S, f i = 0
  · -- No window contains `μ`: both sides are zero.
    rw [Finset.sum_eq_zero none, Finset.sum_eq_zero (by simp +contextual [none])]
    simp
  -- Otherwise both sums reduce to the term of the one scale `i₀` with `f i₀ ≠ 0`.
  obtain ⟨i₀, on_sheet, ne⟩ := none
  have others (i) (_ : i ∈ S) (ne' : i ≠ i₀) : f i = 0 := by
    rcases ne'.lt_or_gt with lt | gt
    · exact by_contra fun ne'' => ne (disjoint lt ne'')
    · exact disjoint gt ne
  rw [Finset.sum_eq_single_of_mem i₀ on_sheet others,
    Finset.sum_eq_single_of_mem i₀ on_sheet (by simp +contextual [others])]

/-- Let the ratio of the ladder `T` be a prime `p`, let `τ ∈ G`, and let `e` be the sum of the `n i`
over the scales placed at `τ`. The sum of the `windowProfile i` at `τ` is a sum of `e` periods
(`IsPeriodSum`): there are `e` intervals `(l, p l]`, `l > 0`, such that at each `μ` the weight is
one on as many low digits as intervals contain `μ`, and zero on the others. These are the weights
for a residue modulo `p ^ e`; `HeightLowerBound.Main` chooses the random vector accordingly. -/
theorem isPeriodSum_sum_windowProfile {p : ℕ} (hp : p.Prime) (T : Ladder G N p) (τ : G) :
    IsPeriodSum p (∑ i with T.sheet i = τ, n i) (∑ i, T.windowProfile n i τ) := by
  -- List the windows at `τ` by their scale `i` and their number `t`; the left end is
  -- `2 n i / t * s i`.
  let S : Finset (Σ _, ℕ) := .sigma {i | T.sheet i = τ} fun i => .Ioc (n i) (2 * n i)
  let left : (Σ _, ℕ) → ℝ := fun ⟨i, t⟩ => 2 * n i / t * T.scale i
  let window (j) : ℝ → ℕ := (Ioc (left j) (p * left j)).indicator 1
  have pos : ∀ j : S, 0 < left j := fun ⟨⟨i, t⟩, mem⟩ => by
    have ⟨n_pos, t_pos⟩ : 0 < n i ∧ 0 < t := by grind
    positivity [T.scale_pos i]
  have card : ∑ i with T.sheet i = τ, n i = S.attach.card := by simp [S, two_mul]
  have count : T.sheetWindowCount n τ = ∑ j ∈ S.attach, window j := by
    -- Each scale counts its own windows.
    ext μ
    rw [Finset.sum_attach, Finset.sum_apply, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => windowCount_div (T.scale_pos i)
  -- The sum of the profiles is the profile of the count, so this is the definition.
  simp only [sum_windowProfile, card, count]
  exact .mk S.attach hp pos

/-- The count vanishes off `(1, B]` if `B` bounds all windows. -/
theorem support_sheetWindowCount_subset {B : ℝ} (wide : ∀ i, 2 * q * T.scale i ≤ B) (τ : G) :
    (T.sheetWindowCount n τ · : ℝ → ℝ).support ⊆ Ioc 1 B := fun μ ne => by
  obtain ⟨i, -, ne⟩ : ∃ i, T.sheet i = τ ∧ windowCount q (n i) (μ / T.scale i) ≠ 0 := by
    simpa [sheetWindowCount, -Nat.cast_sum] using Nat.cast_ne_zero.1 ne
  exact Ioc_subset_Ioc (T.one_le_scale i) (wide i)
    (support_windowCount T.two_le (T.scale_pos i) ne)

variable [Fintype G] [Group G] (Λ : G → ℕ → ℝ) {h : Fin N → ℝ}

/-- **The counts tend to the trapezoids.** If the numbers `n H i` of windows, divided by `H`, tend
to the amplitudes `h i`, then the prime side of their count, divided by `H²`, tends to that of the
trapezoids. -/
theorem tendsto_primeSide_sheetWindowCount {n : ℝ → Fin N → ℕ}
    (limit : ∀ i, Tendsto (fun H => n H i / H) atTop (𝓝 (h i))) :
    Tendsto (fun H => primeSide Λ (T.sheetWindowCount (n H) · ·) / H ^ 2) atTop
      (𝓝 (primeSide Λ (T.trapezoids h))) := by
  -- Apply bounded convergence to the counts divided by `H`.
  let f (H τ μ) : ℝ := T.sheetWindowCount (n H) τ μ / H
  have pointwise (τ μ) : Tendsto (f · τ μ) atTop (𝓝 (T.trapezoids h τ μ)) := by
    simp only [f, sheetWindowCount, Nat.cast_sum, Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => tendsto_windowCount_div T.two_le (limit i) _
  have bounded : ∀ᶠ H in atTop, ∀ τ μ, |f H τ μ| ≤ ∑ i, h i + 1 := by
    filter_upwards [(tendsto_finsetSum .univ fun i _ => limit i).eventually_le_const (lt_add_one _),
      eventually_gt_atTop 0] with H le pos τ μ
    grw [abs_of_nonneg (by positivity), ← le, ← Finset.sum_div, ← Nat.cast_sum]
    unfold f sheetWindowCount
    grw [windowCount_le, Finset.filter_subset]
  obtain ⟨B, wide⟩ := exists_nat_ge (exp (N * T.step))
  have subset (H τ) : (f H τ).support ⊆ Ioc 1 (B : ℝ) := fun μ ne =>
    T.support_sheetWindowCount_subset (n H) (fun i => (T.mul_scale_le i.2).trans wide) τ
      (div_ne_zero_iff.1 ne).1
  simpa only [f, primeSide_div] using tendsto_primeSide Λ (by fun_prop) subset bounded pointwise

variable {Λ} in
/-- **Large counts of windows suffice** for the Castelnuovo–Severi inequality, as both sides are
quadratic forms. Suppose that `primeSide ≤ degreeProduct + C * errorTerm` holds, with the count of
`n i` windows in place of the trapezoid of amplitude `n i` on the left side, for all natural numbers
`n i` that are large against their ratios: `exp (A ∑ n j / n i) ≤ n i`. Then it holds, with the same
constant, for trapezoids of all positive amplitudes. The condition is the range of the upper bound
for heights (`exists_nearHeightLEOn_windowStack`): it wants `exp (z / n i) ≤ n i` for integers of
size `exp z`, and `z` is of the order of `∑ n j`. -/
theorem primeSide_le_of_nat {C : ℝ} (A : ℝ)
    (whole : ∀ n : Fin N → ℕ, (∀ i, exp (A * (∑ j, n j : ℝ) / n i) ≤ n i) →
      primeSide Λ (T.sheetWindowCount n · ·) ≤ T.degreeProduct (n ·) + C * T.errorTerm (n ·))
    (pos : ∀ i, 0 < h i) :
    primeSide Λ (T.trapezoids h) ≤ T.degreeProduct h + C * T.errorTerm h := by
  -- The right side is continuous in the amplitudes and homogeneous of degree two.
  let right (g) := T.degreeProduct g + C * T.errorTerm g
  have continuous : Continuous right := by
    simp only [right, degreeProduct, errorTerm]
    fun_prop
  have homogeneous (g H) : right (g · / H) = right g / H ^ 2 := by
    simp [right, degreeProduct, errorTerm, div_mul_eq_mul_div, ← mul_div_assoc, ← Finset.sum_div,
      add_div, sq, ← div_div]
  -- Round `H h` up to `n H`. The amplitudes `g H = n H / H` tend to `h`.
  let n (H : ℝ) (i : Fin N) := ⌈h i * H⌉₊
  let g (H : ℝ) (i : Fin N) := n H i / H
  have each (i) : Tendsto (g · i) atTop (𝓝 (h i)) := tendsto_nat_ceil_mul_div_atTop (pos i).le
  have limit : Tendsto g atTop (𝓝 h) := tendsto_pi_nhds.2 each
  -- The ratios of the `n H i` converge, while the `n H i` tend to infinity.
  have large (i) : ∀ᶠ H in atTop, exp (A * (∑ j, g H j) / g H i) ≤ n H i := by
    have ratio : ContinuousAt (fun g : Fin N → ℝ => -exp (A * (∑ j, g j) / g i)) h := by
      fun_prop (disch := exact (pos i).ne')
    have grows : Tendsto (fun H => (n H i : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun H => Nat.le_ceil _) (tendsto_id.const_mul_atTop (pos i))
    filter_upwards [(grows.atTop_add (ratio.tendsto.comp limit)).eventually_ge_atTop 0] with H
    exact sub_nonneg.1
  -- Divide the inequality for `n H` by `H²`, and pass to the limit on both sides.
  refine le_of_tendsto_of_tendsto (T.tendsto_primeSide_sheetWindowCount Λ each)
    ((continuous.tendsto h).comp limit) ?_
  filter_upwards [eventually_all.2 large, eventually_gt_atTop 0] with H large H_pos
  calc _ ≤ right (n H ·) / H ^ 2 := by
        grw [whole _ fun i => by
          simpa [g, mul_div_assoc, ← Finset.sum_div, div_div_div_cancel_right₀ H_pos.ne'] using
            large i]
    _ = right (g H) := (homogeneous ..).symm

end Ladder

end ExplicitFormula

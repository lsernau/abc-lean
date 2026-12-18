import Mathlib

/-!
# Taylor expansion without bounds on the derivatives

This calculus lemma starts the point count behind the Zilber–Pink theorem, which goes on in
`SubspaceApproximation`, `Hypersurface` and `SemiRational`. The plan and the glossary of the folder
are in `ControlledArea`. Counts in the manner of Pila and Wilkie need Taylor expansions with
bounded derivatives, usually obtained by reparametrising. Instead we move along the curve until some
rescaled derivative `r ^ i φ⁽ⁱ⁾` first reaches a level `η`, and expand there.

Let `φ : ℝ → ℝ ^ μ` be smooth, with `‖φ(0)‖ < η` and `η / 4 < ‖φ'(0)‖ < η`. Let `r`, `r'` range over
`0` and the powers of two from `2 ^ (-κ)` to `4` (`timeScale`). Main result
(`exists_crossing_isApproxCombination`): at some time `a` a coordinate of some `r' ^ i φ⁽ⁱ⁾(a)`,
`i ≤ κ + 1`, is `±η`, and `φ(0)` is within `O(η 2 ^ (-κ))` of a bounded combination of vectors
`r ^ i φ⁽ⁱ⁾(a)`, `i ≤ κ`, of norm at most `η` (`IsApproxCombination`). Take `r` such that all
`r ^ i φ⁽ⁱ⁾(0)` are below `η`, but not so in the next scale `R`. By the mean value theorem the level
is then crossed at a time in `[-2 R, 0]`. Up to the first crossing `a` the `r ^ i φ⁽ⁱ⁾` stay at most
`η`, so Taylor's formula applies if `r > 0`. If `r = 0`, then `a` is tiny.
-/

open Set

namespace Khovanskii

-- In this first part `φ i t` is the `i`-th derivative at time `t` of a real function `φ 0`.
variable {φ : ℕ → ℝ → ℝ} {n κ : ℕ} {a r η M : ℝ} {μ : Type} [Fintype μ]

/-! ### Crossings -/

/-- Let one of finitely many continuous functions `u k` take the value `η` somewhere in `[M, 0]`.
Then there is a time `a ∈ [M, 0]` at which one of them does so, such that those that are below `η`
at `0` are at most `η` on `[a, 0]`. The proof takes the first crossing, going back from `0`. -/
theorem exists_first_crossing {ι : Type} [Finite ι] {u : ι → ℝ → ℝ} (hu : ∀ k, Continuous (u k))
    (crossing : ∃ t ∈ Icc M 0, ∃ k, u k t = η) :
    ∃ a ∈ Icc M 0, (∃ k, u k a = η) ∧ ∀ k, u k 0 < η → ∀ t ∈ Icc a 0, u k t ≤ η := by
  have closed : IsClosed {t | ∃ k, u k t = η} :=
    ofPred_exists _ ▸ isClosed_iUnion_of_finite fun k => isClosed_eq (hu k) continuous_const
  obtain ⟨a, ⟨ha, level⟩, greatest⟩ := (isCompact_Icc.inter_right closed).exists_isGreatest crossing
  refine ⟨a, ha, level, fun k below t ht => ?_⟩
  -- Otherwise the level is crossed at a time `c` after `t`, so after `a`.
  by_contra! above
  obtain ⟨c, hc, level⟩ : η ∈ u k '' Ioo t 0 :=
    intermediate_value_Ioo' ht.2 (hu k).continuousOn ⟨below, above⟩
  have later : a < c := ht.1.trans_lt hc.1
  exact later.not_ge (greatest ⟨⟨ha.1.trans later.le, hc.2.le⟩, k, level⟩)

/-- Let `|φ 0 0| < η`. If none of the scaled derivatives `r ^ i φ i`, `i ≤ n`, has the absolute
value `η` anywhere in `[-2 r, 0]`, then all of them are below `η` there. -/
theorem abs_scaled_deriv_lt_of_no_crossing (hφ : ∀ (i : ℕ) t, HasDerivAt (φ i) (φ (i + 1) t) t)
    (hr : 0 < r) (start : |φ 0 0| < η)
    (avoids : ∀ i ≤ n, ∀ t ∈ Icc (-(2 * r)) 0, |r ^ i * φ i t| ≠ η) (i) (hi : i ≤ n) :
    ∀ t ∈ Icc (-(2 * r)) 0, |r ^ i * φ i t| < η := by
  have lt : -(2 * r) < 0 := by linarith
  have continuous (i) : ContinuousOn (φ i) (Icc (-(2 * r)) 0) :=
    HasDerivAt.continuousOn fun t _ => hφ i t
  -- As the level is not crossed, it is enough to be below it at one time.
  suffices below : ∃ s ∈ Icc (-(2 * r)) 0, |r ^ i * φ i s| < η from
    fun t => isPreconnected_Icc.gt_of_ne (by fun_prop) (avoids i hi) below
  match i with
  | 0 => exact ⟨0, right_mem_Icc.2 lt.le, by simpa⟩
  | i + 1 =>
    -- The mean value theorem gives such a time, as the derivative before is below `η` at both ends.
    have below := abs_scaled_deriv_lt_of_no_crossing hφ hr start avoids i (by omega)
    obtain ⟨s, hs, slope⟩ := exists_hasDerivAt_eq_slope _ _ lt (continuous i) fun t _ => hφ i t
    refine ⟨s, Ioo_subset_Icc_self hs, ?_⟩
    calc _ = |r ^ i * φ i 0 - r ^ i * φ i (-(2 * r))| / 2 := by
          simp [slope, ← mul_sub, abs_div, abs_of_pos hr, field, pow_succ]
      _ < η := by
          grw [abs_sub]
          linarith [below _ (left_mem_Icc.2 lt.le), below _ (right_mem_Icc.2 lt.le)]

/-! ### Expansions -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vector `y` is, up to an error `4 ^ 16 η / 2 ^ κ`, a linear combination with bounded
coefficients of the `κ + 1` vectors `y' i` of norm at most `η`. The example is a Taylor
expansion of order `κ`, with scaled derivatives as vectors; `4 ^ 16` is a bound for `8 exp 16`. -/
structure IsApproxCombination (κ : ℕ) (η : ℝ) (y : V) (y' : Fin (κ + 1) → V) : Prop where
  norm_le (i) : ‖y' i‖ ≤ η
  /-- The coefficients have `ℓ¹` norm at most `4 ^ 16`. -/
  exists_coeff : ∃ b : Fin (κ + 1) → ℝ,
    ∑ i, |b i| ≤ 4 ^ 16 ∧ ‖y - ∑ i, b i • y' i‖ ≤ 4 ^ 16 * (η / 2 ^ κ)

theorem IsApproxCombination.mono {y : V} {y'} (h : IsApproxCombination κ η y y') (le : η ≤ M) :
    IsApproxCombination κ M y y' :=
  ⟨fun i => (h.norm_le i).trans le, h.exists_coeff.imp fun _ => .imp_right (·.trans (by gcongr))⟩

/-- The factors by which time is rescaled in an expansion of order `κ`, in increasing order: zero,
and the powers of two from `2 ^ (-κ)` to `4`. -/
noncomputable def timeScale (κ : ℕ) (k : Fin (κ + 4)) : ℝ :=
  if k = 0 then 0 else 2 ^ (k : ℕ) / 2 ^ (κ + 1)

/-- **A consequence of Taylor's formula.** Let the curve `φ 0` have the successive derivatives
`φ i`, and let `r > 0`. If `0 ≤ -a ≤ 8 r` and the scaled derivatives `r ^ i φ i`, `i ≤ κ + 1`, are
bounded by `η` on `[a, 0]`, then `φ 0 0` is an approximate combination of the values at `a` of those
with `i ≤ κ`. -/
theorem isApproxCombination_taylor {φ : ℕ → ℝ → V}
    (deriv : ∀ (i : ℕ) t, HasDerivAt (φ i) (φ (i + 1) t) t) (ha : a ≤ 0) (hr : 0 < r)
    (short : -a ≤ 8 * r) (bound : ∀ i ≤ κ + 1, ∀ t ∈ Icc a 0, ‖r ^ i • φ i t‖ ≤ η) :
    IsApproxCombination κ η (φ 0 0) fun i => r ^ i.1 • φ i a := by
  -- Expand `φ 0` about `a` and evaluate at `0`. In terms of the scaled derivatives the Taylor
  -- coefficients are `x ^ i / i!` for `x = -a / r`. The exponential series at `2 x ≤ 16` bounds
  -- their sum and the remainder.
  let x := -a / r
  have x_nonneg : 0 ≤ x := div_nonneg (neg_nonneg.2 ha) hr.le
  have x_le : x ≤ 8 := (div_le_iff₀ hr).2 short
  have exp_le {y : ℝ} (le : y ≤ 16) : Real.exp y ≤ 3 ^ 16 := by
    grw [le, ← Real.exp_one_lt_three]
    simp
  have first := left_mem_Icc.2 ha
  have hη : 0 ≤ η := (norm_nonneg _).trans (bound 0 zero_le a first)
  refine ⟨fun i => bound i (by omega) a first, fun i => x ^ i.1 / i.1.factorial, ?_, ?_⟩
  · calc _ = ∑ i ∈ .range (κ + 1), x ^ i / i.factorial := by
          simp [Finset.sum_range, abs_div, abs_of_nonneg x_nonneg]
      _ ≤ 4 ^ 16 := by
          grw [Real.sum_le_exp_of_nonneg x_nonneg, exp_le (by linarith)]
          norm_num
  -- For `a = 0` there is no error. Otherwise use that the `φ i` are the iterated derivatives of
  -- `φ 0` within `[a, 0]`.
  obtain rfl | ha := ha.eq_or_lt
  · simpa [x, Fin.sum_univ_succ] using by positivity
  have iterated (i) : iteratedDeriv i (φ 0) = φ i := by
    induction i <;> simp [iteratedDeriv_succ, funext_iff, (deriv _ _).deriv, *]
  have smooth {i : ℕ} : ContDiff ℝ i (φ 0) :=
    contDiff_of_differentiable_iteratedDeriv fun i _ t => iterated i ▸ (deriv i t).differentiableAt
  have within (i t) (ht : t ∈ Icc a 0) : iteratedDerivWithin i (φ 0) (Icc a 0) t = φ i t :=
    iterated i ▸ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha) smooth.contDiffAt ht
  -- The derivative of order `κ + 1` bounds the remainder, and `8 · 3 ^ 16 ≤ 4 ^ 16`.
  have last_le (t) (ht : t ∈ Icc a 0) : ‖φ (κ + 1) t‖ ≤ η / r ^ (κ + 1) := by
    simpa [norm_smul, le_div_iff₀', hr, abs_of_pos] using bound _ le_rfl t ht
  have scaled (i : ℕ) : x ^ i / i.factorial * r ^ i = (i.factorial : ℝ)⁻¹ * (-a) ^ i := by
    simp [x, div_pow, field]
  calc _ = ‖φ 0 0 - taylorWithinEval (φ 0) κ (Icc a 0) a 0‖ := by
        simp [taylor_within_apply, within, ha.le, Finset.sum_range, smul_smul, scaled]
    _ ≤ η / r ^ (κ + 1) * (0 - a) ^ (κ + 1) / κ.factorial :=
        taylor_mean_remainder_bound smooth.contDiffOn (right_mem_Icc.2 ha.le) fun t ht =>
          within _ t ht ▸ last_le t ht
    _ = x * ((2 * x) ^ κ / κ.factorial) * (η / 2 ^ κ) := by
        simp only [x, zero_sub, mul_pow, div_pow]
        field
    _ ≤ 4 ^ 16 * (η / 2 ^ κ) := by
        grw [Real.pow_div_factorial_le_exp _ (by positivity), exp_le (by linarith), x_le]
        gcongr
        norm_num

/-- **Taylor expansion where a derivative reaches a given level.** Let the curve `φ 0` have the
successive derivatives `φ i`, and let it start with norm below `η` and with speed in `(η / 4, η)`.
At some time `a` a coordinate of some `r ^ i φ i a` is `±η`, with `r` a time scale (`timeScale`) and
`i ≤ κ + 1`. Also, for some time scale `r`, the start is, up to `O(η / 2 ^ κ)`, a bounded
combination of the `r ^ i φ i a`, `i ≤ κ` (`IsApproxCombination`). -/
theorem exists_crossing_isApproxCombination {φ : ℕ → ℝ → μ → ℝ}
    (deriv : ∀ (i : ℕ) t, HasDerivAt (φ i) (φ (i + 1) t) t) (start : ‖φ 0 0‖ < η)
    (speed : ‖φ 1 0‖ ∈ Ioo (η / 4) η) :
    ∃ a, (∃ k, ∃ i : Fin (κ + 2), ∃ l, |timeScale κ k ^ i.1 * φ i a l| = η) ∧
      ∃ k, IsApproxCombination κ η (φ 0 0) fun i => timeScale κ k ^ i.1 • φ i a := by
  have hη : 0 < η := (norm_nonneg _).trans_lt start
  have continuous (i) : Continuous (φ i) :=
    continuous_iff_continuousAt.2 fun t => (deriv i t).continuousAt
  -- Call a scale small if all derivatives start below `η` in it. The scale `0` is small, and `4` is
  -- not, because of the speed. So some small scale is followed by a scale `R` that is not small.
  let Small (k) := ∀ i ≤ κ + 1, ‖timeScale κ k ^ i • φ i 0‖ < η
  have zero : Small 0 := by rintro (_ | i) - <;> simpa [timeScale]
  obtain ⟨k, small, large⟩ : ∃ k : Fin (κ + 3), Small k.castSucc ∧ ¬Small k.succ := by
    by_contra! step
    have all : ∀ k, Small k := Fin.induction zero step
    have four : timeScale κ (.last _) = 4 := by norm_num [timeScale, pow_succ, field]
    refine speed.1.not_gt ?_
    simpa [four, norm_smul, lt_div_iff₀'] using all (.last _) 1 le_add_self
  let R := timeScale κ k.succ
  have pos : 0 < R := by simp [R, timeScale]
  -- A derivative in the scale `R` crosses the level within the time `2 R`, or `R` would be small.
  let u : _ × Fin (κ + 2) × μ → ℝ → ℝ := fun (k, i, l) t => |timeScale κ k ^ i.1 * φ i t l|
  have crossing : ∃ t ∈ Icc (-(2 * R)) 0, ∃ k, u k t = η := by
    contrapose! large with avoids
    exact fun i hi => (pi_norm_lt_iff hη).2 fun l => abs_scaled_deriv_lt_of_no_crossing
      (fun i t => hasDerivAt_pi.1 (deriv i t) l) pos ((norm_le_pi_norm _ l).trans_lt start)
      (fun i hi t ht => avoids t ht (k.succ, ⟨i, by omega⟩, l)) i hi 0 (by simp [pos.le])
  -- Go back to the first crossing `a`, in any scale. What starts below `η` stays at most `η`.
  obtain ⟨a, ⟨le_a, a_nonpos⟩, level, le⟩ := exists_first_crossing (by fun_prop) crossing
  have stays {k} {i : ℕ} (hi : i ≤ κ + 1) (lt : ‖timeScale κ k ^ i • φ i 0‖ < η) (t)
      (ht : t ∈ Icc a 0) : ‖timeScale κ k ^ i • φ i t‖ ≤ η :=
    (pi_norm_le_iff_of_nonneg hη.le).2 fun l =>
      le (k, ⟨i, by omega⟩, l) ((pi_norm_lt_iff hη).1 lt l) t ht
  have bound : ∀ i ≤ κ + 1, ∀ t ∈ Icc a 0, ‖timeScale κ k.castSucc ^ i • φ i t‖ ≤ η :=
    fun i hi => stays hi (small i hi)
  refine ⟨a, by simpa [u] using level, k.castSucc, ?_⟩
  obtain ne | rfl := ne_or_eq k 0
  · -- If the small scale is positive, `R` is twice as large, and Taylor's formula applies.
    have double : R = 2 * timeScale κ k.castSucc := by simp [R, timeScale, ne, pow_succ, field]
    exact isApproxCombination_taylor deriv a_nonpos (by linarith) (by linarith) bound
  -- The scale `0` leaves the one vector `φ 0 a`; take the coefficient `1`. The time is at most
  -- `2 R = 2 / 2 ^ κ` and the speed stays bounded, so the curve moves by little.
  have short : -a ≤ 2 / 2 ^ κ := by simpa [R, timeScale, pow_succ, field] using neg_le.1 le_a
  have slow (t) (ht : t ∈ Icc a 0) : ‖φ 1 t‖ ≤ η := by
    have one : timeScale κ ⟨κ + 1, by omega⟩ = 1 := by simp [timeScale]
    simpa [one] using stays (k := ⟨κ + 1, by omega⟩) le_add_self (by simpa [one] using speed.2) t ht
  refine ⟨fun i => bound i (by omega) a (left_mem_Icc.2 a_nonpos), Pi.single 0 1,
    by norm_num [Fin.sum_univ_succ], ?_⟩
  calc _ = ‖φ 0 0 - φ 0 a‖ := by simp [timeScale, Pi.single_apply]
    _ ≤ η * (0 - a) := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t _ => (deriv 0 t).hasDerivWithinAt) (fun t ht => slow t (Ico_subset_Icc_self ht)) 0
        (right_mem_Icc.2 a_nonpos)
    _ ≤ 2 * (η / 2 ^ κ) := by grw [zero_sub, short, mul_div_left_comm]
    _ ≤ 4 ^ 16 * (η / 2 ^ κ) := by
        gcongr
        norm_num

end Khovanskii

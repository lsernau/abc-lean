import Lib.Complex.Holomorphic.Osgood
import Lib.Complex.Plurisubharmonic.SubMean

/-!
# The sub-mean value inequality on a disc

A subharmonic function is at the centre of a disc at most its mean over each circle. For `log |f|`
with `f` holomorphic this is Jensen's inequality (`AnalyticOnNhd.mul_log_norm_le_integral`).
As `log s ≤ s - 1`, the same holds for `|f| ^ p`, and by Fubini's theorem `|f| ^ p` is at the
centre at most its mean over the disc (`enorm_rpow_mul_measure_ball_le`). This
turns integral bounds into pointwise bounds in `Lib.Mass.Disc`. With a small `p` it shows that a
function that is nearly largest at the centre is small only on a small part of the disc
(`volume_norm_lt_le`, used in `New.Corollaries.Serre.SupMean`).
-/

open Filter Topology Set Metric MeasureTheory Real
open scoped ENNReal

namespace SeveralVariables

variable {f : ℂ → ℂ} {z : ℂ} {p r : ℝ}

/-- **Maximum modulus principle.** A function that is analytic on a closed disc and has norm at most
`C` on its boundary has norm at most `C` on the disc. -/
theorem norm_le_of_forall_mem_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {r : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) {C : ℝ}
    (h : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ C) : ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ C := fun _ hz ↦
  Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    ⟨hf.differentiableOn, by simpa using hf.continuousOn⟩ (by rwa [frontier_closedBall'])
    (subset_closure hz)

/-- **Jensen's inequality.** Let `H` be an analytic map from the closed unit disc to a normed space
with `H 0 ≠ 0`. Let `c > 0`, and let `g` be a continuous function with `c log |H| ≤ g` at the points
of the circle where `H` is not zero. Then `c log |H 0|` is at most the mean of `g`. -/
theorem _root_.AnalyticOnNhd.mul_log_norm_le_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {H : ℂ → F} (hH : AnalyticOnNhd ℂ H (closedBall 0 1)) (ne : H 0 ≠ 0)
    {c : ℝ} (hc : 0 < c) {g : Circle → ℝ} (hg : Continuous g)
    (le : ∀ z : Circle, H z ≠ 0 → c * Real.log ‖H z‖ ≤ g z) :
    c * Real.log ‖H 0‖ ≤ ∫ z, g z := by
  -- The function `u = log |H|`, with `log 0 = -∞`, is subharmonic.
  let u (t) := ENNReal.log ‖H t‖ₑ
  have hu : PlurisubharmonicOn u (closedBall 0 1) :=
    fun t ht ↦ plurisubharmonicAt_log_enorm (hH t ht)
  have majorant (z : Circle) : u z ≤ (g z / c : ℝ) := by
    obtain zero | ne := eq_or_ne (H z) 0
    · simp [u, zero]
    · simpa [u, ENNReal.log_enorm_of_ne_zero ne, le_div_iff₀' hc] using le z ne
  simpa [u, ENNReal.log_enorm_of_ne_zero ne, integral_div, le_div_iff₀' hc] using
    hu.le_integral (hg.div_const c) majorant

/-- If `H` is analytic on the closed unit disc and `p > 0`, including `p < 1`, then `|H 0| ^ p` is
at most the mean of `|H| ^ p` over the circle. -/
theorem _root_.AnalyticOnNhd.norm_rpow_le_integral {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (closedBall 0 1)) (hp : 0 < p) :
    ‖H 0‖ ^ p ≤ ∫ z : Circle, ‖H z‖ ^ p := by
  obtain zero | ne := eq_or_ne (H 0) 0
  · simpa [zero, hp.ne'] using integral_nonneg fun _ ↦ by positivity
  -- Let `s = |H / H 0| ^ p`. As `log s ≤ s - 1`, Jensen's inequality shows that its mean is at
  -- least `1`.
  let s (z : Circle) := ‖H z / H 0‖ ^ p
  have hs : Continuous s := hH.div_const.continuous_circle.norm.rpow_const fun _ ↦ .inr hp.le
  have majorant (z : Circle) (ne : H z / H 0 ≠ 0) : p * log ‖H z / H 0‖ ≤ s z - 1 := by
    grw [← log_le_sub_one_of_pos (by positivity), log_rpow (by positivity)]
  have jensen : p * log ‖H 0 / H 0‖ ≤ ∫ z, (s z - 1) :=
    hH.div_const.mul_log_norm_le_integral (by simp [ne]) hp (by fun_prop) majorant
  have mean : 1 ≤ ∫ z, s z := by simpa [ne, integral_sub hs.integrable_circle] using jensen
  simpa [s, ne, le_div_iff₀, div_rpow, integral_div, rpow_pos_of_pos] using mean

/-- **Sub-mean value inequality.** If `f` is holomorphic on a ball with centre `z` and `p > 0`, then
`|f z| ^ p` times the measure of the ball is at most the integral of `|f| ^ p` over the ball. -/
theorem enorm_rpow_mul_measure_ball_le (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball z r)) :
    ‖f z‖ₑ ^ p * volume (ball z r) ≤ ∫⁻ y in ball z r, ‖f y‖ₑ ^ p := by
  -- Take the mean over the circle about `z` through each point `z + w`. Let `G` be `|f| ^ p`,
  -- extended by zero. The maps `w ↦ z + w c` with `|c| = 1` preserve the measure.
  classical
  let G := (ball z r).piecewise (‖f ·‖ₑ ^ p) 0
  have hG : Measurable G := (ENNReal.continuous_rpow_const.comp_continuousOn
    hf.continuousOn.eNorm).measurable_piecewise continuousOn_const measurableSet_ball
  have circle (v) (hv : v ∈ ball 0 r) : ‖f z‖ₑ ^ p ≤ ∫⁻ c : Circle, G (z + v * c) := by
    have scaled : AnalyticOnNhd ℂ (fun t ↦ f (z + v * t)) (closedBall 0 1) := fun t ht ↦
      (hf.analyticOnNhd isOpen_ball _ (by simpa using mul_mem_ball hv ht)).comp (by fun_prop)
    calc _ = .ofReal (‖f (z + v * 0)‖ ^ p) := by simp [← ENNReal.ofReal_rpow_of_nonneg, hp.le]
      _ ≤ ∫⁻ c : Circle, ‖‖f (z + v * c)‖ ^ p‖ₑ := by
          grw [scaled.norm_rpow_le_integral hp, ofReal_le_eNorm, eNorm_integral_le_lintegral_eNorm]
      _ = _ := by simp [G, eNorm_rpow_of_nonneg, hp.le, mem_ball_zero_iff.1 hv]
  have moved (c : Circle) : ∫⁻ w, G (z + w * c) = ∫⁻ y in ball z r, ‖f y‖ₑ ^ p := by
    simpa [G, mul_comm, measurableSet_ball] using
      ((measurePreserving_add_left volume z).comp (rotation c).measurePreserving).lintegral_comp hG
  calc _ = ∫⁻ _ in ball (0 : ℂ) r, ‖f z‖ₑ ^ p := by simp
    _ ≤ ∫⁻ w in ball 0 r, ∫⁻ c : Circle, G (z + w * c) :=
        setLIntegral_mono' measurableSet_ball circle
    _ ≤ ∫⁻ w, ∫⁻ c : Circle, G (z + w * c) := setLIntegral_le_lintegral ..
    _ = ∫⁻ c : Circle, ∫⁻ w, G (z + w * c) := lintegral_lintegral_swap (by fun_prop)
    _ = _ := by simp [moved]

/-- A bound for the area of the set of small values. Let `f` be holomorphic on a disc with
`|f| ≤ 1`, and let `|f| ≥ exp (-ℓ)` at the centre, where `ℓ > 0`. For real `n > 0` the part of the
disc on which `|f| < exp (-n ℓ)` has at most `2 / n` times the area of the disc. -/
theorem volume_norm_lt_le (hf : DifferentiableOn ℂ f (ball z r)) (le : ∀ w ∈ ball z r, ‖f w‖ ≤ 1)
    {ℓ n : ℝ} (ℓ_pos : 0 < ℓ) (n_pos : 0 < n) (centre : exp (-ℓ) ≤ ‖f z‖) :
    volume ({w | ‖f w‖ < exp (-(n * ℓ))} ∩ ball z r) ≤ .ofReal (2 / n) * volume (ball z r) := by
  -- The function `G = |f| ^ (1 / (n ℓ))` is at most `1` on the disc `U` and at most `1 / 2` where
  -- `f` is small. Its mean is at least `G z ≥ 1 - 1 / n`.
  set U := ball z r
  let G (w) := ‖f w‖ₑ ^ (n * ℓ)⁻¹
  have G_eq (w) : G w = .ofReal (‖f w‖ ^ (n * ℓ)⁻¹) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm]
  have le_one (w) (hw : w ∈ U) : G w ≤ 1 := by grw [G_eq, le w hw, one_rpow, ENNReal.ofReal_one]
  have le_half : {w | ‖f w‖ < exp (-(n * ℓ))} ⊆ {w | G w + 2⁻¹ ≤ 1} := fun w hw ↦ by
    -- Here `G w ≤ exp (-1) ≤ 1 / 2`.
    grw [mem_ofPred, G_eq, hw.out, ← exp_mul, neg_mul, mul_inv_cancel₀ (by positivity), exp_neg,
      ← exp_one_gt_two]
    simp [ENNReal.inv_two_add_inv_two]
  have large : 1 ≤ G z + .ofReal n⁻¹ := by
    -- At the centre, `G z ≥ exp (-1 / n)`.
    grw [G_eq, ← centre, ← exp_mul, ← add_one_le_exp, ← ENNReal.ofReal_add_le]
    simp [field]
  have mean : G z * volume U ≤ ∫⁻ w in U, G w := enorm_rpow_mul_measure_ball_le (by positivity) hf
  -- Add `G z` times the area of the disc to both sides, and use Markov's inequality for `1 - G`.
  rw [div_eq_mul_inv, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, mul_assoc,
    ← ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.le_of_add_le_add_left (a := G z * volume U) (by finiteness) ?_
  calc _ ≤ (∫⁻ w in U, G w) + 2⁻¹ * volume.restrict U {w | G w + 2⁻¹ ≤ 1} := by
        grw [mean, le_half, Measure.restrict_apply' measurableSet_ball]
    _ ≤ ∫⁻ _ in U, 1 := lintegral_add_mul_meas_add_le_le_lintegral
        (ae_restrict_of_forall_mem measurableSet_ball le_one) aemeasurable_const _
    _ ≤ _ := by grw [setLIntegral_one, ← add_mul, ← large, one_mul]

end SeveralVariables

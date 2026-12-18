import Lib.Analysis.Mellin.Laplace

/-!
# Smooth means and a Tauberian theorem for the Laplace transform

This file recovers the mean value of a function at infinity from a pole of its Laplace transform. A
function `w` on `(0, ∞)` with real or complex values has the *smooth mean* `c` if its dilates
`x ↦ w (T x)` tend to the constant `c` as distributions when `T → ∞` (`HasSmoothMean`).

Let the Laplace transform `F` of `f` converge absolutely for `re s > re ρ` and be
`O((re s - re ρ)⁻²)` near the boundary line. If `(s - ρ) F s` tends to `c` as `s → ρ` from the
right, that is, within the half plane `re s > re ρ`, then `f u * exp (-ρ u)` has the smooth mean `c`
(`HasTemperedLaplace.hasSmoothMean`). Indeed,
on the line `re s = 1` the transforms of its dilates are `O(|s|)` and tend to the transform of the
constant `c`. By Parseval's formula the integral against a test function is an integral of the
transform over this line, so dominated convergence applies. `Lib.LFunction.Artin.OneSidedBound` uses
the theorem for the error term in a count of primes.

Reference: Pilipović, Vindas, Multidimensional Tauberian theorems for vector-valued distributions,
arXiv 1304.4291, §7.2, Cor. 7.2; Vladimirov, Drozhzhinov, Zavialov, Tauberian Theorems for
Generalized Functions, 1988.
-/

open Complex Filter FourierTransform MeasureTheory Set Topology
open scoped ContDiff Distributions Real SchwartzMap

/-- `w` has the smooth mean `c` if its dilates `x ↦ w (T x)` tend to the constant `c` as
distributions on `(0, ∞)`: for every test function `p` (smooth, with compact support in `(0, ∞)`)
the integrals `∫ p x * w (T x) dx` exist for all `T > 0` and tend to `c` times `∫ p x dx`. For
example, the unbounded function `c + u * exp (i u)` has the smooth mean `c`. -/
def HasSmoothMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : ℝ → E) (c : E) : Prop :=
  ∀ p : 𝓓(⟨Ioi 0, isOpen_Ioi⟩, ℝ), (∀ T > 0, Integrable fun x => p x • w (T * x)) ∧
    Tendsto (fun T => ∫ x, p x • w (T * x)) atTop (𝓝 ((∫ x, p x) • c))

namespace HasSmoothMean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {w w' : ℝ → E} {c c' : E}

/-- Smooth means add up. -/
theorem add (hw : HasSmoothMean w c) (hw' : HasSmoothMean w' c') :
    HasSmoothMean (fun u => w u + w' u) (c + c') := by
  intro p
  obtain ⟨integrable, limit⟩ := hw p
  obtain ⟨integrable', limit'⟩ := hw' p
  simp only [smul_add]
  refine ⟨fun T pos => (integrable T pos).add (integrable' T pos), (limit.add limit').congr' ?_⟩
  exact (eventually_gt_atTop 0).mono fun T pos =>
    (integral_add (integrable T pos) (integrable' T pos)).symm

/-- A continuous linear map `L` keeps smooth means: if `w` has the smooth mean `c`, then `L ∘ w` has
the smooth mean `L c`. -/
theorem map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) (hw : HasSmoothMean w c) :
    HasSmoothMean (fun u => L (w u)) (L c) := by
  intro p
  obtain ⟨integrable, limit⟩ := hw p
  simp only [← map_smul]
  refine ⟨fun T pos => L.integrable_comp (integrable T pos),
    ((L.continuous.tendsto _).comp limit).congr' ?_⟩
  exact (eventually_gt_atTop 0).mono fun T pos => (L.integral_comp_comm (integrable T pos)).symm

end HasSmoothMean

/-! ### The Tauberian theorem -/

/-- **Parseval's formula for the Laplace transform.** For a test function `p` on `(0, ∞)` there is a
Schwartz function `P` with the following property. If the Laplace integral of `w` converges
absolutely to `F` on the line `re s = 1`, then `p w` is integrable, with the integral
`∫ F (1 + 2 π i t) * P t dt`. -/
theorem exists_integral_smul_eq_integral_laplace (p : 𝓓(⟨Ioi 0, isOpen_Ioi⟩, ℝ)) :
    ∃ P : 𝓢(ℝ, ℂ), ∀ {w : ℝ → ℂ} {F : ℂ → ℂ},
      (∀ s : ℂ, s.re = 1 → HasLaplace w s (F s)) →
      Integrable (fun x => p x • w x) ∧
        ∫ x, p x • w x = ∫ t : ℝ, F (1 + 2 * π * t * I) * P t := by
  -- Write `p x * exp x` as the Fourier transform of `P`. Move the transform to the other factor.
  obtain ⟨P, inversion⟩ : ∃ P : 𝓢(ℝ, ℂ), ∀ x, 𝓕 P x = p x • exp x :=
    have smooth : ContDiff ℝ ∞ fun x : ℝ => p x • exp x := p.contDiff.smul ofRealCLM.contDiff.cexp
    ⟨𝓕⁻ (p.hasCompactSupport.smul_right.toSchwartzMap smooth), by simp⟩
  refine ⟨P, fun {w F} transform => ?_⟩
  have converges := (transform 1 rfl).1
  have integrand (x : ℝ) : p x • w x = w x * exp (-(1 * x)) * 𝓕 P x := by
    simp [inversion, exp_neg, field]
  have fourier (t : ℝ) : ∫ x in Ioi 0, 𝐞 (-innerₗ ℝ x t) • (w x * exp (-(1 * x))) =
      F (1 + 2 * π * t * I) := by
    rw [← (transform _ (by simp)).2, laplace]
    congr! 2 with x
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_left_comm, ← exp_add]
    push_cast [innerₗ_apply_apply, Real.inner_apply]
    ring_nf
  -- As `p` vanishes off `(0, ∞)`, the integral may be taken over this half line.
  have zero (x) (hx : x ∉ Ioi 0) : p x • w x = 0 := by simp [p.zero_on_compl hx]
  rw [← integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 zero),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  simp only [integrand]
  refine ⟨converges.mul_bdd (by fun_prop) (.of_forall ((𝓕 P).norm_le_seminorm ℝ)), .symm ?_⟩
  simpa only [fourier, VectorFourier.fourierIntegral, flip_innerₗ] using!
    VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (ν := volume)
      Real.continuous_fourierChar (by fun_prop) converges P.integrable

section Tauberian

variable {f : ℝ → ℂ} {ρ c : ℂ} (hf : HasTemperedLaplace f ρ.re)
  (residue : Tendsto (fun s => (s - ρ) * laplace f s) (𝓝[{s | ρ.re < s.re}] ρ) (𝓝 c))
include residue

/-- Let `F` be the transform of `f`, and let `(s - ρ) F s` tend to `c` as `s → ρ` from the right.
For `re s > 0` the transforms `F (ρ + s / T) / T` of the dilates of `f u * exp (-ρ u)` tend to
`c / s`, the transform of the constant `c`. -/
theorem tendsto_laplace_dilate {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun T : ℝ => laplace f (ρ + s / T) / T) atTop (𝓝 (c / s)) := by
  have approach : Tendsto (fun T : ℝ => ρ + s / T) atTop (𝓝[{s | ρ.re < s.re}] ρ) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using! (tendsto_inv_atTop_zero.ofReal.const_mul s).const_add ρ,
        (eventually_gt_atTop 0).mono fun T pos => by simp [hs, pos]⟩
  refine ((residue.comp approach).div_const s).congr fun T => ?_
  simp only [Function.comp_apply, add_sub_cancel_left]
  field [ne_zero_of_re_pos hs]

include hf

/-- Let the transform `F` of `f` be `O((re s - re ρ)⁻²)` near the line `re s = re ρ`, and let
`(s - ρ) F s` have a limit as `s → ρ` from the right. Then `F (ρ + z)` is `O(|z| / (re z)²)` for
`0 < re z ≤ 1`. -/
theorem HasTemperedLaplace.exists_norm_laplace_le :
    ∃ M, ∀ z : ℂ, z.re ∈ Ioc 0 1 → ‖laplace f (ρ + z)‖ * z.re ^ 2 ≤ M * ‖z‖ := by
  -- For `|z|` below some `r` the limit bounds `z F (ρ + z)`. For larger `z` use the hypothesis.
  obtain ⟨A, bound⟩ := hf.exists_bound
  obtain ⟨r, r_pos, near⟩ :=
    Metric.mem_nhdsWithin_iff.1 (residue.norm.eventually_le_const (lt_add_one _))
  refine ⟨max (‖c‖ + 1) (|A| / r), fun z ⟨pos, le_one⟩ => ?_⟩
  set F := laplace f (ρ + z)
  obtain small | large := lt_or_ge ‖z‖ r
  · have le : ‖z‖ * ‖F‖ ≤ ‖c‖ + 1 := by simpa using @near (ρ + z) ⟨by simpa, by simpa⟩
    calc ‖F‖ * z.re ^ 2 ≤ ‖z‖ * ‖F‖ * ‖z‖ := by grw [re_le_norm z, sq, ← mul_assoc, mul_comm ‖F‖]
      _ ≤ _ := by grw [le, ← le_max_left]
  · calc ‖F‖ * z.re ^ 2 ≤ A := by simpa using bound (ρ + z) (by simp [pos, le_one])
      _ ≤ _ := by grw [← le_max_right, ← large, div_mul_cancel₀ _ r_pos.ne', ← le_abs_self]

/-- **A Tauberian theorem: the mean is the residue.** Let the Laplace transform `F` of `f` converge
absolutely for `re s > re ρ` and be `O((re s - re ρ)⁻²)` near the line `re s = re ρ`. If
`(s - ρ) F s` tends to `c` as `s → ρ` within the half plane `re s > re ρ`, then
`f u * exp (-ρ u)` has the smooth mean `c`: its dilates tend to this constant as distributions
(`HasSmoothMean`). -/
theorem HasTemperedLaplace.hasSmoothMean : HasSmoothMean (fun u => f u * exp (-(ρ * u))) c := by
  -- By Parseval's formula both sides are integrals of transforms over the points `s t` of a line.
  intro p
  obtain ⟨P, parseval⟩ := exists_integral_smul_eq_integral_laplace p
  let w (u : ℝ) := f u * exp (-(ρ * u))
  let s (t : ℝ) : ℂ := 1 + 2 * π * t * I
  have dilate (T : ℝ) (pos : 0 < T) : Integrable (fun x => p x • w (T * x)) ∧
      ∫ x, p x • w (T * x) = ∫ t, laplace f (ρ + s t / T) / T * P t :=
    parseval (F := fun z => laplace f (ρ + z / T) / T) fun z hz =>
      laplace_dilate pos (hf.converges _ (by simp [hz, pos]))
  have const : (∫ x, p x) • c = ∫ t, c / s t * P t := by
    simpa [integral_mul_const, integral_complex_ofReal] using
      (parseval fun z hz => laplace_const_mul_exp (ρ := 0) c (by simp [hz])).2
  refine ⟨fun T pos => (dilate T pos).1, ?_⟩
  rw [const, tendsto_congr' ((eventually_gt_atTop 0).mono fun T pos => (dilate T pos).2)]
  -- Pass to the limit under the integral. The transforms are `O(|s t|)`, and `P` decays rapidly.
  obtain ⟨M, bound⟩ := hf.exists_norm_laplace_le residue
  have moment : Integrable fun t => s t • P t := by
    rw [← SchwartzMap.smulLeftCLM_apply (by fun_prop)]
    exact SchwartzMap.integrable _
  refine tendsto_integral_filter_of_dominated_convergence (fun t => M * ‖s t • P t‖) ?measurable
    ?dominated (moment.norm.const_mul M) (.of_forall fun t => ?limit)
  case measurable =>
    filter_upwards [eventually_gt_atTop 0] with T pos
    have : Continuous fun t => laplace f (ρ + s t / T) :=
      hf.analyticOnNhd.continuousOn.comp_continuous (by fun_prop) (by simp [s, pos])
    fun_prop
  case dominated =>
    refine (eventually_ge_atTop 1).mono fun T hT => .of_forall fun t => ?_
    -- Apply the bound at `z = s t / T`, whose real part is `1 / T`, and multiply by `T`.
    have pos : 0 < T := by positivity
    have le : ‖laplace f (ρ + s t / T) / T‖ ≤ M * ‖s t‖ := by
      simpa [s, field, abs_of_pos pos] using bound (s t / T) (by simp [s, inv_le_one₀, *])
    grw [norm_mul, le, norm_smul, mul_assoc]
  case limit => exact (tendsto_laplace_dilate residue (by simp [s])).mul_const _

end Tauberian

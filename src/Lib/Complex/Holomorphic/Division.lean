import Lib.Complex.Holomorphic.Osgood

/-!
# Hadamard's lemma

This file divides the increment `f z - f c` of a holomorphic map by `z - c`, with a quotient that is
holomorphic in `(c, z)`. Here `f` is a holomorphic map near a convex set `Ω` of a
finite-dimensional complex normed space `E` to a Banach space `W`.

The quotient is the mean derivative `meanFDeriv f c z`, the mean of the derivative of `f` over the
segment from `c` to `z`. It is a linear map `H : E → W`, and `f z = f c + H (z - c)` by the
fundamental theorem of calculus (`eq_add_meanFDeriv`). As an integral with parameters it is
holomorphic in `(c, z)` (`analyticOnNhd_meanFDeriv`). The lemma is used for the division of
functions of polynomial growth, in `Lib.Automorphic.Wronskian.Division`.
-/

open AffineMap MeasureTheory Metric Set

namespace SeveralVariables

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
  {Ω : Set E} {f : E → W} {c z : E}

variable (f c z) in
/-- The mean derivative: the mean of the derivative of `f` over the segment from `c` to `z`. It is
the quotient of `f z - f c` by `z - c` in Hadamard's lemma. -/
noncomputable def meanFDeriv : E →L[ℂ] W := ∫ t in (0 : ℝ)..1, fderiv ℂ f (lineMap c z t)

/-- A bound for the derivative on the segment from `c` to `z` is a bound for the mean derivative. -/
theorem norm_meanFDeriv_le {C : ℝ} (le : ∀ x ∈ segment ℝ c z, ‖fderiv ℂ f x‖ ≤ C) :
    ‖meanFDeriv f c z‖ ≤ C := by
  simpa using! intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
    (b := 1) fun t ht ↦ le _ ((segment_eq_image_lineMap ..).ge ⟨t, by grind, rfl⟩)

variable [CompleteSpace W] (convex : Convex ℝ Ω) (hf : AnalyticOnNhd ℂ f Ω)
include convex hf

/-- The mean derivative of a holomorphic map on a convex set is holomorphic in the pair of end
points of the segment. -/
theorem analyticOnNhd_meanFDeriv [FiniteDimensional ℂ E] :
    AnalyticOnNhd ℂ (meanFDeriv f).uncurry (Ω ×ˢ Ω) := by
  -- It is the integral over `t ∈ [0, 1]` of `f' (c + t (z - c))`, which is analytic in `(c, z, t)`.
  intro (c, z) ⟨hc, hz⟩
  let γ : (E × E) × ℂ → E := fun ((c, z), t) ↦ lineMap c z t
  have analytic (t : ℝ) (ht : t ∈ uIcc 0 1) : AnalyticAt ℂ (fderiv ℂ f ∘ γ) ((c, z), t) :=
    (hf.fderiv _
      (by simpa [γ, lineMap_apply] using convex.lineMap_mem hc hz (by simpa using ht))).comp
      (ContDiffAt.analyticAt (by fun_prop))
  simpa [γ, lineMap_apply] using! analyticAt_intervalIntegral Complex.continuous_ofReal analytic

/-- **Hadamard's lemma.** For a holomorphic map on a convex set, `f z - f c` is the mean derivative
between `c` and `z` applied to `z - c`. -/
theorem eq_add_meanFDeriv (hc : c ∈ Ω) (hz : z ∈ Ω) :
    f z = f c + meanFDeriv f c z (z - c) := by
  -- The fundamental theorem of calculus along the segment `γ` from `c` to `z`.
  let γ : ℝ → E := lineMap c z
  have mem (t) (ht : t ∈ uIcc 0 1) : γ t ∈ Ω := convex.lineMap_mem hc hz (by simpa using ht)
  have derivative (t) (ht : t ∈ uIcc 0 1) : HasDerivAt (f ∘ γ) (fderiv ℂ f (γ t) (z - c)) t :=
    ((hf _ (mem t ht)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      hasDerivAt_lineMap
  have continuous : ContinuousOn (fun t ↦ fderiv ℂ f (γ t)) (uIcc 0 1) :=
    hf.fderiv.continuousOn.comp (by fun_prop) mem
  rw [meanFDeriv, ContinuousLinearMap.intervalIntegral_apply continuous.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt derivative
      (continuous.clm_apply continuousOn_const).intervalIntegrable]
  simp [γ]

end SeveralVariables


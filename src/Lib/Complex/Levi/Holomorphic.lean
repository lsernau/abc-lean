import Lib.Complex.Levi.Calculus

/-!
# Levi forms of functions built from holomorphic maps

This file computes the Levi form (complex Hessian) `leviFormDiag φ z v` of the standard real
functions `φ` built from a holomorphic map `f` on a complex normed space `E`.

For `f` with values in a Hilbert space `F`, the Levi form of `‖f‖²` on `v` is `‖df (v)‖²`
(`leviFormDiag_norm_sq`). A harmonic function of one complex variable has Levi form zero, hence so
has `log |f|` off the zeros of a complex valued `f` (`leviFormDiag_log_norm`). The formulas are used
for the basic examples of plurisubharmonic functions. If `dψ (w) = dφ (i w)` for real functions `φ`,
`ψ`, then `φ - i ψ` is complex differentiable (`HasFDerivAt.differentiableAt_sub_I_mul`).
-/

open Complex Filter Topology InnerProductSpace Laplacian

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {z : E}

theorem _root_.AnalyticAt.contDiffAt_log_norm {f : E → ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ Real.log ‖f y‖) z :=
  ((hf.contDiffAt.restrict_scalars ℝ).norm ℂ hz).log (norm_ne_zero_iff.2 hz)

omit [CompleteSpace F] in
/-- On a complex inner product space, the Levi form of `x ↦ ‖x‖²` on the vector `u` is `‖u‖²`, at
every point. -/
theorem leviFormDiag_norm_sq_id (w u : F) : leviFormDiag (fun x : F ↦ ‖x‖ ^ 2) w u = ‖u‖ ^ 2 := by
  -- `‖x‖² = A x x / 2` for `A` twice the real inner product.
  let := InnerProductSpace.rclikeToReal ℂ F
  let A : F →L[ℝ] F →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have diag (v : F) : A v v = 2 * ‖v‖ ^ 2 := congrArg (2 * ·) (real_inner_self_eq_norm_sq v)
  have levi : leviFormDiag (fun x : F ↦ ‖x‖ ^ 2) w u = (2 * ‖u‖ ^ 2 + 2 * ‖u‖ ^ 2) / 4 := by
    simpa [diag, norm_smul] using leviFormDiag_quadratic 0 0 A 0 w u
  linarith

/-- For a holomorphic map `f` to a Hilbert space, the Levi form of `‖f‖²` on `v` is `‖df (v)‖²`. -/
theorem leviFormDiag_norm_sq {f : E → F} (hf : AnalyticAt ℂ f z) (v : E) :
    leviFormDiag (fun y ↦ ‖f y‖ ^ 2) z v = ‖fderiv ℂ f z v‖ ^ 2 :=
  (leviFormDiag_comp_right (contDiff_norm_sq ℂ).contDiffAt hf v).trans (leviFormDiag_norm_sq_id _ _)

/-- A harmonic function of one complex variable has Levi form zero. -/
theorem _root_.InnerProductSpace.HarmonicAt.leviFormDiag_eq_zero {h : ℂ → ℝ} {t : ℂ}
    (hh : HarmonicAt h t) (c : ℂ) : leviFormDiag h t c = 0 := by
  have laplacian : leviFormDiag h t 1 = 4⁻¹ * Δ h t := by
    simp [leviFormDiag_apply, laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
      -smul_add]
  simpa [laplacian, hh.2.eq_of_nhds] using leviFormDiag_smul_right h t c 1

/-- Off the zeros of a holomorphic function `f`, the function `log |f|` has Levi form zero. -/
theorem leviFormDiag_log_norm {f : E → ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) (v : E) :
    leviFormDiag (fun y ↦ Real.log ‖f y‖) z v = 0 :=
  have harmonic : HarmonicAt (Real.log ‖·‖) (f z) := analyticAt_id.harmonicAt_log_norm hz
  (leviFormDiag_comp_right harmonic.1 hf v).trans (harmonic.leviFormDiag_eq_zero _)

/-- **Cauchy–Riemann equations.** If `-ψ` is conjugate to `φ` at `z`, that is `dψ (w) = dφ (i w)`,
then `φ - i ψ` is complex differentiable at `z`. -/
theorem _root_.HasFDerivAt.differentiableAt_sub_I_mul {φ ψ : E → ℝ} {θ θ' : E →L[ℝ] ℝ}
    (hφ : HasFDerivAt φ θ z) (hψ : HasFDerivAt ψ θ' z) (conjugate : ∀ w, θ' w = θ (I • w)) :
    DifferentiableAt ℂ (fun y ↦ φ y - I * ψ y) z := by
  -- The derivative `θ w - i θ (i w)` is complex linear.
  have real := (ofRealCLM.hasFDerivAt.comp z hφ).sub ((ofRealCLM.hasFDerivAt.comp z hψ).const_mul I)
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := StrongDual.extendRCLike θ) real
    (by ext w; simp [conjugate, StrongDual.extendRCLike_apply])).differentiableAt

end SeveralVariables

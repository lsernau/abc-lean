import Mathlib

/-!
# The Levi form

This file defines the Levi form, or complex Hessian, of a function `φ` on a complex normed space
`E`, with values in `ℝ` or another real normed space. In coordinates its value at the point `z` on
the vector `v` is `∑ j k, (∂²φ / ∂z_j ∂z̄_k) v_j v̄_k`. The definition `leviFormDiag φ z v` uses no
coordinates: it is a quarter of the Laplacian of `φ` along the complex line through `z` in the
direction `v`. It is a real quadratic form in `v`, written with the real second derivative of `φ`.

Its rules of calculus are in `Lib.Complex.Levi.Calculus`. Plurisubharmonic functions are defined by
its sign in `Lib.Complex.Plurisubharmonic.Defs`.

Reference: Demailly, Complex analytic and differential geometry, 2012, I 5.10.
-/

open Complex

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The Levi form (complex Hessian) of `φ` at the point `z`, as a real quadratic form: a quarter of
the sum of the real Hessian and of its rotation by `I`. For `φ` of class `C²` its value on `v` is a
quarter of the Laplacian of `t ↦ φ (z + t • v)` at `t = 0`. For example, the Levi form of `|z|²` on
`ℂ` is `|v|²`. It is `0` if `fderiv ℝ φ` is not differentiable at `z`. -/
noncomputable def leviFormDiag (φ : E → F) (z : E) : QuadraticMap ℝ E F :=
  let H := LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ φ) z).toLinearMap₁₂
  (4⁻¹ : ℝ) • (H + H.comp (I • .id))

theorem leviFormDiag_apply (φ : E → F) (z v : E) : leviFormDiag φ z v =
    (4⁻¹ : ℝ) • (fderiv ℝ (fderiv ℝ φ) z v v + fderiv ℝ (fderiv ℝ φ) z (I • v) (I • v)) := rfl

end SeveralVariables

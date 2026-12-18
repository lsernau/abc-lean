import Lib.Complex.Levi.Basic

/-!
# Calculus of the Levi form

This file proves the rules for computing with the Levi form (complex Hessian) of real functions `φ`,
`ψ` of class `C²` on a complex normed space `E`. Here `leviFormDiag φ z v` is a quarter of the
Laplacian of `t ↦ φ (z + t • v)` at `t = 0`.

Multiplying `v` by a complex number `c` multiplies it by `|c|²`, and it is linear in `φ`. The chain
rule for second derivatives gives the Levi form of `χ ∘ φ` for a real function `χ`
(`leviFormDiag_comp_left`), and shows that the Levi form commutes with pullback by holomorphic maps
(`leviFormDiag_comp_right`). It is at least `0` at a local minimum
(`leviFormDiag_nonneg_of_isLocalMin`). On real analytic functions the operators
`φ ↦ leviFormDiag φ · v` commute (`leviFormDiag_comm`). These rules underlie the files on
plurisubharmonic functions and on the curvature of metrics.

Reference: Demailly, Complex analytic and differential geometry, 2012, I 5.10, 5.11.
-/

open Complex Filter Topology

section

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {f : V → W} {z : V}

theorem ContDiffAt.differentiableAt_fderiv (hf : ContDiffAt 𝕜 2 f z) :
    DifferentiableAt 𝕜 (fderiv 𝕜 f) z :=
  (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero

/-- For `f` of class `C²`, the derivative in the direction `v` of the derivative in the direction
`w` is the second derivative evaluated at `(v, w)`. -/
theorem ContDiffAt.fderiv_directional (hf : ContDiffAt 𝕜 2 f z) (v w : V) :
    fderiv 𝕜 (fun y ↦ fderiv 𝕜 f y w) z v = fderiv 𝕜 (fderiv 𝕜 f) z v w := by
  simp [fderiv_clm_apply hf.differentiableAt_fderiv]

/-- The chain rule for second derivatives of `C²` maps:
`D²(f ∘ g) (v, w) = Df (D²g (v, w)) + D²f (Dg v, Dg w)`. -/
theorem ContDiffAt.fderiv_fderiv_comp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {g : X → V} {x : X} (hf : ContDiffAt 𝕜 2 f (g x)) (hg : ContDiffAt 𝕜 2 g x) (v w : X) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ g)) x v w = fderiv 𝕜 f (g x) (fderiv 𝕜 (fderiv 𝕜 g) x v w) +
      fderiv 𝕜 (fderiv 𝕜 f) (g x) (fderiv 𝕜 g x v) (fderiv 𝕜 g x w) := by
  have hchain : fderiv 𝕜 (f ∘ g) =ᶠ[𝓝 x] fun y ↦ (fderiv 𝕜 f ∘ g) y ∘L fderiv 𝕜 g y := by
    filter_upwards [hg.continuousAt.eventually (hf.eventually (by simp)),
      hg.eventually (by simp)] with y hfy hgy
    exact fderiv_comp y (hfy.differentiableAt two_ne_zero) (hgy.differentiableAt two_ne_zero)
  have hdg := hg.differentiableAt two_ne_zero
  rw [hchain.fderiv_eq, fderiv_clm_comp (hf.differentiableAt_fderiv.comp x hdg)
    hg.differentiableAt_fderiv, fderiv_comp x hf.differentiableAt_fderiv hdg]
  simp

end

namespace SeveralVariables

variable {E E' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {F : E → X} {φ ψ : E → ℝ} {z : E}

/-! ### Dependence on the vector -/

/-- Multiplying the vector by a complex number `c` multiplies the Levi form by `|c|²`. -/
theorem leviFormDiag_smul_right (φ : E → ℝ) (z : E) (c : ℂ) (v : E) :
    leviFormDiag φ z (c • v) = ‖c‖ ^ 2 * leviFormDiag φ z v := by
  -- Write `c v` and `i c v` as real combinations of `v` and `i v`. The mixed terms cancel.
  have expand (w : E) : c • w = c.re • w + c.im • I • w := by
    rw [← coe_smul, ← coe_smul, smul_smul, ← add_smul, re_add_im]
  rw [leviFormDiag_apply, smul_comm I c, expand, expand, Complex.sq_norm, normSq_apply]
  simp [leviFormDiag_apply, smul_smul I I]
  ring

/-! ### Dependence on the function -/

/-- The Levi form at `z` depends only on the values of the function near `z`. -/
theorem leviFormDiag_congr (h : φ =ᶠ[𝓝 z] ψ) (v : E) : leviFormDiag φ z v = leviFormDiag ψ z v := by
  simp only [leviFormDiag_apply, h.fderiv.fderiv_eq]

@[simp] theorem leviFormDiag_const (c : ℝ) (z v : E) : leviFormDiag (fun _ ↦ c) z v = 0 := by
  simp [leviFormDiag_apply]

@[simp] theorem leviFormDiag_add_const (φ : E → ℝ) (c : ℝ) (z v : E) :
    leviFormDiag (fun y ↦ φ y + c) z v = leviFormDiag φ z v := by
  simp only [leviFormDiag_apply,
    funext fun y ↦ fderiv_add_const (𝕜 := ℝ) (f := φ) (x := y) c]

/-- The Levi form commutes with translations. -/
theorem leviFormDiag_comp_add_right (φ : E → ℝ) (a z : E) :
    leviFormDiag (fun y ↦ φ (y + a)) z = leviFormDiag φ (z + a) := by
  simp [leviFormDiag, ← fderiv_comp_add_right]

/-- The Levi form commutes with real linear maps of the values. -/
theorem leviFormDiag_clm_comp (ℓ : X →L[ℝ] Y) (hF : ContDiffAt ℝ 2 F z) (v) :
    leviFormDiag (ℓ ∘ F) z v = ℓ (leviFormDiag F z v) := by
  have linear : fderiv ℝ ℓ = fun _ ↦ ℓ := funext fun _ ↦ ℓ.fderiv
  simp [leviFormDiag_apply, ℓ.contDiff.contDiffAt.fderiv_fderiv_comp_apply hF, linear]

theorem leviFormDiag_add (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) (v : E) :
    leviFormDiag (fun y ↦ φ y + ψ y) z v = leviFormDiag φ z v + leviFormDiag ψ z v := by
  -- Near `z` the first derivative is additive, so at `z` the second one is.
  have first : fderiv ℝ (fun y ↦ φ y + ψ y) =ᶠ[𝓝 z] fderiv ℝ φ + fderiv ℝ ψ := by
    filter_upwards [hφ.eventually (by simp), hψ.eventually (by simp)] with y hφy hψy
    exact fderiv_add (hφy.differentiableAt two_ne_zero) (hψy.differentiableAt two_ne_zero)
  simp [leviFormDiag_apply, first.fderiv_eq,
    fderiv_add hφ.differentiableAt_fderiv hψ.differentiableAt_fderiv]
  ring

theorem leviFormDiag_sub (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) (v : E) :
    leviFormDiag (fun y ↦ φ y - ψ y) z v = leviFormDiag φ z v - leviFormDiag ψ z v := by
  rw [eq_sub_iff_add_eq, ← leviFormDiag_add (hφ.sub hψ) hψ]
  simp only [sub_add_cancel]

theorem leviFormDiag_const_mul (c : ℝ) (φ : E → ℝ) (z v : E) :
    leviFormDiag (fun y ↦ c * φ y) z v = c * leviFormDiag φ z v := by
  change leviFormDiag (c • φ) z v = c * leviFormDiag φ z v
  simp only [leviFormDiag_apply, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul]
  ring

/-- The Levi form of a real quadratic polynomial does not depend on the point. -/
theorem leviFormDiag_quadratic (c : ℝ) (g : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ) (a z v : E) :
    leviFormDiag (fun y ↦ c + g (y - a) + A (y - a) (y - a) / 2) z v =
      (A v v + A (I • v) (I • v)) / 4 := by
  -- Differentiating twice along `v` gives `A v v`.
  simp (disch := fun_prop) [leviFormDiag_apply, ← ContDiffAt.fderiv_directional, fderiv_fun_add,
    fderiv_fun_sub, fderiv_clm_apply, div_eq_inv_mul, fderiv_const_mul]
  ring

/-! ### Chain rules -/

/-- For `χ : ℝ → ℝ` and `φ` of class `C²`, the Levi form of `χ ∘ φ` on `v` is
`χ' (φ) * leviFormDiag φ z v + χ'' (φ) * |∂φ (v)|²`, where `|∂φ (v)|² = (dφ (v)² + dφ (i v)²) /
4`. -/
theorem leviFormDiag_comp_left {χ : ℝ → ℝ} (hχ : ContDiffAt ℝ 2 χ (φ z)) (hφ : ContDiffAt ℝ 2 φ z)
    (v : E) :
    leviFormDiag (fun y ↦ χ (φ y)) z v = deriv χ (φ z) * leviFormDiag φ z v +
      deriv (deriv χ) (φ z) * (fderiv ℝ φ z v ^ 2 + fderiv ℝ φ z (I • v) ^ 2) / 4 := by
  have second (a b : ℝ) : fderiv ℝ (fderiv ℝ χ) (φ z) a b = deriv (deriv χ) (φ z) * a * b := by
    rw [← hχ.fderiv_directional]
    simp
    ring
  rw [← Function.comp_def χ φ]
  simp only [leviFormDiag_apply, hχ.fderiv_fderiv_comp_apply hφ, second,
    fderiv_eq_deriv_mul]
  ring

/-- For `φ` of class `C²` and `g` analytic, the Levi form of `φ ∘ g` at `z` on `v` is the Levi form
of `φ` at `g z` on the image of `v` under the derivative of `g`. -/
theorem leviFormDiag_comp_right [CompleteSpace E] {g : E' → E} {z : E'}
    (hφ : ContDiffAt ℝ 2 φ (g z)) (hg : AnalyticAt ℂ g z) (v : E') :
    leviFormDiag (φ ∘ g) z v = leviFormDiag φ (g z) (fderiv ℂ g z v) := by
  -- The second derivative of `g` is complex bilinear, so its two terms in the chain rule cancel.
  replace hg : ContDiffAt ℂ 2 g z := hg.contDiffAt
  have first (u : E') : fderiv ℝ g z u = fderiv ℂ g z u := by
    simp [(hg.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ]
  have second (u : E') : fderiv ℝ (fderiv ℝ g) z u u = fderiv ℂ (fderiv ℂ g) z u u := by
    simpa [iteratedFDeriv_two_apply] using
      congr($(hg.restrictScalars_iteratedFDeriv (𝕜 := ℝ) (n := 2)) ![u, u]).symm
  have cancel : fderiv ℝ (fderiv ℝ g) z (I • v) (I • v) = -fderiv ℝ (fderiv ℝ g) z v v := by
    simp [second, smul_smul]
  simp only [leviFormDiag_apply, hφ.fderiv_fderiv_comp_apply (hg.restrict_scalars ℝ),
    cancel, first, (fderiv ℂ g z).map_smul, map_neg]
  ring

/-- The Levi form of a `C²` function `φ` at `z` on `v` is the Levi form of `t ↦ φ (z + t • v)` at
`0` on the vector `1`. -/
theorem leviFormDiag_comp_line [CompleteSpace E] (hφ : ContDiffAt ℝ 2 φ z) (v : E) :
    leviFormDiag (fun t : ℂ ↦ φ (z + t • v)) 0 1 = leviFormDiag φ z v := by
  let line (t : ℂ) := z + t • v
  have pullback : leviFormDiag (φ ∘ line) 0 1 = leviFormDiag φ (line 0) (fderiv ℂ line 0 1) :=
    leviFormDiag_comp_right (by simpa [line]) (by fun_prop) 1
  exact pullback.trans (by simp [line, deriv_smul_const])

/-! ### The Levi form as an operator -/

section Operator

open scoped ContDiff

variable (hF : ContDiffAt ℝ ω F z)
include hF

/-- The Levi form of an analytic map, on a fixed vector, depends analytically on the point. -/
theorem contDiffAt_leviFormDiag (v) : ContDiffAt ℝ ω (leviFormDiag F · v) z := by
  -- It is a combination of values of the second derivative.
  have := (hF.fderiv_right le_top).fderiv_right (m := ω) le_top
  simp only [leviFormDiag_apply]
  fun_prop

/-- Write `Δ_v F` for the Levi form of `F` on `v`, a quarter of the Laplacian along the complex
lines of direction `v`. These operators commute on real analytic maps: if `F` is real analytic at
`z`, then `Δ_u Δ_v F = Δ_v Δ_u F` at `z`. -/
theorem leviFormDiag_comm (u v) :
    leviFormDiag (leviFormDiag F · v) z u = leviFormDiag (leviFormDiag F · u) z v := by
  -- The fourth derivative is symmetric. It is the second derivative of the second derivative `H`.
  let H := fderiv ℝ (fderiv ℝ F)
  have symm (a b) : fderiv ℝ (fderiv ℝ H) z a a b b = fderiv ℝ (fderiv ℝ H) z b b a a := by
    simpa [H, iteratedFDeriv_succ_apply_right, Fin.init] using!
      hF.iteratedFDeriv_comp_perm ![b, b, a, a] Fin.revPerm
  -- The Levi form on `v` is the image of `H` under a linear map `L v`.
  let twice (v : E) := ContinuousLinearMap.apply ℝ X v ∘L .apply ℝ _ v
  let L (v) := (4⁻¹ : ℝ) • (twice v + twice (I • v))
  have expand (u v) : leviFormDiag (leviFormDiag F · v) z u = L v (leviFormDiag H z u) :=
    leviFormDiag_clm_comp (L v) ((hF.fderiv_right le_top).fderiv_right le_top) u
  rw [expand, expand]
  simp [L, twice, leviFormDiag_apply, symm v, symm (I • v)]
  abel

end Operator

/-! ### Continuity -/

/-- The Levi form of a `C²` function is continuous along a continuous family of points `y` and
vectors `v`. -/
theorem continuousAt_leviFormDiag {X : Type*} [TopologicalSpace X] {y v : X → E} {x : X}
    (hφ : ContDiffAt ℝ 2 φ (y x)) (hy : ContinuousAt y x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t ↦ leviFormDiag φ (y t) (v t)) x := by
  have hessian : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) (y x) :=
    (hφ.fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero
  simp only [leviFormDiag_apply]
  fun_prop

/-! ### Local minima -/

/-- At a local minimum of a `C²` function the Levi form is positive semidefinite. -/
theorem leviFormDiag_nonneg_of_isLocalMin (hφ : ContDiffAt ℝ 2 φ z) (h : IsLocalMin φ z) (v : E) :
    0 ≤ leviFormDiag φ z v := by
  -- If `t ↦ φ (z + t w)` had a negative second derivative at `0`, it would have a local maximum
  -- there too, and so be constant near `0`.
  have second (w : E) : 0 ≤ fderiv ℝ (fderiv ℝ φ) z w w := by
    let line (t : ℝ) := z + t • w
    obtain ⟨smooth, min⟩ : ContDiffAt ℝ 2 φ (line 0) ∧ IsLocalMin φ (line 0) := by
      simpa [line] using ⟨hφ, h⟩
    -- The chain rule; the term with the first derivative of `φ` vanishes at the minimum.
    have eq : deriv (deriv (φ ∘ line)) 0 = fderiv ℝ (fderiv ℝ φ) z w w := by
      simpa [line, h.fderiv_eq_zero, deriv_smul_const, iteratedDeriv_succ, iteratedFDeriv_two_apply]
        using iteratedDeriv_vcomp_two smooth (by fun_prop)
    replace min : IsLocalMin (φ ∘ line) 0 := min.comp_continuous (by fun_prop)
    by_contra! neg
    have constant : φ ∘ line =ᶠ[𝓝 0] fun _ ↦ φ (line 0) := EventuallyLE.antisymm
      (isLocalMax_of_deriv_deriv_neg (eq.trans_lt neg) min.deriv_eq_zero
        (smooth.continuousAt.comp (by fun_prop))) min
    simp [← eq, constant.deriv.deriv_eq] at neg
  rw [leviFormDiag_apply, smul_eq_mul]
  linarith [second v, second (I • v)]

end SeveralVariables

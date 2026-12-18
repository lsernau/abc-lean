import Mathlib

/-!
# Addition formulas, invariant forms and `℘`-functions

This file shows how an addition formula, such as Riemann's relation for theta functions, expresses
the motion of a point of an abelian variety through its projective coordinates. Let `f` be an
analytic map from a real vector space `E` to `ℂ^χ`. An *addition formula* (`IsAdditionFormula`)
writes `2 f_b(x)² F_a(u)` as a bilinear form `B` in `f (x + u)` and `f (x - u)`, for functions `F_a`
whose differentials at `0` separate tangent vectors and one of which has the value one at `0`.

Let `ξ = f / f_b` be the affine coordinates. Keep `q` fixed, and differentiate `B (ξ p, ξ q)` in `p`
at `p = q`. The first derivative shows that the forms `B (dξ, ξ)` are invariant under translation,
the second that, for an `a` with `F_a(0) = 1`, the function `B (∂²ξ, ξ)` is `-∂² log f_b` up to a
constant, like Weierstrass's `℘` (`IsAdditionFormula.bilinear_deriv_affineCoords_along_line`). The
height bound in `New.Mixed.Heights.LogKodaira` uses these identities.
`Lib.Theta.Identities.Addition` proves that theta functions have an addition formula.
-/

open Complex Filter Matrix Topology

variable {E χ A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype χ]
  {f : E → χ → ℂ} {Γ : χ → A → Matrix χ χ ℂ} {F : A → E → ℂ}

variable (f Γ F) in
/-- An *addition formula* for the analytic map `f`: the bilinear form with matrix `Γ b a` takes
`f (x + u)` and `f (x - u)` to `2 f_b(x)² F_a(u)`, where the analytic functions `F a` define an
immersion at the origin and one of them has the value one there. For theta functions this is
Riemann's relation. The factor two cancels the half in the derivatives of `x` and `u` by `x + u`. -/
structure IsAdditionFormula : Prop where
  /-- The map `f` is real analytic. -/
  analyticAt_left (x) : AnalyticAt ℝ f x
  /-- The functions `F a` are real analytic. -/
  analyticAt_right (a x) : AnalyticAt ℝ (F a) x
  /-- The formula itself. -/
  dotProduct_mulVec (b a x u) : f (x + u) ⬝ᵥ Γ b a *ᵥ f (x - u) = 2 * f x b ^ 2 * F a u
  /-- The differentials of the `F a` at the origin have no common zero other than `0`. -/
  eq_zero (v) : (∀ a, fderiv ℝ (F a) 0 v = 0) → v = 0
  /-- One of the functions `F a` has the value one at the origin. -/
  exists_eq_one : ∃ a, F a 0 = 1

namespace IsAdditionFormula

variable (h : IsAdditionFormula f Γ F) {b : χ} (a : A) {t : ℝ}
include h

/-- **The addition formula, differentiated once and twice along a line.** On the line `z + s v` let
`β = f_b` be one coordinate of `f` and `ξ = f / β` the affine coordinates. Let `B` be the bilinear
form with matrix `Γ b a`, and `φ(s) = F_a(s v)` the last factor of the formula. Wherever `β ≠ 0` we
have `B (ξ', ξ) = φ'(0)` and `B (ξ'', ξ) = φ''(0) / 2 - φ(0) (log β)''`. So for `φ(0) = 1` the
rational function `B (ξ'', ξ)` is `-(log β)''` up to a constant, as Weierstrass's `℘` is
`-(log σ)''`. -/
theorem bilinear_deriv_affineCoords_along_line (z v : E) (ne : f (z + t • v) b ≠ 0) :
    let β (s : ℝ) := f (z + s • v) b
    let ξ (e) (s : ℝ) := f (z + s • v) e / β s
    let φ (s : ℝ) := F a (s • v)
    (fun e ↦ deriv (ξ e) t) ⬝ᵥ Γ b a *ᵥ (ξ · t) = deriv φ 0 ∧
      (fun e ↦ deriv (deriv (ξ e)) t) ⬝ᵥ Γ b a *ᵥ (ξ · t) =
        deriv (deriv φ) 0 / 2 - φ 0 * deriv (logDeriv β) t := by
  -- For `g(s) = B (ξ(s), ξ(t))` and `s = t + 2 ε` the addition formula says that `β(s) g(s)` is
  -- `R(ε) = 2 β(t + ε)² φ(ε) / β(t)`. Compare the derivatives of orders `0`, `1`, `2` at `s = t`.
  intro β ξ φ
  change β t ≠ 0 at ne
  let g (s) := (ξ · s) ⬝ᵥ Γ b a *ᵥ (ξ · t)
  let R (ε) := β (t + ε) * β (t + ε) * φ ε / (β t / 2)
  have hf {n} : ContDiff ℝ n f := AnalyticOnNhd.contDiff fun x _ ↦ h.analyticAt_left x
  have hF {n} : ContDiff ℝ n (F a) := AnalyticOnNhd.contDiff fun x _ ↦ h.analyticAt_right a x
  have hβ {n} : ContDiff ℝ n β := by fun_prop
  have hξ {n} (e) : ContDiffAt ℝ n (ξ e) t := .mul (by fun_prop) (hβ.contDiffAt.inv ne)
  have hg {n} : ContDiffAt ℝ n g t := .sum fun e _ ↦ (hξ e).mul contDiffAt_const
  have formula : (fun s ↦ β s * g s) =ᶠ[𝓝 t] fun s ↦ R (2⁻¹ * (s - t)) := by
    filter_upwards [(hβ (n := 0)).continuous.continuousAt.eventually_ne ne] with s ne'
    let ε := 2⁻¹ * (s - t)
    have scale (s) : (ξ · s) = (β s)⁻¹ • f (z + s • v) := funext fun _ ↦ div_eq_inv_mul ..
    have addition : f (z + s • v) ⬝ᵥ Γ b a *ᵥ f (z + t • v) = 2 * β (t + ε) ^ 2 * φ ε := by
      rw [← h.dotProduct_mulVec b a]
      congrm f ?_ ⬝ᵥ _ *ᵥ f ?_ <;> module
    simp [g, R, scale, mulVec_smul, addition, ε, field]
  have leibniz (n) :
      iteratedDeriv n (fun s ↦ β s * g s) t = (2⁻¹ : ℝ) ^ n • iteratedDeriv n R 0 := by
    rw [formula.iteratedDeriv_eq, iteratedDeriv_comp_sub_const n (fun s ↦ R (2⁻¹ * s)),
      iteratedDeriv_comp_const_smul (by fun_prop)]
    simp
  -- By Leibniz's rule these are three equations, which we solve for `g`, `g'` and `g''` in turn:
  -- `β g = 2 β φ`, then `β' g + β g' = 2 β' φ + β φ'`, and then
  -- `β'' g + 2 β' g' + β g'' = (β'' + β'² / β) φ + 2 β' φ' + β φ'' / 2`.
  simp (disch := fun_prop) only [R, iteratedDeriv_div_const, iteratedDeriv_fun_mul,
    iteratedDeriv_comp_const_add] at leibniz
  have zeroth : g t = φ 0 * 2 := by simpa [field] using leibniz 0
  have first : deriv g t = deriv φ 0 := by
    have eq := leibniz 1
    simp [Finset.sum_range_succ, zeroth, field] at eq
    grind
  have second : deriv (deriv g) t = deriv (deriv φ) 0 / 2 - φ 0 * deriv (logDeriv β) t := by
    have eq := leibniz 2
    simp [Finset.sum_range_succ, iteratedDeriv_succ, zeroth, first] at eq
    rw [logDeriv, deriv_div (hβ.differentiable_deriv_two t) (hβ.differentiable one_ne_zero t) ne]
    grind
  -- The derivatives of `g` are those of `ξ` paired with `ξ(t)`.
  have linear (n) :
      (fun e ↦ iteratedDeriv n (ξ e) t) ⬝ᵥ Γ b a *ᵥ (ξ · t) = iteratedDeriv n g t := by
    simp (disch := fun_prop) [g, dotProduct, iteratedDeriv_fun_sum]
  exact ⟨by simpa [first] using linear 1, by simpa [← second, iteratedDeriv_succ] using linear 2⟩

/-- **The invariant one-forms.** Let `ξ = f / f_b` be the affine coordinates and `B` the bilinear
form with matrix `Γ b a`. The one-form `B (dξ, ξ)` is invariant under translation: at every point
with `f_b ≠ 0` it is the differential at zero of the last factor `F_a` of the addition formula. Here
it is evaluated on the velocity `v` of a curve `ζ`. -/
theorem bilinear_deriv_affineCoords_eq_fderiv {ζ : ℝ → E} {v : E} (hζ : HasDerivAt ζ v t)
    (ne : f (ζ t) b ≠ 0) :
    (fun e ↦ deriv (fun s ↦ f (ζ s) e / f (ζ s) b) t) ⬝ᵥ Γ b a *ᵥ (f (ζ t) · / f (ζ t) b) =
      fderiv ℝ (F a) 0 v := by
  -- First derivatives along the curve are those along its tangent line `ζ t + s v`. On that line
  -- the claim is the first equation of the preceding theorem, at `s = 0`.
  let ξ (e) (s : ℝ) := f (ζ t + s • v) e / f (ζ t + s • v) b
  have hf := analyticAt_pi_iff.1 (h.analyticAt_left (ζ t))
  have tangent (e) : deriv (fun s ↦ f (ζ s) e / f (ζ s) b) t = deriv (ξ e) 0 :=
    have hξ := ((hf e).div (hf b) ne).differentiableAt
    (hξ.hasFDerivAt.comp_hasDerivAt t hζ).deriv.trans hξ.lineDeriv_eq_fderiv.symm
  calc _ = (fun e ↦ deriv (ξ e) 0) ⬝ᵥ Γ b a *ᵥ (ξ · 0) := by simp [tangent, ξ]
    _ = deriv (fun s : ℝ ↦ F a (s • v)) 0 :=
      (h.bilinear_deriv_affineCoords_along_line a (t := 0) (ζ t) v (by simpa using ne)).1
    _ = fderiv ℝ (F a) 0 v := by
      simp [← (h.analyticAt_right a 0).differentiableAt.lineDeriv_eq_fderiv, lineDeriv]

end IsAdditionFormula

/-! ### Polynomial curves -/

/-- Let the linear forms `L a` have no common zero but `0`. If their values on an analytic curve
have the `n`-th derivative zero near zero, the curve is its Taylor polynomial of degree `< n`
there. -/
theorem AnalyticAt.eventually_eq_taylor [CompleteSpace E] {g : ℝ → E} (hg : AnalyticAt ℝ g 0)
    (L : A → E →L[ℝ] ℂ) (separates : ∀ v, (∀ a, L a v = 0) → v = 0) {n : ℕ}
    (zero : ∀ a, iteratedDeriv n (L a ∘ g) =ᶠ[𝓝 0] 0) :
    ∀ᶠ t in 𝓝 0, g t = ∑ i ∈ .range n, (t ^ i / i.factorial) • iteratedDeriv i g 0 := by
  have high (i) (le : n ≤ i) : iteratedDeriv i g 0 = 0 := separates _ fun a ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
    have chain : iteratedDeriv (m + n) (L a ∘ g) 0 = L a (iteratedDeriv (m + n) g 0) :=
      congr($((L a).iteratedFDeriv_comp_left hg.contDiffAt le_top) _)
    rw [← chain]
    simpa [iteratedDeriv_eq_iterate, Function.iterate_add_apply] using (zero a).iteratedDeriv_eq m
  obtain ⟨p, r, hp⟩ := hg
  filter_upwards [Metric.eball_mem_nhds 0 hp.r_pos] with t ht
  have series : HasSum (fun i : ℕ ↦ (t ^ i / i.factorial) • iteratedDeriv i g 0) (g t) := by
    simpa [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_smul, div_eq_inv_mul] using
      hp.hasSum_iteratedFDeriv ht
  exact series.unique (hasSum_sum_of_ne_finset_zero (by simp +contextual [high]))

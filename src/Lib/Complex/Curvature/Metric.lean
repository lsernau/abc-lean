import Lib.Complex.Curvature.Griffiths

/-!
# Negatively curved metrics and the Ahlfors–Schwarz lemma

This file bounds the speed of holomorphic discs in a space with a negatively curved metric. The
space is a subset `O` of a complex normed space `B`. A Hermitian pseudometric gives a tangent vector
`v` at `s` the length `‖θ s v‖`, for linear maps `θ s` to an inner product space. It is negatively
curved (`IsNegativelyCurved`) if its restriction to every complex submanifold has Ricci curvature at
most `-1`, where the Ricci form is `-∂∂̄ log det`; on a curve this is Gaussian curvature at most
`-2`. This is expressed by Gram determinants of holomorphic vector fields along discs.

If `B` is complete, then for such a metric a holomorphic disc of radius `1 / a` in `O` has speed at
most `3 a` at its centre (`IsNegativelyCurved.ahlfors_schwarz`). The squared speed `Ψ` satisfies
`∂∂̄ log Ψ ≥ Ψ`, and one compares it with the Poincaré metric at a maximum of their quotient
(`ahlfors_schwarz_lemma`). The example is the Hodge metric (`Lib.Hodge.Variation.Higgs`);
`Lib.Complex.Curvature.Volume` studies the volume form.

Reference: Ahlfors, An extension of Schwarz's lemma, 1938, Part I; Brunebarbe, Cadorel,
Hyperbolicity of varieties supporting a variation of Hodge structure, 2020, Prop. 2.4, Lemma 2.5
(arXiv numbering).
-/

open Filter Topology SeveralVariables Submodule Metric
open scoped InnerProductSpace

/-! ### The Ahlfors–Schwarz lemma on a disc -/

namespace SeveralVariables

open Real

/-- The curvature of the Poincaré metric of the disc of radius `r`: the function `d = r² - |z|²` has
`∂∂̄ log d = -r² / d²` at each point `z` of the disc. -/
theorem leviFormDiag_log_sq_sub_norm_sq {r : ℝ} {z : ℂ} (hz : r ^ 2 - ‖z‖ ^ 2 ≠ 0) :
    leviFormDiag (fun t ↦ log (r ^ 2 - ‖t‖ ^ 2)) z 1 = -r ^ 2 / (r ^ 2 - ‖z‖ ^ 2) ^ 2 := by
  -- By the chain rule `∂∂̄ log d = ∂∂̄ d / d - |∂d|² / d²`, where `∂∂̄ d = -1` and `|∂d| = |z|`.
  let d (t : ℂ) := r ^ 2 - ‖t‖ ^ 2
  have square : ContDiffAt ℝ 2 (‖·‖ ^ 2) z := contDiffAt_id.norm_sq ℂ
  have first (v) : fderiv ℝ d z v = -2 * inner ℝ z v := by
    simp [d, fderiv_const_sub, fderiv_norm_sq_apply, -Complex.inner]
  have second : leviFormDiag d z 1 = -1 := by
    simp [d, leviFormDiag_sub contDiffAt_const square, leviFormDiag_norm_sq_id]
  calc _ = -1 / d z - ‖z‖ ^ 2 / d z ^ 2 := by
        rw [leviFormDiag_comp_left (φ := d) (contDiffAt_log.2 hz) (contDiffAt_const.sub square),
          first, first, second]
        simp [Complex.sq_norm z, Complex.normSq_apply]
        ring
    _ = _ := by simp [d, field]

/-- **Ahlfors–Schwarz lemma** (Ahlfors 1938). Let `Ψ ≥ 0` be continuous on the closed disc of radius
`r` about `0`. If `∂∂̄ log Ψ ≥ Ψ` at each point of the disc, in the viscosity sense, then
`Ψ(0) r² ≤ 2`. -/
theorem ahlfors_schwarz_lemma {Ψ : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (nonneg : ∀ z, 0 ≤ Ψ z)
    (hΨ : ContinuousOn Ψ (closedBall 0 r))
    (curvature : ∀ z ∈ closedBall 0 r, LaplacianGE (fun t ↦ ENNReal.log ‖Ψ (z + t)‖ₑ) (Ψ z)) :
    Ψ 0 * r ^ 2 ≤ 2 := by
  -- Put `d = r² - |t|²`, and let `Ψ d²` attain its maximum `M` at `y`. If the claim fails,
  -- `M > 2 r²`.
  let d (t : ℂ) : ℝ := r ^ 2 - ‖t‖ ^ 2
  obtain ⟨y, hy, maximal⟩ : ∃ y ∈ closedBall 0 r,
      IsMaxOn (fun t ↦ Ψ t * d t ^ 2) (closedBall 0 r) y :=
    (isCompact_closedBall 0 r).exists_isMaxOn (nonempty_closedBall.2 hr.le)
      (hΨ.fun_mul (Continuous.continuousOn (by fun_prop)))
  let M := Ψ y * d y ^ 2
  have centre_le : Ψ 0 * (r ^ 2) ^ 2 ≤ M := by simpa [d] using maximal (mem_closedBall_self hr.le)
  by_contra! large
  have lt : 2 * r ^ 2 < M := by nlinarith [pow_pos hr 2]
  have M_pos : 0 < M := lt.trans' (by positivity)
  -- So `y` is inside the disc, and `φ = log M - 2 log d` touches `log Ψ` from above at `y`.
  obtain ⟨Ψ_ne, d_ne⟩ : Ψ y ≠ 0 ∧ d y ≠ 0 := by simpa [M] using M_pos.ne'
  have inside : ‖y‖ < r := (mem_closedBall_zero_iff.1 hy).lt_of_ne fun eq ↦ by simp [d, eq] at d_ne
  let φ (t) := log M - 2 * log (d t)
  have smooth : ContDiffAt ℝ 2 (fun t ↦ log (d t)) y :=
    (contDiffAt_const.sub (contDiffAt_id.norm_sq ℂ)).log d_ne
  have touches : TouchesFromAbove φ (fun t ↦ ENNReal.log ‖Ψ t‖ₑ) y := by
    refine ⟨by fun_prop, ?_, by simp [φ, M, ENNReal.log_enorm_of_ne_zero, log_mul, Ψ_ne, d_ne]⟩
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const inside] with t lt
    have pos : 0 < d t := sub_pos.2 (by gcongr)
    have le : Ψ t * d t ^ 2 ≤ M := maximal (by simpa using lt.le)
    have exp_φ : exp (φ t) = M / d t ^ 2 := by
      simp [φ, exp_sub, two_mul, exp_add, exp_log, M_pos, pos, sq]
    rwa [ENNReal.log_enorm_le_coe_iff, norm_of_nonneg (nonneg t), exp_φ,
      le_div_iff₀ (by positivity)]
  -- The curvature condition, tested on `φ`, gives `M ≤ 2 r²`.
  have compare : Ψ y ≤ 2 * r ^ 2 / d y ^ 2 := calc
    Ψ y ≤ leviFormDiag φ y 1 := touches.le_leviFormDiag (by simpa using curvature y hy)
    _ = 2 * r ^ 2 / d y ^ 2 := by
      rw [leviFormDiag_sub contDiffAt_const (by fun_prop), leviFormDiag_const,
        leviFormDiag_const_mul, leviFormDiag_log_sq_sub_norm_sq d_ne]
      ring
  exact lt.not_ge ((le_div_iff₀ (by positivity)).1 compare)

end SeveralVariables

/-! ### Negatively curved metrics -/

variable {B W : Type*} {ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [Fintype ι] [DecidableEq ι]

/-- The pseudometric on `O` in which a tangent vector `v` at `s` has length `‖θ s v‖` is continuous,
and its restriction to every complex submanifold has Ricci curvature at most `-1`, where the Ricci
form is `-∂∂̄ log det`. Any negative bound takes this form after scaling. The simplest examples are
the Poincaré metric `2 |dz|² / (1 - |z|²)²` of the unit disc, of Gaussian curvature `-2`, and its
analogue on a ball. On curves the condition gives Schwarz's lemma, and in top degree it makes the
logarithm of the volume form plurisubharmonic. -/
structure IsNegativelyCurved (θ : B → B →ₗ[ℂ] W) (O : Set B) : Prop where
  /-- The inner product of two tangent vectors is continuous in the point and the vectors. -/
  continuousAt : ∀ s ∈ O, ∀ v w, ContinuousAt (fun (s, v, w) ↦ ⟪θ s v, θ s w⟫_ℂ) (s, v, w)
  /-- The curvature condition. Take holomorphic vector fields `ξ` along a holomorphic disc `γ` with
  centre in `O`, whose span at `0` contains the velocity of `γ`. Then their Gram determinant has
  `∂∂̄ log` at `0` at least the squared speed of `γ`, in the viscosity sense. -/
  laplacianGE {ι : Type} [Fintype ι] [DecidableEq ι] {γ : ℂ → B} {ξ : ι → ℂ → B} :
    AnalyticAt ℂ γ 0 → γ 0 ∈ O → (∀ a, AnalyticAt ℂ (ξ a) 0) →
      deriv γ 0 ∈ span ℂ (Set.range (ξ · 0)) →
    LaplacianGE (fun t ↦ ENNReal.log ‖gramDet fun a ↦ θ (γ t) (ξ a t)‖ₑ)
      (‖θ (γ 0) (deriv γ 0)‖ ^ 2)

namespace IsNegativelyCurved

variable {θ : B → B →ₗ[ℂ] W} {O : Set B} (hθ : IsNegativelyCurved θ O) {X : Type*}
  [TopologicalSpace X] {Φ : X → B} {x : X}
include hθ

/-- The Gram determinant of continuous vector fields along a continuous map is continuous at each
point that is mapped into `O`. -/
theorem continuousAt_gramDet {ξ : ι → X → B} (hΦ : ContinuousAt Φ x) (mem : Φ x ∈ O)
    (hξ : ∀ a, ContinuousAt (ξ a) x) :
    ContinuousAt (fun x ↦ gramDet fun a ↦ θ (Φ x) (ξ a x)) x :=
  have gram : ContinuousAt (fun x ↦ Matrix.gram ℂ fun a ↦ θ (Φ x) (ξ a x)) x :=
    continuousAt_pi.2 fun a ↦ continuousAt_pi.2 fun b ↦
      (hθ.continuousAt _ mem _ _).comp (f := fun x ↦ (Φ x, ξ a x, ξ b x)) (by fun_prop)
  continuous_id.matrix_det.norm.continuousAt.comp gram

/-- **Ahlfors–Schwarz lemma** for a metric `‖θ‖` on `O` of Ricci curvature at most `-1` on all
complex submanifolds. Let the ambient space `B` be complete. A holomorphic map `γ` from the disc of
radius `1 / a` about `0` to `O` has speed at most `3 a` at `0` in this metric (the proof gives
`√8 a`). -/
theorem ahlfors_schwarz [CompleteSpace B] {γ : ℂ → B} {a : ℝ} (ha : 0 < a)
    (hγ : DifferentiableOn ℂ γ (ball 0 a⁻¹)) (maps : Set.MapsTo γ (ball 0 a⁻¹) O) :
    ‖θ (γ 0) (deriv γ 0)‖ ≤ 3 * a := by
  -- The squared speed is the Gram determinant of the single field `deriv γ`. Apply the lemma for a
  -- disc to it, on the closed disc `D` of half the radius.
  let D := closedBall (0 : ℂ) (a⁻¹ / 2)
  have half : D ⊆ ball 0 a⁻¹ := closedBall_subset_ball (by simpa)
  have analytic (t) (ht : t ∈ D) : AnalyticAt ℂ γ t := hγ.analyticOnNhd isOpen_ball t (half ht)
  let Ψ (t) := ‖θ (γ t) (deriv γ t)‖ ^ 2
  have continuous (t) (ht : t ∈ D) : ContinuousAt Ψ t := by
    simpa only [gramDet_unique] using hθ.continuousAt_gramDet (analytic t ht).continuousAt
      (maps (half ht)) fun _ : Unit ↦ (analytic t ht).deriv.continuousAt
  have curvature (t) (ht : t ∈ D) : LaplacianGE (fun s ↦ ENNReal.log ‖Ψ (t + s)‖ₑ) (Ψ t) := by
    have shift {f : ℂ → B} (hf : AnalyticAt ℂ f t) : AnalyticAt ℂ (fun s ↦ f (t + s)) 0 :=
      hf.comp_of_eq (by fun_prop) (add_zero t)
    simpa [Ψ, gramDet_unique, deriv_comp_const_add] using hθ.laplacianGE (shift (analytic t ht))
      (by simpa using maps (half ht)) (fun _ : Unit ↦ shift (analytic t ht).deriv)
      (subset_span ⟨(), by simp [deriv_comp_const_add]⟩)
  have ahlfors : ‖θ (γ 0) (deriv γ 0)‖ ^ 2 * (a⁻¹ / 2) ^ 2 ≤ 2 :=
    ahlfors_schwarz_lemma (Ψ := Ψ) (by positivity) (fun _ ↦ sq_nonneg _)
      (continuousOn_of_forall_continuousAt continuous) curvature
  refine le_of_sq_le_sq ?_ (by positivity)
  field_simp at ahlfors
  linarith [sq_nonneg a]

end IsNegativelyCurved

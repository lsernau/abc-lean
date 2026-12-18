import Lib.Complex.Plurisubharmonic.Semiconvex
import Lib.Complex.Plurisubharmonic.SupConvolution
import Lib.Complex.RiemannDomain.Kiselman

/-!
# Semiconvex regularisation of a subsolution on a Riemann domain

This file replaces a plurisubharmonic subsolution of a Monge–Ampère equation by one that is
semiconvex near a point, that is, convex after adding a multiple of `|ξ|²`. Let `p : X → ℂⁿ` be a
Hausdorff Riemann domain (a local homeomorphism). Let `ρ : X → (0, 1]` be continuous with `-log ρ`
plurisubharmonic, and let `p` have a section through each `y` over the ball of radius `ρ y`
(`IsSheetRadius`). Let `w` be plurisubharmonic and at most `u y` on this section.

Suppose that on a neighbourhood `O` of some point `w` is bounded below and a viscosity subsolution
of `det (∂∂̄ w) = c`. Then some plurisubharmonic `W ≤ u - log ρ` is a semiconvex subsolution of this
equation on an open set that does not depend on `w` (`RiemannDomain.IsSheetRadius.exists_convexOn`).
For `W` take Kiselman's partial Legendre transform of the sup-convolutions of `w`
(`kiselmanTransform`); on the open set it is a single sup-convolution.
`Lib.BDivisor.CurvatureCriterion` applies this to the multiples of one function, to prove that a
divisor is big.

Reference: a step towards Boucksom, *On the volume of a line bundle*, 2002, Thm 1.2(i); Crandall,
Ishii, Lions, *User's guide to viscosity solutions of second order partial differential equations*,
1992, Lemma A.5; cf. Demailly, *Regularization of closed positive currents and intersection theory*,
1992.
-/

open Filter Metric Set Topology SeveralVariables Real

/-- **Semiconvex regularisation.** On a Hausdorff Riemann domain let `s y` be a section through `y`
over the ball of radius `ρ y` (`IsSheetRadius`), and let `O` be a neighbourhood of the point `x`.
Then there is an open neighbourhood `N` of `x` with the following property. Let `w` be
plurisubharmonic and at most a real `u y` on the image of `s y`. On `O` let `w` be at least `a` and
a viscosity subsolution of `det (∂∂̄ w) = c`. Then some plurisubharmonic `W ≤ u - log ρ` is a
semiconvex subsolution of this equation on `N` (`IsSemiconvexSubsolutionOn`). Neither `N` nor the
error term `-log ρ` depends on `w`. -/
theorem RiemannDomain.IsSheetRadius.exists_convexOn {X : Type*} [TopologicalSpace X] [T2Space X]
    {n : ℕ} {p : RiemannDomain X (Fin n → ℂ)} {ρ : X → ℝ} {s x O}
    (h : p.IsSheetRadius ρ s) (hO : O ∈ 𝓝 x) :
    ∃ N, IsOpen N ∧ x ∈ N ∧ ∀ {w : X → EReal} {u : X → ℝ} {a c : ℝ}, p.Plurisubharmonic w →
      (∀ y, ∀ ξ ∈ ball (p y) (ρ y), w (s y ξ) ≤ u y) →
      (∀ y ∈ O, a ≤ w y ∧ p.MongeAmpereGEAt w c y) →
      ∃ W, p.Plurisubharmonic W ∧ (∀ y, W y ≤ (u y - log (ρ y) : ℝ)) ∧
        p.IsSemiconvexSubsolutionOn W c N := by
  -- Over a closed ball `B` of radius `ε < ρ x` the section `t` through `x` lies in `O`.
  set t := s x
  have ht : p.IsSectionOn t (ball (p x) (ρ x)) := h.isSectionOn x
  obtain ⟨ε, hε, lt_ρ : ε < ρ x, mem : ∀ ξ ∈ closedBall (p x) ε, t ξ ∈ O⟩ :=
    ((eventually_lt_nhds (h.pos x)).and
      (eventually_closedBall_subset ((h.map_nhds x).le hO))).exists_gt
  set B := closedBall (p x) ε
  have subset : B ⊆ ball (p x) (ρ x) := closedBall_subset_ball lt_ρ
  -- For `y` near `x` the ball of radius `ε / 2` about `p y` lies in `B`, and there `s y` is `t`.
  have near : ∀ᶠ y in 𝓝 x,
      ε / 2 ≤ ρ y ∧ ball (p y) (ε / 2) ⊆ B ∧ EqOn (s y) t (ball (p y) (ε / 2)) := by
    filter_upwards [(h.continuous.tendsto x).eventually_const_le ((half_lt_self hε).trans lt_ρ),
      p.continuous.tendsto x (ball_mem_nhds _ (half_pos hε)), h.eventually_eqOn_sheet x]
      with y wide close agree
    have inside : ball (p y) (ε / 2) ⊆ B := (ball_half_subset _ close).trans ball_subset_closedBall
    exact ⟨wide, inside, agree.mono (subset_inter (ball_subset_ball wide) (inside.trans subset))⟩
  obtain ⟨N, near, isOpen, centre⟩ := eventually_nhds_iff.1 near
  refine ⟨N, isOpen, centre, fun {w u a c} hw w_le bound ↦ ?_⟩
  -- On `B` the function `w ∘ t` is a subsolution between `a` and `u x`.
  have low (ξ) (hξ : ξ ∈ B) : a ≤ w (t ξ) := (bound _ (mem ξ hξ)).1
  have high (ξ) (hξ : ξ ∈ B) : w (t ξ) ≤ u x := w_le x ξ (subset hξ)
  have equation (ξ) (hξ : ξ ∈ B) : MongeAmpereGE (w ∘ t) c ξ :=
    (bound _ (mem ξ hξ)).2.comp_section ht (isOpen_ball.mem_nhds (subset hξ))
  -- Choose `σ` and `R` with `σ > u x - a` and `e^σ R < ε / 2`.
  obtain ⟨σ, steep⟩ := exists_nat_gt (u x - a)
  obtain ⟨R, hR, reach : exp σ * R < ε / 2⟩ := exists_pos_mul_lt (half_pos hε) _
  have R_lt : R < ε / 2 := by nlinarith [one_le_exp σ.cast_nonneg]
  have R_lt_one : R < 1 := by linarith [h.le_one x]
  -- For some `K` the sup-convolution `G` of `w ∘ t` is a semiconvex subsolution.
  have usc (ξ) (hξ : ξ ∈ B) : UpperSemicontinuousAt (w ∘ t) ξ :=
    (hw.upperSemicontinuous _).comp (ht.1.continuousAt (isOpen_ball.mem_nhds (subset hξ)))
  obtain ⟨K, hK, G, convex, hG⟩ := exists_convexOn_supConvolution (isCompact_closedBall ..)
    (mem_closedBall_self hε.le) usc low high equation hR
  -- Let `W` be the Kiselman transform of `w` with the parameters `R`, `K`.
  let W := p.kiselmanTransform w ρ s R K
  have W_le (y) : W y ≤ (u y - log (ρ y) : ℝ) :=
    h.kiselmanTransform_le_sub hK.le R_lt_one (w_le y)
  have hW : p.Plurisubharmonic W := h.plurisubharmonic_kiselmanTransform hw hR
    fun y ↦ ne_top_of_le_ne_top (EReal.coe_ne_top _) (W_le y)
  -- It remains to show that `W y = G (p y)` for `y ∈ N`.
  refine ⟨W, hW, W_le, G, K, convex, fun y hy ↦ ?_⟩
  obtain ⟨wide, inside, agree⟩ := near y hy
  set ξ := p y
  obtain ⟨le_G : a ≤ G ξ, subsolution, value⟩ :=
    hG ξ ((closedBall_subset_ball R_lt).trans inside)
  -- The scale `1` serves just the heights above `G ξ`, and the scale `e^σ` serves `G ξ`.
  let S := p.scalesBelow w ρ s R K y
  have one (τ) : 0 ∈ S τ ↔ G ξ < τ := by
    rw [value]
    refine (and_iff_right (by simpa using R_lt.trans_le wide)).trans (forall₂_congr fun θ hθ ↦ ?_)
    rw [agree (add_smul_mem_ball (by simpa) hθ)]
    simp
  have large : ↑σ ∈ S (G ξ) := mem_scalesBelow_of_forall_le hK.le reach wide
    (fun η hη ↦ by grw [agree hη, high η (inside hη)]) (by linarith)
  exact ⟨h.kiselmanTransform_eq hw hR one σ.cast_nonneg large, subsolution⟩

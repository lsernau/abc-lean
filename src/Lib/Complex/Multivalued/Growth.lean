import Lib.Complex.Multivalued.Basic

/-!
# Holomorphic functions of polynomial growth vary slowly

This file shows that a holomorphic function of polynomial growth on a covering of the complement of
a hypersurface varies slowly. Let `p : Y → ℂ^σ ∖ {Δ = 0}` be a covering, for a polynomial `Δ`. The
*exhaustion* `ρ(ξ) = 2 + ‖ξ‖ + 1 / |Δ(ξ)|` is large near infinity and near the hypersurface, and a
holomorphic function on `Y` has *moderate growth*, or is *moderate*, if it is bounded by a power of
`ρ ∘ p`.

For a moderate `f` there is `e` such that `f` moves at rate at most `ρ(ξ)ᵉ` on a sheet over the ball
of radius `ρ(ξ)⁻ᵉ` about `ξ` (`RiemannDomain.exists_isSectionOn_norm_sub_le`). On this ball `Δ` has
no zero and `ρ` at most doubles (`MvPolynomial.exists_exhaustion_le_two_mul`), and Schwarz's lemma
applies. So on a universal covering the derivatives of a moderate function are moderate
(`UniversalCover.fderiv_mem_moderateGrowth`). Used in `Lib.AxSchanuel.Moderate` and
`Lib.BDivisor.CurvatureCriterion`.
-/

open MvPolynomial Metric

variable {Y σ : Type} [TopologicalSpace Y] [Fintype σ]

/-- Let `p` be a covering of the complement of `Δ = 0`, and let `f` be holomorphic and bounded by a
power of the exhaustion `2 + ‖ξ‖ + 1 / |Δ(ξ)|` at `ξ = p x`. There is `e` with the following
property. If the exhaustion is at most `T` at `p x`, then a section of `p` over the ball of radius
`T⁻ᵉ` passes through `x`, and along it `f` moves from `f x` by at most `Tᵉ` times the distance to
the centre. -/
theorem RiemannDomain.exists_isSectionOn_norm_sub_le {k F : Type*} [CommRing k] [Algebra k ℂ]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : RiemannDomain Y (σ → ℂ)} {Δ : MvPolynomial σ k}
    (covering : IsCoveringMapOn p {ξ | aeval ξ Δ ≠ 0}) {f : Y → F} (hf : p.Holomorphic f)
    (growth : IsPolyBounded ⊤ f (Δ.exhaustion <| p ·)) :
    ∃ e : ℕ, ∀ {x T}, aeval (p x) Δ ≠ 0 → Δ.exhaustion (p x) ≤ T →
      ∃ s, p.IsSectionOn s (ball (p x) (T ^ e)⁻¹) ∧ s (p x) = x ∧
        ∀ ξ ∈ ball (p x) (T ^ e)⁻¹, ‖f (s ξ) - f x‖ ≤ T ^ e * ‖ξ - p x‖ := by
  -- The ball `B` of radius `T⁻ᶜ` misses `Δ = 0`, so it carries a section. On it the exhaustion is
  -- at most `2 T ≤ T²`, so `f` is at most `T ^ (2 a)`.
  obtain ⟨a, f_le⟩ := growth.exists_le_pow
  obtain ⟨c, near⟩ := Δ.exists_exhaustion_le_two_mul
  refine ⟨2 * a + 1 + c, fun {x T} ne le ↦ ?_⟩
  choose base doubles using near ne le
  have two_le : 2 ≤ T := (Δ.two_le_exhaustion _).trans le
  let B := ball (p x) (T ^ c)⁻¹
  obtain ⟨s, hs : p.IsSectionOn s B, through⟩ := p.exists_isSectionOn_of_isCoveringMapOn covering
    (convex_ball ..) base (mem_ball_self (by positivity))
  have bounded (ξ) (hξ : ξ ∈ B) : ‖f (s ξ)‖ ≤ (T ^ 2) ^ a := by
    have double_le : 2 * T ≤ T ^ 2 := by nlinarith
    refine f_le _ _ (by linarith) ?_
    grw [Real.norm_of_nonneg (Δ.exhaustion_pos _).le, hs.apply_eq ξ hξ, doubles ξ hξ, double_le]
  -- Schwarz's lemma on `B` bounds the rate at which it moves.
  have smaller : ball (p x) (T ^ (2 * a + 1 + c))⁻¹ ⊆ B :=
    ball_subset_ball (by gcongr <;> linarith)
  refine ⟨s, hs.mono smaller, through, fun ξ hξ ↦ ?_⟩
  calc ‖f (s ξ) - f x‖ ≤ 2 * (T ^ 2) ^ a / (T ^ c)⁻¹ * ‖ξ - p x‖ := by
        simpa only [Function.comp, through] using
          SeveralVariables.norm_sub_le_of_forall_mem_ball_norm_le
            (hf.analyticOnNhd_comp_section hs isOpen_ball).differentiableOn bounded (smaller hξ)
    _ ≤ T * (T ^ 2) ^ a / (T ^ c)⁻¹ * ‖ξ - p x‖ := by gcongr
    _ = T ^ (2 * a + 1 + c) * ‖ξ - p x‖ := by field

/-- **Cauchy's estimate.** If `f` is moderate, that is, holomorphic and bounded by a power of
`2 + ‖ξ‖ + 1 / |Δ(ξ)|`, then so is its derivative in a constant direction `v`. -/
theorem UniversalCover.fderiv_mem_moderateGrowth (p : UniversalCover σ) {f : p.Y → ℂ}
    (hf : f ∈ p.moderateGrowth) (v : σ → ℂ) : (p.fderiv ℂ f · v) ∈ p.moderateGrowth := by
  -- On a sheet the function moves at rate at most `ρᵉ`, so its derivative is at most `ρᵉ`.
  obtain ⟨e, sheets⟩ := p.exists_isSectionOn_norm_sub_le p.isCoveringMapOn hf.1 hf.2
  refine ⟨hf.1.fderiv_apply v,
    ((isPolyBounded_self.pow e).mul (isPolyBounded_const ‖v‖)).of_le (.of_forall fun x ↦ ?_)⟩
  set ρ := p.discr.exhaustion (p x)
  obtain ⟨s, hs, through, close⟩ := sheets (T := ρ) (p.eval_discr_ne_zero x) le_rfl
  have pos : 0 < ρ := p.discr.exhaustion_pos (p x)
  have near : ball (p x) (ρ ^ e)⁻¹ ∈ nhds (p x) := ball_mem_nhds _ (by positivity)
  have rate : ‖fderiv ℂ (f ∘ s) (p x)‖ ≤ ρ ^ e := norm_fderiv_le_of_lip' ℂ (by positivity)
    (Filter.eventually_of_mem near (by simpa [through] using close))
  calc ‖p.fderiv ℂ f x v‖ = ‖fderiv ℂ (f ∘ s) (p x) v‖ := by
        rw [← hs.fderiv_eq near, through]
    _ ≤ ρ ^ e * ‖v‖ := (fderiv ℂ _ _).le_of_opNorm_le rate v

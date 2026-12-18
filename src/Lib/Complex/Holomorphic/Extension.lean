import Lib.Complex.Holomorphic.ZeroSet

/-!
# Riemann's extension theorem

This file extends holomorphic maps of several variables across a hypersurface. Here `c` is a point
of a finite-dimensional complex normed space, `g` is analytic at `c` and not identically zero near
`c`, and `f` is a map to a Banach space.

If `f` is analytic and bounded off the zeros of `g`, then it agrees there with a map that is
analytic at `c` (`exists_analyticAt_extension_of_norm_le`). On a family of parallel discs the zeros
of `g` are isolated, so the singularities are removable, and the extension is the mean over small
circles, which is analytic in all variables. The global form is
`RiemannDomain.exists_holomorphic_extension`.

Reference: Demailly, Complex analytic and differential geometry, 2012, I 5.25, 5.26.
-/

open Complex Filter Metric Set Topology

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {g : E → ℂ} {c : E}

/-- **Mean value property** across isolated singularities. Let `f` be continuous at `0`, and
analytic and bounded on a punctured neighbourhood of each point of a closed disc about `0`. Then
`f 0` is the mean of `f` over the boundary circle, even if there are singularities on it. -/
theorem circleAverage_eq_of_norm_le {f : ℂ → F} {ρ M : ℝ} (centre : ContinuousAt f 0) (hρ : 0 < ρ)
    (hf : ∀ t ∈ closedBall (0 : ℂ) ρ, ∀ᶠ s in 𝓝[≠] t, AnalyticAt ℂ f s ∧ ‖f s‖ ≤ M) :
    Real.circleAverage f 0 ρ = f 0 := by
  -- The map `φ` of the limits of `f` is `f` except at isolated points.
  rw [← abs_of_pos hρ] at hf
  let φ (t : ℂ) := limUnder (𝓝[≠] t) f
  have eq {t} (hf : ContinuousAt f t) : φ t = f t := hf.continuousWithinAt.limUnder_eq
  have near {t} (ht : t ∈ closedBall 0 |ρ|) : f =ᶠ[𝓝[≠] t] φ :=
    (hf t ht).mono fun s hs ↦ (eq hs.1.continuousAt).symm
  have on_circle : f =ᶠ[codiscreteWithin (sphere 0 |ρ|)] φ :=
    mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun t ht ↦ (near ht.le).mono fun _ ↦ .inl
  -- As `f` is bounded, the limits exist. So `φ` is continuous, and its singularities are removable.
  have hφ : AnalyticOnNhd ℂ φ (closedBall 0 |ρ|) := fun t ht ↦ by
    have limit : Tendsto f (𝓝[≠] t) (𝓝 (φ t)) :=
      tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
        ((hf t ht).mono fun s hs ↦ hs.1.differentiableAt)
        ⟨_, (hf t ht).mono fun s hs ↦ norm_sub_le_of_le hs.2 le_rfl⟩
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_iff_punctured_nhds.2 (limit.congr' (near ht)))
    filter_upwards [hf t ht, eventually_nhdsNE_eventually_nhds_iff.2 (near ht)] with s hs same
    exact (hs.1.congr same).differentiableAt
  calc Real.circleAverage f 0 ρ
      = Real.circleAverage φ 0 ρ := Real.circleAverage_congr_codiscreteWithin on_circle hρ.ne'
    _ = φ 0 := (hφ.differentiableOn.diffContOnCl_ball subset_rfl).circleAverage
    _ = f 0 := eq centre

/-- **Riemann's extension theorem**, local form. Let `g` be analytic at `c` and not identically zero
near `c`. If near `c` and off the zeros of `g` the map `f` is analytic and bounded, then it agrees
there with a map that is analytic at `c`. -/
theorem exists_analyticAt_extension_of_norm_le [FiniteDimensional ℂ E] (hg : AnalyticAt ℂ g c)
    (often : ∃ᶠ z in 𝓝 c, g z ≠ 0) {M : ℝ}
    (hf : ∀ᶠ z in 𝓝 c, g z ≠ 0 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ M) :
    ∃ h, AnalyticAt ℂ h c ∧ ∀ᶠ z in 𝓝 c, g z ≠ 0 → h z = f z := by
  -- Let the hypotheses hold on the ball of radius `r`. Take `y = c + v` in the ball of radius
  -- `r / 3` with `g y ≠ 0`. For `z` in this smaller ball the disc `γ z t = z + t v`, `|t| < 2`,
  -- lies in the ball of radius `r`.
  obtain ⟨r, pos, on_ball⟩ := eventually_nhds_iff_ball.1 (hg.eventually_analyticAt.and hf)
  choose g_analytic f_bounded using on_ball
  have near : ball c (r / 3) ∈ 𝓝 c := ball_mem_nhds c (by positivity)
  obtain ⟨y, y_ne, hy⟩ := (often.and_eventually near).exists
  let v := y - c
  let γ (z) (t : ℂ) := z + t • v
  have disc {z} (hz : z ∈ ball c (r / 3)) : MapsTo (γ z) (ball 0 2) (ball c r) := fun t ht ↦ by
    grw [mem_ball, dist_triangle _ z, dist_self_add_left, norm_smul, (mem_ball_zero_iff.1 ht).le]
    linarith [mem_ball.1 hz, dist_eq_norm y c]
  have line (z t) : AnalyticAt ℂ (γ z) t := by fun_prop
  -- On a disc on which `g` is not identically zero, the singularities of `f` are isolated.
  have isolated {z s t} (hz : z ∈ ball c (r / 3)) (hs : s ∈ ball 0 2) (ne : g (γ z s) ≠ 0)
      (ht : t ∈ ball 0 2) : ∀ᶠ u in 𝓝[≠] t, AnalyticAt ℂ f (γ z u) ∧ ‖f (γ z u)‖ ≤ M := by
    have on_disc : AnalyticOnNhd ℂ (g ∘ γ z) (ball 0 2) :=
      .comp g_analytic (fun t _ ↦ line z t) (disc hz)
    have zeros : ∀ᶠ u in 𝓝[≠] t, g (γ z u) ≠ 0 := not_frequently.1 fun often ↦
      ne (on_disc.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_ball ht often hs)
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht), zeros] with u hu
      using f_bounded _ (disc hz hu)
  -- The disc about `c` contains `y`. So a circle of small radius `ρ` about `c` has no
  -- singularities.
  have centre : (0 : ℂ) ∈ ball 0 2 := mem_ball_self two_pos
  have about_c := isolated (s := 1) (mem_of_mem_nhds near) (by simp) (by simpa [γ, v]) centre
  obtain ⟨ρ, hρ, small⟩ := nhds_basis_closedBall.eventually_iff.1
    ((eventually_nhdsWithin_iff.1 about_c).and (isOpen_ball.mem_nhds centre))
  choose punctured subset using small
  have on_circle (θ) : AnalyticAt ℂ (f ∘ γ.uncurry) (c, circleMap 0 ρ θ) :=
    (punctured (circleMap_mem_closedBall 0 hρ.le θ) (circleMap_ne_center hρ.ne')).1.comp_of_eq
      (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)) rfl
  -- The extension is the mean of `f` over the parallel circle about `z`.
  refine ⟨fun z ↦ Real.circleAverage (f ∘ γ z) 0 ρ, ?_, ?_⟩
  · exact (analyticAt_intervalIntegral (continuous_circleMap 0 ρ) fun θ _ ↦ on_circle θ).const_smul
  · filter_upwards [near] with z hz ne
    replace ne : g (γ z 0) ≠ 0 := by simpa [γ]
    have regular : AnalyticAt ℂ (f ∘ γ z) 0 := (f_bounded _ (disc hz centre) ne).1.comp (line z 0)
    simpa [γ] using! circleAverage_eq_of_norm_le regular.continuousAt hρ fun t ht ↦
      (isolated hz centre ne (subset ht)).mono fun u ↦ .imp_left (·.comp (line z u))

end SeveralVariables

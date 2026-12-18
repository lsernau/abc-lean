import Lib.Complex.Holomorphic.Montel

/-!
# Holomorphy descends along an open analytic function

This file shows that a function of one complex variable is analytic if it is so after a nonconstant
analytic substitution. Let `χ : ℂ → ℂ` be analytic at `z` and *open at* `z`: the image of each
neighbourhood of `z` is a neighbourhood of `χ z`. If `g ∘ χ` is analytic at `z`, then `g` is
analytic at `χ z` (`AnalyticAt.of_comp_of_nhds_le`). Indeed `g` is continuous at `χ z`, and
holomorphic on a punctured neighbourhood since the zeros of `χ'` are isolated; so the singularity is
removable. They are isolated since a function with `χ' = 0` near `z` is constant near `z`
(`Complex.eventually_eq_of_hasDerivAt_zero`, also read by `Lib.Elliptic.Uniformization`).

`Lib.Complex.Uniformization.Surface` deduces that on Riemann surfaces a local inverse of a
holomorphic map is holomorphic.
-/

open Complex Filter Function Set Topology

/-- A function of a complex variable whose derivative vanishes near a point is constant near that
point. -/
theorem Complex.eventually_eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {a : ℂ} (h : ∀ᶠ t in 𝓝 a, HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 a, f t = f a := by
  obtain ⟨r, pos, rest⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Metric.ball_mem_nhds a pos] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero Metric.isPreconnected_ball
    (fun t ht ↦ (rest t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ (rest t ht).deriv)
    ht (Metric.mem_ball_self pos)

/-- Let `χ` be analytic at `z` and map each neighbourhood of `z` onto a neighbourhood of `χ z`. If
`g ∘ χ` is analytic at `z`, then `g` is analytic at `χ z`. -/
theorem AnalyticAt.of_comp_of_nhds_le {χ g : ℂ → ℂ} {z : ℂ} (hχ : AnalyticAt ℂ χ z)
    (onto : 𝓝 (χ z) ≤ map χ (𝓝 z)) (comp : AnalyticAt ℂ (g ∘ χ) z) : AnalyticAt ℂ g (χ z) := by
  -- The function `g` is continuous at `χ z` and holomorphic on a punctured neighbourhood, so
  -- Riemann's theorem on removable singularities applies.
  have continuous : ContinuousAt g (χ z) := .mono_left (tendsto_map' comp.continuousAt) onto
  have varies : ¬∀ᶠ x in 𝓝 z, χ x = χ z :=
    fun eq ↦ infinite_of_mem_nhds (χ z) (onto eq) (finite_singleton (χ z))
  have regular : ∀ᶠ x in 𝓝[≠] z, deriv χ x ≠ 0 :=
    hχ.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun zero ↦ varies <|
      eventually_eq_of_hasDerivAt_zero <| (zero.and hχ.eventually_analyticAt).mono
        fun _ ⟨eq, hx⟩ ↦ eq ▸ hx.differentiableAt.hasDerivAt
  -- If `χ x ≠ χ z`, then `x ≠ z`, so `χ` is invertible near `x`. These values fill a
  -- punctured neighbourhood of `χ z`.
  have off : ∀ᶠ x in 𝓝 z, χ x ≠ χ z → DifferentiableAt ℂ g (χ x) := by
    filter_upwards [eventually_nhdsWithin_iff.1 regular, hχ.eventually_analyticAt,
      comp.eventually_analyticAt] with x regular hx comp ne
    exact ((analyticAt_comp_iff_of_deriv_ne_zero hx
      (regular (ne_of_apply_ne χ ne))).1 comp).differentiableAt
  exact analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (eventually_nhdsWithin_iff.2 (onto off)) continuous

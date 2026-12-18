import Lib.Complex.ArcMonodromy
import Lib.Complex.Germ.Basic
import Lib.Complex.Multivalued.Model
import Lib.Field.Transcendence.Basis

/-!
# Multivalued functions of polynomial growth along an arc

This file restricts multivalued functions to meromorphic arcs. Let `p : Y → ℂ^σ ∖ {Δ = 0}` be the
universal covering. A holomorphic function on `Y` has *moderate growth*, or is *moderate*, if it is
bounded by a power of the *exhaustion* `2 + ‖ξ‖ + 1 / |Δ(ξ)|` at `ξ = p y`. An *arc* is a map
`s ↦ c s ∈ ℂ^σ` that is meromorphic at `s = 0`. If it avoids `Δ = 0` for small `s ≠ 0`, it has a
lift `τ` to `Y` in the coordinate `ζ = log s`, on which `ζ ↦ ζ + 2πi` acts by a deck transformation
`γ` (`UniversalCover.exists_isArcLift`).

For a moderate function `f` that is invariant under `γ`, the function `f (τ (log s))` is meromorphic
at `s = 0` (`IsArcLift.meromorphicAt`). Indeed, it is single valued and holomorphic on a punctured
disc, and grows at most like a power of `1 / |s|`. So if `γ` lies in the fundamental group of an
étale model and the coordinates of the arc have algebraically independent germs, the lift embeds the
function field in the germs (`IsArcLift.exists_algHom_cover`). Used in `Lib.Complex.Germ.Puiseux`,
`Lib.Complex.Multivalued.FunctionField` and `Lib.Curve.ComplexArc`.
-/

open Complex Filter meromorphicGerms MvPolynomial Set Topology

variable {σ G : Type} [Fintype σ] [Group G] {c : ℂ → σ → ℂ} {γ : G}
  (hc : ∀ i, MeromorphicAt (c · i) 0)
include hc

/-- Let `τ` lift a meromorphic arc to a Riemann domain over `ℂ^σ`, in the coordinate `ζ = log s`.
Then `τ` is holomorphic at each `ζ` whose real part is sufficiently negative. -/
theorem IsArcLift.eventually_isHolomorphicAt {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    {q : RiemannDomain Y (σ → ℂ)} {τ : ℂ → Y} (lift : IsArcLift q c γ τ) :
    ∀ᶠ ζ in comap re atBot, q.IsHolomorphicAt τ ζ := by
  have arc : ∀ᶠ s in 𝓝[≠] 0, ∀ i, AnalyticAt ℂ (c · i) s :=
    eventually_all.2 fun i ↦ (hc i).eventually_analyticAt
  filter_upwards [eventually_nhds_of_comap_re lift.lifts, map_exp_comap_re_atBot.le arc]
    with ζ near arc
  exact ⟨lift.continuous.continuousAt,
    ((AnalyticAt.pi arc).comp analyticAt_cexp).congr (.symm near)⟩

variable {p : UniversalCover σ} {τ : ℂ → p.Y}

omit hc in
/-- Let the coordinates of the arc `c` have germs `η` with `Δ(η) ≠ 0`. Then `c` has a lift `τ` to
the universal covering, in the coordinate `ζ = log s`, with `τ (ζ + 2πi) = γ τ(ζ)` for some deck
transformation `γ`. -/
theorem UniversalCover.exists_isArcLift {η : σ → meromorphicGerms}
    (hc : ∀ i, (η i).val.HasSumNearZero (c · i)) (ne : aeval η p.discr ≠ 0) :
    ∃ (γ : deck p) (τ : _), IsArcLift p c γ τ := by
  -- The arc avoids `Δ = 0` for small `s ≠ 0`.
  have points : ∀ᶠ s in 𝓝[≠] 0, ∃ x : p.base, x = c s :=
    ((hasSumNearZero_aeval hc _).eventually_ne_zero (by simpa)).mono fun s hs ↦ ⟨⟨_, hs⟩, rfl⟩
  obtain ⟨c', eq⟩ := points.choice
  have continuous : ∀ᶠ s in 𝓝[≠] 0, ContinuousAt c' s := by
    filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 eq,
      eventually_all.2 fun i ↦ (hc i).meromorphicAt.eventually_analyticAt] with s eq analytic
    exact IsInducing.subtypeVal.continuousAt_iff.2
      ((AnalyticAt.pi analytic).continuousAt.congr (.symm eq))
  obtain ⟨γ, τ, hτ, turn, lifts⟩ := p.isQuotientCoveringMap.exists_isArcLift continuous
  exact ⟨γ, τ, hτ, turn, (lifts.fun_comp Subtype.val).trans (map_exp_comap_re_atBot.le eq)⟩

/-- Let `τ` lift a meromorphic arc to the universal covering, with `τ (ζ + 2πi) = γ τ(ζ)` for a deck
transformation `γ`. If `f` is moderate (holomorphic, of polynomial growth) and invariant under `γ`,
then `s ↦ f (τ (log s))` is meromorphic at `0`. -/
theorem IsArcLift.meromorphicAt {γ : deck p} (lift : IsArcLift p c γ τ) {f : p.Y → ℂ}
    (hf : f ∈ p.moderateGrowth) (fixed : ∀ y, f (γ • y) = f y) : MeromorphicAt (f ∘ τ ∘ log) 0 := by
  -- The function is holomorphic on a punctured disc, as one sees in the coordinate `ζ`.
  have analytic : ∀ᶠ s in 𝓝[≠] 0, AnalyticAt ℂ (f ∘ τ ∘ log) s := by
    suffices ∀ᶠ ζ in comap re atBot, AnalyticAt ℂ (f ∘ τ ∘ log) (exp ζ) by
      rwa [← map_exp_comap_re_atBot, eventually_map]
    have single_valued : (f ∘ τ ∘ log) ∘ exp = f ∘ τ := lift.comp_log_exp fixed
    filter_upwards [lift.eventually_isHolomorphicAt hc] with ζ holomorphic
    have along : AnalyticAt ℂ (f ∘ τ) ζ := hf.1.analyticAt_comp holomorphic
    rwa [← analyticAt_comp_iff_of_deriv_ne_zero analyticAt_cexp (by simp), single_valued]
  -- It is bounded by a power of `1 / |s|`, as the terms of the exhaustion
  -- `2 + ‖c s‖ + 1 / |Δ(c s)|` are norms of meromorphic functions.
  have discr : MeromorphicAt (fun s ↦ (eval (c s) p.discr)⁻¹) 0 := by
    simp only [eval_eq']
    fun_prop
  have exhaustion : IsPolyBounded (𝓝[≠] 0) (p.discr.exhaustion ∘ c) (·⁻¹) := by
    simpa only [norm_inv] using!
      ((isPolyBounded_const 2).add (IsPolyBounded.pi fun i ↦ (hc i).isPolyBounded).norm).add
        discr.isPolyBounded.norm
  have growth : IsPolyBounded (𝓝[≠] 0) (f ∘ τ ∘ log) (·⁻¹) :=
    hf.2.comp (exhaustion.congr (lift.eventuallyEq_log.symm.fun_comp _))
  exact growth.meromorphicAt analytic

omit hc in
/-- Let `M` be an affine model of the function field `K`, finite and étale over `ℂ^σ ∖ {Δ = 0}`, and
`B` the universal cover of its complex points. Let the arc `s ↦ c s` in the base have coordinates
with algebraically independent germs `η`. Let `τ` be a lift of `ζ ↦ c (e^ζ)` to the cover, with
`τ (ζ + 2πi) = h τ(ζ)` for some `h` in the fundamental group of `M`. Then `K` has an embedding in
the field of meromorphic germs that sends the coordinates to `η` and each regular function `b` to
the germ of its values at the points under `τ (log s)`. -/
theorem IsArcLift.exists_algHom_cover {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
    {ξ : σ → K} {M : EtaleModel k ξ} {B : M.Cover} {h : B.group} {τ : ℂ → B.Y}
    (lift : IsArcLift B.p c h.1 τ) {η : σ → meromorphicGerms}
    (independent : AlgebraicIndependent k η) (hc : ∀ i, (η i).val.HasSumNearZero (c · i)) :
    ∃ φ : K →ₐ[k] meromorphicGerms, (∀ i, φ (ξ i) = η i) ∧
      ∀ b : M.ring, (φ b).val.HasSumNearZero fun s ↦ B (τ (log s)) b := by
  -- The regular functions have germs `χ` along the lift. Those of the coordinates are `η`.
  have meromorphic (b) : MeromorphicAt (fun s ↦ B (τ (log s)) b) 0 :=
    lift.meromorphicAt (fun i ↦ (hc i).meromorphicAt) (B.apply_mem_moderateGrowth b)
      fun y ↦ congr($(B.apply_smul h y) b)
  obtain ⟨χ, hχ⟩ := exists_algHom_represents meromorphic
  have coord (i) : χ (M.coord i) = η i := eq_of_eventuallyEq (hχ _) (hc i) <|
    lift.eventuallyEq_log.mono fun s above ↦ congrFun ((B.branch.apply_eq _).trans above) i
  -- So `χ` is injective, and extends to the field.
  have injective : Function.Injective χ :=
    M.etale.isTranscendenceBasis.injective_of_algebraicIndependent_comp
      (by rwa [← funext coord] at independent)
  obtain ⟨φ, extension⟩ : ∃ φ : K →ₐ[k] meromorphicGerms, ∀ a : M.ring, φ a = χ a :=
    ⟨IsFractionRing.liftAlgHom injective, IsFractionRing.lift_algebraMap injective⟩
  exact ⟨φ, fun i ↦ (extension _).trans (coord i), by simpa only [extension] using! hχ⟩

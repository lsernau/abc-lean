import Lib.Projective.Cone.Proportional

/-!
# Weierstrass products and homogeneous coordinates of curves

This file proves Weierstrass's theorem that there is a meromorphic function on `ℂ` with prescribed
zeros and poles (`Complex.weierstrass_product`), and deduces that a holomorphic map from a closed
connected set in `ℂ` to projective space has analytic homogeneous coordinates without a common zero
(`exists_analyticOnNhd_proportional`).

Such a map is given by a function `v : ℂ → α → ℂ`, not necessarily continuous, that near each point
is a nonzero multiple of an analytic map `q`; this is written `Proportional (v t) (q t)`. Its affine
coordinates in one chart are meromorphic, and a function with the opposite divisor clears their
poles. This is used on `ℂ` for Brody's theorem, and on the closed disc for the images of discs.

Reference: Rudin, Real and complex analysis, 1987, Thm 15.9.
-/

open Filter Metric Set Topology

namespace Complex

/-- **Elementary factors.** There is an entire function `(z - a) exp (P z)`, with a simple zero at
`a` and no other, that is as close to `1` as we please on the disc of radius `|a| / 2`. -/
theorem exists_weierstrassFactor (a : ℂ) {U : Set ℂ} (hU : U ∈ 𝓝 1) :
    ∃ P, Differentiable ℂ P ∧ ∀ z ∈ ball 0 (‖a‖ / 2), (z - a) * exp (P z) ∈ U := by
  -- Subtract from `log (1 - z / a)` a Taylor polynomial of high degree `k`.
  obtain ⟨δ, pos, close⟩ := Metric.eventually_nhds_iff.1 (continuous_exp.tendsto' 0 1 exp_zero hU)
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one pos one_half_lt_one
  refine ⟨fun z ↦ -log (-a) - logTaylor (k + 1) (-z / a), ?_, fun z hz ↦ ?_⟩
  · unfold logTaylor
    fun_prop
  have ne : a ≠ 0 := by simpa using pos_of_mem_ball hz
  have half : ‖-z / a‖ ≤ 1 / 2 := by
    grw [norm_div, norm_neg, mem_ball_zero_iff.1 hz]
    simp [field]
  have lt := half.trans_lt one_half_lt_one
  have remainder := calc ‖log (1 + -z / a) - logTaylor (k + 1) (-z / a)‖
    _ ≤ ‖-z / a‖ ^ (k + 1) * (1 - ‖-z / a‖)⁻¹ / (k + 1) := norm_log_sub_logTaylor_le k lt
    _ ≤ (1 / 2) ^ (k + 1) * (1 - 1 / 2)⁻¹ / 1 := by
      gcongr
      simp
    _ = (1 / 2) ^ k := by ring
    _ < δ := small
  convert close ((dist_zero_right _).trans_lt remainder) using 1
  rw [exp_sub, exp_sub, exp_log (slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one lt)), exp_neg,
    exp_log (neg_ne_zero.2 ne)]
  field

/-- **The Weierstrass product theorem.** Let `m : ℂ → ℤ` vanish outside a closed discrete set. There
is a meromorphic function on `ℂ` that has order exactly `m z` at each point `z`. -/
theorem weierstrass_product {m : ℂ → ℤ} (closed : IsClosed m.support)
    (discrete : IsDiscrete m.support) :
    ∃ H : ℂ → ℂ, ∀ z, MeromorphicAt H z ∧ meromorphicOrderAt H z = m z := by
  -- The support `S` is countable. Multiply factors `W a` within `ε a` of `1`, with `∑ ε a < ∞`.
  classical
  let S := m.support
  obtain ⟨ε, pos, _, sum, -⟩ :=
    (closed.isLindelof.countable_of_isDiscrete discrete).exists_pos_hasSum_le one_pos
  have tolerance (a : S) : ∀ᶠ w in 𝓝 (1 : ℂ), ‖w ^ m a - 1‖ ≤ ε a := by
    simpa [dist_eq_norm] using (continuousAt_zpow₀ (1 : ℂ) (m a) (by simp)).eventually
      (eventually_mem_set.2 (closedBall_mem_nhds _ (pos a)))
  choose P hP close using fun a : S ↦ exists_weierstrassFactor a (tolerance a)
  let W (a : S) (t) := ((t - a) * exp (P a t)) ^ m a
  refine ⟨fun t ↦ ∏' a, W a t, fun z ↦ ?_⟩
  -- Remove `t - z` from the factor at `z`. On a neighbourhood `N` of `z` without other points of
  -- `S`, the new factors `V a` are holomorphic without zeros, and their product `u` converges
  -- locally uniformly.
  let V (a : S) (t : ℂ) := ((if a = z then 1 else t - a.1) * exp (P a t)) ^ m a
  let u (t) := ∏' a, V a t
  let N := ball z 1 \ (S \ {z})
  have isOpen : IsOpen N :=
    isOpen_ball.sdiff (isClosed_of_subset_discrete_closed sdiff_subset discrete closed)
  have near : N ∈ 𝓝 z := isOpen.mem_nhds (by simp [N])
  have ne (a : S) (t) (ht : t ∈ N) :
      (if a = z then 1 else t - a.1) * exp (P a t) ≠ 0 := by grind [exp_ne_zero]
  have hV (a) : DifferentiableOn ℂ (V a) N := .zpow (by split_ifs <;> fun_prop) (.inl (ne a))
  have far : Tendsto (fun a : S ↦ ‖a.1‖) cofinite atTop :=
    tendsto_norm_cocompact_atTop.comp (closed.tendsto_coe_cofinite_of_isDiscrete discrete)
  have bound : ∀ᶠ a in cofinite, ∀ t ∈ N, ‖V a t - 1‖ ≤ ε a := by
    filter_upwards [far.eventually_ge_atTop (2 * (1 + ‖z‖))] with a far t ht
    have ne : a.1 ≠ z := by grind [norm_nonneg z]
    simpa [V, ne] using close a t (ball_subset_ball' (by simp; linarith) ht.1)
  have product : HasProdLocallyUniformlyOn V u N := by
    simpa using sum.summable.hasProdLocallyUniformlyOn_one_add isOpen bound
      fun a ↦ (hV a).continuousOn.sub continuousOn_const
  have analytic : AnalyticAt ℂ u z :=
    (TendstoLocallyUniformlyOn.differentiableOn product
      (.of_forall fun _ ↦ by fun_prop) isOpen).analyticAt near
  have centre := mem_of_mem_nhds near
  have u_ne : u z ≠ 0 := by
    have absolute : Summable (‖V · z - 1‖) := sum.summable.of_norm_bounded_eventually
      (bound.mono fun a le ↦ by simpa using le z centre)
    have V_ne (a) : V a z ≠ 0 := zpow_ne_zero _ (ne a z centre)
    simpa using tprod_one_add_ne_zero_of_summable (by simp [V_ne]) absolute
  -- The removed factor is `(t - z) ^ m z`, which is `1` if `z ∉ S`.
  have factor : ∀ᶠ t in 𝓝[≠] z, ∏' a, W a t = (t - z) ^ m z • u t := by
    filter_upwards [nhdsWithin_le_nhds near] with t ht
    have removed : HasProd (fun a : S ↦ if a = z then (t - z) ^ m z else 1) ((t - z) ^ m z) :=
      (hasProd_subtype_iff_of_mulSupport_subset
        (by simp +contextual [S, subset_def, not_imp_not])).2 (hasProd_ite_eq z _)
    have eq (a) : W a t = (if a = z then (t - z) ^ m z else 1) * V a t := by
      by_cases eq : a = z <;> simp [V, W, eq, mul_zpow]
    simpa only [eq] using! (removed.mul (product.hasProd ht)).tprod_eq
  have meromorphic : MeromorphicAt (fun t ↦ ∏' a, W a t) z :=
    MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.2 ⟨m z, u, analytic, factor⟩
  exact ⟨meromorphic, (meromorphicOrderAt_eq_int_iff meromorphic).2 ⟨u, analytic, u_ne, factor⟩⟩

end Complex

/-- Let `v` be proportional to an analytic map near each point of a closed connected set `U ⊆ ℂ`,
and not zero at some point of `U`. Then there is one analytic map `F` without zeros on `U` that is
proportional to `v` at each point of `U` where `v` is not zero. -/
theorem SeveralVariables.exists_analyticOnNhd_proportional {α : Type} [Fintype α] {U : Set ℂ}
    (closed : IsClosed U) (connected : IsPreconnected U) {v : ℂ → α → ℂ} {z₀ : ℂ} (mem : z₀ ∈ U)
    (ne : v z₀ ≠ 0)
    (lifts : ∀ z ∈ U, ∃ q, AnalyticAt ℂ q z ∧ ∀ᶠ t in 𝓝 z, Proportional (v t) (q t)) :
    ∃ F, AnalyticOnNhd ℂ F U ∧ ∀ z ∈ U, F z ≠ 0 ∧ (v z ≠ 0 → Proportional (v z) (F z)) := by
  -- The affine coordinates `W` in a chart `i` at `z₀` are meromorphic. They are not zero near `z₀`,
  -- so their order is finite everywhere, by the identity theorem.
  choose! q hq above using lifts
  obtain ⟨i, chart⟩ := Function.ne_iff.1 ((above z₀ mem).self_of_nhds.ne_zero ne)
  have coordinate {z} (hz : z ∈ U) : AnalyticAt ℂ (q z · i) z := analyticAt_pi_iff.1 (hq z hz) i
  let W (t) := (v t i)⁻¹ • v t
  have affine {z} (hz : z ∈ U) : ∀ᶠ t in 𝓝[≠] z, (q z t i)⁻¹ • q z t = W t :=
    nhdsWithin_le_nhds <| (above z hz).mono fun t ⟨c, hc, eq⟩ ↦ by simp [W, eq, smul_smul, hc]
  have meromorphic : MeromorphicOn W U := fun z hz ↦
    ((coordinate hz).meromorphicAt.inv.smul (hq z hz).meromorphicAt).congr (affine hz)
  have start : ∀ᶠ t in 𝓝[≠] z₀, W t ≠ 0 := by
    filter_upwards [affine mem,
      nhdsWithin_le_nhds ((coordinate mem).continuousAt.eventually_ne chart)] with t eq ne
    exact Function.ne_iff.2 ⟨i, by simpa [← eq] using ne⟩
  have finite {z} (hz : z ∈ U) : meromorphicOrderAt W z ≠ ⊤ :=
    meromorphic.meromorphicOrderAt_ne_top_of_isPreconnected connected mem hz
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (meromorphic z₀ mem)).2 start)
  -- Let `H` have the opposite divisor, and let `F` be `H • W` with its removable singularities
  -- filled in. Then `F` has order `0` everywhere.
  let D := -MeromorphicOn.divisor W U
  obtain ⟨H, hH⟩ := Complex.weierstrass_product (D.closedSupport closed) D.discreteSupport
  have cleared : MeromorphicOn (H • W) U := fun z hz ↦ (hH z).1.smul (meromorphic z hz)
  let F := toMeromorphicNFOn (H • W) U
  have order {z} (hz : z ∈ U) : meromorphicOrderAt F z = 0 := by
    obtain ⟨n, eq⟩ := WithTop.ne_top_iff_exists.1 (finite hz)
    rw [meromorphicOrderAt_toMeromorphicNFOn cleared hz,
      meromorphicOrderAt_smul (hH z).1 (meromorphic z hz), (hH z).2]
    simp [D, meromorphic, hz, ← eq]
  -- So `F` is analytic without zeros. It is proportional to `q z` on a punctured neighbourhood of
  -- `z`, and by continuity at `z`.
  have normal := meromorphicNFOn_toMeromorphicNFOn (H • W) U
  have analytic : AnalyticOnNhd ℂ F U := fun z hz ↦
    (normal hz).meromorphicOrderAt_nonneg_iff_analyticAt.1 (order hz).ge
  have F_ne {z} (hz : z ∈ U) : F z ≠ 0 := (normal hz).meromorphicOrderAt_eq_zero_iff.1 (order hz)
  refine ⟨F, analytic, fun z hz ↦ ⟨F_ne hz, fun ne ↦ (above z hz).self_of_nhds.trans ?_⟩⟩
  refine .of_tendsto (l := 𝓝[≠] z) ((above z hz).self_of_nhds.ne_zero ne) (F_ne hz)
    (hq z hz).continuousAt.continuousWithinAt (analytic z hz).continuousAt.continuousWithinAt ?_
  filter_upwards [cleared.toMeromorphicNFOn_eq_self_on_nhdsNE hz, affine hz,
    nhdsWithin_le_nhds ((analytic z hz).continuousAt.eventually_ne (F_ne hz))]
    with t (eq : F t = H t • W t) affine ne
  exact .of_mem_span (by simp [eq, ← affine, Submodule.smul_mem]) ne

import Lib.Complex.Holomorphic.Osgood
import Lib.Topology.Ultralimit

/-!
# Montel's theorem and a weak form of Vitali's theorem

This file shows that limits of locally bounded families of holomorphic maps are holomorphic. The
maps `f i` go from a finite-dimensional complex normed space `E` to a Banach space `F`, limits are
taken along a filter `l` on the indices, and holomorphic means complex differentiable. A family is
locally bounded at a point if on some neighbourhood of it almost all `f i` are holomorphic and
bounded by one constant (`IsLocallyBoundedFamily`).

A pointwise limit of such a family is holomorphic, and the derivatives converge
(`IsLocallyBoundedFamily.analyticAt_of_tendsto`): by Schwarz's lemma the convergence is locally
uniform, and by Cauchy's estimate so is that of the derivatives. If `F` has finite dimension too, a
limit exists along every ultrafilter (`exists_analyticOnNhd_tendstoLocallyUniformlyOn`). Series
with locally bounded sums of norms are differentiated term by term (`analyticAt_tsum`).
These results are used for Poincaré series and in uniformization.

Reference: Demailly, Complex analytic and differential geometry, 2012, I 3.12; Vitali 1903.
-/

open Asymptotics Filter Metric Set Topology

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {U : Set E} {ι : Type*} {l : Filter ι} {f : ι → E → F} {g : E → F} {c : E}

/-! ### Locally bounded families -/

/-- The family `f` is locally bounded at `c` along the filter `l`: on some neighbourhood of `c`
almost all `f i` are holomorphic and bounded by one constant. This is the hypothesis of the theorems
of Vitali and Montel. -/
def IsLocallyBoundedFamily (f : ι → E → F) (l : Filter ι) (c : E) : Prop :=
  ∃ V ∈ 𝓝 c, ∃ M : ℝ, ∀ᶠ i in l, DifferentiableOn ℂ (f i) V ∧ ∀ y ∈ V, ‖f i y‖ ≤ M

namespace IsLocallyBoundedFamily

/-- On a neighbourhood `U` of `c` let almost all `f i` be holomorphic, with norms at most one
function `b` that is bounded above near `c`. Then the family is locally bounded at `c`. -/
theorem of_norm_le {b : E → ℝ} (hU : U ∈ 𝓝 c) (hb : IsBoundedUnder (· ≤ ·) (𝓝 c) b)
    (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) U ∧ ∀ y ∈ U, ‖f i y‖ ≤ b y) :
    IsLocallyBoundedFamily f l c :=
  have ⟨M, le_M⟩ := hb
  ⟨_, inter_mem hU le_M, M, hf.mono fun _ ⟨holomorphic, le⟩ ↦
    ⟨holomorphic.mono inter_subset_left, fun y hy ↦ (le y hy.1).trans hy.2⟩⟩

/-- A family that is locally bounded at `c` is equicontinuous there: if its values `f i c` tend to
`a` along `l`, then `f i z` tends to `a` as `i` runs along `l` and `z → c` at once. -/
theorem tendsto_prod (hf : IsLocallyBoundedFamily f l c) {a : F}
    (lim : Tendsto (f · c) l (𝓝 a)) : Tendsto ↿f (l ×ˢ 𝓝 c) (𝓝 a) := by
  -- The members stay uniformly close to their values at `c`.
  obtain ⟨V, hV, M, bounded⟩ := hf
  have small : Tendsto (fun q : ι × E ↦ f q.1 q.2 - f q.1 c) (l ×ˢ 𝓝 c) (𝓝 0) :=
    NormedAddGroup.tendsto_nhds_zero.2 fun ε pos ↦
      (bounded.prod_mk (eventually_norm_sub_lt F hV M pos)).mono
        fun _ ⟨⟨holomorphic, le⟩, close⟩ ↦ close _ holomorphic le
  simpa using! small.add (lim.comp tendsto_fst)

/-- A locally bounded family that converges pointwise on a set converges locally uniformly there. -/
theorem tendstoLocallyUniformlyOn (hf : ∀ z ∈ U, IsLocallyBoundedFamily f l z)
    (lim : ∀ z ∈ U, Tendsto (f · z) l (𝓝 (g z))) : TendstoLocallyUniformlyOn f g l U := by
  -- Near each point `z` both `f i` and `f j` are close to `g z`, and so to each other.
  refine tendstoLocallyUniformlyOn_iff_filter.2 fun z hz ↦ ?_
  have limit : Tendsto ↿f (l ×ˢ 𝓝 z) (𝓝 (g z)) := (hf z hz).tendsto_prod (lim z hz)
  have cauchy : UniformCauchySeqOnFilter f l (𝓝 z) := fun u hu ↦
    (limit.comp (tendsto_fst.prodMap tendsto_id)).prodMk_nhds
      (limit.comp (tendsto_snd.prodMap tendsto_id)) (nhds_le_uniformity _ hu)
  exact (cauchy.mono_right nhdsWithin_le_nhds).tendstoUniformlyOnFilter_of_tendsto
    (eventually_nhdsWithin_of_forall lim)

variable [FiniteDimensional ℂ E] [CompleteSpace F] [l.NeBot]

/-- **A weak form of Vitali's theorem.** If a family is locally bounded at `c` and converges
pointwise to `g` near `c`, then `g` is analytic at `c`, and the derivatives of the members at `c`
converge to that of `g`. Classically, convergence on a set of uniqueness suffices; this is not
proved here. The convergence is locally uniform by
`IsLocallyBoundedFamily.tendstoLocallyUniformlyOn`. -/
theorem analyticAt_of_tendsto (hf : IsLocallyBoundedFamily f l c)
    (lim : ∀ᶠ z in 𝓝 c, Tendsto (f · z) l (𝓝 (g z))) :
    AnalyticAt ℂ g c ∧ Tendsto (fun i ↦ fderiv ℂ (f i) c) l (𝓝 (fderiv ℂ g c)) := by
  -- The family converges uniformly on a closed ball about `c`.
  obtain ⟨V, hV, M, bounded⟩ := hf
  obtain ⟨r, hr, inside⟩ :=
    nhds_basis_closedBall.eventually_iff.1 ((eventually_mem_nhds_iff.2 hV).and lim)
  have uniform : TendstoUniformlyOn f g l (closedBall c r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall c r)).1 <|
      tendstoLocallyUniformlyOn (fun z hz ↦ ⟨V, (inside hz).1, M, bounded⟩) fun z hz ↦ (inside hz).2
  have holomorphic : ∀ᶠ i in l, DifferentiableOn ℂ (f i) (ball c r) :=
    bounded.mono fun i hi ↦ hi.1.mono fun z hz ↦ mem_of_mem_nhds (inside hz.out.le).1
  -- By Cauchy's estimate the derivatives are uniformly Cauchy on the ball of half the radius.
  have lt := half_lt_self hr
  have derivatives : UniformCauchySeqOn (fun i ↦ fderiv ℂ (f i)) l (ball c (r / 2)) := by
    intro u hu
    obtain ⟨ε, hε, small⟩ := uniformity_basis_dist_le.mem_iff.1 hu
    filter_upwards [holomorphic.prod_mk holomorphic, uniform.uniformCauchySeqOn _
      (dist_mem_uniformity (mul_pos hε (sub_pos.2 lt)))] with (i, j) ⟨hi, hj⟩ close z hz
    have near : ball c r ∈ 𝓝 z := isOpen_ball.mem_nhds (hz.trans lt)
    refine small (?_ : dist _ _ ≤ ε)
    rw [dist_eq_norm, ← fderiv_sub (hi.differentiableAt near) (hj.differentiableAt near)]
    exact norm_fderiv_le_of_mem_ball (hi.sub hj)
      (fun y hy ↦ (dist_eq_norm ..).ge.trans (close y hy.out.le).le) lt le_rfl z hz
  -- So they converge uniformly there, and their limit is the derivative of `g`.
  choose! g' limit using fun z hz ↦
    cauchy_map_iff_exists_tendsto.1 (derivatives.cauchy_map (x := z) hz)
  have uniformly : TendstoUniformlyOn (fun i ↦ fderiv ℂ (f i)) g' l (ball c (r / 2)) :=
    derivatives.tendstoUniformlyOn_of_tendsto limit
  have derivative (z) (hz : z ∈ ball c (r / 2)) : HasFDerivAt g (g' z) z :=
    have near : ball c r ∈ 𝓝 z := isOpen_ball.mem_nhds (hz.trans lt)
    hasFDerivAt_of_tendstoUniformlyOnFilter
      (uniformly.tendstoUniformlyOnFilter.mono_right (le_principal_iff.2 (isOpen_ball.mem_nhds hz)))
      ((holomorphic.prod_mk (eventually_mem_nhds_iff.2 near)).mono fun _ ⟨h, hy⟩ ↦ h.hasFDerivAt hy)
      (eventually_of_mem near fun y hy ↦ (inside hy.out.le).2)
  have centre : c ∈ ball c (r / 2) := mem_ball_self (half_pos hr)
  refine ⟨?_, (derivative c centre).fderiv ▸ limit c centre⟩
  -- A map that is differentiable near `c` is analytic at `c`.
  exact analyticAt_iff_eventually_differentiableAt.2
    ((isOpen_ball.eventually_mem centre).mono fun z hz ↦ (derivative z hz).differentiableAt)

end IsLocallyBoundedFamily

variable [FiniteDimensional ℂ E]

/-- **Montel's theorem.** A family of maps between finite-dimensional spaces that is locally bounded
along an ultrafilter at each point of `U` converges locally uniformly on `U` to a map that is
analytic at these points. -/
theorem exists_analyticOnNhd_tendstoLocallyUniformlyOn [FiniteDimensional ℂ F]
    {𝒰 : Ultrafilter ι} (hf : ∀ z ∈ U, IsLocallyBoundedFamily f 𝒰 z) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ TendstoLocallyUniformlyOn f g 𝒰 U := by
  let g (y) := limUnder 𝒰 (f · y)
  have lim (z) (hz : z ∈ U) : ∀ᶠ y in 𝓝 z, Tendsto (f · y) 𝒰 (𝓝 (g y)) :=
    have ⟨V, hV, M, hM⟩ := hf z hz
    eventually_of_mem hV fun y hy ↦ 𝒰.tendsto_limUnder_of_norm_le (hM.mono fun _ hi ↦ hi.2 y hy)
  exact ⟨g, fun z hz ↦ ((hf z hz).analyticAt_of_tendsto (lim z hz)).1,
    IsLocallyBoundedFamily.tendstoLocallyUniformlyOn hf fun z hz ↦ (lim z hz).self_of_nhds⟩

/-! ### Series -/

variable [CompleteSpace F] {b : E → ℝ}

/-- Let the `f i` be holomorphic on a neighbourhood `U` of `c`, and let all finite sums of their
norms be at most a continuous function `b` on `U`. Then the sum of the series is analytic at
`c`, and its derivative in each direction is the sum of those of the terms. -/
theorem analyticAt_tsum (hU : U ∈ 𝓝 c) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ContinuousOn b U)
    (le : ∀ z ∈ U, ∀ S : Finset ι, ∑ i ∈ S, ‖f i z‖ ≤ b z) : AnalyticAt ℂ (∑' i, f i ·) c ∧
      ∀ v, HasSum (fun i ↦ fderiv ℂ (f i) c v) (fderiv ℂ (∑' i, f i ·) c v) := by
  -- The partial sums `s S` are bounded near `c`, and converge.
  let s (S : Finset ι) (z) := ∑ i ∈ S, f i z
  have bounded : IsLocallyBoundedFamily s atTop c :=
    .of_norm_le hU (hb.continuousAt hU).isBoundedUnder_le <| .of_forall fun S ↦
      ⟨.fun_sum fun i _ ↦ hf i, fun y hy ↦ (norm_sum_le ..).trans (le y hy S)⟩
  have lim (z) (hz : z ∈ U) : Tendsto (s · z) atTop (𝓝 (∑' i, f i z)) :=
    (summable_of_sum_le (fun _ ↦ norm_nonneg _) (le z hz)).of_norm.hasSum
  have termwise (S) : fderiv ℂ (s S) c = ∑ i ∈ S, fderiv ℂ (f i) c :=
    fderiv_fun_sum fun i _ ↦ (hf i).differentiableAt hU
  obtain ⟨analytic, limit⟩ := bounded.analyticAt_of_tendsto (eventually_of_mem hU lim)
  exact ⟨analytic, fun v ↦ (ContinuousLinearMap.apply ℂ F v).hasSum (limit.congr termwise)⟩

end SeveralVariables

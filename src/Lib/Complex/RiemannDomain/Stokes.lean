import Lib.Analysis.TensorPowerTrick
import Lib.Complex.ArcMonodromy

/-!
# Stokes' inequality on the punctured plane

This file states Green's theorem for the plane minus a finite set `B` as an inequality between
integrals around its ends, which are the points of `B` and infinity. The curl of a real one-form `ω`
is the function with `dω = curl ω · dx ∧ dy`.
An end is an element `e` of `Option ℂ`, with `none` for infinity. Near it we use the local parameter
`s`, for the point `β + s` or `1 / s` (`endParam`), and the logarithmic parameter `ζ` with
`s = exp (N ζ)` (`endLogParam`). The vertical segment from `x` to `x + 2πi` then runs `N` times
around the end; the integral of `ω` along this loop, that is, of its pull-back along the segment
(`Complex.lineIntegral`), is called a period.

Let `ω` be `C¹` with nonnegative curl outside `B`. Cut it off in small discs about the points of
`B`. By Stokes' formula on discs (`Complex.integral_curl_ball`) the periods are multiples of
integrals of the curl, and their sum is `-N` times the integral over a large disc without the small
ones. So for all sufficiently negative `x` the sum of the periods of `ω` at the ends is at most zero
(`eventually_sum_lineIntegral_nonpos`). The local parameters are used in `Lib.Curve.ComplexArc`,
and the periods in the Milnor–Wood inequality of `New.Curves.SharpMordell`.

Reference: Green's theorem.
-/

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped Real Manifold

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : ℂ → ℂ →L[ℝ] ℝ}

/-! ### Line integrals -/

/-- The integral of the real one-form `ω` along the vertical segment from `x` to `x + 2πi`. -/
noncomputable def lineIntegral (ω : ℂ → ℂ →L[ℝ] ℝ) (x : ℝ) : ℝ :=
  ∫ y in 0..2 * π, ω (x + y * I) I

/-- The pull-back to `ℂ` of the one-form `ω` on `E` along the map `ψ`. Its integral along a path is
that of `ω` along the image of the path. A bilinear form `S` is the one-form `S (x, dx)`, and its
pull-back is `S (ψ, dψ)`. -/
noncomputable abbrev pullbackForm (ω : E → E →L[ℝ] ℝ) (ψ : ℂ → E) (ζ : ℂ) : ℂ →L[ℝ] ℝ :=
  ω (ψ ζ) ∘L fderiv ℝ ψ ζ

/-- A form that is continuous on the line `Re ζ = x` has a continuous integrand along it. -/
theorem continuous_apply_I {x : ℝ} (hω : ∀ ζ, ζ.re = x → ContinuousAt ω ζ) :
    Continuous fun y : ℝ ↦ ω (x + y * I) I :=
  continuous_iff_continuousAt.2 fun y ↦
    ((hω _ (by simp)).comp (f := fun y : ℝ ↦ x + y * I) (by fun_prop)).clm_apply continuousAt_const

/-- If `ω` is a finite sum of continuous forms on the line `Re ζ = x`, its integral is the sum of
theirs. -/
theorem lineIntegral_eq_sum {ι : Type*} [Fintype ι] {η : ι → ℂ → ℂ →L[ℝ] ℝ} {x : ℝ}
    (eq : ∀ ζ, ζ.re = x → ω ζ = ∑ i, η i ζ) (hη : ∀ i ζ, ζ.re = x → ContinuousAt (η i) ζ) :
    lineIntegral ω x = ∑ i, lineIntegral (η i) x := by
  simpa [lineIntegral, eq] using intervalIntegral.integral_finsetSum
    fun i _ ↦ (continuous_apply_I (hη i)).intervalIntegrable _ _

/-! ### Stokes' formula on a disc -/

/-- The curl of a real one-form `ω` on `ℂ`: the density of `dω` with respect to area. For
`ω = P dx + Q dy` it is `∂Q/∂x - ∂P/∂y`. -/
noncomputable def curl (ω : ℂ → ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ := fderiv ℝ ω z 1 I - fderiv ℝ ω z I 1

theorem curl_congr {ω' : ℂ → ℂ →L[ℝ] ℝ} {z : ℂ} (h : ω =ᶠ[𝓝 z] ω') : curl ω z = curl ω' z := by
  rw [curl, curl, h.fderiv_eq]

theorem curl_sum {ι : Type*} {s : Finset ι} {ω : ι → ℂ → ℂ →L[ℝ] ℝ} {z : ℂ}
    (hω : ∀ i ∈ s, DifferentiableAt ℝ (ω i) z) :
    curl (fun y ↦ ∑ i ∈ s, ω i y) z = ∑ i ∈ s, curl (ω i) z := by
  simp [curl, fderiv_fun_sum hω]

/-- **The curl of a product.** For a bilinear form `S` and a `C²` map `F` the one-form `S (F, dF)`
is `C¹`. Its curl is `S (dF 1, dF i) - S (dF i, dF 1)`, as second derivatives are symmetric. -/
theorem curl_pullbackForm (S : E →L[ℝ] E →L[ℝ] ℝ) {F : ℂ → E} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    letI D := fderiv ℝ F z
    ContDiffAt ℝ 1 (pullbackForm S F) z ∧
      curl (pullbackForm S F) z = S (D 1) (D I) - S (D I) (D 1) := by
  have second : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right le_rfl
  -- By the product rule the derivative along `v` is `S (dF v, dF) + S (F, d²F v)`.
  have product : HasFDerivAt (pullbackForm S F) _ z :=
    (S.hasFDerivAt.comp z (hF.differentiableAt two_ne_zero).hasFDerivAt).clm_comp
      (second.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨(S.contDiff.comp_contDiffAt z (hF.of_le one_le_two)).clm_comp second, ?_⟩
  simp [curl, product.fderiv, hF.isSymmSndFDerivAt (by simp) 1 I]

theorem continuous_curl (hω : ContDiff ℝ 1 ω) : Continuous (curl ω) := by
  unfold curl
  fun_prop

/-- The value of the two-form `dω` on the pair of vectors `(w, i w)` is `|w|²` times the curl. -/
theorem fderiv_sub_fderiv_eq_mul_curl (ω : ℂ → ℂ →L[ℝ] ℝ) (z w : ℂ) :
    fderiv ℝ ω z w (w * I) - fderiv ℝ ω z (w * I) w = ‖w‖ ^ 2 * curl ω z := by
  rw [Complex.sq_norm, normSq_apply, curl,
    show w * I = w.re • I - w.im • (1 : ℂ) by simp [Complex.ext_iff]]
  nth_rw 1 6 [show w = w.re • (1 : ℂ) + w.im • I by simp]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- Integration in polar coordinates: the integral of `f` over the disc with centre `c` and radius
`R` is the integral of `r f(c + r exp (i θ))` over `0 ≤ r ≤ R`, `-π ≤ θ ≤ π`. -/
theorem setIntegral_ball_eq_polar (f : ℂ → ℝ) (c : ℂ) (R : ℝ) : ∫ z in ball c R, f z =
    ∫ p in Icc ((0, -π) : ℝ × ℝ) (R, π), p.1 * f (c + p.1 • exp (p.2 * I)) := by
  calc _ = ∫ p in polarCoord.target,
          p.1 • (ball c R).indicator f (c + Complex.polarCoord.symm p) := by
        rw [Complex.integral_comp_polarCoord_symm fun z ↦ indicator _ f (c + z),
          integral_add_left_eq_self, integral_indicator measurableSet_ball]
    _ = ∫ p in polarCoord.target ∩ Iio R ×ˢ univ, p.1 * f (c + p.1 • exp (p.2 * I)) := by
        rw [← setIntegral_indicator (measurableSet_Iio.prod .univ)]
        refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
        simp [indicator, ← exp_mul_I, abs_of_pos hp.1.out]
    _ = _ := setIntegral_congr_set <| by
        -- The open and the closed rectangle differ by a null set.
        simpa [prod_inter_prod, Ioi_inter_Iio] using!
          Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc (μ := volume) (ν := volume)

/-- **Stokes' formula** on a disc. For a `C¹` one-form on `ℂ`, the integral of the curl over a disc
equals the integral of the form over the boundary, taken counterclockwise. -/
theorem integral_curl_ball (hω : ContDiff ℝ 1 ω) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫ z in ball c R, curl ω z = ∫ θ in -π..π, ω (circleMap c R θ) (circleMap 0 R θ * I) := by
  -- In polar coordinates `∂_r ω(∂_θ) - ∂_θ ω(∂_r) = r curl ω`. Integrate over a rectangle.
  let e (p : ℝ × ℝ) : ℂ := exp (p.2 * I)
  let z (p : ℝ × ℝ) : ℂ := c + p.1 • e p
  let f (p : ℝ × ℝ) : ℝ := ω (z p) (p.1 • e p * I)
  let g (p : ℝ × ℝ) : ℝ := -ω (z p) (e p)
  have he p : HasFDerivAt e _ p :=
    ((ofRealCLM.hasFDerivAt.comp p hasFDerivAt_snd).mul_const I).cexp
  have ray p := hasFDerivAt_fst.smul (he p)
  have form p := (hω.differentiable one_ne_zero _).hasFDerivAt.comp p ((ray p).const_add c)
  have hf p : HasFDerivAt f _ p := (form p).clm_apply ((ray p).mul_const I)
  have hg p : HasFDerivAt g _ p := ((form p).clm_apply (he p)).neg
  have divergence p : fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = p.1 * curl ω (z p) := by
    have radial : fderiv ℝ f p (1, 0) =
        p.1 * fderiv ℝ ω (z p) (e p) (e p * I) + ω (z p) (e p * I) := by
      simp [(hf p).fderiv, -real_smul, z, mul_comm I, add_comm]
    have angular : fderiv ℝ g p (0, 1) =
        -p.1 * fderiv ℝ ω (z p) (e p * I) (e p) - ω (z p) (e p * I) := by
      simp [(hg p).fderiv, -real_smul, z, e, mul_comm I, sub_eq_add_neg]
    have rotated := fderiv_sub_fderiv_eq_mul_curl ω (z p) (e p)
    rw [norm_exp_ofReal_mul_I] at rotated
    linear_combination radial + angular + p.1 * rotated
  have := hω.continuous
  have := continuous_curl hω
  have stokes : ∫ p in Icc (0, -π) (R, π), p.1 * curl ω (z p) =
      (∫ r in 0..R, g (r, π)) - (∫ r in 0..R, g (r, -π)) +
        (∫ θ in -π..π, f (R, θ)) - ∫ θ in -π..π, f (0, θ) := by
    simpa only [divergence] using integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g _ _
      (0, -π) (R, π) ⟨hR.le, neg_le_self Real.pi_pos.le⟩ (by fun_prop) (by fun_prop)
      (fun p _ ↦ (hf p).differentiableAt.hasFDerivAt)
      (fun p _ ↦ (hg p).differentiableAt.hasFDerivAt)
      (by simpa only [divergence] using Continuous.integrableOn_Icc (by fun_prop))
  -- The sides `θ = ± π` cancel, and the side `r = 0` is a point.
  simpa [setIntegral_ball_eq_polar, f, g, z, e, circleMap] using stokes

/-- A form that is `C¹` outside a finite set `B` agrees, near each point outside a given open set
`U ⊇ B`, with one form that is `C¹` on the whole plane. -/
theorem exists_contDiff_eventuallyEq {B : Finset ℂ} (hω : ∀ z ∉ B, ContDiffAt ℝ 1 ω z) {U : Set ℂ}
    (hU : IsOpen U) (subset : ↑B ⊆ U) :
    ∃ ω' : ℂ → ℂ →L[ℝ] ℝ, ContDiff ℝ 1 ω' ∧ ∀ z ∉ U, ω =ᶠ[𝓝 z] ω' := by
  -- Multiply `ω` by a function `χ` that is zero near `B` and one near the complement of `U`.
  obtain ⟨χ, zero, one, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ) (n := 1)
    B.isClosed hU.isClosed_compl (disjoint_compl_right_iff_subset.2 subset)
  refine ⟨fun z ↦ χ z • ω z, contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    fun z hz ↦ (one.filter_mono (nhds_le_nhdsSet hz)).mono fun η eq ↦ by simp [eq]⟩
  by_cases hz : z ∈ B
  · exact contDiffAt_const.congr_of_eventuallyEq <| (zero.filter_mono (nhds_le_nhdsSet hz)).mono
      fun η eq ↦ smul_eq_zero_of_left eq _
  · exact χ.contMDiff.contDiff.contDiffAt.smul (hω z hz)

end Complex

/-! ### Parameters at the ends -/

/-- The point of the plane with local parameter `s` at the end `e`: it is `β + s` at a puncture
`e = some β`, and `1 / s` at the point at infinity `e = none`. -/
noncomputable def endParam : Option ℂ → ℂ → ℂ
  | some β, s => β + s
  | none, s => s⁻¹

/-- The point of the plane with logarithmic parameter `ζ` at the end `e`, that is, with local
parameter `exp (N ζ)`. It is `β + exp (N ζ)` at a puncture `β` and `exp (-N ζ)` at infinity, and for
`N > 0` it approaches the end as `Re ζ → -∞`. The integer `N` allows for a ramified cover of the
plane. -/
noncomputable def endLogParam (e : Option ℂ) (N : ℕ) (ζ : ℂ) : ℂ := endParam e (ζ.exp ^ N)

/-- One formula for both kinds of end: `endLogParam e N ζ = c + exp (m ζ)`, where `(c, m)` is
`(β, N)` at a puncture `β` and `(0, -N)` at infinity. -/
theorem endLogParam_eq (e : Option ℂ) (N : ℕ) :
    endLogParam e N = fun ζ ↦ e.getD 0 + exp ((e.elim (-N) fun _ ↦ N : ℤ) * ζ) := by
  cases e <;> simp [funext_iff, endLogParam, endParam, exp_neg, exp_nat_mul]

/-- The logarithmic parametrisation of an end is an entire function. -/
theorem analyticAt_endLogParam (e : Option ℂ) (N : ℕ) (ζ : ℂ) :
    AnalyticAt ℂ (endLogParam e N) ζ := by
  rw [endLogParam_eq]
  fun_prop

/-- For `N > 0` the logarithmic parametrisation of an end is an open map. -/
theorem isOpenMap_endLogParam (e : Option ℂ) (N : ℕ+) : IsOpenMap (endLogParam e N) :=
  endLogParam_eq e N ▸ (isOpenMap_add_left _).comp
    (isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ (by cases e <;> simp)).isOpenMap)

/-- Let `N ≥ 1`, and let a property of points of the plane hold near every point of the projective
line, the point itself excepted: that is, at `β + exp (N ζ)` for each `β`, and at `exp (-N ζ)`, for
all `ζ` far to the left (`endLogParam`). Then it fails at finitely many points only, so it holds
outside every large enough finite set. -/
theorem eventually_forall_notMem_of_endLogParam (N : ℕ+) {P : ℂ → Prop}
    (hP : ∀ e, ∀ᶠ ζ in comap re atBot, P (endLogParam e N ζ)) :
    ∀ᶠ B : Finset ℂ in atTop, ∀ ξ ∉ B, P ξ := by
  -- Every small local parameter `s ≠ 0` is `exp (N ζ)` for some `ζ` far to the left.
  have near (e) : ∀ᶠ s in 𝓝[≠] 0, P (endParam e s) := by
    rw [← map_pow_nhdsNE_zero N, ← map_exp_comap_re_atBot]
    exact hP e
  -- So the set where the property fails is bounded and has no limit point `β`, hence is finite.
  have bounded : IsBounded {ξ | P ξ}ᶜ := isBounded_compl_iff.2 (inv_nhdsNE_zero.ge (near none))
  have finite : {ξ | P ξ}ᶜ.Finite := by
    by_contra infinite
    obtain ⟨β, -, limit⟩ :=
      Infinite.exists_accPt_of_subset_isCompact infinite bounded.isCompact_closure subset_closure
    refine accPt_iff_frequently_nhdsNE.1 limit ?_
    simpa using! ((Homeomorph.addLeft β).map_punctured_nhds_eq 0).ge (near β)
  filter_upwards [eventually_ge_atTop finite.toFinset] with B le ξ
  exact not_imp_comm.1 fun fails ↦ le (finite.mem_toFinset.2 fails)

/-! ### Periods -/

variable {ω : ℂ → ℂ →L[ℝ] ℝ} {x : ℝ}

/-- On the line `Re ζ = x` let the form `ω` be continuous, and let `v` be differentiable with
vertical derivative at most `ω (i) + c`. Then from `x` to `x + 2πi` the function `v` grows by at
most the integral of `ω` plus `2π c`. -/
theorem sub_le_lineIntegral_add {v : ℂ → ℝ} {c : ℝ} (hω : ∀ ζ, ζ.re = x → ContinuousAt ω ζ)
    (hv : ∀ ζ, ζ.re = x → DifferentiableAt ℝ v ζ)
    (slow : ∀ ζ, ζ.re = x → fderiv ℝ v ζ I ≤ ω ζ I + c) :
    v (x + 2 * π * I) - v x ≤ lineIntegral ω x + 2 * π * c := by
  have line (y : ℝ) : HasDerivAt (fun y : ℝ ↦ x + y * I) I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
  have continuous := continuous_apply_I hω
  have derivative (y : ℝ) : HasDerivAt (fun y : ℝ ↦ v (x + y * I)) (fderiv ℝ v (x + y * I) I) y :=
    (hv _ (by simp)).hasFDerivAt.comp_hasDerivAt y (line y)
  have growth : v (x + (2 * π : ℝ) * I) - v (x + (0 : ℝ) * I) ≤
      ∫ y in 0..2 * π, ω (x + y * I) I + c :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le Real.two_pi_pos.le
      (HasDerivAt.continuousOn fun y _ ↦ derivative y) (fun y _ ↦ (derivative y).hasDerivWithinAt)
      (continuous.add_const c).integrableOn_Icc fun y _ ↦ slow _ (by simp)
  simpa [lineIntegral, continuous.intervalIntegrable] using growth

/-- **Stokes' formula** for a loop that runs `m` times around a disc. For a `C¹` one-form on `ℂ`,
the integral along `c + exp (m (x + i y))`, `0 ≤ y ≤ 2π`, is `m` times the integral of the curl over
the disc of radius `exp (m x)` about `c`. -/
theorem lineIntegral_add_exp (hω : ContDiff ℝ 1 ω) (c : ℂ) (m : ℤ) (x : ℝ) :
    lineIntegral (pullbackForm ω fun ζ ↦ c + exp (m * ζ)) x =
      m * ∫ z in ball c (rexp (m * x)), curl ω z := by
  -- Substitute `θ = m y`; the integrand `g` along the circle has period `2π`.
  let g (θ : ℝ) := ω (circleMap c (rexp (m * x)) θ) (circleMap 0 (rexp (m * x)) θ * I)
  have periodic : Function.Periodic g (2 * π) := fun θ ↦ by simp only [g, periodic_circleMap _ _ θ]
  have continuous : Continuous g := by fun_prop
  have speed (ζ) : fderiv ℝ (fun ζ ↦ exp (m * ζ)) ζ I = (m : ℝ) • (exp (m * ζ) * I) := by
    simp [(hasDerivAt_const_mul _).cexp.complexToReal_fderiv.fderiv, mul_left_comm, mul_assoc]
  calc _ = ∫ y in 0..2 * π, m * g (m * y) := by
        simp [lineIntegral, speed, -real_smul, g, circleMap, mul_add, exp_add, mul_assoc]
    _ = ∫ θ in 0..m • (2 * π), g θ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left,
          mul_zero, zsmul_eq_mul]
    _ = m * ∫ θ in -π..π, g θ := by
        rw [← zero_add (m • _),
          periodic.intervalIntegral_add_zsmul_eq m 0 continuous.intervalIntegrable,
          periodic.intervalIntegral_add_eq 0 (-π)]
        simp [two_mul]
    _ = _ := by rw [integral_curl_ball hω c (Real.exp_pos _)]

/-- **Stokes' inequality.** Let the real one-form `ω` be `C¹` with `dω ≥ 0` outside a finite set
`B`, and let `N ≥ 1`. Integrate `ω` along the loops `β + exp (N (x + i y))` for `β ∈ B` and
`exp (-N (x + i y))`, with `0 ≤ y ≤ 2π`, which run `N` times around the points of `B` and around
infinity. For all sufficiently negative `x` the sum of these integrals is at most zero. -/
theorem eventually_sum_lineIntegral_nonpos {B : Finset ℂ}
    (hω : ∀ ξ ∉ B, ContDiffAt ℝ 1 ω ξ ∧ 0 ≤ curl ω ξ) (N : ℕ+) : ∀ᶠ x : ℝ in atBot,
      ∑ e ∈ B.insertNone, lineIntegral (pullbackForm ω (endLogParam e N)) x ≤ 0 := by
  -- As `x → -∞` the discs of radius `ρ = exp (N x)` about the points of `B` are far apart and lie
  -- in the disc of radius `R = exp (-N x)`.
  have small : Tendsto (fun x ↦ rexp (N * x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))
  have large : Tendsto (fun x ↦ rexp (-N * x)) atBot atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (by simp))
  have apart : ∀ᶠ x in atBot, ∀ β ∈ B, ∀ γ ∈ B, β ≠ γ →
      rexp (N * x) + rexp (N * x) ≤ dist β γ := by
    simp only [eventually_all_finset, eventually_imp_distrib_left (p := _ ≠ _)]
    exact fun β _ γ _ ne ↦ (small.add small).eventually_le_const (by simpa)
  have inside : ∀ᶠ x in atBot, ∀ β ∈ B, ball β (rexp (N * x)) ⊆ ball 0 (rexp (-N * x)) :=
    B.eventually_all.2 fun β _ ↦ ((large.atTop_add small.neg).eventually_ge_atTop (dist β 0)).mono
      fun x le ↦ ball_subset_ball' (by linarith)
  filter_upwards [apart, inside] with x apart inside
  set ρ := rexp (N * x)
  set R := rexp (-N * x)
  -- Cut `ω` off inside the union `U` of the small discs.
  let U := ⋃ β ∈ B, ball β ρ
  have isOpen : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have subset : ↑B ⊆ U := fun β hβ ↦ mem_biUnion hβ (mem_ball_self (Real.exp_pos _))
  obtain ⟨ω', hω', eq⟩ := exists_contDiff_eventuallyEq (fun z hz ↦ (hω z hz).1) isOpen subset
  -- The loops miss `U`, so Stokes' formula for `ω'` gives the periods of `ω`.
  let period (φ : ℂ → ℂ) := lineIntegral (pullbackForm ω φ) x
  have stokes (c : ℂ) (m : ℤ) (off : ∀ γ ∈ B, Disjoint (sphere c (rexp (m * x))) (ball γ ρ)) :
      period (fun ζ ↦ c + exp (m * ζ)) = m * ∫ z in ball c (rexp (m * x)), curl ω' z := by
    rw [← lineIntegral_add_exp hω']
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    unfold pullbackForm
    rw [(eq _ ((disjoint_iUnion₂_right.2 off).notMem_of_mem_left ?_)).eq_of_nhds]
    simp [norm_exp]
  have inner (β) (hβ : β ∈ B) : period (endLogParam β N) = N * ∫ z in ball β ρ, curl ω' z := by
    rw [endLogParam_eq]
    refine stokes β N fun γ hγ ↦ ?_
    obtain rfl | ne := eq_or_ne β γ
    · exact sphere_disjoint_ball
    · exact (closedBall_disjoint_ball (apart β hβ γ hγ ne)).mono_left sphere_subset_closedBall
  have outer : period (endLogParam none N) = -N * ∫ z in ball 0 R, curl ω' z := by
    simpa [endLogParam_eq, R] using stokes 0 (-N) fun γ hγ ↦
      sphere_disjoint_ball.mono_right (by simpa [R] using inside γ hγ)
  -- The small discs are disjoint, and on the rest of the large disc the curl is that of `ω`.
  have integrable (c r) : IntegrableOn (curl ω') (ball c r) :=
    ((continuous_curl hω').continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  have holes : ∑ β ∈ B, ∫ z in ball β ρ, curl ω' z = ∫ z in U, curl ω' z :=
    (integral_biUnion_finset B (fun _ _ ↦ measurableSet_ball)
      (fun β hβ γ hγ ne ↦ ball_disjoint_ball (apart β hβ γ hγ ne)) fun _ _ ↦ integrable ..).symm
  calc ∑ e ∈ B.insertNone, period (endLogParam e N) = -N * ∫ z in ball 0 R \ U, curl ω' z := by
        rw [Finset.sum_insertNone, outer, Finset.sum_congr rfl inner, ← Finset.mul_sum, holes,
          setIntegral_sdiff isOpen.measurableSet (integrable ..) (iUnion₂_subset inside)]
        ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) <|
        setIntegral_nonneg (measurableSet_ball.diff isOpen.measurableSet) fun z hz ↦
          (hω z fun mem ↦ hz.2 (subset mem)).2.trans_eq (curl_congr (eq z hz.2))

import Lib.Analysis.Integral.AreaFormula
import Lib.Analysis.Mellin.Basic
import Lib.Automorphic.Degree.Basis
import Lib.Automorphic.Holomorphic.Slash
import Lib.Hermitian.BoundedDomain.Rotation

/-!
# Every cusp form is a Poincaré series

This file proves Petersson's theorem that Poincaré series give all cusp forms of large weight. Let
`X` be a hermitian symmetric domain in a Lie algebra with a lattice of rank `n` (the datum `D`),
`Γ` an arithmetic group acting on it, and `j` the canonical automorphy factor. Let `K` be the
reciprocal of the Bergman kernel on the diagonal, up to a constant (the square of `kernelMetric`);
on the unit disc it is `(1 - |z|²)²`. A *cusp form* of weight `k` is a holomorphic function `φ` of
weight `k` for `Γ` with `|φ|² K ^ k` bounded (`boundedForms`).

Main result (`exists_eqOn_poincareSeries`): in large weight every cusp form is
`∑ h(γ y) / j(γ, y) ^ k` for a bounded holomorphic function `h`. Idea: pair a cusp form `φ` with a
bounded `h` by the Petersson product, the integral of `φ h̄ K ^ k` over `X` for the invariant
measure. If the series of `h` is zero, the product is zero, by unfolding. For each point `p` there
is an `h` whose product with every `φ` is a fixed nonzero multiple of `φ(p)`, by the mean value
property. So the series of these `h` at suitable points are independent, and their number is the
dimension. Used in `Series.Generation`.

Reference: Petersson, Über eine Metrisierung der automorphen Formen und die Theorie der
Poincaréschen Reihen, 1940; Baily, Borel, Compactification of arithmetic quotients of bounded
symmetric domains, 1966.
-/

open Matrix MeasureTheory Set Complex

noncomputable section

namespace HermitianDatum

variable {n k : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {y : Fin n → ℝ}
  {g : Matrix (Fin n) (Fin n) ℝ} {f h φ : (Fin n → ℝ) → ℂ}

local notation "c" => fixedChart D

/-! ### The invariant measure -/

theorem continuous_kernelMetric : Continuous fun y : D.domain ↦ (D.kernelMetric y : ℝ) :=
  continuousOn_kernelMetric.domRestrict

variable (D) in
/-- The invariant measure `dz / K` of the domain. Here `dz` is Lebesgue measure in the fixed
Harish-Chandra chart (`fixedChart`), which realises the domain as a bounded open set in `ℂ^N`, and
`K` is the kernel on the diagonal, the square of `kernelMetric`. On the unit disc it is proportional
to the hyperbolic area. -/
def invariantMeasure : Measure D.domain :=
  (volume.comap fun y : D.domain ↦ (c).coord y).withDensity
    fun y ↦ .ofReal (D.kernelMetric y ^ 2)⁻¹

local notation "μ" => invariantMeasure D

/-- The integral for the invariant measure, as an integral over the image of the chart. -/
theorem lintegral_invariantMeasure (u : (Fin n → ℝ) → ENNReal) : ∫⁻ y : D.domain, u y ∂μ =
    ∫⁻ z in (c).target, .ofReal (D.kernelMetric ((c).point z) ^ 2)⁻¹ * u ((c).point z) := by
  have he := (c).isOpenEmbedding_coord.measurableEmbedding
  have measurable := (continuous_kernelMetric (D := D)).measurable
  have range_eq : range (fun y : D.domain ↦ (c).coord y) = (c).target :=
    (image_eq_range ..).symm.trans (c).bijOn_coord.image_eq
  -- The volume on the image of the chart is the image of `dz`.
  rw [← range_eq, ← he.map_comap, he.lintegral_map]
  refine (lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (by simp) _).trans ?_
  simp [(c).point_coord (Subtype.property _)]

/-- The automorphisms of the real Lie algebra that map the domain into itself preserve the invariant
measure. -/
theorem IsRealAut.measurePreserving (hg : D.IsRealAut g) :
    MeasurePreserving hg.onDomain μ μ := by
  have measurable : Measurable hg.onDomain := by fun_prop
  refine ⟨measurable, Measure.ext_of_lintegral _ fun u hu ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Subtype.val_injective.surjective_comp_right u
  -- In the chart `g` is a bijection with the Jacobian `|j| ^ (-2)`. Change variables.
  have bijective : BijOn g.mulVec D.domain D.domain :=
    ⟨hg.mapsTo, (mulVec_injective_of_isUnit hg.isUnit).injOn, hg.image_domain.ge⟩
  have bijOn : BijOn ((c).act g) (c).target (c).target :=
    (c).bijOn_coord.comp (bijective.comp (c).bijOn_point)
  have deriv (z) (hz : z ∈ (c).target) :=
    (((c).analyticOnNhd_act hg z hz).differentiableAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
      (s := (c).target)
  let ρ (z) := ENNReal.ofReal (D.kernelMetric ((c).point z) ^ 2)⁻¹
  have hs := (c).isOpen_target.measurableSet
  calc _ = ∫⁻ z in (c).target, ρ z * u (g *ᵥ (c).point z) :=
        (lintegral_map hu measurable).trans (lintegral_invariantMeasure fun y ↦ u (g *ᵥ y))
    _ = ∫⁻ z in (c).act g '' (c).target, ρ z * u ((c).point z) := by
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs deriv bijOn.injOn]
        -- The integrands agree, as `|j| ^ (-2) / K(g y) = 1 / K(y)`.
        refine setLIntegral_congr_fun hs fun z hz ↦ ?_
        simp only [ρ, ContinuousLinearMap.det_restrictScalars_real, (c).det_fderiv_act hg hz,
          (c).point_act hg hz, ← hg.kernelMetric_mul_norm_automorphyFactor ((c).point_mem hz)]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
        simp [mul_pow, mul_comm]
    _ = ∫⁻ y : D.domain, u y ∂μ := by rw [bijOn.image_eq, lintegral_invariantMeasure]

/-- The invariant measure `μ = dz / K` is σ-finite: `dz` is, since its image in the chart is, and
the density is finite. -/
instance : SigmaFinite μ :=
  have he := (c).isOpenEmbedding_coord.measurableEmbedding
  have := SigmaFinite.of_map (volume.comap _) he.measurable.aemeasurable
    (by rw [he.map_comap]; infer_instance)
  .withDensity_ofReal _

/-- The integral of `K` for the invariant measure is the volume of the chart. -/
theorem lintegral_kernelMetric_sq :
    ∫⁻ y : D.domain, .ofReal (D.kernelMetric y ^ 2) ∂μ = volume (c).target := by
  rw [lintegral_invariantMeasure fun y ↦ .ofReal (D.kernelMetric y ^ 2), ← setLIntegral_one]
  refine setLIntegral_congr_fun (c).isOpen_target.measurableSet fun z hz ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  simp [(kernelMetric_pos ((c).point_mem hz)).ne']

/-- For `k ≥ 2` the power `K ^ (k / 2)` is integrable: it is at most `K`, and the chart is
bounded. -/
theorem integrable_kernelMetric_pow (hk : 2 ≤ k) :
    Integrable (fun y : D.domain ↦ (D.kernelMetric y ^ k : ℝ)) μ := by
  refine ⟨(continuous_kernelMetric.pow k).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).2 ?_⟩
  refine (lintegral_kernelMetric_sq.trans_lt (c).isBounded_target.measure_lt_top).trans_le' ?_
  gcongr ∫⁻ _, .ofReal ?_ ∂_ with y
  exact pow_le_pow_of_le_one (by positivity) (kernelMetric_le_one y.2) hk

/-! ### The Petersson product -/

variable (D) in
/-- The integrand `φ h̄ K ^ k` of the Petersson product in weight `k`. The product is its integral
over the whole domain for the invariant measure. -/
def peterssonDensity (k : ℕ) (φ h : (Fin n → ℝ) → ℂ) (y : D.domain) : ℂ :=
  φ y * starRingEnd ℂ (h y) * D.kernelMetric y ^ (2 * k)

/-- The integrand for the slashes `φ ∣ g` and `h ∣ g` at `y` is the integrand for `φ` and `h` at
`g y`. -/
theorem IsRealAut.peterssonDensity_slash (hg : D.IsRealAut g) (k φ h) :
    D.peterssonDensity k (D.slash k g φ) (D.slash k g h) =
      D.peterssonDensity k φ h ∘ hg.onDomain := by
  ext ⟨y, hy⟩
  have ne := hg.automorphyFactor_ne_zero hy
  have ne' := (map_ne_zero (starRingEnd ℂ)).2 ne
  simp [peterssonDensity, slash, ← hg.kernelMetric_mul_norm_automorphyFactor hy, ← mul_conj',
    mul_pow, pow_mul, field]

/-- The metric `√k(y, y)` is invariant under the rotations about the base point. -/
theorem kernelMetric_rotation (t : ℝ) (hy : y ∈ D.domain) :
    D.kernelMetric (D.rotation t D.base *ᵥ y) = D.kernelMetric y := by
  -- The Jacobian matrix of the rotation `g` is the scalar `exp (i t)`. So its determinant, which is
  -- `1 / j(g, y)`, has modulus one.
  have aut := D.isRealAut_rotation t D.base
  have unit : ‖D.automorphyFactor ((D.rotation t D.base).map (↑)) y‖ = 1 := by
    simpa [(c).autJacobian_rotation] using congr(‖$((c).det_jacobian_apply aut ⟨y, hy⟩)‖⁻¹).symm
  simpa [unit] using aut.kernelMetric_mul_norm_automorphyFactor hy

/-- **The mean value property.** If the Petersson product of a holomorphic function `φ` and `1`
converges, it is the value of `φ` at the base point times the integral of `K ^ k`. -/
theorem integral_peterssonDensity_one (hφ : D.IsHolomorphic φ)
    (integrable : Integrable (D.peterssonDensity k φ 1) μ) :
    ∫ y, D.peterssonDensity k φ 1 y ∂μ =
      φ D.base * ↑(∫ y : D.domain, (D.kernelMetric y ^ (2 * k) : ℝ) ∂μ) := by
  -- The rotations `T t` about the base point preserve the measure and the kernel.
  have aut (t) := D.isRealAut_rotation t D.base
  let T (t) := (aut t).onDomain
  have kernel (t y) : D.kernelMetric (T t y) = D.kernelMetric y := kernelMetric_rotation t y.2
  -- The mean of `φ` over the circle through `y` is its value at the centre.
  let F := D.peterssonDensity k φ 1
  have mean (y : D.domain) : ∫ t in 0..2 * Real.pi, F (T t y) =
      (2 * Real.pi) • (φ D.base * D.kernelMetric y ^ (2 * k)) := by
    simp only [F, peterssonDensity, kernel]
    simpa [T, mul_assoc] using!
      congr($(hφ.integral_rotation 0 y.2) * D.kernelMetric y ^ (2 * k))
  -- Integrate over both variables. The map `(t, y) ↦ (t, T t y)` preserves the product measure.
  have joint : Continuous fun p : ℝ × D.domain ↦ T p.1 p.2 := continuous_induced_rng.2 <|
    (D.continuous_innerAut.comp (by fun_prop)).matrix_mulVec (by fun_prop)
  let ν := volume.restrict (Ioc 0 (2 * Real.pi))
  have shear : MeasurePreserving (fun p ↦ (p.1, T p.1 p.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product joint.measurable
      (.of_forall fun t ↦ (aut t).measurePreserving.map_eq)
  have product : Integrable (F ·.2) (ν.prod μ) := integrable.comp_snd ν
  have double : ∫ p, F p.2 ∂ν.prod μ = ∫ y, ∫ t, F (T t y) ∂ν ∂μ :=
    (shear.hasLaw.integral_comp product.1).symm.trans
      (integral_prod_symm _ (shear.integrable_comp_of_integrable product))
  -- The left side is `2 π` times the product. By `mean` the right side is `2 π` times the value at
  -- the base point times the integral of `K ^ k`. Cancel `2 π`.
  simpa [ν, ← intervalIntegral.integral_of_le Real.two_pi_pos.le, mean, integral_fun_snd,
    integral_const_mul, ← integral_complex_ofReal, Real.pi_ne_zero, Real.pi_pos.le] using double

variable (hk : 2 ≤ k)
include hk

/-- For `k ≥ 2` the Petersson product of a cusp form `φ` of weight `k` and a bounded holomorphic
function `h` converges: the integrand is at most a constant times `K ^ (k / 2)`. -/
theorem integrable_peterssonDensity (hφ : φ ∈ D.boundedForms Γ k) (hh : h ∈ D.growthLE 0) :
    Integrable (D.peterssonDensity k φ h) μ := by
  obtain ⟨B, -, le_B⟩ := exists_nonneg_norm_le_of_mem_growthLE hh
  obtain ⟨holomorphic, -, S, le_S⟩ := hφ
  have continuous : Continuous (D.peterssonDensity k φ h) :=
    (holomorphic.continuousOn.domRestrict.mul
      (continuous_conj.comp hh.1.continuousOn.domRestrict)).mul
      ((continuous_ofReal.comp continuous_kernelMetric).pow _)
  refine ((integrable_kernelMetric_pow hk).const_mul (S * B)).mono' continuous.aestronglyMeasurable
    (.of_forall fun ⟨y, hy⟩ ↦ ?_)
  calc _ = D.peterssonNorm k φ y * ‖h y‖ * D.kernelMetric y ^ k := by
        simp [peterssonDensity, peterssonNorm, two_mul, pow_add, mul_assoc, mul_left_comm]
    _ ≤ _ := by
        grw [le_S y hy, le_B y hy, pow_zero, mul_one]
        exact peterssonNorm_nonneg.trans (le_S y hy)

/-- For `k ≥ 2` the integral of `K ^ k` is positive. -/
theorem integral_kernelMetric_pow_pos :
    0 < ∫ y : D.domain, (D.kernelMetric y ^ (2 * k) : ℝ) ∂μ := by
  -- The integrand is positive. The measure is not zero, as the chart is open.
  have ne : μ ≠ 0 := fun zero ↦ (c).isOpen_target.measure_ne_zero volume
    ⟨_, (c).coord_mem base_mem_domain⟩ (by simp [← lintegral_kernelMetric_sq, zero])
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity)
    (integrable_kernelMetric_pow (by omega))).2 ?_
  simpa [Function.support, fun y : D.domain ↦ (kernelMetric_pos y.2).ne'] using ne

/-- **The reproducing kernel.** For `k ≥ 2` and each point `p` there are a bounded holomorphic
function `ψ` and a constant `b ≠ 0` such that the Petersson product of each cusp form `φ` with `ψ`
is `b φ(p)`. -/
theorem exists_integral_peterssonDensity_eq_mul {p} (hp : p ∈ D.domain) :
    ∃ ψ ∈ D.growthLE 0, ∃ b ≠ 0, ∀ φ ∈ D.boundedForms Γ k,
      ∫ y, D.peterssonDensity k φ ψ y ∂μ = b * φ p := by
  -- Let the involution `g` exchange `p` and the base point. Take `ψ = 1 ∣ g`.
  obtain ⟨g, hg, sq, rfl⟩ := exists_isRealAut_mulVec_eq base_mem_domain hp
  have hψ : D.slash k g 1 ∈ D.growthLE 0 := hg.slash_mem_growthLE (SetLike.one_mem_graded _)
  set I := ∫ y : D.domain, (D.kernelMetric y ^ (2 * k) : ℝ) ∂μ
  refine ⟨_, hψ, I / D.automorphyFactor (g.map (↑)) D.base ^ k, ?_, fun φ hφ ↦ ?_⟩
  · simp [(integral_kernelMetric_pow_pos hk).ne', I, hg.automorphyFactor_ne_zero base_mem_domain]
  -- The substitution `y ↦ g y` turns the product of `φ` and `ψ` into that of `φ ∣ g` and `1`.
  have integrable := integrable_peterssonDensity hk hφ hψ
  have moved : D.peterssonDensity k φ (D.slash k g 1) ∘ hg.onDomain =
      D.peterssonDensity k (D.slash k g φ) 1 := (hg.peterssonDensity_slash ..).symm.trans <|
    funext fun y ↦ by simp only [peterssonDensity, slash_slash_self hg sq y.2]
  calc _ = ∫ y, D.peterssonDensity k (D.slash k g φ) 1 y ∂μ := by
        rw [← hg.measurePreserving.hasLaw.integral_comp integrable.1, moved]
    _ = D.slash k g φ D.base * I := integral_peterssonDensity_one (hφ.1.slash hg)
        (moved ▸ hg.measurePreserving.integrable_comp_of_integrable integrable)
    _ = _ := by rw [slash, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]

/-- Let `k ≥ 2`. If the Poincaré series of a bounded holomorphic function `h` is zero, then the
Petersson product of each cusp form `φ` with `h` is zero. -/
theorem integral_peterssonDensity_eq_zero (hφ : φ ∈ D.boundedForms Γ k)
    (hh : h ∈ D.growthLE 0) (zero : EqOn (D.poincareSeries Γ k h) 0 D.domain) :
    ∫ y, D.peterssonDensity k φ h y ∂μ = 0 := by
  -- The sum of the integrand over an orbit is the integrand for `φ` and the series of `h`.
  have real (γ : Γ) := isRealAut_coe γ.1
  have orbit_sum (y : D.domain) : ∑' γ : Γ, D.peterssonDensity k φ h (γ • y) = 0 := calc
    _ = ∑' γ : Γ, D.peterssonDensity k φ (D.slash k (D.realMatrix γ) h) y := tsum_congr fun γ ↦ by
      simpa only [peterssonDensity, hφ.2.1 γ γ.2 y.2] using!
        congrFun ((real γ).peterssonDensity_slash k φ h).symm y
    _ = D.peterssonDensity k φ (D.poincareSeries Γ k h) y := by
      simp only [peterssonDensity, poincareSeries, tsum_mul_right, tsum_mul_left, conj_tsum]
    _ = 0 := by simp [peterssonDensity, zero y.2]
  -- A negative power of `1 + ‖y‖` is summable over each orbit, so the translates of some density
  -- `χ` add up to one. Unfold.
  obtain ⟨C, sum_le⟩ := exists_sum_inv_pow_le Γ
  have preserving (γ : Γ) : MeasurePreserving (γ • ·) μ μ := (real γ).measurePreserving
  have : MeasurableConstSMul Γ D.domain := ⟨fun γ ↦ (preserving γ).measurable⟩
  obtain ⟨χ, hχ, unity⟩ := Measurable.exists_tsum_smul_eq_one (G := Γ)
    (f := fun y : D.domain ↦ (1 + ‖y.1‖)⁻¹ ^ (4 * n ^ 2)) (by fun_prop)
    (fun y ↦ summable_of_sum_le (fun _ ↦ by positivity) (sum_le y y.2)) fun _ ↦ ⟨1, by positivity⟩
  calc _ = ∫ y, ∑' γ : Γ, D.peterssonDensity k φ h (γ • y) ∂(μ).withDensity χ :=
        ((integrable_peterssonDensity hk hφ hh).tsum_comp_withDensity
          .smul preserving hχ unity).2.symm
    _ = 0 := by simp [orbit_sum]

omit hk in
/-- **Petersson's theorem.** Every cusp form of weight `k ≥ 4 n² + 2` for an arithmetic group is the
Poincaré series of a bounded holomorphic function. The bound on `k` makes these series converge. -/
theorem exists_eqOn_poincareSeries (large : 4 * n ^ 2 + 2 ≤ k) [Γ.FiniteIndex]
    (hf : f ∈ D.boundedForms Γ k) :
    ∃ h ∈ D.growthLE 0, EqOn f (D.poincareSeries Γ k h) D.domain := by
  -- Take a basis `z` of the cusp forms, points `p t` where its values form an invertible matrix,
  -- and the reproducing kernels `ψ t` at these points.
  have hk : 2 ≤ k := by omega
  have converges : 0 + 4 * n ^ 2 ≤ k := by omega
  obtain ⟨r, z, hz⟩ := exists_isFormBasis Γ k
  obtain ⟨p, det_ne⟩ := linearIndependent_iff_exists_det_ne_zero.1 hz.linearIndependent
  choose ψ hψ b ne reproduces using fun t ↦ exists_integral_peterssonDensity_eq_mul
    (Γ := Γ) hk (p t).2
  have mem (a : Fin r → ℂ) : ∑ t, a t • ψ t ∈ D.growthLE 0 :=
    Submodule.sum_smul_mem _ _ fun t _ ↦ hψ t
  have linear (a) {y} := poincareSeries_sum_smul (Γ := Γ) (y := y) converges hψ a
  -- If the series of `∑ a_t ψ_t` is zero, then so is its product `∑ conj a_t b_t z_s(p_t)` with
  -- each `z_s`.
  have independent : LinearIndependent ℂ fun t ↦ D.restrict (D.poincareSeries Γ k (ψ t)) := by
    refine Fintype.linearIndependent_iff.2 fun a relation ↦ ?_
    suffices of (fun s t ↦ z (p t) s) *ᵥ (star a * b) = 0 by
      simpa [funext_iff, ne] using eq_zero_of_mulVec_eq_zero det_ne this
    ext s
    have hφ := hz.mem_boundedForms s
    calc _ = ∑ t, star (a t) * ∫ y, D.peterssonDensity k (z · s) (ψ t) y ∂μ := by
          simp [mulVec, dotProduct, reproduces _ _ hφ, mul_comm, mul_assoc]
      _ = ∫ y, D.peterssonDensity k (z · s) (∑ t, a t • ψ t) y ∂μ := by
          simp only [← integral_const_mul]
          rw [← integral_finsetSum _ fun t _ ↦
            (integrable_peterssonDensity hk hφ (hψ t)).const_mul _]
          simp [peterssonDensity, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]
      _ = 0 := integral_peterssonDensity_eq_zero hk hφ (mem a) fun y hy ↦ by
          simpa [linear a hy, restrict] using congrFun relation ⟨y, hy⟩
  -- These series are as many as the dimension, so they span the cusp forms.
  have spans : D.SpansCuspForms Γ k fun y t ↦ D.poincareSeries Γ k (ψ t) y := by
    have cusp (t) := poincareSeries_mem_boundedForms (Γ := Γ) converges (hψ t)
    refine ⟨cusp, ge_of_eq <| Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 <| range_subset_iff.2 fun t ↦ ⟨_, cusp t, rfl⟩) ?_⟩
    rw [← hz.span_eq, finrank_span_eq_card independent, finrank_span_eq_card hz.linearIndependent]
  obtain ⟨a, eq⟩ := spans.exists_eq_sum hf
  exact ⟨_, mem a, fun y hy ↦ (eq y hy).trans (linear a hy).symm⟩

end HermitianDatum

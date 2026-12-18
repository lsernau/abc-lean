import Lib.Abelian.Analytic.GenericPoint
import Lib.Analysis.Integral.AreaFormula
import Lib.Complex.Plurisubharmonic.Average

/-!
# The `L²` norm of a top form as an integral over the torus

This file computes the `L²` norm of a rational form `φ dx₁ ∧ ⋯ ∧ dx_g` on an abelian variety `A`
over a countable subfield `L` of `ℂ`. On any function field over `L` the squared norm is the
integral over `y ∈ ℂ^g` of the sum of `|φ|²` over the `L`-embeddings of the field in `ℂ` that take
`x` to `y` (`FunctionField.archSqNorm_eq_lintegral`). On the complex torus of `A` the form is
`f dz₁ ∧ ⋯ ∧ dz_g`. By the area formula, and since almost all points of the torus are such
embeddings, this integral equals that of `|f|²` over a fundamental domain of the period lattice
(`AbelianVariety.archSqNorm_eq_lintegral`).

The file also shows that `|h|⁻²` is not integrable near a zero of an analytic function `h`, by the
sub-mean value inequality (`AnalyticAt.ne_zero_of_lintegral_inv_sq_lt_top`).
`Lib.Abelian.Form.Regular` combines the two results to show that forms of finite norm are invariant.
-/

open Filter FunctionField MeasureTheory Metric Set
open SeveralVariables Topology
open scoped ENNReal

/-! ### Poles are not square integrable -/

/-- If a function `g` of one complex variable is differentiable at `a`, and `|g|⁻²` has a finite
integral over a neighbourhood of `a`, then `g a ≠ 0`. -/
theorem DifferentiableAt.ne_zero_of_lintegral_inv_sq_lt_top {g : ℂ → ℂ} {a : ℂ} {D : Set ℂ}
    (hg : DifferentiableAt ℂ g a) (hD : D ∈ 𝓝 a) (finite : ∫⁻ t in D, ‖g t‖ₑ⁻¹ ^ 2 < ⊤) :
    g a ≠ 0 := fun zero ↦ by
  -- As `|g t| ≤ C |t - a|`, the integral over a small disc is at least `π / C²`.
  obtain ⟨C, hC, bound⟩ := hg.isBigO_sub.exists_pos
  let μ := volume.restrict D
  have large : ∀ᶠ r in 𝓝[>] 0, (.ofReal C)⁻¹ ^ 2 * NNReal.pi ≤
      ∫⁻ t in ball a r, ‖g t‖ₑ⁻¹ ^ 2 ∂μ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_ball_subset (inter_mem bound.bound hD)),
      self_mem_nhdsWithin] with r near (hr : 0 < r)
    calc _ = ∫⁻ _ in ball a r, (.ofReal (C * r))⁻¹ ^ 2 ∂μ := by
          simp [μ, volume.restrict_eq_self (near.trans inter_subset_right),
            ENNReal.ofReal_mul hC.le,
            ENNReal.mul_inv, ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel_right, hr]
      _ ≤ _ := setLIntegral_mono' measurableSet_ball fun t ht ↦ by
          grw [← mem_ball_iff_norm.1 ht, ← (near ht).1.out, zero, sub_zero, ofReal_norm]
  -- But it tends to zero as the discs shrink to the null set `{a}`.
  have area : Tendsto (μ ∘ ball a) (𝓝[>] 0) (𝓝 0) := by
    simpa [μ] using! tendsto_measure_thickening (μ := μ) (s := {a})
      ⟨1, one_pos, by simpa using measure_ball_lt_top.ne⟩
  exact (ge_of_tendsto (tendsto_setLIntegral_zero finite.ne area) large).not_gt
    (by simp [pos_iff_ne_zero, NNReal.pi_ne_zero])

/-- **Sub-mean value inequality** for `|g|⁻²` with values in `[0, ∞]`, where `g` is holomorphic on a
disc and may have zeros. -/
theorem DifferentiableOn.inv_sq_mul_volume_ball_le {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (pos : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) :
    ‖g c‖ₑ⁻¹ ^ 2 * volume (ball c r) ≤ ∫⁻ t in ball c r, ‖g t‖ₑ⁻¹ ^ 2 := by
  -- If the integral is finite, then `g` has no zeros and `g⁻¹` is holomorphic.
  refine (eq_top_or_lt_top _).elim (fun infinite ↦ le_top.trans infinite.ge) fun finite ↦ ?_
  have ne (t) (ht : t ∈ ball c r) : g t ≠ 0 :=
    (hg.differentiableAt (isOpen_ball.mem_nhds ht)).ne_zero_of_lintegral_inv_sq_lt_top
      (isOpen_ball.mem_nhds ht) finite
  calc _ = ‖(g c)⁻¹‖ₑ ^ (2 : ℝ) * volume (ball c r) := by
        simp [eNorm_inv (ne c (mem_ball_self pos))]
    _ ≤ ∫⁻ t in ball c r, ‖(g t)⁻¹‖ₑ ^ (2 : ℝ) :=
        enorm_rpow_mul_measure_ball_le (f := g⁻¹) two_pos (hg.inv ne)
    _ = _ := setLIntegral_congr_fun measurableSet_ball fun t ht ↦ by simp [eNorm_inv (ne t ht)]

variable {n : ℕ} {L F : Type} [Field L] [Algebra L ℂ] [Field F] [Algebra L F]

/-- If a function `g` of several complex variables is analytic at `a`, and `|g|⁻²` has a finite
integral over a neighbourhood of `a`, then `g a ≠ 0`. -/
theorem AnalyticAt.ne_zero_of_lintegral_inv_sq_lt_top {g : (Fin n → ℂ) → ℂ} {a D}
    (hg : AnalyticAt ℂ g a) (hD : D ∈ 𝓝 a) (finite : ∫⁻ z in D, ‖g z‖ₑ⁻¹ ^ 2 < ⊤) :
    g a ≠ 0 := by
  -- The hypotheses pass to a hyperplane through `a`. Use induction on the number of variables.
  induction n with
  | zero =>
    -- The space is one point of mass one, so the integral is `|g a|⁻²`.
    classical
    simpa [volume_pi, Measure.pi_of_empty _ a, restrict_dirac, mem_of_mem_nhds hD,
      lt_top_iff_ne_top] using finite
  | succ n ih =>
    -- Read `g` as a function `G` of pairs `(t, x)` in `ℂ × ℂⁿ`, with `a = (c, b)`. Let `u = |G|⁻²`.
    let e := Fin.consEquivL ℂ fun _ : Fin (n + 1) ↦ ℂ
    have preserving : MeasurePreserving e := by
      simpa using! (volume_preserving_piFinSuccAbove (fun _ ↦ ℂ) 0).symm
    rw [← preserving.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding] at finite
    obtain ⟨⟨c, b⟩, rfl⟩ := e.surjective a
    let G := g ∘ e
    let u (p) := ‖G p‖ₑ⁻¹ ^ 2
    have hG : AnalyticAt ℂ G (c, b) := hg.comp (e.analyticAt _)
    -- On a small polydisc apply the sub-mean value inequality in `t`, and integrate over `x`.
    obtain ⟨r, pos, inside⟩ :=
      eventually_nhds_iff_ball.1 (hG.eventually_analyticAt.and (e.continuousAt hD))
    rw [← ball_prod_same] at inside
    choose analytic inside using inside
    have mean (x) (hx : x ∈ ball b r) : u (c, x) * volume (ball c r) ≤ ∫⁻ t in ball c r, u (t, x) :=
      DifferentiableOn.inv_sq_mul_volume_ball_le (g := fun t ↦ G (t, x)) pos
        fun t ht ↦ (analytic (t, x) ⟨ht, hx⟩).curry_left.differentiableWithinAt
    have continuous : ContinuousOn u (ball c r ×ˢ ball b r) :=
      (ENNReal.continuous_pow 2).comp_continuousOn (AnalyticOnNhd.continuousOn analytic).eNorm.inv
    have bound := calc (∫⁻ x in ball b r, u (c, x)) * volume (ball c r)
      _ ≤ ∫⁻ x in ball b r, ∫⁻ t in ball c r, u (t, x) :=
          (lintegral_mul_const_le ..).trans (setLIntegral_mono' measurableSet_ball mean)
      _ = ∫⁻ p in ball c r ×ˢ ball b r, u p :=
          (setLIntegral_prod_symm _ (continuous.aemeasurable (by measurability))).symm
      _ ≤ ∫⁻ p in e ⁻¹' D, u p := lintegral_mono_set inside
      _ < ⊤ := finite
    -- So the integral over the hyperplane `t = c` is finite.
    exact ih hG.curry_right (ball_mem_nhds b pos)
      (ENNReal.lt_top_of_mul_ne_top_left bound.ne (measure_ball_pos _ c pos).ne')

/-! ### Sums over fibres -/

/-- Over a countable field `L`, the squared `L²` norm of a form `φ dx` is the integral over `z` of
the sum of `|φ|²` over the `L`-embeddings of `F` in `ℂ` that take `x` to `z`. In particular it does
not depend on the affine model. -/
theorem FunctionField.archSqNorm_eq_lintegral [Countable L] (m : TopFormModel L F n) :
    m.archSqNorm (algebraMap L ℂ) =
      ∫⁻ z : Fin n → ℂ, ∑' p : {p : F →ₐ[L] ℂ // ∀ j, p (m.coord j) = z j}, ‖p.1 m.coeff‖ₑ ^ 2 := by
  -- Almost every `z` has algebraically independent coordinates. A complex point of the model above
  -- such a `z` is injective on the coordinate ring, so it extends to a unique embedding of `F`.
  have := m.isFractionRing
  have basis : IsTranscendenceBasis L m.coord :=
    .of_comp m.ring.val Subtype.val_injective m.isTranscendenceBasis
  refine lintegral_congr_ae ?_
  filter_upwards [ae_algebraicIndependent L (Fin n)] with z generic
  let Point := {p : m.ring →+* ℂ //
    p.comp (algebraMap L _) = algebraMap L ℂ ∧ ∀ j, p (m.coord j) = z j}
  let restrict (q : {q : F →ₐ[L] ℂ // ∀ j, q (m.coord j) = z j}) : Point :=
    ⟨q.1.comp m.ring.val, (q.1.comp m.ring.val).comp_algebraMap, q.2⟩
  have unique : restrict.Injective := fun q q' eq ↦ Subtype.ext <| AlgHom.toRingHom_injective <|
    IsFractionRing.ringHom_ext (A := m.ring) fun a ↦ congr($eq.1 a)
  have extension : restrict.Surjective := fun ⟨p, comp_eq, coord_eq⟩ ↦ by
    have injective : Function.Injective (⟨p, RingHom.congr_fun comp_eq⟩ : m.ring →ₐ[L] ℂ) :=
      basis.injective_of_algebraicIndependent_comp (by simpa [Function.comp_def, coord_eq])
    have lift (a : m.ring) : IsFractionRing.liftAlgHom injective (a : F) = p a :=
      IsFractionRing.lift_algebraMap (g := p) injective a
    exact ⟨⟨_, fun j ↦ (lift _).trans (coord_eq j)⟩, Subtype.ext (RingHom.ext lift)⟩
  exact ((Equiv.ofBijective _ ⟨unique, extension⟩).tsum_eq fun p ↦ ‖p.1 m.coeff‖ₑ ^ 2).symm

namespace AbelianVariety

open AlgebraicGeometry

variable {A : AbelianVariety L}

/-- A half-open unit cube in the real coordinates is a fundamental domain of the period lattice:
each complex point of `A` is the exponential of exactly one of its points. -/
private theorem existsUnique_exp_eq (t : A.PeriodIndex → ℝ) (P : A.points (algebraMap L ℂ)) :
    ∃! z, z ∈ (A.periodMap.symm ⁻¹' univ.pi fun k ↦ Ico (t k) (t k + 1)) ∧ A.exp z = P := by
  -- Let `P` have the real coordinates `x`. Its other coordinates differ by integer vectors.
  obtain ⟨x, rfl⟩ := A.expRealCoord_surjective P
  have exp_eq (y) : A.exp (A.periodMap y) = A.expRealCoord x ↔ ∀ k, ∃ n : ℤ, n = (x - y) k := by
    rw [← mem_intVectors_iff, ← A.ker_expRealCoord, AddMonoidHom.sub_mem_ker_iff]
    exact eq_comm
  -- The one such vector in the cube is `x` with each coordinate reduced modulo one.
  have reduced (y : A.PeriodIndex → ℝ) : (fun k ↦ toIcoMod one_pos (t k) (x k)) = y ↔
      (∀ k, y k ∈ Ico (t k) (t k + 1)) ∧ ∀ k, ∃ n : ℤ, n = (x - y) k := by
    simp [funext_iff, toIcoMod_eq_iff, forall_and, eq_sub_iff_add_eq', eq_comm (b := x _),
      -Sum.forall]
  refine A.periodMap.toEquiv.existsUnique_congr_right.1 ?_
  simpa [exp_eq, reduced, -Sum.forall] using existsUnique_eq'
    (a' := fun k ↦ toIcoMod one_pos (t k) (x k))

/-- On an abelian variety over a countable field, the squared `L²` norm of a form is the integral of
`|f|²` over any unit cube in the real coordinates, where `f` is the value of the form on the
invariant vector fields. -/
theorem archSqNorm_eq_lintegral [Countable L] (m : TopFormModel L A.functionField A.dim)
    (t : A.PeriodIndex → ℝ) : m.archSqNorm (algebraMap L ℂ) =
      ∫⁻ z in A.periodMap.symm ⁻¹' univ.pi fun k ↦ Ico (t k) (t k + 1),
        ‖A.valueAtExp (formPairing A.invariantVectorField (m.formIn L _)) z‖ₑ ^ 2 := by
  -- Each embedding `χ` of the function field is a point `exp (z χ)`, for exactly one `z χ` in the
  -- cube `D`. These `z χ` fill almost all of `D`.
  set D := A.periodMap.symm ⁻¹' univ.pi fun k ↦ Ico (t k) (t k + 1)
  choose z hz unique using fun χ ↦ existsUnique_exp_eq t (A.pointOfEmbedding χ)
  have inside (χ) : z χ ∈ D := (hz χ).1
  have exp_eq (χ) : A.exp (z χ) = A.pointOfEmbedding χ := (hz χ).2
  -- At `z χ` a rational function `f` is analytic, with the value `χ f`, and its partial derivatives
  -- are the values `χ (Vₗ f)` for the invariant vector fields `Vₗ`.
  have at_z (χ f) : A.valueAtExp f (z χ) = χ f ∧ AnalyticAt ℂ (A.valueAtExp f) (z χ) ∧
      ∀ v, fderiv ℂ (A.valueAtExp f) (z χ) v = ∑ l, v l * χ (A.invariantVectorField l f) :=
    A.valueAtExp_of_exp_eq (exp_eq χ) f
  choose value analytic derivative using at_z
  have injective : z.Injective :=
    fun χ χ' eq ↦ pointOfEmbedding_injective (by rw [← exp_eq, eq, exp_eq])
  have full : range z =ᵐ[volume] D := by
    filter_upwards [A.ae_exp_mem_range_pointOfEmbedding] with w ⟨χ, hχ⟩
    exact ⟨fun ⟨_, eq⟩ ↦ eq ▸ inside _, fun hw ↦ ⟨χ, (unique χ w ⟨hw, hχ.symm⟩).symm⟩⟩
  have measurable : NullMeasurableSet (range z) := .congr
    (A.periodMap.symm.continuous.measurable (.univ_pi fun _ ↦ measurableSet_Ico)).nullMeasurableSet
    full.symm
  -- The form is `φ dx`. Apply the area formula to the coordinates `x` and the weight `|φ|²`.
  let φ : A.functionField := m.coeff
  let x (i) : A.functionField := m.coord i
  let Φ (w i) := A.valueAtExp (x i) w
  let G (w) := ‖A.valueAtExp φ w‖ₑ ^ 2
  have on_range (f) : AnalyticOnNhd ℂ (A.valueAtExp f) (range z) :=
    forall_mem_range.2 (analytic · f)
  obtain ⟨-, area_formula⟩ := lintegral_tsum_fiber_complex volume (f := Φ) (G := G) measurable
    (fun w hw ↦ differentiableAt_pi.2 fun i ↦ (on_range (x i) w hw).differentiableAt)
    ((on_range φ).continuousOn.domRestrict.measurable.eNorm.pow_const 2)
  have det_eq (χ) : (fderiv ℂ Φ (z χ)).det = χ (jacobian A.invariantVectorField x) :=
    (AnalyticAt.pi fun _ ↦ analytic ..).differentiableAt.det_fderiv_eq χ
      (by simp [derivative, Pi.single_apply])
  rw [FunctionField.archSqNorm_eq_lintegral, formIn_eq_smul_topWedge, map_smul,
    formPairing_topWedge]
  calc _ = ∫⁻ y, ∑' w : ↥(range z ∩ Φ ⁻¹' {y}), G w := lintegral_congr fun y ↦ by
        have fibre : z ⁻¹' (Φ ⁻¹' {y}) = {χ | ∀ j, χ (x j) = y j} := by
          simp [Φ, value, preimage, funext_iff]
        rw [← image_preimage_eq_range_inter, fibre, tsum_image G injective.injOn]
        exact tsum_congr (by simp [G, φ, value])
    _ = ∫⁻ w in range z, ‖(fderiv ℂ Φ w).det‖ₑ ^ 2 * G w := area_formula
    _ = ∫⁻ w in range z, ‖A.valueAtExp (φ * jacobian A.invariantVectorField x) w‖ₑ ^ 2 :=
        setLIntegral_congr_fun₀ measurable <| forall_mem_range.2 fun χ ↦ by
          simp only [G, det_eq, value, map_mul, eNorm_mul, mul_pow, mul_comm (‖χ φ‖ₑ ^ 2)]
    _ = _ := setLIntegral_congr full

end AbelianVariety

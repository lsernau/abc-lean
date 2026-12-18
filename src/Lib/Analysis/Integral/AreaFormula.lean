import Mathlib

/-!
# The area formula

This file extends the change of variables formula to maps that are not injective. Let `E` be a
finite-dimensional real vector space with a Haar measure, `Φ : E → E` differentiable at the points
of a Lebesgue measurable set `T`, and `G` a Borel function on `T` with values in `[0, ∞]`.
Then the integral of `|det dΦ| G` over `T` is the integral over `y ∈ E` of the sum of `G` over the
preimages of `y` in `T` (`MeasureTheory.lintegral_tsum_fiber`). For a holomorphic map the Jacobian
is `|det dΦ|²`, with the complex determinant (`MeasureTheory.lintegral_tsum_fiber_complex`).

The regular points are cut into countably many sets on which `Φ` is injective, and the critical
values form a null set by Sard's lemma. The formula is used for the `L²` norms of holomorphic forms
(`Lib.Abelian.Analytic.InvariantForm`), on Riemann domains (`Lib.Complex.RiemannDomain.Area`) and
for areas counted with multiplicity (`New.Shimura.ZilberPink.Counting.ControlledArea`).

Reference: Federer, Geometric Measure Theory, 1969, Theorem 3.2.3.
-/

open Set Function
open scoped ENNReal

/-- The real determinant of a complex linear map is the square of the modulus of the complex one. -/
theorem ContinuousLinearMap.det_restrictScalars_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : E →L[ℂ] E) :
    (L.restrictScalars ℝ).det = ‖L.det‖ ^ 2 :=
  calc (L.restrictScalars ℝ).det = Algebra.norm ℝ L.det := LinearMap.det_restrictScalars
    _ = ‖L.det‖ ^ 2 := by rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- If `G = H ∘ f` on a set where `f` is injective, then the sum of `G` over the preimages of `y`
in the set is `H y` on the image of the set, and zero elsewhere. -/
theorem Set.InjOn.tsum_fiber {X Y : Type*} {f : X → Y} {A : Set X} {G : X → ℝ≥0∞}
    {H : Y → ℝ≥0∞} (inj : InjOn f A) (eq : ∀ x ∈ A, H (f x) = G x) (y : Y) :
    ∑' x : ↥(A ∩ f ⁻¹' {y}), G x = (f '' A).indicator H y :=
  calc _ = ∑' z : ↥(f '' A ∩ {y}), H z := by
        rw [← image_inter_preimage, tsum_image H (inj.mono inter_subset_left)]
        exact tsum_congr fun ⟨x, hx, _⟩ ↦ (eq x hx).symm
    _ = ∑' z : ({y} : Set Y), (f '' A).indicator H z := by
        simp only [tsum_subtype, indicator_indicator, inter_comm]
    _ = _ := tsum_singleton ..

namespace MeasureTheory

/-! ### Differentiable maps -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {T : Set E} {Φ : E → E}
  {G : E → ℝ≥0∞}

/-- If `Φ` is differentiable with invertible derivative at every point of a measurable set `T`, then
`T` is a disjoint union of countably many measurable sets on each of which `Φ` is injective. -/
theorem exists_partition_injOn (hT : MeasurableSet T) (hΦ : ∀ x ∈ T, DifferentiableAt ℝ Φ x)
    (regular : ∀ x ∈ T, (fderiv ℝ Φ x).det ≠ 0) : ∃ A : ℕ → Set E,
      Pairwise (Disjoint on A) ∧ ⋃ i, A i = T ∧ ∀ i, MeasurableSet (A i) ∧ InjOn Φ (A i) := by
  -- Cut `T` into pieces on which `Φ` is close to an invertible linear map.
  obtain ⟨S, A, disjoint, measurable, cover, close, isDeriv⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt Φ T (fderiv ℝ Φ)
      (fun x hx ↦ (hΦ x hx).hasFDerivAt.hasFDerivWithinAt) (fun A ↦ (‖A.inverse‖₊ + 1)⁻¹)
      fun _ ↦ by positivity
  refine ⟨(T ∩ S ·), disjoint.mono fun _ _ ↦ .mono inf_le_right inf_le_right,
    by rwa [← inter_iUnion, inter_eq_left], fun i ↦ ⟨hT.inter (measurable i), fun y hy ↦ ?_⟩⟩
  obtain ⟨x, hx, eq⟩ := isDeriv ⟨y, hy.1⟩ i
  let e := (fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero (regular x hx)
  have close : ApproximatesLinearOn Φ (e : E →L[ℝ] E) (T ∩ S i)
      (‖(e.symm : E →L[ℝ] E)‖₊ + 1)⁻¹ := by
    simpa [show A i = e by simp [eq, e]] using close i
  exact close.injOn (e.subsingleton_or_nnNorm_symm_pos.imp_right fun pos ↦
    inv_strictAnti₀ pos (lt_add_one _)) hy

variable (hΦ : ∀ x ∈ T, DifferentiableAt ℝ Φ x) (hG : Measurable fun x : T ↦ G x)
include hΦ hG

/-- The area formula for a map `Φ` that is injective on `T`: the sum of `G` over the preimages of
`y` in `T` is almost everywhere measurable in `y`, and its integral is that of `|det dΦ| G` over
`T`. -/
theorem lintegral_tsum_fiber_of_injOn (hT : MeasurableSet T) (inj : InjOn Φ T) :
    letI N (y) := ∑' x : ↥(T ∩ Φ ⁻¹' {y}), G x
    AEMeasurable N μ ∧ ∫⁻ y, N y ∂μ = ∫⁻ x in T, .ofReal |(fderiv ℝ Φ x).det| * G x ∂μ := by
  -- The sum over the fibres is `H = G ∘ Φ⁻¹` on the image and zero elsewhere.
  have deriv (x) (hx : x ∈ T) : HasFDerivWithinAt Φ (fderiv ℝ Φ x) T x :=
    (hΦ x hx).hasFDerivAt.hasFDerivWithinAt
  obtain ⟨H, hH, H_comp⟩ :=
    (measurableEmbedding_of_fderivWithin hT deriv inj).exists_measurable_extend hG
      fun _ ↦ inferInstance
  have H_apply (x : E) (hx : x ∈ T) : H (Φ x) = G x := congrFun H_comp ⟨x, hx⟩
  have image : MeasurableSet (Φ '' T) := measurable_image_of_fderivWithin hT deriv inj
  simp only [inj.tsum_fiber H_apply]
  refine ⟨(hH.indicator image).aemeasurable, ?_⟩
  rw [lintegral_indicator image, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hT deriv inj]
  exact setLIntegral_congr_fun hT fun x hx ↦ by rw [H_apply x hx]

/-- **The area formula.** Let `Φ` be differentiable at the points of a Lebesgue measurable set `T`,
and let `G ≥ 0` be Borel on `T`. The sum of `G` over the preimages of `y` in `T` is almost
everywhere measurable in `y`, and its integral equals the integral of `|det dΦ| G` over `T`. -/
theorem lintegral_tsum_fiber (hT : NullMeasurableSet T μ) :
    letI N (y) := ∑' x : ↥(T ∩ Φ ⁻¹' {y}), G x
    AEMeasurable N μ ∧ ∫⁻ y, N y ∂μ = ∫⁻ x in T, .ofReal |(fderiv ℝ Φ x).det| * G x ∂μ := by
  -- Let `S ⊆ T` be a Borel set of full measure. Off the set `Z` of critical points cut `S` into
  -- sets `A i` on which `Φ` is injective.
  obtain ⟨S, inside, hS, full⟩ := hT.exists_measurable_subset_ae_eq
  set Z := {x | (fderiv ℝ Φ x).det = 0}
  have hZ : MeasurableSet Z :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ Φ) (.singleton 0)
  obtain ⟨A, disjoint, union, hA⟩ :=
    exists_partition_injOn (hS.diff hZ) (fun x hx ↦ hΦ x (inside hx.1)) fun _ hx ↦ hx.2
  have subset (i) : A i ⊆ T :=
    (subset_iUnion A i).trans (union.trans_le (sdiff_subset.trans inside))
  choose measurable eq using fun i ↦ lintegral_tsum_fiber_of_injOn μ
    (fun x hx ↦ hΦ x (subset i hx)) (hG.comp (measurable_inclusion (subset i))) (hA i).1 (hA i).2
  -- By Sard's lemma almost no fibre meets `Z`, and almost none meets the null set `T \ S`.
  have sard : μ (Φ '' (T ∩ Z)) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (fun x hx ↦ (hΦ x hx.1).hasFDerivAt.hasFDerivWithinAt) fun _ hx ↦ hx.2
  have null : μ (Φ '' (T \ S)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun x hx ↦ (hΦ x hx.1).differentiableWithinAt) (ae_eq_set.1 full).2
  have split : (fun y ↦ ∑' i, ∑' x : ↥(A i ∩ Φ ⁻¹' {y}), G x) =ᵐ[μ]
      fun y ↦ ∑' x : ↥(T ∩ Φ ⁻¹' {y}), G x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_union_null sard null)] with y hy
    rw [← tsum_iUnion fun _ _ _ _ ne ↦ (disjoint ne).mono inf_le_left inf_le_left,
      ← iUnion_inter, union]
    exact tsum_congr_set_coe G (by grind)
  refine ⟨(AEMeasurable.tsum measurable).congr split, ?_⟩
  calc _ = ∫⁻ x in S \ Z, .ofReal |(fderiv ℝ Φ x).det| * G x ∂μ := by
        rw [← lintegral_congr_ae split, lintegral_tsum measurable, tsum_congr eq,
          ← lintegral_iUnion (hA · |>.1) disjoint, union]
    _ = _ := by
        rw [← setLIntegral_congr full, ← lintegral_inter_add_sdiff _ S hZ,
          setLIntegral_eq_zero (hS.inter hZ) fun x hx ↦ by simp [hx.2.out], zero_add]

end Real

/-! ### Holomorphic maps -/

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {T : Set E}

/-- **The area formula** for a holomorphic map. Let `f` be complex differentiable at the points of a
Lebesgue measurable set `T`, and let `G ≥ 0` be Borel on `T`. The sum of `G` over the preimages
of `y` in `T` is almost everywhere measurable in `y`, and its integral is that of `|det df|² G` over
`T`. -/
theorem lintegral_tsum_fiber_complex {f : E → E} {G : E → ℝ≥0∞} (hT : NullMeasurableSet T μ)
    (hf : ∀ w ∈ T, DifferentiableAt ℂ f w) (hG : Measurable fun w : T ↦ G w) :
    letI N (y) := ∑' x : ↥(T ∩ f ⁻¹' {y}), G x
    AEMeasurable N μ ∧ ∫⁻ y, N y ∂μ = ∫⁻ w in T, ‖(fderiv ℂ f w).det‖ₑ ^ 2 * G w ∂μ := by
  obtain ⟨measurable, real⟩ := lintegral_tsum_fiber μ (fun w hw ↦ (hf w hw).restrictScalars ℝ) hG hT
  -- The real Jacobian is the square of the complex one.
  refine ⟨measurable, real.trans (setLIntegral_congr_fun₀ hT fun w hw ↦ ?_)⟩
  simp [(hf w hw).fderiv_restrictScalars ℝ, ContinuousLinearMap.det_restrictScalars_real]

end Complex

end MeasureTheory

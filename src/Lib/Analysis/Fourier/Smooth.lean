import Lib.Analysis.Fourier.Torus
import Lib.Analysis.SumBounds

/-!
# Fourier series of smooth periodic functions

This file shows that the smooth periodic functions correspond to the rapidly decreasing families of
Fourier coefficients.

Let `e : ℝ^ι → V` be a linear isomorphism onto a real normed space, and let `F : V → ℂ` be periodic
for the lattice `e ℤ^ι`, with Fourier coefficients `c n`, `n ∈ ℤ^ι`. If `F` is smooth, then
`∑ ‖n‖ ^ k * ‖c n‖` converges for every `k` (`TorusFourier.IsPeriodic.summable_pow_mul_coeff`),
because differentiation in the direction `e v` multiplies `c n` by `2 π i (n ⬝ v)`. Conversely, each
such family `c` is the family of coefficients of a smooth periodic function
(`TorusFourier.exists_contDiff_coeff_eq`). Both are used for the theorem of Appell and Humbert in
`Lib.Abelian.Theta.AppellHumbert`.

Reference: Stein, Weiss, Introduction to Fourier Analysis on Euclidean Spaces, 1971, ch. VII.
-/

open Complex MeasureTheory
open scoped ContDiff FourierTransform Real

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {e : (ι → ℝ) ≃L[ℝ] V}

omit [Fintype ι] in
/-- The function `F ∘ e` has the periods `ℤ^ι` if and only if `F` is invariant under `e ℤ^ι`. -/
theorem TorusFourier.isPeriodic_comp_iff {β : Type} {F : V → β} :
    IsPeriodic (F ∘ e) ↔ ∀ (l : ι → ℤ) z, F (z + e ((↑) ∘ l)) = F z := by
  simp [IsPeriodic, Function.Periodic, e.surjective.forall]

namespace TorusFourier.IsPeriodic

variable {F : V → ℂ} (periodic : IsPeriodic (F ∘ e))
include periodic

omit [Fintype ι] in
/-- The derivative of a periodic function in a fixed direction `v` is periodic. -/
theorem fderiv_apply (v : V) : IsPeriodic ((fderiv ℝ F · v) ∘ e) :=
  isPeriodic_comp_iff.2 fun l z ↦ by simp [← fderiv_comp_add_right, isPeriodic_comp_iff.1 periodic]

/-- Let `F` be of class `C¹` and periodic for the lattice `e ℤ^ι`. Differentiation in the direction
`v` multiplies the Fourier coefficient of index `n` by `2 π i (n ⬝ e⁻¹ v)`. -/
theorem coeff_fderiv (hF : ContDiff ℝ 1 F) (v : V) (n : ι → ℤ) :
    coeff ((fderiv ℝ F · v) ∘ e) n = 2 * π * I * (∑ i, n i * e.symm v i :) * coeff (F ∘ e) n := by
  -- Differentiate the law for the translates by `s v` at `s = 0`, under the integral sign.
  let f (s : ℝ) (t : ι → ℝ) := 𝐞 (-∑ i, n i * t i) * F (e t + s • v)
  have slope (t) : HasDerivAt (f · t) (𝐞 (-∑ i, n i * t i) * fderiv ℝ F (e t) v) 0 :=
    ((hF.differentiable_one _).hasFDerivAt.hasLineDerivAt v).const_mul _
  have smooth : ContDiff ℝ 1 f.uncurry := by
    simp only [f, Real.fourierChar_apply, ← real_smul]
    fun_prop
  have left : HasDerivAt (∫ t in .Icc 0 1, f · t) (coeff ((fderiv ℝ F · v) ∘ e) n) 0 := by
    have integral : HasFDerivAt (∫ t in .Icc 0 1, f · t) (∫ t in .Icc 0 1, fderiv ℝ (f · t) 0) 0 :=
      hasFDerivAt_integral_of_contDiffOn Filter.univ_mem isCompact_Icc
        isCompact_Icc.measure_ne_top subset_rfl smooth.contDiffOn
    simp only [(slope _).hasFDerivAt.fderiv] at integral
    exact integral.congr_fderiv
      ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℂ).toLinearIsometry.integral_comp_comm _)
  set a := ∑ i, n i * e.symm v i
  set c := coeff (F ∘ e) n
  have law (s : ℝ) : ∫ t in .Icc 0 1, f s t = 𝐞 (s * a) * c := by
    simpa [a, Finset.mul_sum, mul_left_comm s] using! periodic.coeff_comp_add (s • e.symm v) n
  have right : HasDerivAt (fun s : ℝ ↦ 𝐞 (s * a) * c) (2 * π * I * a * c) 0 := by
    simpa [mul_comm] using!
      ((Real.hasDerivAt_fourierChar _).scomp 0 (hasDerivAt_mul_const a)).mul_const c
  exact left.unique (by simpa only [law] using right)

/-- The coefficients of a smooth periodic function decay faster than each power of `1 / ‖n‖`. -/
theorem exists_pow_mul_coeff_le (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    ∃ C, ∀ n, ‖n‖ ^ k * ‖coeff (F ∘ e) n‖ ≤ C := by
  classical
  induction k generalizing F with
  | zero =>
    refine ⟨∫ t in .Icc 0 1, ‖F (e t)‖, fun n ↦ ?_⟩
    grw [coeff, norm_integral_le_integral_norm]
    simp
  | succ k ih =>
    -- Apply this to the partial derivatives, whose coefficients are `2 π i nᵢ` times those of `F`.
    choose C le using fun i ↦ ih (periodic.fderiv_apply (e (Pi.single i 1))) (by fun_prop)
    refine ⟨(∑ i, C i) / (2 * π), fun n ↦ (le_div_iff₀' Real.two_pi_pos).2 ?_⟩
    calc _ ≤ 2 * π * (‖n‖ ^ k * (∑ i, ‖n i‖) * ‖coeff (F ∘ e) n‖) := by
          grw [pow_succ, ← pi_norm_le_sum n]
      _ = ∑ i, ‖n‖ ^ k * ‖coeff ((fderiv ℝ F · (e (Pi.single i 1))) ∘ e) n‖ := by
          simp [periodic.coeff_fderiv (hF.of_le (by simp)), Pi.single_apply, Finset.mul_sum,
            Finset.sum_mul, Int.norm_eq_abs, mul_assoc, mul_left_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ le i n

/-- For the Fourier coefficients `c n` of a smooth periodic function, the series `∑ ‖n‖ ^ k * ‖c n‖`
converges for every `k`. -/
theorem summable_pow_mul_coeff (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    Summable fun n ↦ ‖n‖ ^ k * ‖coeff (F ∘ e) n‖ := by
  -- Compare with the sum of a high power of `1 / ‖n‖` over the lattice.
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  let m := Module.finrank ℤ L + 1
  let j (n : ι → ℤ) : L := ⟨(n ·), ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ _).2 (by simp)⟩
  have lattice : Summable fun n : ι → ℤ ↦ ‖n‖⁻¹ ^ m :=
    (ZLattice.summable_norm_pow_inv L m (lt_add_one _)).comp_injective (i := j)
      fun _ _ eq ↦ by simpa [j, funext_iff] using eq
  obtain ⟨C, le⟩ := periodic.exists_pow_mul_coeff_le hF (m + k)
  refine (lattice.mul_right C).of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n ne
  simpa [le_inv_mul_iff₀, ne, pow_add, mul_assoc] using le n

end TorusFourier.IsPeriodic

variable (e) in
/-- If `∑ ‖n‖ ^ k * ‖c n‖` converges for every `k`, then `c` is the family of Fourier coefficients
of a smooth function that is periodic for the lattice `e ℤ^ι`. -/
theorem TorusFourier.exists_contDiff_coeff_eq {c : (ι → ℤ) → ℂ}
    (hc : ∀ k : ℕ, Summable fun n ↦ ‖n‖ ^ k * ‖c n‖) :
    ∃ F, ContDiff ℝ ∞ F ∧ IsPeriodic (F ∘ e) ∧ coeff (F ∘ e) = c := by
  -- Let `F` be the Fourier integral of an extension `f` of `c`, for the measure `μ` that counts the
  -- integer points and the pairing `L v (e t) = -v ⬝ t`. It is the sum of the series.
  let f (v : ι → ℝ) := c fun i ↦ round (v i)
  let μ := Measure.sum fun n : ι → ℤ ↦ (1 : ENNReal) • .dirac fun i ↦ (n i : ℝ)
  let L : (ι → ℝ) →L[ℝ] V →L[ℝ] ℝ :=
    -∑ i, .bilinearComp (.mul ℝ ℝ) (.proj i) (.proj i ∘L e.symm.toContinuousLinearMap)
  let F (z) := ∫ v, 𝐞 (-L v z) • f v ∂μ
  have series : F ∘ e = fun t ↦ ∑' n, c n * 𝐞 (∑ i, n i * t i) := funext fun t ↦
    (integral_sum_dirac (by simp)).trans (by simp [L, f, Circle.smul_def, mul_comm (c _)])
  have moments (k : ℕ) : Integrable (fun v ↦ ‖v‖ ^ k * ‖f v‖) μ :=
    integrable_sum_dirac (by simp) (by simpa [f] using! hc k)
  have summable : Summable c := .of_norm (by simpa using hc 0)
  refine ⟨F, VectorFourier.contDiff_fourierIntegral L fun k _ ↦ moments k, ?_⟩
  rw [series]
  exact ⟨fun m x ↦ by simp [← mFourier_coe], coeff_tsum Function.injective_id summable⟩

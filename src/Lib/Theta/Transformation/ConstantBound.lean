import Lib.Theta.Transformation.EvenLevel

/-!
# The size of theta constants

This file bounds the theta constant `θ(τ; x; 0)` as a function of the real characteristic `x`; its
absolute value is periodic. A matrix `γ ∈ Sp(2g, ℤ)` is an isomorphism from the torus of `τ` to that
of `γ τ`, with complex `g × g` matrix `R` (`tangentMap`), and `κ(γ, τ)` is the constant in the
transformation law (`thetaMultiplier`).

The maximum of `|θ|` over `x` (`thetaMax`) is at least `1`. The mean of `|θ|²` over `x` is
`det (2 Im τ) ^ (-1/2)` (`integral_norm_theta_sq`). Taking means in the transformation law gives
`|κ|² = |det R|` (`norm_det_tangentMap`). So the product `max |θ|⁴ · det Im τ` is invariant, and it
bounds `det Im` on an orbit (`det_imPart_smul_le_thetaMax_pow_mul_det`). A bound for the entries of
the complex structure `J_τ` bounds `Im τ` from below, so it bounds `|θ|` polynomially
(`thetaMax_le_mul_one_add_pow`). These facts are used in Siegel reduction and in estimates for
theta constants.

Reference: Igusa, Theta Functions, 1972; for the invariant norm, Pazuki, Theta height and Faltings
height, 2012, §2.1 and Prop. 5.5.
-/

open Complex Matrix MeasureTheory
open scoped Real

noncomputable section

variable {ι : Type} [Fintype ι]

namespace SiegelSpace

variable (τ : SiegelSpace ι)

/-- The absolute value of a theta constant depends only on the characteristic modulo integer
vectors. -/
theorem isPeriodic_norm_theta : TorusFourier.IsPeriodic (‖τ.theta · 0‖) := by
  classical
  exact Heisenberg.isPeriodic_norm τ.theta_mem_thetaFunctions

/-- A theta constant is a continuous function of its real characteristic. -/
theorem continuous_theta_zero : Continuous (τ.theta · 0) :=
  continuous_theta_comp continuous_const continuous_id

/-- The maximum of `|θ(τ; x; 0)|` over all real characteristics `x`. It is the sup norm of the
unitary theta function on the torus. -/
def thetaMax : ℝ := ⨆ x, ‖τ.theta x 0‖

/-- The supremum bounds `|θ|`, which is bounded because it is continuous and periodic. -/
theorem norm_theta_le_thetaMax (x : ι ⊕ ι → ℝ) : ‖τ.theta x 0‖ ≤ τ.thetaMax :=
  le_ciSup (τ.isPeriodic_norm_theta.isCompact_range τ.continuous_theta_zero.norm).bddAbove x

theorem one_le_thetaMax : 1 ≤ τ.thetaMax := τ.one_le_of_norm_theta_le τ.norm_theta_le_thetaMax

theorem thetaMax_pos : 0 < τ.thetaMax := one_pos.trans_le τ.one_le_thetaMax

variable {τ} in
/-- If `Im τ ≥ 1 / K` as a quadratic form, with `K ≥ 1`, then every theta constant of `τ` is at most
`(9 K) ^ g` in absolute value. -/
theorem thetaMax_le_of_imPart_lower_bound {K : ℝ} (hK : 1 ≤ K)
    (lower : ∀ v : ι → ℝ, v ⬝ᵥ v ≤ K * (v ⬝ᵥ τ.imPart *ᵥ v)) :
    τ.thetaMax ≤ (9 * K) ^ Fintype.card ι := by
  -- Move a characteristic `x` to a vector `y` with entries at most `1 / 2`, and compare the terms
  -- with a Gaussian.
  refine ciSup_le fun x ↦ ?_
  have pos : 0 < K⁻¹ := by positivity
  obtain ⟨b, hb, sum_le, le⟩ := Real.exists_summable_gaussian_translate_le (ι := ι) pos 0 (1 / 2)
  let y := x + Int.cast ∘ fun s ↦ -round (x s)
  have short : ‖y ∘ .inl‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg one_half_pos.le).2 fun i ↦ by
    simpa [y, sub_eq_add_neg] using abs_sub_round (x (.inl i))
  have term_le (n) : ‖τ.thetaTerm y 0 n‖ ≤ b n := by
    grw [← le (fun v ↦ (inv_mul_le_iff₀ (by positivity)).2 (lower v)) n _ short, norm_thetaTerm]
    simp [Matrix.gaussian, add_comm, Function.comp_def, Pi.add_def]
  have exponent : (0 + K⁻¹) ^ 2 / (4 * K⁻¹) + K⁻¹ * (1 / 2) ≤ 1 := by
    field_simp
    linarith
  calc ‖τ.theta x 0‖ = ‖τ.theta y 0‖ := (τ.isPeriodic_norm_theta _ x).symm
    _ ≤ (Real.exp 1 * (1 + 2 * K)) ^ Fintype.card ι := by
        grw [theta, tsum_of_norm_bounded hb.hasSum term_le, sum_le, exponent, div_inv_eq_mul]
    _ ≤ _ := by
        gcongr ?_ ^ _
        grw [Real.exp_one_lt_three]
        linarith

variable [DecidableEq ι]

/-- If the entries of the complex structure `J_τ` are at most `c r` in absolute value, then every
theta constant of `τ` is at most `(9 (1 + g c) (1 + r)) ^ g`. -/
theorem thetaMax_le_mul_one_add_pow {c : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (entry_le : ∀ i j, |τ.complexStructure i j| ≤ c * r) :
    τ.thetaMax ≤ (9 * (1 + Fintype.card ι * c)) ^ Fintype.card ι * (1 + r) ^ Fintype.card ι := by
  -- For `Y = Im τ`, the trace of the block `Y⁻¹` of `J_τ` is at most `g c r`. This bounds `Y` from
  -- below.
  have trace_le : τ.imPart⁻¹.trace ≤ Fintype.card ι • (c * r) :=
    Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ by
      simpa [τ.complexStructure_eq_fromBlocks rfl rfl]
        using le_of_abs_le (entry_le (.inl i) (.inr i))
  rw [← mul_pow, mul_assoc]
  refine thetaMax_le_of_imPart_lower_bound (by bound) fun v ↦ ?_
  have form_nonneg : 0 ≤ v ⬝ᵥ τ.imPart *ᵥ v := τ.posDef_im.posSemidef.dotProduct_mulVec_nonneg v
  calc v ⬝ᵥ v ≤ τ.imPart⁻¹.trace * (v ⬝ᵥ τ.imPart *ᵥ v) := by
        simpa using! τ.posDef_im.dotProduct_mulVec_le_trace_mul PosSemidef.one v
    _ ≤ _ := by grw [trace_le, nsmul_eq_mul, ← mul_assoc, ← le_add_of_nonneg_left zero_le_one,
        ← le_add_of_nonneg_left zero_le_one]

variable (γ : symplecticGroup ι ℤ)

/-- The transformation law in absolute value: `|θ(τ; x; 0)| = |κ(γ, τ)| |θ(γ τ; γ x + η; 0)|`, where
`η` is the shift of `γ` modulo two. -/
theorem norm_theta_eq_norm_thetaMultiplier_mul (x : ι ⊕ ι → ℝ) :
    ‖τ.theta x 0‖ = ‖τ.thetaMultiplier γ‖ *
      ‖(γ • τ).theta (γ.1.map (↑) *ᵥ x + (thetaShift (γ.1.map (↑))).toReal) 0‖ := by
  simpa [twistedTranslation_unitaryTheta, symplecticPhase, norm_exp, add_comm] using
    congr(‖$(τ.unitaryTheta_smul γ x 0)‖)

/-- The maximum of `|θ|` for `τ` is `|κ(γ, τ)|` times the maximum for `γ τ`. -/
theorem thetaMax_smul : τ.thetaMax = ‖τ.thetaMultiplier γ‖ * (γ • τ).thetaMax := by
  have onto : Function.Surjective (γ.1.map (↑) *ᵥ · + (thetaShift (γ.1.map (↑))).toReal) :=
    (add_right_surjective _).comp
      (bijective_mulVec_map_intCast (SymplecticGroup.symplectic_det γ.2).ne_zero).surjective
  simp only [thetaMax, τ.norm_theta_eq_norm_thetaMultiplier_mul γ,
    ← Real.mul_iSup_of_nonneg (norm_nonneg _), onto.iSup_comp (‖(γ • τ).theta · 0‖)]

/-- **The mean square of `θ`.** The mean of `|θ(τ; x; 0)|²` over the unit cube is
`det (2 Im τ) ^ (-1/2)`. -/
theorem integral_norm_theta_sq :
    ∫ x in Set.Icc 0 1, ‖τ.theta x 0‖ ^ 2 = (√((2 : ℝ) • τ.imPart).det)⁻¹ := by
  -- Write `x = (a, b)`. Up to a phase `θ` is a Fourier series in `b`. By Parseval's identity its
  -- mean square is the periodisation in `a` of a Gaussian `G`, and the mean of that is `∫ G`.
  let G := ((2 : ℝ) • τ.imPart).gaussian
  have posDef : ((2 : ℝ) • τ.imPart).PosDef := τ.posDef_im.smul two_pos
  -- The uniform measure on the cube is the product of those on its two halves.
  have split : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι ↦ ℝ).symm
      ((volume.restrict (Set.Icc 0 1)).prod (volume.restrict (Set.Icc 0 1)))
      (volume.restrict (Set.Icc 0 1)) := by
    simpa only [← Measure.restrict_pi_pi, Set.pi_univ_Icc] using!
      measurePreserving_sumPiEquivProdPi_symm fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  calc _ = ∫ a in Set.Icc 0 1, ∫ b in Set.Icc 0 1, ‖τ.theta (a ⊕ᵥ b) 0‖ ^ 2 :=
        (split.integral_comp' (‖τ.theta · 0‖ ^ 2)).symm.trans <| integral_prod _ <|
          split.integrable_comp_of_integrable (τ.continuous_theta_zero.norm.pow 2).integrableOn_Icc
    _ = ∫ a in Set.Icc 0 1, ∑' n, ‖τ.thetaTerm (a ⊕ᵥ 0) 0 n‖ ^ 2 := by
        simp [← TorusFourier.integral_norm_tsum_sq (τ.summable_thetaTerm ..),
          theta_elim_eq_mul_tsum]
    _ = ∫ a : ι → ℝ in Set.Icc 0 1, ∑' n : ι → ℤ, G fun j ↦ a j + n j := by
        simp [G, gaussian, norm_thetaTerm, ← Real.exp_nat_mul, smul_mulVec, Pi.add_def,
          Function.comp_def, add_comm, mul_left_comm]
    _ = ∫ u, G u := Real.integral_cube_tsum_translate posDef.integrable_gaussian
    _ = _ := posDef.integral_gaussian

/-- The mean of `|θ|²` does not change under `x ↦ A x + v`, for a matrix `A` invertible over `ℤ`. -/
theorem integral_norm_theta_mulVec_add_sq {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (unit : IsUnit A) (v) :
    ∫ x in Set.Icc 0 1, ‖τ.theta (A.map (↑) *ᵥ x + v) 0‖ ^ 2 = (√((2 : ℝ) • τ.imPart).det)⁻¹ := by
  have periodic : TorusFourier.IsPeriodic (‖τ.theta · 0‖ ^ 2) :=
    fun l ↦ (τ.isPeriodic_norm_theta l).comp (· ^ 2)
  rw [periodic.integral_comp_mulVec_add unit, integral_norm_theta_sq]

/-- **The theta multiplier has weight one half**: the tangent map `R` of `γ` has
`|det R| = |κ(γ, τ)|²`. -/
theorem norm_det_tangentMap : ‖(τ.tangentMap γ).det‖ = ‖τ.thetaMultiplier γ‖ ^ 2 := by
  -- Take mean squares in the transformation law. The mean square of `θ` is `1 / r τ`, and `γ`
  -- multiplies `r` by `|det R|`.
  let r (τ : SiegelSpace ι) := √((2 : ℝ) • τ.imPart).det
  have r_ne : r τ ≠ 0 := Real.sqrt_ne_zero'.2 (τ.posDef_im.smul two_pos).det_pos
  have means : (r τ)⁻¹ = ‖τ.thetaMultiplier γ‖ ^ 2 * (r (γ • τ))⁻¹ := by
    simp only [r, ← τ.integral_norm_theta_sq, τ.norm_theta_eq_norm_thetaMultiplier_mul γ,
      mul_pow, integral_const_mul, integral_norm_theta_mulVec_add_sq _ (SymplecticGroup.isUnit γ)]
  have scales : r (γ • τ) = ‖(τ.tangentMap γ).det‖ * r τ := by
    simp [r, det_imPart_smul, mul_left_comm]
  rw [scales] at means
  -- Clear the denominators.
  grind

/-- On the whole orbit of `τ`, the determinant of the imaginary part is at most
`thetaMax ^ 4 * det Im τ`. -/
theorem det_imPart_smul_le_thetaMax_pow_mul_det :
    (γ • τ).imPart.det ≤ τ.thetaMax ^ 4 * τ.imPart.det := by
  -- It is `|det R|² = |κ|⁴` times that of `Im τ`, and `thetaMax` is `|κ|` times a number `≥ 1`.
  grw [det_imPart_smul, norm_det_tangentMap, ← pow_mul, τ.thetaMax_smul γ, ← one_le_thetaMax,
    mul_one]
  exact τ.posDef_im.det_pos.le

end SiegelSpace

end

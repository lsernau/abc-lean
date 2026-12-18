import Mathlib

/-!
# Integrals over the plane of functions with finitely many poles

Let `ρ` be the distance to the nearest of finitely many points of `ℂ`, and let `ε > 0`. A
nonnegative function has a finite integral if, everywhere off these points, it is at most a constant
times both `ρ ^ (ε - 2)` and `ρ ^ (-ε - 2)` (`lintegral_le_of_le_nearest`). For it is then dominated
by a sum of translates of the smaller of the two powers, whose integral is computed in polar
coordinates.

This bounds the mass of a form on a complex curve in `Lib.Mass.Value`. With `ε = 1` it applies to
`|(z - e₁) (z - e₂) (z - e₃)|⁻¹` for distinct `eᵢ` (`lintegral_inv_norm_prod_sub_le`), and so bounds
the `L²` norm of `dx / y` on the elliptic curve `y² = ∏ (x - eᵢ)` in
`New.Abelian.FaltingsHeight.SlopeSharp`.
-/

open MeasureTheory

namespace Complex

open scoped Real ENNReal

variable {ε r : ℝ}

/-- For `ε > 0` the smaller of `|w| ^ (ε - 2)` and `|w| ^ (-ε - 2)` has integral `4 π / ε` over the
plane. -/
theorem integral_min_norm_rpow (hε : 0 < ε) :
    ∫ w : ℂ, min (‖w‖ ^ (ε - 2)) (‖w‖ ^ (-ε - 2)) = 4 * π / ε := by
  -- Take polar coordinates with the radius `ρ = exp u`.
  have radial := calc ∫ ρ in Set.Ioi (0 : ℝ), ρ * min (ρ ^ (ε - 2)) (ρ ^ (-ε - 2))
    _ = ∫ u, Real.exp (-ε * |u|) := by
        have exponent (u : ℝ) : min (u * (ε - 2)) (u * (-ε - 2)) = -ε * |u| - 2 * u := by
          grind [abs_mul ε u]
        rw [← integral_comp_exp]
        simp only [← Real.exp_mul, ← Real.exp_monotone.map_min, exponent, smul_eq_mul,
          ← Real.exp_add]
        ring_nf
    _ = 2 / ε := by
        rw [integral_comp_abs (f := fun u ↦ Real.exp (-ε * u)), integral_exp_mul_Ioi (by simpa)]
        simp [field]
  rw [integral_fun_norm_addHaar volume fun ρ ↦ min (ρ ^ (ε - 2)) (ρ ^ (-ε - 2))]
  simp [radial, Measure.real]
  ring

/-- Let `ρ` be the distance from `z` to the nearest of `k` points `b i`, in units of `r`. If `f z`
is at most both `A ρ ^ (ε - 2)` and `A ρ ^ (-ε - 2)` for `ρ > 0`, then `∫ f ≤ k A r² 4 π / ε`. -/
theorem lintegral_le_of_le_nearest (hε : 0 < ε) (hr : 0 < r) {A : ℝ} (hA : 0 ≤ A) {σ : Type*}
    [Fintype σ] [Nonempty σ] (b : σ → ℂ) {f : ℂ → ℝ≥0∞}
    (le : ∀ z ∉ Set.range b, ∀ i, (∀ j, ‖z - b i‖ ≤ ‖z - b j‖) →
      letI ρ := ‖z - b i‖ / r
      f z ≤ .ofReal (A * ρ ^ (ε - 2)) ∧ f z ≤ .ofReal (A * ρ ^ (-ε - 2))) :
    ∫⁻ z, f z ≤ .ofReal (Fintype.card σ * A * (r ^ 2 * (4 * π / ε))) := by
  -- The bound is `A W (z - b i)`. The integral of `W` follows from the case `r = 1` by scaling.
  let W (w : ℂ) := min ((‖w‖ / r) ^ (ε - 2)) ((‖w‖ / r) ^ (-ε - 2))
  have integral_eq : ∫ w, W w = r ^ 2 * (4 * π / ε) := by
    simpa [integral_min_norm_rpow hε, abs_of_pos hr, inv_mul_eq_div] using
      volume.integral_comp_inv_smul_of_nonneg
        (fun w : ℂ ↦ min (‖w‖ ^ (ε - 2)) (‖w‖ ^ (-ε - 2))) hr.le
  have integrable : Integrable W := .of_integral_ne_zero (integral_eq.trans_ne (by positivity))
  calc ∫⁻ z, f z ≤ ∫⁻ z, ∑ i, .ofReal (A * W (z - b i)) := by
        -- The `b i` form a null set. Elsewhere keep the term of the nearest one.
        refine lintegral_mono_ae (((Set.countable_range b).ae_notMem volume).mono fun z hz ↦ ?_)
        obtain ⟨i, nearest⟩ := Finite.exists_min fun i ↦ ‖z - b i‖
        grw [le_min_iff.2 (le z hz i nearest), ← ENNReal.ofReal_min, ← mul_min_of_nonneg _ _ hA,
          ← Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)]
    _ = Fintype.card σ * ∫⁻ w, .ofReal (A * W w) := by
        rw [lintegral_finsetSum _ (by fun_prop)]
        simp [lintegral_sub_right_eq_self fun w ↦ .ofReal (A * W w)]
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable.const_mul A)
          (.of_forall fun w ↦ by positivity)]
        simp [integral_const_mul, integral_eq, ENNReal.ofReal_mul, mul_assoc]

/-- If three points `e j` are at least `r > 0` apart, then `∫ |∏ (z - e j)|⁻¹ ≤ 24 π / r`. -/
theorem lintegral_inv_norm_prod_sub_le (hr : 0 < r) {e : Fin 3 → ℂ}
    (apart : Pairwise fun i j ↦ r ≤ ‖e i - e j‖) :
    ∫⁻ z, .ofReal ‖∏ j, (z - e j)‖⁻¹ ≤ .ofReal (24 * π / r) := by
  refine (lintegral_le_of_le_nearest (r := r / 2) (A := (2 / r) ^ 3) one_pos (by positivity)
    (by positivity) e fun z hz i nearest ↦ ?_).trans_eq (congrArg _ (by norm_num [field]))
  -- If the nearest point is at distance `d`, the other two are at least `r / 2` and `d` away.
  set d := ‖z - e i‖
  have pos : 0 < d := norm_sub_pos_iff.2 fun eq ↦ hz ⟨i, eq.symm⟩
  have far (j : Fin 2) : r / 2 ≤ ‖z - e (i.succAbove j)‖ := by
    linarith [apart (i.ne_succAbove j), nearest (i.succAbove j), norm_sub_rev z (e i),
      norm_sub_le_norm_sub_add_norm_sub (e i) z (e (i.succAbove j))]
  rw [norm_prod, Fin.prod_univ_succAbove _ i, Fin.prod_univ_two]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · calc _ ≤ (d * (r / 2 * (r / 2)))⁻¹ := by gcongr <;> apply far
      _ = _ := by norm_num [Real.rpow_neg_one, field]
  · calc _ ≤ (d * (d * d))⁻¹ := by gcongr <;> apply nearest
      _ = _ := by norm_num [field]

end Complex

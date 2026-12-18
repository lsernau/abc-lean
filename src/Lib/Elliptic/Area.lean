import Definitions.EllipticCurve.Invariants

/-!
# An upper bound for the Faltings height by `c₄` and `c₆`

This file bounds the Faltings height of a Weierstrass equation over `ℤ` by its invariants `c₄` and
`c₆`. For an equation `W` over `ℂ`, the two-division cubic is `f = 4 x³ + b₂ x² + 2 b₄ x + b₆`
(`twoCubic`), and the area of the period lattice is `2 ∫ |f|⁻¹`, an integral over `ℂ`
(`periodArea`). The Faltings height of an equation over `ℤ` is `-1 / 2` times the logarithm of
this area (`faltingsHeight`). It is the Faltings height of the curve over `ℚ` if the equation is
globally minimal and `Δ ≠ 0`.

If `B ≥ 1` and `|c₄| ^ 3` and `c₆ ^ 2` are at most `B ^ 12`, then the height is at most `log B`
(`faltingsHeight_le`). Indeed, if `|c₄| ≤ R ^ 2` and `|c₆| ≤ R ^ 3`, then `|f|` is `O(R ^ 3)` on
a disc of radius `R`, so the area is at least `R⁻¹`. The bound is used for
`Theorems.szpiro_faltingsHeight`.

Reference: cf. Silverman, Heights and elliptic curves, in Cornell, Silverman (eds.), Arithmetic
Geometry, 1986.
-/

open WeierstrassCurve MeasureTheory

namespace WeierstrassCurve

variable {W : WeierstrassCurve ℂ} {R : ℝ}

/-- The value at `x` of the two-division cubic, whose roots are the abscissae of the points of order
two. -/
abbrev twoCubic (W : WeierstrassCurve ℂ) (x : ℂ) : ℂ :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

/-- If `|c₄| ≤ R ^ 2` and `|c₆| ≤ R ^ 3`, then the two-division cubic has absolute value at most
`5 R ^ 3` on the disc of radius `R` around `-b₂ / 12`, the mean of its roots. Here `5` bounds
`4 + 1 / 12 + 1 / 216`. -/
theorem norm_twoCubic_le (hc₄ : ‖W.c₄‖ ≤ R ^ 2) (hc₆ : ‖W.c₆‖ ≤ R ^ 3) {x : ℂ}
    (hx : x ∈ Metric.ball (-(W.b₂ / 12)) R) : ‖twoCubic W x‖ ≤ 5 * R ^ 3 := by
  have hR : 0 < R := Metric.pos_of_mem_ball hx
  set z := x + W.b₂ / 12 with hz
  have norm_z : ‖z‖ ≤ R := by simpa using (mem_ball_iff_norm.mp hx).le
  have depressed : twoCubic W x = 4 * z ^ 3 - W.c₄ * z / 12 - W.c₆ / 216 := by
    simp only [twoCubic, hz, c₄, c₆]
    ring
  calc ‖twoCubic W x‖ ≤ 4 * ‖z‖ ^ 3 + ‖W.c₄‖ * ‖z‖ / 12 + ‖W.c₆‖ / 216 := by
        grw [depressed, norm_sub_le, norm_sub_le]
        simp
    _ ≤ 4 * R ^ 3 + R ^ 2 * R / 12 + R ^ 3 / 216 := by gcongr
    _ ≤ 5 * R ^ 3 := by linarith [pow_pos hR 3]

/-- If `|c₄| ≤ R ^ 2` and `|c₆| ≤ R ^ 3` with `R > 0`, then the area `2 ∫ |f|⁻¹` of the period
lattice is at least `R⁻¹`, provided that the integral converges. Here `f` is the two-division
cubic. -/
theorem inv_le_periodArea (integrable : Integrable fun x => ‖twoCubic W x‖⁻¹) (hR : 0 < R)
    (hc₄ : ‖W.c₄‖ ≤ R ^ 2) (hc₆ : ‖W.c₆‖ ≤ R ^ 3) : R⁻¹ ≤ periodArea W := by
  let disc := Metric.ball (-(W.b₂ / 12)) R
  have roots := Polynomial.finite_setOfPred_isRoot
    (Cubic.ne_zero_of_a_ne_zero (P := W.twoTorsionPolynomial) (by simp [twoTorsionPolynomial]))
  have lower : ∀ᵐ x, x ∈ disc → (5 * R ^ 3)⁻¹ ≤ ‖twoCubic W x‖⁻¹ := by
    filter_upwards [roots.countable.ae_notMem volume] with x cubic_ne hx
    rw [Polynomial.IsRoot, eval_toPoly_twoTorsionPolynomial] at cubic_ne
    exact inv_anti₀ (norm_pos_iff.mpr cubic_ne) (norm_twoCubic_le hc₄ hc₆ hx)
  calc R⁻¹ ≤ 2 * (R ^ 2 * Real.pi * (5 * R ^ 3)⁻¹) := by
        field_simp
        linarith [Real.pi_gt_three]
    _ = 2 * ∫ _ in disc, (5 * R ^ 3)⁻¹ := by simp [disc, Measure.real, hR.le]
    _ ≤ 2 * ∫ x in disc, ‖twoCubic W x‖⁻¹ := by
        grw [setIntegral_mono_on_ae (integrableOn_const measure_ball_lt_top.ne)
          integrable.integrableOn measurableSet_ball lower]
    _ ≤ periodArea W := by
        grw [periodArea, setIntegral_le_integral integrable (.of_forall fun _ => by positivity)]

/-- **Upper bound for the Faltings height.** If `B ≥ 1` and `|c₄| ^ 3` and `c₆ ^ 2` are at most
`B ^ 12`, then the Faltings height of an equation over `ℤ` is at most `log B`. There is no
hypothesis `Δ ≠ 0`: by convention a divergent integral has the value `0`, and then so has the
height. -/
theorem faltingsHeight_le {V : WeierstrassCurve ℤ} {B : ℝ} (hB : 1 ≤ B)
    (hc₄ : |(V.c₄ : ℝ)| ^ 3 ≤ B ^ 12) (hc₆ : (V.c₆ : ℝ) ^ 2 ≤ B ^ 12) :
    faltingsHeight V ≤ Real.log B := by
  obtain divergent | integrable :=
    em' (Integrable fun x => ‖twoCubic (V.map (Int.castRingHom ℂ)) x‖⁻¹)
  · rw [faltingsHeight, periodArea, integral_undef divergent]
    simpa using Real.log_nonneg hB
  have c₄_le : |(V.c₄ : ℝ)| ≤ (B ^ 2) ^ 2 :=
    le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (by simpa [← pow_mul] using hc₄)
  have c₆_le : |(V.c₆ : ℝ)| ≤ (B ^ 2) ^ 3 :=
    abs_le_of_sq_le_sq (by simpa [← pow_mul] using hc₆) (by positivity)
  have area_ge : (B ^ 2)⁻¹ ≤ periodArea (V.map (Int.castRingHom ℂ)) :=
    inv_le_periodArea integrable (by positivity) (by simpa using c₄_le) (by simpa using c₆_le)
  have log_area_ge := Real.log_le_log (by positivity) area_ge
  rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at log_area_ge
  rw [faltingsHeight]
  linarith

end WeierstrassCurve

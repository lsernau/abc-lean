import Lib.Complex.Plurisubharmonic.MaximumPrinciple

/-!
# The sub-mean value property on discs

This file derives the sub-mean value property of subharmonic functions `u : ℂ → [-∞, ∞)` from the
maximum principle. Means over the unit circle are integrals over `Circle`, with its Haar measure of
mass one.

A continuous function on the circle is uniformly close to the real part of a polynomial, for which
the mean value property holds. So `u 0` is at most the mean of any continuous majorant on the
circle (`PlurisubharmonicOn.le_integral`), and an upper bound for the Laplacian of a `C²` function
bounds its means from above (`integral_circle_le_add_of_leviForm_le`);
`Lib.Complex.Plurisubharmonic.Average` passes from circles to discs. These results are used for
variations of holomorphic discs, for envelopes and in Perron's method.

Reference: Eyssidieux, Guedj, Zeriahi, *Viscosity solutions to degenerate complex Monge-Ampère
equations*, arXiv 1007.0076, Prop 1.3; Hörmander, *An Introduction to Complex Analysis in Several
Variables*, 1966, §§1.6, 2.6.
-/

open Filter Topology Set Metric MeasureTheory Real
open scoped Polynomial

/-! ### Means on the unit circle -/

/-- The unit circle carries its Haar measure of mass one, so that integrals over it are means. -/
noncomputable instance : MeasureSpace Circle := ⟨.haarMeasure ⊤⟩

instance : IsProbabilityMeasure (volume : Measure Circle) := ⟨Measure.haarMeasure_self⟩

instance : (volume : Measure Circle).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure ⊤

@[fun_prop]
theorem Continuous.integrable_circle {f : Circle → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A function analytic on the closed unit disc has continuous boundary values. -/
theorem AnalyticOnNhd.continuous_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) : Continuous fun z : Circle ↦ f z :=
  hf.continuousOn.comp_continuous (by fun_prop) (by simp)

/-- The mean over the circle of a jointly continuous function is continuous in the parameter. -/
theorem Continuous.integral_circle {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [LocallyCompactSpace T] {f : T → Circle → ℝ} (hf : Continuous f.uncurry) :
    Continuous (∫ z, f · z) := by
  simpa using continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_univ

theorem Metric.mul_mem_ball {t z : ℂ} {ρ : ℝ} (ht : t ∈ ball 0 ρ) (hz : z ∈ closedBall 0 1) :
    t * z ∈ ball 0 ρ :=
  mul_comm t z ▸ balanced_ball_zero.smul_mem (mem_closedBall_zero_iff.1 hz) ht

/-- **Mean value property.** The mean over the unit circle of the real part of a polynomial is its
value at `0`. -/
theorem Polynomial.integral_re_eval_circle (p : ℂ[X]) :
    ∫ z : Circle, (p.eval ↑z).re = (p.eval 0).re := by
  -- Integrate term by term. The constant term is its own mean.
  simp only [eval_eq_sum_range, Complex.re_sum]
  rw [integral_finsetSum _ fun _ _ ↦ Continuous.integrable_circle (by fun_prop)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain rfl | ne := eq_or_ne k 0
  · simp
  -- The rotation by `π / k` changes the sign of `z ^ k`, so the mean of this term is zero.
  have turn : (Circle.exp (π / k) : ℂ) ^ k = -1 := by
    simp [← Complex.exp_nat_mul, ← mul_assoc, mul_div_cancel₀, ne]
  have zero : ∫ z : Circle, (p.coeff k * z ^ k).re = 0 :=
    integral_eq_zero_of_mul_left_eq_neg (g := Circle.exp (π / k)) fun z ↦ by
      rw [Circle.coe_mul, mul_pow, turn, neg_one_mul, mul_neg, Complex.neg_re]
  simpa [ne] using zero

namespace SeveralVariables

/-! ### Approximation by real parts of polynomials -/

/-- For a continuous function `g` on the circle and `ε > 0`, the real part of some polynomial lies
between `g` and `g + ε`. -/
theorem exists_polynomial_re_mem_Ioo {g : Circle → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z : Circle, (p.eval ↑z).re ∈ Ioo (g z) (g z + ε) := by
  -- Approximate `g + ε / 2` by a trigonometric polynomial, and use `Re (c z⁻ⁿ) = Re (conj c * zⁿ)`.
  have monomial (c : ℂ) (n : ℤ) : ∃ p : ℂ[X],
      ∀ x : UnitAddCircle, (p.eval ↑x.toCircle).re = (c * fourier n x).re := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨.monomial m c, fun x ↦ by simp [AddCircle.toCircle_nsmul]⟩
    · refine ⟨.monomial m (starRingEnd ℂ c), fun x ↦ ?_⟩
      rw [fourier_neg]
      simp [AddCircle.toCircle_nsmul, -map_pow]
  choose p re_eq using monomial
  let G : C(UnitAddCircle, ℂ) := ⟨fun x ↦ (g x.toCircle + ε / 2 : ℝ), by fun_prop⟩
  obtain ⟨f, hf, close : dist G f < ε / 2⟩ :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top).exists_dist_lt
      G (half_pos hε)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨∑ n ∈ c.support, p (c n) n,
    (AddCircle.homeomorphCircle one_ne_zero).surjective.forall.2 fun x ↦ ?_⟩
  grw [← ContinuousMap.dist_apply_le_dist x, dist_eq_norm, ← Complex.abs_re_le_norm] at close
  simp [G, Finsupp.sum, AddCircle.homeomorphCircle_apply, Polynomial.eval_finsetSum, re_eq, abs_lt]
    at close ⊢
  constructor <;> linarith [close.1, close.2]

/-- For a continuous function `g` on any circle and `ε > 0`, the real part of some entire function
lies between `g` and `g + ε`. -/
theorem exists_entire_re_mem_Ioo {c : ℂ} {R : ℝ} (hR : 0 < R) {g : sphere c R → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ t : sphere c R, (H t).re ∈ Ioo (g t) (g t + ε) := by
  let point (z : Circle) : sphere c R := ⟨c + R * z, by simp [abs_of_pos hR]⟩
  obtain ⟨p, between⟩ := exists_polynomial_re_mem_Ioo (g := (g <| point ·)) (by fun_prop) hε
  refine ⟨fun t ↦ p.eval ((t - c) / R), by fun_prop, fun ⟨t, ht⟩ ↦ ?_⟩
  let z : Circle := ⟨(t - c) / R, by simp_all [Submonoid.unitSphere, abs_of_pos hR, hR.ne']⟩
  simpa [point, z, mul_div_cancel₀, hR.ne'] using between z

/-- To each point `t` of a circle attach a real interval `S t` with a member `σ ≤ 0`, in such a way
that the pairs `(t, σ)` with `σ ∈ S t` form an open set. Then there is an entire function `H` with
`Re (H t) ≤ 0` and `Re (H t) ∈ S t` on the circle. -/
theorem exists_entire_re_mem_interval_on_sphere {c : ℂ} {R : ℝ} (hR : 0 < R)
    {S : sphere c R → Set ℝ} (isOpen : IsOpen {q : _ × ℝ | q.2 ∈ S q.1})
    (interval : ∀ t, (S t).OrdConnected) (nonempty : ∀ t, ∃ σ ≤ 0, σ ∈ S t) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ t : sphere c R, (H t).re ∈ Iic 0 ∩ S t := by
  -- Locally a constant serves, so by convexity a continuous function `σ` serves on the whole
  -- circle.
  have constant (z) : ∃ σ, ∀ᶠ t in 𝓝 z, σ ∈ Iic 0 ∩ S t :=
    have ⟨σ, nonpos, mem⟩ := nonempty z
    ⟨σ, .and (.of_forall fun _ ↦ nonpos) ((isOpen.preimage (.prodMk_left σ)).mem_nhds mem)⟩
  obtain ⟨σ, mem⟩ : ∃ σ : C(sphere c R, ℝ), ∀ z, σ z ∈ Iic 0 ∩ S z :=
    exists_continuous_forall_mem_convex_of_local_const
      (fun z ↦ (convex_Iic 0).inter (interval z).convex) constant
  -- The graph of `σ` is compact, so a tube about it, of some radius `ε`, lies in the open set.
  obtain ⟨ε, hε, tube⟩ : ∃ ε > 0, thickening ε (range fun z ↦ (z, σ z)) ⊆ {q | q.2 ∈ S q.1} :=
    (isCompact_range (by fun_prop)).exists_thickening_subset_open isOpen
      (range_subset_iff.2 fun z ↦ (mem z).2)
  -- Fit `Re H` between `σ - ε` and `σ`: then `Re H < σ ≤ 0`, and its graph lies in the tube.
  obtain ⟨H, hH, between⟩ := exists_entire_re_mem_Ioo hR (g := (σ · - ε)) (by fun_prop) hε
  refine ⟨H, hH, fun z ↦ ⟨by grind, ?_⟩⟩
  have close : dist (z, (H z).re) (z, σ z) < ε := by grind [dist_prod_same_left, Real.dist_eq]
  exact tube (mem_thickening_iff.2 ⟨_, mem_range_self z, close⟩)

/-! ### The sub-mean value property -/

/-- **Sub-mean value property.** If `u` is subharmonic on the closed unit disc, then `u 0` is at
most the mean of any continuous majorant of `u` on the circle. -/
theorem PlurisubharmonicOn.le_integral {u : ℂ → EReal} {g : Circle → ℝ}
    (hu : PlurisubharmonicOn u (closedBall 0 1)) (hg : Continuous g)
    (le : ∀ z : Circle, u z ≤ g z) : u 0 ≤ ∫ z, g z := by
  -- Fit the real part of a polynomial `p` between `g` and `g + ε` on the circle.
  refine EReal.le_coe_of_forall_pos_le_add_mul 1 fun ε hε ↦ ?_
  obtain ⟨p, between⟩ := exists_polynomial_re_mem_Ioo hg hε
  have on_circle (z : Circle) : u z < (p.eval ↑z).re :=
    (le z).trans_lt (EReal.coe_lt_coe (between z).1)
  have centre : u 0 < (p.eval 0).re := hu.lt_of_lt_on_frontier (isCompact_closedBall ..)
    (fun t _ ↦ (p.differentiable.analyticAt t).harmonicAt_re.superharmonicAt)
    (fun t ht ↦ on_circle ⟨t, frontier_closedBall_subset_sphere ht⟩) (by simp)
  have mean := calc (p.eval 0).re
    _ = ∫ z : Circle, (p.eval ↑z).re := p.integral_re_eval_circle.symm
    _ ≤ ∫ z, g z + ε := integral_mono (Continuous.integrable_circle (by fun_prop))
        (by fun_prop) fun z ↦ (between z).2.le
    _ = (∫ z, g z) + ε * 1 := by simp (disch := fun_prop) [integral_add]
  grw [centre, mean]

/-- Let `u` be `C²` on the disc of radius `ρ` about `0`, with `Δu / 4 ≤ b` there, and let
`‖v‖ < ρ`. Then the mean of any continuous minorant of `u` on the circle of radius `‖v‖` is at
most `u 0 + b ‖v‖²`. -/
theorem integral_circle_le_add_of_leviForm_le {u : ℂ → ℝ} {b ρ : ℝ} {v : ℂ} (hv : v ∈ ball 0 ρ)
    (hu : ∀ t ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ 2 u t ∧ leviFormDiag u t 1 ≤ b) {g : Circle → ℝ}
    (hg : Continuous g) (g_le : ∀ z, g z ≤ u (v * z)) : ∫ z, g z ≤ u 0 + b * ‖v‖ ^ 2 := by
  -- The function `b |t|² - u` is subharmonic on the disc `v t`.
  let w (t : ℂ) : ℝ := b * ‖t‖ ^ 2 - u t
  have subharmonic : PlurisubharmonicOn (fun t ↦ w (v * t)) (closedBall 0 1) := fun t ht ↦
    ((hu _ (mul_mem_ball hv ht)).elim plurisubharmonicAt_mul_norm_sq_sub).comp (by fun_prop)
  have majorant (z : Circle) : w (v * z) ≤ b * ‖v‖ ^ 2 - g z := by
    simpa [w] using sub_le_sub_left (g_le z) (b * ‖v‖ ^ 2)
  have mean : (w (v * 0) : EReal) ≤ ∫ z, b * ‖v‖ ^ 2 - g z :=
    subharmonic.le_integral (by fun_prop) fun z ↦ EReal.coe_le_coe (majorant z)
  simpa [w, integral_sub (integrable_const _) hg.integrable_circle, le_sub_iff_add_le]
    using EReal.coe_le_coe_iff.1 mean

end SeveralVariables


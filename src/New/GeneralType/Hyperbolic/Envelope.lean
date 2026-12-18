import New.GeneralType.Hyperbolic.Supersolution
import Lib.Complex.Plurisubharmonic.MongeAmpere

/-!
# The envelope of supersolutions is a subsolution

This file proves that the metric `e^{-w}` on the logarithmic canonical bundle of a hyperbolic
variety has positive curvature on an affine chart, if `w < +∞` there. Here `w` (`envelope`) is
Perron's infimum of the supersolutions of `det (∂∂̄ w / n) = e^w`, on a `LogVectorFieldModel` of
dimension `n`. A point `p` of the chart `0`, the étale model `M`, is a homomorphism from its ring to
`ℂ`. It has the homogeneous coordinates `p ∘ C.coord` and the étale coordinates `M.etale.domain p`
in `ℂⁿ`, whose local inverse is `sheet p`. As `w` need not be smooth, it is tested on `C²` functions
`ψ` that touch it from above.

Main result (`mongeAmpereGE_envelope`): `w` is a viscosity subsolution of this equation, up to a
constant factor. Hence `w` is plurisubharmonic on the chart if it is nowhere `+∞` there
(`RiemannDomain.plurisubharmonic_of_mongeAmpereGE`). If the Levi form of `ψ` is small in a basis
with too large a determinant, then comparison with the envelope gives `w < ψ` at the point, which is
absurd. `Bigness` bounds `w` above and applies the curvature criterion for bigness.
-/

open SeveralVariables Filter Topology Matrix Metric

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} [NeZero n]
  {ξ : Fin n → K} {M : EtaleModel k ξ} {C : LogVectorFieldModel M}

omit [NeZero n] in
/-- Let the metric `a` have the weight `φ` and the matrix `q`, whose rows are orthogonal fields of
squared length `e^φ`. At `y` let `φ > 0`, and let the Levi form of `φ` on each combination `s q` be
at most `|s|²`. Then the curvature of `a` at `y`, the largest Levi form of `φ` on a field of length
at most one, is less than `1`. -/
theorem VectorFieldMetric.curvature_lt_one (a : C.VectorFieldMetric) {y}
    (small : ∀ s, C.leviForm a.weight y (s ᵥ* a.basis) ≤ normSq s) (pos : 0 < a.weight y) :
    a.curvature y < 1 := by
  -- The curvature is the supremum of the values on the unit ball, divided by `e^φ > 1`.
  have form (s : EuclideanSpace ℂ C.Φ) (short : s ∈ closedBall 0 1) :
      C.leviForm a.weight y (s ᵥ* a.basis) ≤ 1 :=
    (small s).trans (by simpa [normSq_eq_norm_toLp] using short)
  exact (div_lt_one (Real.exp_pos _)).2 <|
    (csSup_le (by simp) (Set.forall_mem_image.2 form)).trans_lt (Real.one_lt_exp_iff.2 pos)

/-- **The bump step of Perron's method.** Let `ψ` be a `C²` function of the coordinates whose Levi
form at `p`, read in the basis of the rows of `B`, is at most the standard form, and let
`e^ψ |det B|² > 1` at `p`. If `ψ` exceeds the envelope on a punctured neighbourhood of `p`, then it
does so at `p`. -/
theorem envelope_lt_of_eventually_lt {ψ : (Fin n → ℂ) → ℝ} {B : Matrix (Fin n) (Fin n) ℂ}
    {p : M.Point} (hψ : ContDiffAt ℝ 2 ψ (M.etale.domain p))
    (small : ∀ s, leviFormDiag ψ (M.etale.domain p) (s ᵥ* B) ≤ normSq s)
    (large : 1 < Real.exp (ψ (M.etale.domain p)) * ‖B.det‖ ^ 2)
    (strict : ∀ᶠ q in 𝓝 p, q ≠ p → C.envelope q < ψ (M.etale.domain q)) :
    C.envelope p < ψ (M.etale.domain p) := by
  -- Add zero rows to `B`, to get a matrix `A` with one row for each generating field. Let `V r` be
  -- the metric with the Fubini–Study weight plus `r` for which the combinations by `A` of the
  -- partial derivatives are orthogonal. For large `r` its curvature is small. Lower this weight
  -- near the line of `p` to a weight `φ` that agrees with `f = (ψ + m) / n` there, where
  -- `m = log |det B|²`.
  set y := p ∘ C.coord
  set t₀ := M.etale.domain p
  have hn : (0 : ℝ) < n := mod_cast NeZero.pos n
  obtain ⟨m, exp_m⟩ : ∃ m, Real.exp m = ‖B.det‖ ^ 2 :=
    ⟨_, Real.exp_log (pos_of_mul_pos_right (one_pos.trans large) (Real.exp_nonneg _))⟩
  let f (t) := (n : ℝ)⁻¹ * (ψ t + m)
  let A : Matrix C.Φ (Fin n) ℂ := fromRows B 0
  have gram : Aᴴ * A = Bᴴ * B := by
    simp [A, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have rows (s) : s ᵥ* A = (s ∘ .inl) ᵥ* B := by simp [A, vecMul_fromRows]
  let V := VectorFieldMetric.fubiniStudy (A * C.frame .inl)
  obtain ⟨r, flat, high⟩ : ∃ r, (∀ z ∈ C.cone, (V r).curvature z < 1) ∧ f t₀ < (V r).weight y :=
    ((VectorFieldMetric.eventually_curvature_fubiniStudy_lt _).and
      ((tendsto_atTop_add_const_left _ _ tendsto_id).eventually_gt_atTop _)).exists
  -- At `y` the weight `φ` has the value and the Levi form of `f`. A point `z` of the cone either
  -- has the old weight around it, or lies on the line of a point `q` near `p` at which `f ≤ φ`.
  obtain ⟨φ, hφ, at_y : φ y = f t₀,
      levi_eq : ∀ c, C.leviForm φ y c = leviFormDiag f t₀ (c ᵥ* C.values y),
      near : ∀ z ∈ C.cone, φ =ᶠ[𝓝 z] (V r).weight ∨
        ∃ q, (q ≠ p → C.envelope q < ψ (M.etale.domain q)) ∧
          Proportional (q ∘ C.coord) z ∧ f (M.etale.domain q) ≤ φ (q ∘ C.coord)⟩ :=
    (V r).isMetricWeight.exists_leviForm_eq (by fun_prop) high strict
  -- On the chart the fields of the new metric `a` have the coordinates `A`. This gives its density.
  let a : C.VectorFieldMetric := ⟨φ, (V r).basis, hφ⟩
  have values (q : M.Point) : a.basis * C.values (q ∘ C.coord) = A := by
    rw [Matrix.mul_assoc, frame_inl_mul_values, Matrix.mul_one]
  have density (q : M.Point) :
      a.density (q ∘ C.coord) = Real.exp (m - n * φ (q ∘ C.coord)) := by
    rw [VectorFieldMetric.density, values, gram, Real.exp_sub, exp_m]
    simp [sq, a]
  have value : n * φ y = ψ t₀ + m := by rw [at_y, mul_inv_cancel_left₀ hn.ne']
  -- At `y` the Levi form of `φ` is that of `ψ / n`, and `φ > 0`. So the curvature is less than `1`.
  have levi (s) := calc C.leviForm φ y (s ᵥ* a.basis)
    _ = (n : ℝ)⁻¹ * leviFormDiag ψ t₀ ((s ∘ .inl) ᵥ* B) := by
        rw [levi_eq, vecMul_vecMul, values, rows, leviFormDiag_const_mul, leviFormDiag_add_const]
    _ ≤ (n : ℝ)⁻¹ * normSq (s ∘ .inl) := by grw [small]
    _ ≤ normSq (s ∘ .inl) := mul_le_of_le_one_left (normSq_nonneg _) n.cast_inv_le_one
    _ ≤ normSq s := by simp [normSq, Finset.sum_nonneg]
  have pos : 0 < n * φ y := by rwa [value, ← Real.one_lt_exp_iff, Real.exp_add, exp_m]
  have curved : a.curvature y < 1 := a.curvature_lt_one levi ((mul_pos_iff_of_pos_left hn).1 pos)
  -- The potential of `a` at `p` is `ψ`. Apply the comparison principle to `a`.
  have at_p : a.density y = Real.exp (-ψ t₀) := by rw [density, value, sub_add_cancel_right]
  refine envelope_lt_of_le_density a (fun z hz ↦ ?_) at_p.ge
  obtain same | ⟨q, hq, ⟨t, ht, rfl⟩, le_φ⟩ := near z hz
  · -- Near `z` the metrics `a` and `V r` have the same weight.
    have old : a.curvature z = (V r).curvature z := by
      simp [VectorFieldMetric.curvature, leviForm, a, V, leviFormDiag_congr same, same.eq_of_nhds]
    exact .inl (old.trans_lt (flat z hz))
  obtain rfl | other := eq_or_ne q p
  · -- The point `z` lies on the line of `p`.
    exact .inl ((a.curvature_smul hz.1).trans_lt curved)
  · -- The point `z` lies on the line of another point `q` near `p`. There `ψ + m ≤ n φ`, so the
    -- potential of `a` is at least `ψ`, which exceeds the envelope.
    obtain ⟨W, c, hc, dense⟩ := envelope_lt_iff.1 (hq other)
    have thin : a.density (q ∘ C.coord) ≤ Real.exp (-ψ (M.etale.domain q)) := by
      grw [density, ← (inv_mul_le_iff₀ hn).1 le_φ, sub_add_cancel_right]
    exact .inr ⟨W, c,
      hc, by simpa [VectorFieldMetric.density_smul _ hz.1, ht] using thin.trans_lt dense⟩

/-- **The envelope is a subsolution** of the Kähler–Einstein equation `det (∂∂̄ w / n) = exp w`, in
the viscosity sense and up to a constant factor. At a point `p` of the affine chart where the
envelope `w` is at least `a`, it has `det (∂∂̄ w) ≥ exp a` in the étale coordinates. -/
theorem mongeAmpereGE_envelope {p : M.Point} {a : ℝ} (height : a ≤ C.envelope p) :
    M.etale.domain.MongeAmpereGEAt C.envelope (Real.exp a) p := by
  -- Let `ψ` touch the envelope from above at `t₀`, and suppose that its Levi form is small in a
  -- basis `B` with too large a determinant. The bump applies to a function `ψ'` that exceeds `ψ`
  -- off `t₀` by `∑ |tⱼ - t₀ⱼ|⁴`, which has the Levi form zero at `t₀`.
  set t₀ := M.etale.domain p
  set σ := M.etale.domain.sheet p
  rintro ψ ⟨smooth, above : ∀ᶠ t in 𝓝 t₀, C.envelope (σ t) ≤ ψ t, meets : C.envelope (σ t₀) = ψ t₀⟩
    B (short : ∀ s, leviFormDiag ψ t₀ (s ᵥ* B) ≤ normSq s)
  refine le_of_not_gt fun large : 1 < Real.exp a * ‖B.det‖ ^ 2 ↦ ?_
  have center : σ t₀ = p := M.etale.domain.sheet_apply_self p
  let ψ' (t) := ψ t + normSq ((t - t₀) ^ 2)
  have small (s) : leviFormDiag ψ' t₀ (s ᵥ* B) ≤ normSq s := by
    have flat : HasFDerivAt (𝕜 := ℂ) (fun t ↦ (t - t₀) ^ 2) 0 t₀ := by
      simpa using ((hasFDerivAt_id (𝕜 := ℂ) t₀).sub_const t₀).pow 2
    rw [leviFormDiag_add smooth (by fun_prop), leviFormDiag_normSq (by fun_prop), flat.fderiv]
    simpa [normSq] using short s
  have strict : ∀ᶠ q in 𝓝 p, q ≠ p → C.envelope q < ψ' (M.etale.domain q) := by
    rw [← M.etale.domain.map_sheet_nhds, eventually_map]
    filter_upwards [above, M.etale.domain.eventually_apply_sheet p]
      with t le (lifts : M.etale.domain (σ t) = t) (ne : σ t ≠ p)
    have off : t ≠ t₀ := ne_of_apply_ne σ (ne.trans_eq center.symm)
    have raised : ψ t < ψ' t := by simp [ψ', normSq_pos, sub_eq_zero, off]
    rw [lifts]
    exact le.trans_lt (EReal.coe_lt_coe raised)
  have eq : C.envelope p = ψ' t₀ := by simpa [ψ', normSq, center] using meets
  have high : 1 < Real.exp (ψ' t₀) * ‖B.det‖ ^ 2 := by
    grw [← EReal.coe_le_coe_iff.1 (height.trans_eq eq), large]
  have below : C.envelope p < ψ' t₀ :=
    envelope_lt_of_eventually_lt (smooth.add (by fun_prop)) small high strict
  exact below.ne eq

end Hyperbolic.LogVectorFieldModel

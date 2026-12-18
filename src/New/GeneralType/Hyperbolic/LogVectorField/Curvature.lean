import New.GeneralType.Hyperbolic.LogVectorField.Discs

/-!
# Metrics on the hyperplane bundle and their curvature on logarithmic tangent vectors

This file defines the curvature terms of the Kähler–Einstein equation `det (∂∂̄ w / n) = e^w`, by
which one proves that hyperbolic varieties are of logarithmic general type. Let `C` be a
`LogVectorFieldModel`: the affine cone over a projective variety of dimension `n`, with polynomial
vector fields in place of the logarithmic tangent bundle. A *field* is a row of coefficients in
these. A *weight* `U` (`IsMetricWeight`) is a `C²` function such that `exp (-U)` is a metric on `e`
times the hyperplane bundle, where `e` is the degree of the fields. The curvature is the Levi form
`Q(v) = ∑ ∂ᵢ∂̄ⱼU vᵢ v̄ⱼ` (`leviFormDiag` on vectors, `LogVectorFieldModel.leviForm` on fields).

Main result (`IsMetricWeight.exists_leviForm_eq`): if a `C²` function `ψ` is strictly below `U` at a
point of the chart `0`, then some weight `φ` has the value and the Levi form of `ψ` there. Each
point of the cone has `φ = U` around it, or lies on the line of a nearby point at which `ψ ≤ φ`.
The proof cuts
off the difference `U - ψ`. In `Envelope` this makes a local test function a global
competitor in Perron's method.
-/

open SeveralVariables Filter Topology Matrix Metric

namespace Hyperbolic

/-- The cone over a closed ball that misses `0` is closed away from the vertex: if `x / x 0` is not
in the ball, the same holds near `x`. -/
theorem eventually_affine_notMem_closedBall {ι : Type} [Fintype ι] [Zero ι] {x y : ι → ℂ} {ρ : ℝ}
    (vertex : 0 ∉ closedBall y ρ) (hx : x ≠ 0) (off : affine x ∉ closedBall y ρ) :
    ∀ᶠ u in 𝓝 x, affine u ∉ closedBall y ρ := by
  -- A homogeneous inequality defines the complement of this cone.
  have far_iff {u} (hu : u ≠ 0) : affine u ∉ closedBall y ρ ↔ ‖u 0‖ * ρ < ‖u - u 0 • y‖ := by
    obtain zero | chart := eq_or_ne (u 0) 0
    · simpa [affine, zero, hu] using vertex
    · rw [show u - u 0 • y = u 0 • (affine u - y) by simp [smul_sub, chart], norm_smul]
      simp [chart, dist_eq_norm]
  have far : ∀ᶠ u in 𝓝 x, ‖u 0‖ * ρ < ‖u - u 0 • y‖ :=
    ((continuousAt_apply 0 x).norm.mul_const ρ).eventually_lt (by fun_prop) ((far_iff hx).1 off)
  filter_upwards [far, eventually_ne_nhds hx] with u far ne using (far_iff ne).2 far

namespace LogVectorFieldModel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} (C : LogVectorFieldModel M) {U : C.AmbientSpace → ℝ} {y : C.AmbientSpace}
      {t : ℂ}

/-! ### Weights -/

/-- A *weight*: a `C²` function off the vertex that gains `2 e log |t|` under scaling by `t`, where
`e` is the degree of the fields. Then `exp (-U)` is a metric on `e H`, where `H` is the hyperplane
bundle; the example is `2 e logNorm`. -/
structure IsMetricWeight (U : C.AmbientSpace → ℝ) : Prop where
  /-- The weight is of class `C²` off the vertex. -/
  contDiffAt {y : C.AmbientSpace} : y ≠ 0 → ContDiffAt ℝ 2 U y
  /-- Scaling by `t` adds `2 e log |t|`. -/
  smul {y : C.AmbientSpace} {t : ℂ} :
    t • y ≠ 0 → U (t • y) = U y + 2 * C.e * Real.log ‖t‖

/-- The function `e log ∑ |y_i|² + r` is a weight, that of a multiple of the Fubini–Study metric.
On `ℙ¹` its Levi form is `e |v|² / (1 + |ξ|²)²`. -/
theorem isMetricWeight_mul_logNorm_add (r : ℝ) : C.IsMetricWeight (2 * C.e * logNorm · + r) where
  contDiffAt hy := (contDiffAt_const.mul (contDiffAt_logNorm hy)).add contDiffAt_const
  smul ne := by
    rw [logNorm_smul (left_ne_zero_of_smul ne) (right_ne_zero_of_smul ne)]
    ring

variable {C} (hU : C.IsMetricWeight U)
include hU

/-- A weight is continuous along a continuous map that avoids the vertex. -/
theorem IsMetricWeight.continuous_comp {T : Type*} [TopologicalSpace T] {Y : T → C.AmbientSpace}
    (hY : Continuous Y) (ne : ∀ t, Y t ≠ 0) : Continuous fun t ↦ U (Y t) :=
  continuous_iff_continuousAt.2 fun t ↦ (hU.contDiffAt (ne t)).continuousAt.comp hY.continuousAt

/-- The Levi form of a weight is invariant under scaling and ignores the radial direction: its value
at `t y` on `t v + s y` is its value at `y` on `v`. -/
theorem IsMetricWeight.leviFormDiag_smul (ne : t • y ≠ 0) (v) (s : ℂ) :
    leviFormDiag U (t • y) (t • v + s • y) = leviFormDiag U y v := by
  -- Pull the weight back along the map `S (u, r) = r u`. The scale only adds a pluriharmonic
  -- function.
  obtain ⟨ht, hy⟩ : t ≠ 0 ∧ y ≠ 0 := smul_ne_zero_iff.1 ne
  let S (q : C.AmbientSpace × ℂ) := q.2 • q.1
  have analytic : AnalyticAt ℂ S (y, t) := analyticAt_snd.smul analyticAt_fst
  have velocity : fderiv ℂ S (y, t) (v, s) = t • v + s • y := by
    rw [fderiv_fun_smul (by fun_prop) (by fun_prop), fderiv_fst, fderiv_snd]
    rfl
  have scaled : U ∘ S =ᶠ[𝓝 (y, t)] fun q ↦ U q.1 + 2 * C.e * Real.log ‖q.2‖ :=
    (analytic.continuousAt.eventually_ne ne).mono fun _ ↦ hU.smul
  calc _ = leviFormDiag (U ∘ S) (y, t) (v, s) := by
        rw [leviFormDiag_comp_right (g := S) (hU.contDiffAt ne) analytic, velocity]
    _ = leviFormDiag (U ∘ Prod.fst) (y, t) (v, s) +
        2 * C.e * leviFormDiag (fun q : _ × ℂ ↦ Real.log ‖q.2‖) (y, t) (v, s) := by
        rw [leviFormDiag_congr scaled, ← leviFormDiag_const_mul]
        exact leviFormDiag_add (hU.contDiffAt hy).fst'
          (contDiffAt_const.mul (analyticAt_snd.contDiffAt_log_norm ht)) _
    _ = _ := by
        rw [leviFormDiag_log_norm analyticAt_snd ht,
          leviFormDiag_comp_right (hU.contDiffAt hy) analyticAt_fst]
        simp [fderiv_fst]

/-! ### The curvature form on fields -/

variable [Algebra k ℂ]

variable (C) in
/-- The curvature form `Q` of the weight `U`: the Levi form of `U` at `y`, on the tangent vector at
`y` of the combination of the generating fields with the coefficients `c`. -/
noncomputable abbrev leviForm (U : C.AmbientSpace → ℝ) (y : C.AmbientSpace) (c : C.FieldCoeffs) :=
  leviFormDiag U y (C.fieldAt y c)

/-- At a point of the cone the curvature form does not change when a relation is added, since the
vector of a relation is radial. -/
theorem leviForm_add_relation (hy : y ∈ C.cone) (c v) :
    C.leviForm U y (c + v ᵥ* C.relation y) = C.leviForm U y c := by
  obtain ⟨s, radial⟩ := exists_fieldAt_relation_eq_smul hy (c := v)
  simpa [leviForm, radial] using
    hU.leviFormDiag_smul (t := 1) (by simpa using hy.1) (C.fieldAt y c) s

/-- Scaling the point by `t` multiplies the curvature form by `|t| ^ (2 e)`, where `e` is the degree
of the fields. -/
theorem leviForm_smul (ne : t • y ≠ 0) (c) :
    C.leviForm U (t • y) c = (‖t‖ ^ 2) ^ C.e * C.leviForm U y c := by
  have invariant (v) : leviFormDiag U (t • y) (t • v) = leviFormDiag U y v := by
    simpa using hU.leviFormDiag_smul ne v 0
  rw [leviForm, fieldAt_smul, pow_succ', mul_smul, invariant, leviFormDiag_smul_right, norm_pow,
    pow_right_comm]

/-- Off the vertex the curvature form is jointly continuous in the point and the coefficients. -/
theorem continuousAt_leviForm {α : Type*} [TopologicalSpace α] {Y : α → C.AmbientSpace}
    {c : α → C.FieldCoeffs} {t} (ne : Y t ≠ 0) (hY : ContinuousAt Y t) (hc : ContinuousAt c t) :
    ContinuousAt (fun t ↦ C.leviForm U (Y t) (c t)) t :=
  continuousAt_leviFormDiag (hU.contDiffAt ne) hY (by fun_prop)

/-! ### Weights with a given germ in the chart `0` -/

/-- **The Levi form of a weight is read in the chart.** On the hyperplane `y 0 = 1` the étale
coordinates `ξ` are some of the coordinates. Let the weight equal a `C²` function `ψ` of `ξ` on this
hyperplane, near `y`. Then its Levi form on the vector field with the coefficients `c` is that of
`ψ` on `c ᵥ* values y`, the coordinates of this vector in the `∂/∂ξ_j`. -/
theorem leviForm_eq_leviFormDiag (one : y 0 = 1) {ψ : (Fin n → ℂ) → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (y ∘ C.coordIndex))
    (germ : ∀ᶠ u in 𝓝 y, u 0 = 1 → U u = ψ (u ∘ C.coordIndex)) (c) :
    C.leviForm U y c = leviFormDiag ψ (y ∘ C.coordIndex) (c ᵥ* C.values y) := by
  -- Subtract a radial vector from the vector `v` of the field, so that it points along the
  -- hyperplane. On the line in this direction `w` the weight is `ψ`.
  set v := C.fieldAt y c
  let w := v - v 0 • y
  have ne : y ≠ 0 := Function.ne_iff.2 ⟨0, by simp [one]⟩
  have values : c ᵥ* C.values y = w ∘ C.coordIndex := vecMul_values one
  have line : Tendsto (fun t : ℂ ↦ y + t • w) (𝓝 0) (𝓝 y) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  calc leviFormDiag U y v = leviFormDiag U y w := by
        simpa [w, sub_eq_add_neg] using (hU.leviFormDiag_smul (t := 1) (by simpa) v (-v 0)).symm
    _ = _ := by
        rw [values, ← leviFormDiag_comp_line (hU.contDiffAt ne), ← leviFormDiag_comp_line hψ]
        exact leviFormDiag_congr ((line.eventually germ).mono fun t eq ↦ eq (by simp [w, one])) 1

/-- **Lowering a weight near a point.** A weight is the potential of a metric on a multiple of the
hyperplane bundle, read on the affine cone over the variety. Let `p` be a point of the affine chart
`y 0 = 1`, with the neighbourhood `W`. Let `f` be a function of the étale coordinates, of class `C²`
and strictly below the weight `U` at `p`. Then some weight `φ` has the value and the Levi form of
`f` at `p`. Each point of the cone has `φ = U` around it, or lies on the line of a point `q ∈ W`
with `f ≤ φ` at `q`. -/
theorem IsMetricWeight.exists_leviForm_eq {p : M.Point} {f : (Fin n → ℂ) → ℝ}
    (hf : ContDiffAt ℝ 2 f (M.etale.domain p)) (lt : f (M.etale.domain p) < U (p ∘ C.coord)) {W}
    (hW : W ∈ 𝓝 p) : ∃ φ, C.IsMetricWeight φ ∧ φ (p ∘ C.coord) = f (M.etale.domain p) ∧
      (∀ c, C.leviForm φ (p ∘ C.coord) c =
        leviFormDiag f (M.etale.domain p) (c ᵥ* C.values (p ∘ C.coord))) ∧
      ∀ z ∈ C.cone, φ =ᶠ[𝓝 z] U ∨
        ∃ q ∈ W, Proportional (q ∘ C.coord) z ∧ f (M.etale.domain q) ≤ φ (q ∘ C.coord) := by
  -- Embed the chart in the hyperplane `u 0 = 1`. On a ball about the point the function `h = U - f`
  -- is smooth and nonnegative. Cut it off by a bump `β`, extend it as a constant on lines, and
  -- subtract it from `U`.
  rw [C.isClosedEmbedding_comp_coord.nhds_eq_comap] at hW
  simp only [C.domain_eq_comp_coordIndex] at hf lt ⊢
  set y := p ∘ C.coord
  let h (u) := U u - f (u ∘ C.coordIndex)
  have hh : ContDiffAt ℝ 2 h y := (hU.contDiffAt (C.comp_coord_mem_cone p).1).sub (by fun_prop)
  obtain ⟨ρ, hρ, near⟩ : ∃ ρ > 0, ∀ u ∈ closedBall y ρ,
      (∀ q : M.Point, q ∘ C.coord = u → q ∈ W) ∧ u 0 ≠ 0 ∧ ContDiffAt ℝ 2 h u ∧ 0 ≤ h u := by
    -- Each of the four conditions holds near `y`.
    refine nhds_basis_closedBall.eventually_iff.1 (.and ?mem (.and ?chart (.and ?smooth ?nonneg)))
    case mem => exact eventually_comap.1 hW
    case chart => exact (continuousAt_apply ..).eventually_ne (by simp [y])
    case smooth => exact hh.eventually (by simp)
    case nonneg => exact hh.continuousAt.eventually_const_le (sub_pos.2 lt)
  choose subset ne_zero hh nonneg using near
  let β : ContDiffBump y := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let φ (u) := U u - β (affine u) * h (affine u)
  -- Points over the ball lie in the chart. Near the other points the weight does not change.
  have chart {x} (mem : affine x ∈ closedBall y ρ) : x 0 ≠ 0 := right_ne_zero_of_mul (ne_zero _ mem)
  have same {x} (hx : x ≠ 0) (off : affine x ∉ closedBall y ρ) : φ =ᶠ[𝓝 x] U := by
    filter_upwards [eventually_affine_notMem_closedBall (ne_zero 0 · rfl) hx off] with u far
    simp [φ, β.zero_of_le_dist (le_of_not_ge far)]
  -- So `φ` is of class `C²`, and it scales like `U`.
  have hφ : C.IsMetricWeight φ := by
    refine ⟨fun {x} hx ↦ ?_, fun ne ↦ ?_⟩
    · by_cases mem : affine x ∈ closedBall y ρ
      · exact (hU.contDiffAt hx).sub <| (β.contDiffAt.mul (hh _ mem)).comp x <|
          (analyticAt_affine (chart mem)).contDiffAt.restrict_scalars ℝ
      · exact (hU.contDiffAt hx).congr_of_eventuallyEq (same hx mem)
    · simp only [φ, hU.smul ne, affine_smul (left_ne_zero_of_smul ne), add_sub_right_comm]
  -- Near `y` the bump is `1`, and on the hyperplane `affine u = u`. So there `φ` is `f`.
  have germ : ∀ᶠ u in 𝓝 y, u 0 = 1 → φ u = f (u ∘ C.coordIndex) := by
    filter_upwards [β.eventuallyEq_one] with u (bump : β u = 1) one
    simp [φ, h, affine, one, bump]
  have one : y 0 = 1 := by simp [y]
  refine ⟨φ, hφ, germ.self_of_nhds one, leviForm_eq_leviFormDiag hφ one hf germ, fun z hz ↦ ?_⟩
  by_cases mem : affine z ∈ closedBall y ρ
  · -- A point over the ball lies on the line of a point `q` of the chart, and `β ≤ 1`.
    obtain ⟨q, t, ht, rfl⟩ := exists_proportional_comp_coord hz (chart mem)
    set u := q ∘ C.coord
    replace mem : u ∈ closedBall y ρ := by simpa [u, affine, ht] using mem
    refine .inr ⟨q, subset u mem q rfl, ⟨t, ht, rfl⟩, ?_⟩
    calc f (u ∘ C.coordIndex) = U u - h u := by simp [h]
      _ ≤ U u - β u * h u := sub_le_sub_left (mul_le_of_le_one_left (nonneg u mem) β.le_one) _
      _ = φ u := by simp [φ, u, affine]
  · exact .inl (same hz.1 mem)

end LogVectorFieldModel

end Hyperbolic

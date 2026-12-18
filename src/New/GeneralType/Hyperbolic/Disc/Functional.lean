import Lib.Complex.Disc.Jet
import New.GeneralType.Hyperbolic.Supersolution

/-!
# The disc functional

This file defines the functional on holomorphic discs by which `LowerBound` bounds the
Kähler–Einstein supersolutions of a hyperbolic variety from below, as for Poletsky's disc envelopes;
the head of `LowerBound` works the case of a curve. Let `C` be a `LogVectorFieldModel` of dimension
`n`. A
*field* is a row of coefficients in its generating vector fields. Its *components* are the
coordinates of its vector in the `∂/∂ξ_j` (`components`), and a *relation* is a field with
the components zero. The *cost* of fields for a supersolution `W` is the least `φ + ℓ - 1` over its
metrics, where `φ` is the weight and `e^φ ℓ` their mean squared length. For a disc `X` and `d n`
fields `f z`, holomorphic in `z` (`FieldsOnDisc`), the functional (`FieldsOnDisc.discFunctional`) is
`G = |X'(0)|² + log |J|² / (n d) - mean cost`, with the cost taken at `X z` and the lengths of
`f z`, `|z| = 1`. Here `J` is the determinant of the `jets`, the Taylor coefficients at `0` of order
below `d` of the components of `f`. Another lift of the disc to the cone, with the same centre,
changes the cost by a harmonic function with mean zero. So an *admissible* disc, one with `J ≠ 0`
(and `d > 0`), may be replaced by one with the same `G` and an almost constant cost
(`IsAdmissible.exists_abs_cost_sub_integral_le`).

The smallest case has `n = d = 1`, the single generator `∂/∂ξ`, one metric with `q = 1` and a disc
`ξ(z)` lifted with `X₀ = 1`. Then the weight `φ` is the potential `w`, the field is `c(z) ∂/∂ξ`,
`J = c(0)` and `G = |ξ'(0)|² + log |c(0)|² - mean (w + |c|² - 1)`. As
`log |c(0)|² ≤ mean log |c|² ≤ mean (|c|² - 1)`, the best field is `c = 1`, and
`G = |ξ'(0)|² - mean w` is the functional of the curve in `LowerBound`. The function `a` there is
a multiple of `X₀ ^ e`, for the lift of constant cost and the degree `e` of the fields.

At a constant disc `G` reaches `1 / n` times the logarithm of the density of each member of `W`, so
an upper bound for `G` bounds the densities. Near a maximum over discs the speed term lets
curvature bound
`J` (`Disc.Variation`). Near a maximum over `d` and `f` the cheapest members are nearly the densest,
so their curvature has a mean of at most about `1` (`Disc.FrameChange`):
`n` holomorphic fields cannot easily be given
prescribed lengths and angles on the circle, but the average over `d n` of them can, for large `d`.
-/

open SeveralVariables Filter Topology Metric MeasureTheory Matrix

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} {C : LogVectorFieldModel M}
  {W : C.Supersolution} {x : M.Point} {y : C.AmbientSpace} {X : ℂ → C.AmbientSpace}

/-! ### Components on the chart -/

variable (C y) in
/-- The *components* of the generating fields, one row for each: the coordinates in the `∂/∂ξ_j` of
their vectors at `y / y 0`. They depend only on the line through `y`. -/
noncomputable abbrev components := C.values (affine y)

/-- The rows of `relation y` are the linear relations between the generating fields at `y`, so their
components are zero. On `ℙ¹` the generators `∂/∂ξ` and `ξ ∂/∂ξ` have the components `1` and `ξ`, and
the row `(-ξ, 1)` is a relation. -/
theorem relation_mul_components (hy : y ∈ C.cone) : C.relation y * C.components y = 0 := by
  simp [components, values_smul, relation_mul_values hy]

/-- In the chart `0` the components of a holomorphic field along a holomorphic map are
holomorphic. -/
theorem analyticAt_vecMul_components {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : E → C.AmbientSpace} {c : E → C.FieldCoeffs} {z : E} (hY : AnalyticAt ℂ Y z)
    (chart : Y z 0 ≠ 0) (hc : AnalyticAt ℂ c z) (j) :
    AnalyticAt ℂ (fun t ↦ (c t ᵥ* C.components (Y t)) j) z :=
  analyticAt_pi_iff.1 (((analyticAt_affine chart).comp hY).vecMul_values hc) j

theorem IsDiscThrough.analyticAt_components (hX : C.IsDiscThrough x X) {c : ℂ → C.FieldCoeffs}
    (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (j) :
    AnalyticAt ℂ (fun z ↦ (c z ᵥ* C.components (X z)) j) 0 :=
  analyticAt_vecMul_components (hX.analyticOnNhd 0 (by simp)) hX.chart (hc 0 (by simp)) j

/-! ### The cost of fields -/

namespace Supersolution

variable (W) {ι : Type} [Fintype ι] {p : Matrix ι C.Φ ℂ}

variable (y p) in
/-- The *cost* of the fields in the rows of `p` at the point `y`: the least, over the metrics in
`W`, of their `price`, which is an upper bound for the logarithm of their mean squared length. The
disc functional subtracts its mean along the boundary of the disc. -/
noncomputable def cost : ℝ := W.members.inf' W.nonempty (·.price y p)

theorem cost_le {b} (hb : b ∈ W.members) : W.cost y p ≤ b.price y p := Finset.inf'_le _ hb

/-- Off the vertex the cost is continuous in the point and the fields. -/
theorem continuous_cost {α : Type} [TopologicalSpace α] {Y : α → C.AmbientSpace}
    {p : α → Matrix ι C.Φ ℂ} (ne : ∀ t, Y t ≠ 0) (hY : Continuous Y) (hp : Continuous p) :
    Continuous fun t ↦ W.cost (Y t) (p t) :=
  .finset_inf'_apply W.nonempty fun b _ ↦ b.continuous_price ne hY hp

/-- Scaling the point by `t` adds `2 e log |t|` to all weights, hence to the cost. -/
theorem cost_smul {t : ℂ} (ne : t • y ≠ 0) :
    W.cost (t • y) p = W.cost y p + 2 * C.e * Real.log ‖t‖ := by
  have prices (b : C.VectorFieldMetric) : b.price (t • y) p =
      b.price y p + 2 * C.e * Real.log ‖t‖ := by
    rw [VectorFieldMetric.price, b.isMetricWeight.smul ne, add_right_comm]
  rw [cost, funext prices]
  exact (map_finset_inf' (OrderIso.addRight (_ : ℝ)) ..).symm

end Supersolution

/-! ### The functional -/

variable (C) in
/-- The derivative `X'(0)` of a disc at its centre, in the affine coordinates `ξ` of the chart `0`.
Its squared Euclidean length is the first term of the disc functional. -/
noncomputable def velocity (X : ℂ → C.AmbientSpace) : Fin n → ℂ :=
  deriv (affine ∘ X) 0 ∘ C.coordIndex

variable (C) in
/-- Combinations of the generating vector fields of `C`, indexed by `ι`, with coefficients
holomorphic on the closed unit disc. They may be dependent. For `ι = Fin n` this is a `Frame` (`n`
fields) that is holomorphic in `z`. For `ι = Fin n × Fin d` these are the data of the disc
functional that stay fixed while the disc varies; an example is given by the `z ^ l • p i`,
`l < d`, for `n` fields `p i`. -/
structure FieldsOnDisc (ι : Type) where
  /-- the coefficients in the generating fields, one row for each field, as functions of `z` -/
  toFun : ℂ → Matrix ι C.Φ ℂ
  /-- the coefficients are holomorphic on the closed disc -/
  analyticOnNhd (a) : AnalyticOnNhd ℂ (toFun · a) (closedBall 0 1)

instance {ι} : CoeFun (C.FieldsOnDisc ι) fun _ ↦ ℂ → Matrix ι C.Φ ℂ :=
  ⟨FieldsOnDisc.toFun⟩

namespace FieldsOnDisc

variable (f : C.FieldsOnDisc (Fin n × Fin d))

variable (X) in
/-- The Taylor coefficients at `0`, of order below `d`, of the components of the fields along the
disc `X`. This matrix has a row for each field and a column for each pair of a component and an
order. It is block triangular if the components of the fields `(i, l)` vanish to the order `l`.
For the fields `z ^ l • p i` its determinant `J` is the `d`-th power of that of `p` at the centre;
in general `J` plays the role of a block Toeplitz determinant in Szegő's limit theorem. -/
noncomputable abbrev jets := jetMatrix d fun z ↦ f z * C.components (X z)

variable (X) in
/-- The term `log |J|² / (n d)` of the disc functional, where `J` is the determinant of the `jets`.
For the fields `z ^ l • p i` the jets form a block triangular Toeplitz matrix, and this term is
`log |det p|² / n` at the centre. If the disc stays in the chart `0` and `det p` has no zero on it,
that is the mean of `log |det p|² / n` on the circle (Jensen). So `J` plays the role of the Toeplitz
determinant in Szegő's limit theorem, by which `log det T_d(u) / d` tends to the mean of `log u` for
a positive continuous `u`. -/
noncomputable def logJetDet : ℝ := 2 * Real.log ‖(f.jets X).det‖ / (n * d)

variable (W X) in
/-- The disc functional `|X'(0)|² + log |J|² / (n d)` minus the mean `cost` on the circle, where `J`
is the determinant of the `jets`. The last two terms play the role of the mean over the circle of
the logarithm of the density over `n`, read in a holomorphic frame along the disc; the first term
rewards a large derivative. For a constant disc and a constant frame `p` it is
`log |det p|² / n - cost`. -/
noncomputable def discFunctional : ℝ :=
  normSq (C.velocity X) + f.logJetDet X - ∫ z : Circle, W.cost (X z) (f z)

variable (x X) in
/-- The *admissible* discs, over which the functional is maximised: discs through `x` along which
the jets of the fields, of an order `d > 0`, are independent. -/
structure IsAdmissible : Prop extends C.IsDiscThrough x X where
  d_pos : 0 < d
  det_jets_ne_zero : (f.jets X).det ≠ 0

variable (W X) in
/-- The function `τ` on the circle is continuous, and at each `z` it is at most the `curvature` at
`X z` (the largest value of the Levi form of the weight on fields of length at most one) of some
metric in `W` that attains the `cost` of the fields `f z`. That curvature may jump with `z`. The two
estimates for the disc functional meet here: near a maximum over discs the mean of one such `τ`
bounds the functional, and near a maximum over fields each such `τ` has a mean of at most
about `1`. -/
structure IsCurvatureMinorant (τ : Circle → ℝ) : Prop where
  continuous : Continuous τ
  /-- `τ` is at most the curvature of some metric whose price is the cost -/
  exists_le_curvature (z : Circle) : ∃ b ∈ W.members,
    W.cost (X z) (f z) = b.price (X z) (f z) ∧ τ z ≤ b.curvature (X z)

omit [Algebra k ℂ] in
theorem continuous : Continuous fun z : Circle ↦ f z :=
  continuous_pi fun a ↦ (f.analyticOnNhd a).continuous_circle

variable (W)

theorem continuous_cost (hX : C.IsDiscThrough x X) :
    Continuous fun z : Circle ↦ W.cost (X z) (f z) :=
  W.continuous_cost (hX.mem_cone · |>.1) hX.analyticOnNhd.continuous_circle f.continuous

/-- The cost of the fields `f z`, `|z| = 1`, at a point `y ≠ 0` is `2 e log ‖y‖` up to a bounded
error. -/
theorem exists_abs_cost_sub_le :
    ∃ A, ∀ y ≠ 0, ∀ z : Circle, |W.cost y (f z) - 2 * C.e * Real.log ‖y‖| ≤ A := by
  -- The difference is the cost at the unit vector `y / ‖y‖`, and the unit sphere is compact.
  have continuous : Continuous fun ((u, z) : sphere (0 : C.AmbientSpace) 1 × Circle) ↦
      W.cost u (f z) :=
    W.continuous_cost (ne_zero_of_mem_unit_sphere ·.1) (by fun_prop) f.continuous.snd'
  obtain ⟨A, le_A⟩ := isCompact_univ.exists_bound_of_continuousOn continuous.continuousOn
  refine ⟨A, fun y ne z ↦ ?_⟩
  have scale : W.cost y (f z) = W.cost (‖y‖⁻¹ • y) (f z) + 2 * C.e * Real.log ‖y‖ := by
    simpa [ne] using W.cost_smul (y := ‖y‖⁻¹ • y) (p := f z) (t := ‖y‖) (by simp [ne])
  simpa [scale] using le_A (⟨‖y‖⁻¹ • y, by simp [norm_smul, ne]⟩, z) trivial

/-- The points at which the cost of some `f z`, `|z| = 1`, is at most `r` in absolute value lie in a
compact set that misses the vertex. -/
theorem exists_isCompact_of_abs_cost_le (r : ℝ) : ∃ Q, IsCompact Q ∧ 0 ∉ Q ∧
    ∀ y ≠ 0, ∀ z : Circle, |W.cost y (f z)| ≤ r → y ∈ Q := by
  -- There `|log ‖y‖|` is at most a number `B`.
  obtain ⟨A, le_A⟩ := f.exists_abs_cost_sub_le W
  let B := (r + A) / (2 * C.e)
  refine ⟨closedBall 0 (Real.exp B) \ ball 0 (Real.exp (-B)),
    (isCompact_closedBall ..).diff isOpen_ball, by simp [Real.exp_pos], fun y ne z le_r ↦ ?_⟩
  have log_le : |Real.log ‖y‖| ≤ B := by
    rw [le_div_iff₀' (by simp [C.e_pos]), ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C.e),
      ← abs_mul]
    grind [le_A y ne z]
  simpa [abs_le, Real.log_le_iff_le_exp, Real.le_log_iff_exp_le, ne, and_comm] using log_le

variable (x) in
/-- The mean cost on the circle has one lower bound for all discs through `x`. -/
theorem exists_le_integral_cost :
    ∃ A, ∀ {X}, C.IsDiscThrough x X → A ≤ ∫ z : Circle, W.cost (X z) (f z) := by
  -- The cost is at least `2 e log ‖X‖ - A`, and `log ‖X‖` is subharmonic.
  obtain ⟨A, le_A⟩ := f.exists_abs_cost_sub_le W
  refine ⟨2 * C.e * Real.log ‖x ∘ C.coord‖ - A, fun {X} hX ↦ ?_⟩
  have cost := f.continuous_cost W hX
  have jensen : 2 * C.e * Real.log ‖X 0‖ ≤ ∫ z : Circle, W.cost (X z) (f z) + A :=
    hX.analyticOnNhd.mul_log_norm_le_integral (Function.ne_iff.2 ⟨0, hX.chart⟩)
      (by simp [C.e_pos]) (by fun_prop) fun z ne ↦ by linarith [neg_le_of_abs_le (le_A _ ne z)]
  simpa [hX.center, integral_add cost.integrable_circle] using jensen

variable {f} in
/-- **Levelling the cost.** For each admissible disc `X` through `x` there is an admissible disc `Y`
through `x` with the same disc functional, along whose boundary the cost is within `1` of its mean.
The proof takes another lift to the cone of the same disc in the variety. -/
theorem IsAdmissible.exists_abs_cost_sub_integral_le (hX : f.IsAdmissible x X) :
    ∃ Y, f.IsAdmissible x Y ∧ f.discFunctional W Y = f.discFunctional W X ∧
      ∀ z : Circle, |W.cost (Y z) (f z) - ∫ u : Circle, W.cost (Y u) (f u)| ≤ 1 := by
  -- Let `Re p` approximate minus the cost on the circle, and let `|t|^{2 e} = |e^{p - p(0)}|`.
  have cost := f.continuous_cost W hX.toIsDiscThrough
  obtain ⟨p, near⟩ :=
    exists_polynomial_re_mem_Ioo (g := fun z ↦ -W.cost (X z) (f z)) cost.neg one_pos
  let q := p - .C (p.eval 0)
  let t (z) := (q.eval z / (2 * C.e : ℝ)).exp
  have log_t (z) : 2 * C.e * Real.log ‖t z‖ = (q.eval z).re := by
    rw [Complex.norm_exp, Real.log_exp, Complex.div_ofReal_re,
      mul_div_cancel₀ _ (by simp [C.e_pos.ne'])]
  have ne (z) : t z ≠ 0 := Complex.exp_ne_zero _
  let Y (z) := t z • X z
  have same : f.jets Y = f.jets X :=
    congrArg (jetMatrix d) (funext (by simp [Y, components, affine_smul, ne]))
  have hY : f.IsAdmissible x Y :=
    { mem z hz := smul_mem_interior (hX.mem z hz) (ne z)
      analyticOnNhd z hz :=
        (q.differentiable.analyticAt z).div_const.cexp.smul (hX.analyticOnNhd z hz)
      center := by simp [Y, t, q, hX.center]
      d_pos := hX.d_pos
      det_jets_ne_zero := same.symm ▸ hX.det_jets_ne_zero }
  have boundary (z : Circle) : W.cost (Y z) (f z) = W.cost (X z) (f z) + (q.eval ↑z).re := by
    rw [W.cost_smul (hY.mem_cone z).1, log_t]
  refine ⟨Y, hY, ?_, fun z ↦ ?_⟩
  · -- The cost changes by `Re q`, which is harmonic and zero at the centre.
    have harmonic : Continuous fun z : Circle ↦ (q.eval ↑z).re := by fun_prop
    have speed : C.velocity Y = C.velocity X := by
      simp [Y, velocity, Function.comp_def, affine_smul, ne]
    rw [discFunctional, discFunctional, logJetDet, logJetDet, speed, same, funext boundary,
      integral_add cost.integrable_circle harmonic.integrable_circle, q.integral_re_eval_circle]
    simp [q]
  · -- Any two of the new costs differ by at most `1`. Take the mean over the second one.
    have close (u : Circle) : ‖W.cost (Y z) (f z) - W.cost (Y u) (f u)‖ ≤ 1 := by
      simp only [boundary, q, Polynomial.eval_sub, Polynomial.eval_C, Complex.sub_re]
      grind [near z, near u, Real.norm_eq_abs]
    simpa [integral_sub, (f.continuous_cost W hY.toIsDiscThrough).integrable_circle] using
      norm_integral_le_of_norm_le_const (μ := volume) (.of_forall close)

end FieldsOnDisc

end Hyperbolic.LogVectorFieldModel

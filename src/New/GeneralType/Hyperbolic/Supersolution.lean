import Lib.InnerProduct.GramDet
import New.GeneralType.Hyperbolic.LogVectorField.Curvature

/-!
# Supersolutions of a Kähler–Einstein equation and their envelope

This file sets up Perron's method for the proof that hyperbolic varieties are of logarithmic general
type. Let `C` be a `LogVectorFieldModel`: a projective variety `Y` of dimension `n` with a boundary
`D` and generating vector fields of degree `e`, indexed by `C.Φ`. A *field* is a row `c` of
coefficients in them, and a *frame* is a matrix `p` of `n` fields, whose determinant in the `∂/∂ξ_j`
is `det p`. A weight `φ` on `e` times the hyperplane bundle, with the Levi form `Q`, and an
invertible matrix `q` give the Hermitian metric `h(c) = e^φ |c q⁻¹|²` on the fields
(`VectorFieldMetric`). On the chart `0` the fields span the tangent space, since the `∂/∂ξ_j` are
among them, so `h` gives a quotient metric there: a vector has the least length of a field through
it. The `curvature` is the largest `Q(c)` with `h(c) ≤ 1`. The `density` is the inverse of the
volume form `e^w`. The *potential* is `w = n φ - log det (Aᴴ A)`, where the holomorphic matrix `A`
holds the coordinates of the rows of `q` in the `∂/∂ξ_j`. As `det (Aᴴ A)` is the sum of the squared
moduli of the maximal minors of `A`, its logarithm is plurisubharmonic, and `∂∂̄ w ≤ n Q`. So
`curvature < 1`, that is `Q < h`, gives the Ricci bound `∂∂̄ w < n h`, and the
Kähler–Einstein inequality `det (∂∂̄ w / n) < e^w` where `∂∂̄ w ≥ 0`.

Perron's method needs the minimum of two supersolutions, which need not be `C²`. So a
`Supersolution` is a finite set of metrics, read as the minimum of their potentials, with
`curvature < 1` for the densest members at each point of the cone. The `envelope` is the
infimum of the potentials of the members of all supersolutions. The comparison principle
`envelope_lt_of_le_density` bounds it from above, for `Envelope` and `Bigness`. The bound from below
(`Disc.Functional`, `LowerBound`) charges frames a `price`, and the density is the largest number
`|det p|² e^{-n price}` over all frames `p` (`isGreatest_density`).
-/

open SeveralVariables Filter Topology Matrix Metric

/-- Each square matrix is a limit of invertible ones. -/
theorem Matrix.frequently_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (q : Matrix ι ι ℂ) :
    ∃ᶠ q' in 𝓝 q, IsUnit q' := by
  -- Subtract a small scalar that is not an eigenvalue.
  have regular : ∀ᶠ η in 𝓝[≠] (0 : ℂ), IsUnit (q - algebraMap ℂ _ η) :=
    (q.finite_spectrum.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)).mono
      fun η off ↦ (IsUnit.sub_iff ..).1 (spectrum.notMem_iff.1 off)
  refine Tendsto.frequently (.mono_left ?_ nhdsWithin_le_nhds) regular.frequently
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} {C : LogVectorFieldModel M} {y : C.AmbientSpace} {x : M.Point}

/-! ### Metrics on the fields -/

variable (C) in
/-- A *metric* on the vector fields `c`: the Hermitian form `h(c) = e^φ |c q⁻¹|²`, for a weight `φ`
and a constant matrix `q`. The matrix may be singular; then the fields of finite length are the
combinations of its rows. -/
structure VectorFieldMetric where
  /-- the weight `φ` -/
  weight : C.AmbientSpace → ℝ
  /-- the matrix `q`; if it is invertible, its rows are orthogonal of squared length `e^φ` -/
  basis : Matrix C.Φ C.Φ ℂ
  isMetricWeight : C.IsMetricWeight weight

namespace VectorFieldMetric

variable (b : C.VectorFieldMetric) (y)

/-- The largest value of the Levi form `Q` of the weight on a field `c` with `h(c) ≤ 1`. It is the
least `ρ ≥ 0` with `Q ≤ ρ h`. -/
noncomputable def curvature : ℝ :=
  sSup ((fun s : EuclideanSpace ℂ C.Φ ↦ C.leviForm b.weight y (s ᵥ* b.basis)) '' closedBall 0 1) /
    Real.exp (b.weight y)

/-- The *density* `det (Aᴴ A) e^{-n φ}` of the metric `h`, where `A = q * values y`. For
`y 0 = 1` the rows of `A` are the coordinates in the `∂/∂ξ_j` of the rows of `q`, and the density is
`|dξ₁ ∧ ⋯ ∧ dξₙ|²` in the metric `h`, the inverse of its volume form. For `n > 0` it
vanishes off the chart `0`. Densities are only compared at one point or read at `y 0 = 1`. -/
noncomputable def density : ℝ :=
  ‖((b.basis * C.values y)ᴴ * (b.basis * C.values y)).det‖ / Real.exp (n * b.weight y)

/-- The *price* `φ + ℓ - 1` at `y` of the fields in the rows of `p`, where `e^φ ℓ` is the mean of
their squared lengths `h(p a)`. It is an upper bound for the logarithm of this mean, by
`log t ≤ t - 1`. The bound is affine in `ℓ`, so that it can be averaged, and it is exact for
`ℓ = 1`. -/
noncomputable abbrev price {ι : Type} [Fintype ι] (p : Matrix ι C.Φ ℂ) : ℝ :=
  b.weight y + ((∑ a, normSq ((p * b.basis⁻¹) a)) / Fintype.card ι - 1)

variable {y}

omit [Algebra k ℂ] in
/-- Prices are averaged. Multiply `d` frames `m j` by numbers `t j` with mean square `1`. The price
of these `n d` fields is the mean of the prices of the frames, with the weights `|t j|² / d`. -/
theorem price_eq_sum {d} {g : Matrix (Fin n × Fin d) C.Φ ℂ} {m : Fin d → C.Frame} {t : Fin d → ℂ}
    (rows : ∀ i j, g (i, j) = t j • m j i) (one : ∑ j, ‖t j‖ ^ 2 / d = 1) :
    b.price y g = ∑ j, ‖t j‖ ^ 2 / d * b.price y (m j) := by
  have row (i j) : (g * b.basis⁻¹) (i, j) = t j • (m j * b.basis⁻¹) i :=
    (congrArg (· ᵥ* _) (rows i j)).trans (smul_vecMul ..)
  have length : (∑ a, normSq ((g * b.basis⁻¹) a)) / (n * d) =
      ∑ j, ‖t j‖ ^ 2 / d * ((∑ i, normSq ((m j * b.basis⁻¹) i)) / n) := by
    simp [row, normSq_smul, Fintype.sum_prod_type_right, Finset.mul_sum, Finset.sum_div,
      div_mul_div_comm, mul_comm]
  simp [length, mul_add, mul_sub, Finset.sum_add_distrib, ← Finset.sum_mul, one]

omit [Algebra k ℂ] in
theorem continuous_price {α ι : Type} [TopologicalSpace α] [Fintype ι] {Y : α → C.AmbientSpace}
    {p : α → Matrix ι C.Φ ℂ} (ne : ∀ t, Y t ≠ 0) (hY : Continuous Y) (hp : Continuous p) :
    Continuous fun t ↦ b.price (Y t) (p t) :=
  (b.isMetricWeight.continuous_comp hY ne).add (by fun_prop)

section

variable {α : Type*} [TopologicalSpace α] {Y : α → C.cone} {q : α → Matrix C.Φ C.Φ ℂ}

/-- The curvature is continuous in the point of the cone and in the matrix `q`. -/
theorem continuous_curvature (hY : Continuous Y) (hq : Continuous q := by fun_prop) :
    Continuous fun t ↦ curvature (Y t) { b with basis := q t } :=
  .div ((isCompact_closedBall 0 1).continuous_sSup <| continuous_iff_continuousAt.2 fun u ↦
      continuousAt_leviForm b.isMetricWeight (Y _).2.1 (by fun_prop) (by fun_prop))
    (b.isMetricWeight.continuous_comp hY.subtype_val (Y · |>.2.1)).rexp fun _ ↦ Real.exp_ne_zero _

/-- The density is continuous in the point of the cone and in the matrix `q`. -/
theorem continuous_density (hY : Continuous Y) (hq : Continuous q := by fun_prop) :
    Continuous fun t ↦ density (Y t) { b with basis := q t } :=
  .div (by fun_prop)
    ((b.isMetricWeight.continuous_comp hY.subtype_val (Y · |>.2.1)).const_mul _).rexp
    fun _ ↦ Real.exp_ne_zero _

end

theorem curvature_nonneg : 0 ≤ b.curvature y :=
  div_nonneg (Real.sSup_nonneg' ⟨0, ⟨0, by simp [leviForm]⟩, le_rfl⟩) (Real.exp_nonneg _)

section

variable {b} (hb : IsUnit b.basis)
include hb

open scoped InnerProductSpace in
/-- For an invertible matrix `q` and `n > 0` the density is the largest number `|det p|² e^{-n s}`
over all frames `p`. Here `det p` is the determinant of the coordinates in the `∂/∂ξ_j` if
`y 0 = 1`, and `s` is the `price` of `p`, so that `e^{n s}` bounds the Gram determinant of the
fields. -/
theorem isGreatest_density [NeZero n] : IsGreatest
    {‖(p * C.values y).det‖ ^ 2 / Real.exp (n * b.price y p) | p : C.Frame} (b.density y) := by
  -- Let `v j` be the columns of `A = q * values y`. Each frame is `p z = S q`, where `S` has the
  -- rows `conj (z i)`, and its values are the inner products of the `z i` and the `v j`.
  have := hb.invertible
  let v (j) : EuclideanSpace ℂ C.Φ := .toLp 2 ((b.basis * C.values y) · j)
  let p (z : Fin n → EuclideanSpace ℂ C.Φ) : C.Frame := (of fun i ↦ star (z i).ofLp) * b.basis
  have density : b.density y = gramDet v / Real.exp (n * b.weight y) := by
    rw [gramDet, gram_eq_conjTranspose_mul (EuclideanSpace.basisFun ..)]
    rfl
  have quotient (z) : ‖(p z * C.values y).det‖ ^ 2 / Real.exp (n * b.price y (p z)) =
      ‖(of fun i j ↦ ⟪z i, v j⟫_ℂ).det‖ ^ 2 / Real.exp (∑ i, ‖z i‖ ^ 2 - n) /
        Real.exp (n * b.weight y) := by
    have values : p z * C.values y = of fun i j ↦ ⟪z i, v j⟫_ℂ :=
      (Matrix.mul_assoc ..).trans (ext fun i j ↦ dotProduct_comm ..)
    simp [values, p, normSq, EuclideanSpace.norm_sq_eq, Real.exp_add, mul_add, mul_sub,
      mul_div_cancel₀, NeZero.ne]
    ring
  constructor
  · -- For independent columns take an orthonormal basis of their span.
    by_cases independent : LinearIndependent ℂ v
    · obtain ⟨z, hz, mem, -⟩ := exists_orthonormal_mem_span independent (zero_mem _)
      use p z
      simp [quotient, density, norm_det_inner_sq_eq_of_mem_span mem, hz.1, gramDet,
        gram_eq_one_iff_orthonormal.2 hz]
    · have zero : (gram ℂ v).det = 0 :=
        of_not_not (det_gram_ne_zero_iff_linearIndependent.not.2 independent)
      exact ⟨0, by simp [density, gramDet, zero]⟩
  · -- This is the Cauchy–Schwarz inequality for determinants.
    rintro _ ⟨c, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z, p z = c := ⟨fun i ↦ .toLp 2 (star ((c * b.basis⁻¹) i)), by
      simpa only [p, star_star] using! inv_mul_cancel_right_of_invertible b.basis c⟩
    grw [quotient, density, norm_det_inner_sq_le, Fintype.card_fin,
      mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

open scoped Pointwise in
/-- At a point `y ≠ 0` the curvature bounds the Levi form `Q` of the weight `φ` by the metric:
`Q(c) ≤ curvature * h(c)` for each field `c`, where `h(c) = e^φ |c q⁻¹|²` and the matrix `q` is
invertible. -/
theorem leviForm_le (ne : y ≠ 0) (c) : C.leviForm b.weight y c ≤
    b.curvature y * Real.exp (b.weight y) * normSq (c ᵥ* b.basis⁻¹) := by
  -- Write `c = s q` and `s = ‖s‖ u` with `u` in the unit ball.
  have := hb.invertible
  obtain ⟨s, rfl⟩ : ∃ s : EuclideanSpace ℂ C.Φ, s ᵥ* b.basis = c :=
    ⟨.toLp 2 (c ᵥ* b.basis⁻¹), by simp⟩
  obtain ⟨u, hu, eq⟩ : s ∈ (‖s‖ : ℂ) • closedBall 0 1 := by simp [smul_unitClosedBall]
  have unit : C.leviForm b.weight y (u ᵥ* b.basis) ≤ b.curvature y * Real.exp (b.weight y) := by
    rw [curvature, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
    refine le_csSup ((isCompact_closedBall 0 1).bddAbove_image fun _ _ ↦ ?_) ⟨u, hu, rfl⟩
    exact ContinuousAt.continuousWithinAt <|
      continuousAt_leviForm b.isMetricWeight ne continuousAt_const (by fun_prop)
  calc C.leviForm b.weight y (s ᵥ* b.basis) = C.leviForm b.weight y (u ᵥ* b.basis) * ‖s‖ ^ 2 := by
        conv_lhs => rw [← eq]
        simp [leviForm, smul_vecMul, leviFormDiag_smul_right, mul_comm, -Complex.coe_smul]
    _ ≤ _ := by
        grw [unit]
        simp [normSq_eq_norm_toLp]

end

section

variable {t : ℂ} (off : t • y ≠ 0)
include off

omit [Algebra k ℂ] in
theorem exp_weight_smul :
    Real.exp (b.weight (t • y)) = (‖t‖ ^ 2) ^ C.e * Real.exp (b.weight y) := by
  rw [b.isMetricWeight.smul off, Real.exp_add, mul_comm, mul_rotate, mul_assoc, Real.exp_nat_mul,
    ← Real.rpow_def_of_pos (norm_pos_iff.2 (left_ne_zero_of_smul off)), Real.rpow_two]

/-- Scaling the point multiplies the densities of all metrics by the same factor. -/
theorem density_smul : b.density (t • y) = ‖t‖ ^ (6 * n) * b.density y := by
  simp [density, Real.exp_nat_mul, b.exp_weight_smul off, values_smul, smul_smul]
  field [left_ne_zero_of_smul off]

/-- The curvature depends only on the line through the point. -/
theorem curvature_smul : b.curvature (t • y) = b.curvature y := by
  have pos : 0 < (‖t‖ ^ 2) ^ C.e := by positivity [left_ne_zero_of_smul off]
  simp only [curvature, leviForm_smul b.isMetricWeight off, b.exp_weight_smul off, sSup_image',
    ← Real.mul_iSup_of_nonneg pos.le, mul_div_mul_left _ _ pos.ne']

end

/-- In a dimension `n > 0`, arbitrarily near the matrix of a metric there are invertible matrices
that give a larger density at `y`, if the density is not zero there. -/
theorem frequently_isUnit_and_density_lt [NeZero n] (pos : 0 < b.density y) :
    ∃ᶠ q in 𝓝 b.basis, IsUnit q ∧ b.density y < density y { b with basis := q } := by
  -- Stretching the matrix by a factor `s > 1` raises the density `m`.
  let m (q) := density y { b with basis := q }
  have stretch (s : ℝ) (hs : 1 < s) := calc b.density y
    _ < (s ^ 2) ^ n * b.density y :=
        lt_mul_of_one_lt_left pos (one_lt_pow₀ (one_lt_pow₀ hs two_ne_zero) (NeZero.ne n))
    _ = m ((s : ℂ) • b.basis) := by
        simp [m, density, smul_smul, mul_div_assoc, sq, -Complex.coe_smul]
  have tendsto : Tendsto (fun s : ℝ ↦ (s : ℂ) • b.basis) (𝓝 1) (𝓝 b.basis) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have denser : ∃ᶠ q in 𝓝 b.basis, b.density y < m q :=
    tendsto.frequently ((frequently_gt_nhds 1).mono stretch)
  -- Each denser matrix is a limit of invertible ones, and those close to it are still denser.
  have continuous : Continuous m := by
    simp only [m, density]
    fun_prop
  exact frequently_frequently_nhds.1 <| denser.mono fun q lt ↦
    q.frequently_isUnit.and_eventually (continuous.continuousAt.eventually_const_lt lt)

/-- The curvature is bounded on the cone, as the variety is compact. -/
theorem eventually_curvature_lt_const : ∀ᶠ L in atTop, ∀ z ∈ C.cone, b.curvature z < L := by
  refine eventually_forall_mem_cone (fun _ _ _ off ↦ (curvature_smul _ off).trans_lt) fun z ↦ ?_
  have near : ∀ᶠ u : C.cone in 𝓝 z, b.curvature u < b.curvature z + 1 :=
    (b.continuous_curvature continuous_id).continuousAt.eventually_lt_const (lt_add_one _)
  filter_upwards [(eventually_gt_atTop (b.curvature z + 1)).prod_mk near] with u ⟨high, low⟩
  exact low.trans high

/-- The metric with the matrix `q` and the weight `e log ∑ |y_i|² + r`, that of the Fubini–Study
metric raised by a constant `r`. Perron's method starts from these metrics. -/
noncomputable abbrev fubiniStudy (q : Matrix C.Φ C.Φ ℂ) (r : ℝ) : C.VectorFieldMetric :=
  ⟨_, q, C.isMetricWeight_mul_logNorm_add r⟩

/-- Raising the Fubini–Study weight by a large constant makes the curvature less than `1` on the
cone. -/
theorem eventually_curvature_fubiniStudy_lt (q : Matrix C.Φ C.Φ ℂ) :
    ∀ᶠ r in atTop, ∀ z ∈ C.cone, (fubiniStudy q r).curvature z < 1 := by
  -- The constant `r` leaves the Levi form as it is, so it divides the curvature by `e^r`.
  let b := fubiniStudy q 0
  filter_upwards [Real.tendsto_exp_atTop.eventually b.eventually_curvature_lt_const] with r lt z hz
  calc _ = b.curvature z / Real.exp r := by simp [b, curvature, leviForm, Real.exp_add, div_div]
    _ < 1 := (div_lt_one (Real.exp_pos _)).2 (lt z hz)

end VectorFieldMetric

/-! ### Supersolutions -/

variable (C) in
/-- A finite set of metrics `h` on the fields. At each point of the cone the members
of largest density have curvature less than `1`, that is, the Levi form of the weight is less than
`h`. So their least potential `w` is a viscosity supersolution of `det (∂∂̄ w / n) = e^w`. On the
unit disc the Poincaré metric `w = log (2 / (1 - |ξ|²)²)` has equality, and `w + ε` is the model. An
example is one metric with an invertible matrix whose weight has been raised by a large constant.
The union of two supersolutions is one, and its least potential is the minimum of theirs. -/
structure Supersolution where
  /-- the metrics -/
  members : Finset C.VectorFieldMetric
  nonempty : members.Nonempty
  /-- all fields have a finite length -/
  isUnit : ∀ a ∈ members, IsUnit a.basis
  /-- at each point a member has curvature less than `1`, or it is not a densest one -/
  curvature_lt_or : ∀ a ∈ members, ∀ z ∈ C.cone,
    a.curvature z < 1 ∨ ∃ b ∈ members, a.density z < b.density z

variable (C x) in
/-- Perron's envelope at a point `x` of the chart `0`, read on `y 0 = 1`: the infimum `w` of the
*potentials* `-log density` of the members of all supersolutions. It gives a singular metric
`e^{-w}` on the logarithmic canonical bundle; it may be `-∞`. -/
noncomputable def envelope : EReal :=
  ⨅ (W : C.Supersolution) (b ∈ W.members), -(ENNReal.ofReal (b.density (x ∘ C.coord))).log

theorem envelope_lt_iff {r : ℝ} : C.envelope x < r ↔
    ∃ W : C.Supersolution, ∃ b ∈ W.members, Real.exp (-r) < b.density (x ∘ C.coord) := by
  simp only [envelope, iInf_lt_iff, exists_prop, EReal.neg_lt_comm (b := r), ← EReal.coe_neg]
  simp only [← EReal.exp_lt_exp_iff, ENNReal.exp_log, EReal.exp_coe,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_nonneg _)]

/-- As an infimum of continuous functions the envelope is upper semicontinuous. -/
theorem upperSemicontinuous_envelope : UpperSemicontinuous C.envelope :=
  upperSemicontinuous_iInf fun _ ↦ upperSemicontinuous_biInf fun b _ ↦
    (ENNReal.continuous_log.comp <| ENNReal.continuous_ofReal.comp <| b.continuous_density <|
      C.isClosedEmbedding_comp_coord.continuous.subtype_mk
        C.comp_coord_mem_cone).neg.upperSemicontinuous

/-- The condition on the members of a supersolution is open. Let `ρ` and `m` be continuous functions
of a parameter and a point, in the roles of curvature and density. If `ρ < 1` at `(t, z)`, or `m` is
less than the density of a metric in `S`, then the same holds near `(t, z)`. -/
theorem eventually_lt_or_exists_lt_density {α : Type} [TopologicalSpace α] {ρ m : α × C.cone → ℝ}
    (hρ : Continuous ρ) (hm : Continuous m) {S : Finset C.VectorFieldMetric} {t z}
    (super : ρ (t, z) < 1 ∨ ∃ b ∈ S, m (t, z) < b.density z) :
    ∀ᶠ u in 𝓝 t ×ˢ 𝓝 z, ρ u < 1 ∨ ∃ b ∈ S, m u < b.density u.2 := by
  rw [← nhds_prod_eq]
  obtain small | ⟨b, hb, lt⟩ := super
  · exact (hρ.continuousAt.eventually_lt_const small).mono fun _ ↦ .inl
  · have density : Continuous fun u : α × C.cone ↦ b.density u.2 :=
      b.continuous_density continuous_snd
    exact (hm.continuousAt.eventually_lt density.continuousAt lt).mono fun _ lt ↦ .inr ⟨b, hb, lt⟩

section Comparison

variable (a : C.VectorFieldMetric) (super : ∀ z ∈ C.cone, a.curvature z < 1 ∨
  ∃ W : C.Supersolution, ∃ b ∈ W.members, a.density z < b.density z)
include super

/-- Let `a` be a metric whose matrix may be singular. Suppose (the hypothesis `super`) that at each
point of the cone `a` has curvature less than `1`, or a member of some supersolution is denser than
`a`. Then the weight of `a` with an invertible matrix near that of `a` is a member of a
supersolution. -/
theorem eventually_exists_mem_members : ∀ᶠ q in 𝓝 a.basis, IsUnit q →
    ∃ W : C.Supersolution, { a with basis := q } ∈ W.members := by
  -- Let `S T` be the members of a finite set `T` of supersolutions. As the variety is compact, the
  -- property `super` holds with these members for all large `T` and all `q` near the matrix of `a`.
  classical
  let a' (q) : C.VectorFieldMetric := { a with basis := q }
  let S (T : Finset C.Supersolution) := T.biUnion (·.members)
  let P (T q z) := (a' q).curvature z < 1 ∨ ∃ b ∈ S T, (a' q).density z < b.density z
  have finite : ∀ᶠ u in atTop ×ˢ 𝓝 a.basis, ∀ z ∈ C.cone, P u.1 u.2 z := by
    refine eventually_forall_mem_cone (fun u y t off ↦ ?_) fun z ↦ ?_
    · simp [P, (a' _).curvature_smul off, VectorFieldMetric.density_smul _ off,
        left_ne_zero_of_smul off]
    -- Some `T` serves at `z`, hence near `z`, and so do the larger sets.
    obtain ⟨T, hT⟩ : ∃ T, P T a.basis z := by
      obtain small | ⟨W, denser⟩ := super z z.2
      · exact ⟨∅, .inl small⟩
      · exact ⟨{W}, .inr (by simpa [S])⟩
    have near : ∀ᶠ u : _ × C.cone in 𝓝 a.basis ×ˢ 𝓝 z, P T u.1 u.2 :=
      eventually_lt_or_exists_lt_density (a.continuous_curvature continuous_snd)
        (a.continuous_density continuous_snd) hT
    filter_upwards [(tendsto_fst.snd.prodMk tendsto_snd).eventually near,
      tendsto_fst.fst.eventually_ge_atTop T] with ((T', q), y) (old : P T q y) (sub : T ⊆ T')
    grind
  obtain ⟨T, near : ∀ᶠ q in 𝓝 a.basis, ∀ z ∈ C.cone, P T q z⟩ := finite.curry.exists
  -- The metric `a' q` and the members `S T` form a supersolution.
  filter_upwards [near] with q new unit
  let W : C.Supersolution :=
    { members := insert (a' q) (S T)
      nonempty := by simp
      isUnit := by grind [Supersolution.isUnit]
      curvature_lt_or := by grind [Supersolution.curvature_lt_or] }
  exact ⟨W, Finset.mem_insert_self ..⟩

/-- **Comparison principle.** In a dimension `n > 0` let `a` be a metric whose matrix may be
singular. Suppose (`super`) that at each point of the cone `a` has curvature less than `1`, or a
member of some supersolution is denser than `a`. Then the envelope lies strictly below the potential
`-log density` of `a`: if the density at `x` is at least `e^{-r}`, the envelope is less than `r`. -/
theorem envelope_lt_of_le_density [NeZero n] {r : ℝ}
    (le : Real.exp (-r) ≤ a.density (x ∘ C.coord)) : C.envelope x < r := by
  -- Take an invertible matrix `q` near that of `a` which raises the density at `x`.
  have pos : 0 < a.density (x ∘ C.coord) := (Real.exp_pos _).trans_le le
  obtain ⟨q, ⟨unit, lt⟩, member⟩ := ((a.frequently_isUnit_and_density_lt pos).and_eventually
    (eventually_exists_mem_members a super)).exists
  obtain ⟨W, mem⟩ := member unit
  exact envelope_lt_iff.2 ⟨W, _, mem, le.trans_lt lt⟩

end Comparison

/-- The strict inequality in the definition of a supersolution holds with a uniform gap. There is an
`α > 0` such that at each point of the cone a metric `a` in `W` has a curvature `ρ < 1`, or another
metric in `W` has more than `e^{n α (ρ - 1)}` times the density of `a` there. -/
theorem Supersolution.exists_exp_mul_density_lt (W : C.Supersolution) :
    ∃ α > 0, ∀ a ∈ W.members, ∀ z ∈ C.cone, a.curvature z < 1 ∨
      ∃ b ∈ W.members, Real.exp (n * (α * (a.curvature z - 1))) * a.density z < b.density z := by
  -- Fix `a`, and show this for all `α` near `0`. The variety is compact, so it is enough to treat
  -- the `u = (α, z')` near `(0, z)`.
  refine Eventually.exists_gt (W.members.eventually_all.2 fun a ha ↦ ?_)
  refine eventually_forall_mem_cone (fun α y t off ↦ ?_) fun z ↦ ?_
  · -- The property depends only on the line through the point.
    simp [a.curvature_smul off, VectorFieldMetric.density_smul _ off, left_ne_zero_of_smul off,
      mul_left_comm (Real.exp _)]
  -- It is an open condition on `u`, and at `(0, z)` it is the property of a supersolution.
  have curvature : Continuous fun u : ℝ × C.cone ↦ a.curvature u.2 :=
    a.continuous_curvature continuous_snd
  have density : Continuous fun u : ℝ × C.cone ↦ a.density u.2 :=
    a.continuous_density continuous_snd
  exact eventually_lt_or_exists_lt_density curvature (by fun_prop)
    (by simpa using W.curvature_lt_or a ha z z.2)

end Hyperbolic.LogVectorFieldModel

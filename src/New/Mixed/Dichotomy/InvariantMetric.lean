import Lib.Hermitian.Thick.ShortBasis
import Lib.MixedDomain.Analytic.Gauge
import Lib.MixedDomain.Reduction.Near

/-!
# An invariant metric on the Lie algebra of a mixed Shimura datum

The dichotomy (see `New.Mixed.Dichotomy.LevelCovers`) bounds monodromy by means of an invariant
metric that varies along holomorphic discs as slowly as the Hodge metric of a pure variation. This
file builds such a metric for a mixed datum `M`, and `LevelLattice` applies it. The Lie algebra is
`P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, with degree `0` on `w` and `𝔢`, `1` on `V` and `2` on `W`. The domain
consists of the points `p = (y, v, s)` of `X × V_ℝ × W_ℂ`, with `X` hermitian symmetric.

The orthogonal sum of the Hodge forms of the graded pieces at `y` is a Hodge metric along discs
(`isHodgeMetricAt_gradedHodgeForm`), but translations of the fibres do not preserve it. So first
undo the translation by `(v, Re s)`, and scale the degrees `0, 1, 2` by `1, ε, ε²` for a parameter
`ε` (`dilation`). This gives `invariantMetric`, modelled on the mixed Hodge metric, for which
integral automorphisms are isometries. The scaling damps the translation, as `diag (1, ε)`
conjugates a lower unipotent matrix with the entry `v` to one with the entry `ε v`. Main result
(`isComparable_invariantMetric`): if `ε` is small in terms of the norm of `p`, the metric is within
a factor near `1` of the scaled sum of Hodge forms.
-/

open Matrix Complex

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {p : M.Point} {y : Fin n → ℝ} {ε : ℝ} {σ : GrowthScale} {s : ℕ}

/-! ### The metric -/

variable (ε p) in
/-- The form `gradedHodgeForm` at `p.y`, with lengths in the degrees `0, 1, 2` scaled by `1, ε, ε²`
(`dilation`), pulled back by the unipotent automorphism `p.gauge` of `P_ℝ`, which moves
`p = (y, v, s)` to `(y, 0, i Im s)`. On the domain and for `ε > 0` it is a metric
on `P_ℝ`, equivariant under integral automorphisms; it plays the part of the Hodge metric of a pure
variation. It imitates the mixed Hodge metric of Kaplan and Pearlstein, which transports the Hodge
metric of the graded pieces by Deligne's splitting. Here the splitting is that of the `ℝ`-split
point `(y, v, Re s)`, and the weights are scaled. -/
def invariantMetric : Matrix M.Index M.Index ℝ :=
  (M.dilation ε * p.gauge)ᵀ * M.gradedHodgeForm p.y * (M.dilation ε * p.gauge)

theorem posDef_gradedHodgeForm (hy : y ∈ M.pure.domain) : (M.gradedHodgeForm y).PosDef :=
  PosDef.one.fromBlocks_zero <| (HermitianDatum.posDef_hodgeForm hy).fromBlocks_zero <|
    (posDef_fibreHodgeForm hy).fromBlocks_zero .one

open scoped Matrix.Norms.Operator in
/-- The metric depends continuously on the point. -/
theorem continuous_invariantMetric : Continuous (invariantMetric · ε : M.Point → _) := by
  have gauge : Continuous (Point.gauge : M.Point → _) :=
    continuous_iff_continuousAt.2 fun _ ↦ (fderiv_gauge analyticAt_id).1.continuousAt
  have fibre : Continuous M.fibreHodgeForm :=
    continuous_const.matrix_mul (M.rep ℝ).continuous_of_finiteDimensional
  have pure := M.pure.continuous_hodgeForm
  unfold invariantMetric gradedHodgeForm
  fun_prop

/-- **Invariance.** An integral automorphism `a` is an isometry from the metric at `p` to the metric
at `a • p`: the Gram matrix of its columns at `a • p` is the matrix of the metric at `p`. -/
theorem gramCols_invariantMetric_smul_adjointRep (a : M.Aut) :
    (invariantMetric (a • p) ε).gramCols (M.adjointRep ℤ a) = invariantMetric p ε := by
  -- Between the gauges at `p` and `a • p` only the graded part `L` of `a` acts. It is an isometry
  -- of the graded Hodge forms and commutes with the dilation `D`.
  let L := a.linearMatrix ℝ
  let D := M.dilation ε
  have commute : D * L = L * D := ext_iff_mulVec.2 fun c : M.LieAlg ℝ ↦ by
    simp [D, L, ← mulVec_mulVec, dilation_mulVec, Aut.linearMatrix_mulVec, mulVec_smul]
  calc _ = (D * L * p.gauge)ᵀ * M.gradedHodgeForm (a • p).y * (D * L * p.gauge) := by
        simp only [D, L, ← p.gauge_smul_mul a, gramCols, invariantMetric, transpose_mul, mul_assoc]
    _ = _ := by
        simp only [D, L, commute, invariantMetric, ← a.transpose_mul_gradedHodgeForm_mul p,
          transpose_mul, mul_assoc]

/-- If the Hodge norms on `𝔢` at two points agree up to `c`, the graded Hodge forms agree up to
`c²`, since their blocks do. -/
theorem isComparable_gradedHodgeForm {c x} (near : M.pure.HodgeNormsComparable c x y) :
    IsComparable (c ^ 2) (M.gradedHodgeForm x) (M.gradedHodgeForm y) :=
  have one_le : 1 ≤ c ^ 2 := one_le_pow₀ near.one_le
  (IsComparable.refl .one one_le).fromBlocks <| near.isComparable.fromBlocks <|
    (M.isPolarizedRep.isComparable near).fromBlocks (.refl .one one_le)

/-- The dilation by `1 / c ≤ 1` changes squared lengths by a factor of at most `c ^ 4`. -/
theorem isComparable_dilation {c : ℝ} (one_le : 1 ≤ c) :
    IsComparable (c ^ 4) ((M.dilation c⁻¹)ᵀ * 1 * M.dilation c⁻¹) 1 := by
  rw [dilation, diagonal_transpose, mul_one, diagonal_mul_diagonal]
  refine isComparable_diagonal_one (by bound) ?_
  simp [LieAlg.mk, field, one_le_pow₀ one_le]

/-! ### Small points

In this section `s` is a level of the growth scale `σ` (`GrowthScale`), not the toric coordinate.
The offsets in `σ (s + c)` are not sharp. -/

variable (size : M.SizeLE (σ.dim s)) (mem : p ∈ M.domain) (p_le : ‖p‖ ≤ σ s)
include size mem p_le

/-- Let the ranks and structure constants of `M` be at most `σ.dim s` and `p` a point of the domain
with `‖p‖ ≤ σ s`. Then the graded Hodge form at `p.y` and the standard form bound each other up to
the factor `σ (s + 11)`. -/
theorem isComparable_gradedHodgeForm_one : IsComparable (σ (s + 11)) (M.gradedHodgeForm p.y) 1 := by
  -- Compare the blocks one by one.
  have y_le := (Point.norm_le_iff.1 p_le).1
  have pure : IsComparable (σ (s + 11)) (M.pure.hodgeForm p.y) 1 :=
    (HermitianDatum.isShortBasis_one size.pure.sizeIn mem).isComparable_one.mono (by small)
  have fibre : IsComparable (σ (s + 11)) (M.fibreHodgeForm p.y) 1 :=
    (size.isComparable_fibreHodgeForm_one mem y_le).mono (by small)
  simpa only [fromBlocks_one] using! (IsComparable.refl .one (σ.one_le_cast _)).fromBlocks
    (pure.fromBlocks (fibre.fromBlocks (.refl .one (σ.one_le_cast _))))

omit mem in
/-- **The weights damp the translation.** Let the ranks and structure constants of the datum be at
most `σ.dim s` and `‖p‖ ≤ σ s`, in a scale `σ`, and let `|ε| ≤ 1`. Then the dilation of the degrees
`0, 1, 2` by `1, ε, ε²` conjugates the gauge at `p` to `1 + ε N`, where the entries of `N` are at
most `σ (s + 23)` in absolute value, whatever `ε` is. -/
theorem exists_dilation_mul_gauge_eq (le_one : |ε| ≤ 1) :
    ∃ N : Matrix M.Index M.Index ℝ,
      M.dilation ε * p.gauge = (1 + ε • N) * M.dilation ε ∧ ∀ i j, |N i j| ≤ σ (s + 23) := by
  -- The factor `1 + ε N` is the exponential of `ε A`, where `A` is the bracket with the small
  -- vector `z = -(v, ε Re s)`.
  obtain ⟨-, v_le, s_le⟩ := Point.norm_le_iff.1 p_le
  let z : M.LieAlg ℝ := .mk 0 0 (-p.v) (-ε • re ∘ p.s)
  let A := M.adMatrix ℝ z
  have ε_le : |ε| ≤ σ s := le_one.trans (σ.one_le_cast s)
  have z_le : ∀ i, |z i| ≤ σ (s + 1) := by
    have re_le (k) : |(p.s k).re| ≤ σ s := (abs_re_le_norm _).trans (by small)
    simpa [z, LieAlg.mk, -abs_mul] using ⟨⟨by small, by small⟩, by small⟩
  have A_le (i j) : |A i j| ≤ σ (s + 11) := by
    rw [show A = _ from adMatrix_eq_sum z]
    small [size.natAbs_adMatrix_single_le, size.pure.dim_le, size.card_α, size.card_β]
  refine ⟨A + (ε / 2) • (A * A), ext_iff_mulVec.2 fun c : M.LieAlg ℝ ↦ ?series, fun i j ↦ ?bound⟩
  case series =>
    -- Compare the four components. Passing the scaling multiplies `v` by `ε` and `Re s` by `ε²`.
    ext1 <;> simp [Point.gauge, A, z, ← mulVec_mulVec, add_mulVec, smul_mulVec,
      dilation_mulVec, mulVec_neg] <;> match_scalars <;> ring
  case bound =>
    -- An entry is a polynomial in `ε / 2` and the entries of `A`.
    have half_le : |ε / 2| ≤ σ s := by grw [abs_div, abs_two, half_le_self (abs_nonneg _), ε_le]
    clear_value A
    show |A i j + ε / 2 * ∑ k, A i k * A k j| ≤ σ (s + 23)
    small [size.pure.dim_le, size.card_α, size.card_β]

/-- **At small points the invariant metric is nearly a Hodge metric.** Let the ranks and structure
constants of the datum be at most `σ.dim s`, let `p` be a point of the domain with `‖p‖ ≤ σ s`, and
let `0 < ε ≤ 1 / σ (s + 40)`. Then the invariant metric and the scaled graded Hodge form bound each
other up to the factor `1 + 1 / σ s`. -/
theorem isComparable_invariantMetric (pos : 0 < ε) (ε_le : ε ≤ (σ (s + 40) : ℝ)⁻¹) :
    IsComparable (1 + (σ s : ℝ)⁻¹) (invariantMetric p ε)
      ((M.dilation ε)ᵀ * M.gradedHodgeForm p.y * M.dilation ε) := by
  -- The dilation conjugates the gauge to `1 + ε N`, and `ε N` is negligible against the form `H`.
  let H := M.gradedHodgeForm p.y
  have le_one : |ε| ≤ 1 := by grw [abs_of_pos pos, ε_le, Nat.cast_inv_le_one]
  obtain ⟨N, conj, N_le⟩ := exists_dilation_mul_gauge_eq size p_le le_one
  have trace_le : |(Nᵀ * N).trace| ≤ σ (s + 28) := by
    simp only [trace, diag]
    small [size.pure.dim_le, size.card_α, size.card_β]
  have small : σ (s + 11) * ((ε • N)ᵀ * ε • N).trace * σ (s + 11) ≤ ((σ s : ℝ)⁻¹ / 4) ^ 2 := by
    grw [transpose_smul, smul_mul_smul_comm, trace_smul, smul_eq_mul, le_of_abs_le trace_le,
      mul_le_of_le_one_left pos.le (le_of_abs_le le_one), ε_le]
    field_simp [σ.cast_pos s, σ.cast_pos (s + 40)]
    small
  have near : IsComparable (1 + (σ s : ℝ)⁻¹) ((1 + ε • N)ᵀ * H * (1 + ε • N)) H :=
    (isComparable_gradedHodgeForm_one size mem p_le).transpose_one_add_mul_mul_of_trace_le
      ⟨by positivity, (σ s).cast_inv_le_one⟩ small
  rw [invariantMetric, conj]
  simpa only [transpose_mul, mul_assoc] using
    near.transpose_mul_mul_of_injective (mulVec_injective_of_isUnit (isUnit_dilation pos.ne'))

end PolarizedMixedDatum

import Lib.Elimination.ComplexPoints.SmallBall
import Lib.GradedDatum.Structure
import Lib.LinearAlgebra.PositiveForm.IntegralVectors
import Lib.LinearAlgebra.Integral.SymplecticBasis

/-!
# Polarisations of a graded Shimura datum

This file constructs the polarisations by which a mixed Shimura datum is embedded into one of Siegel
type times a pure factor.
The datum `D` is a Lie lattice `P = P₀ ⊕ P₁ ⊕ P₂` of rank `n` graded by `w`. A polarisation is
a real linear form `χ` on `P₂` with `χ [v, [J, v]] > 0` for all nonzero `v ∈ P₁` and all
`J ∈ P₀` in the underlying hermitian symmetric domain (the pure points below the domain). A size
bounds dimensions and heights. If `D` has size at most `σ s`, where `σ` is a fast-growing sequence
of bounds (`GrowthScale`), "small" means of size at most `σ (s + c)` for an absolute constant `c`.

There is a family `(χ_o)` of `n + 1` small rational polarisations that span the dual of `P₂`
(`SizeLE.exists_polarizations_span_dual`): positivity holds on a component of the complement of a
small hypersurface, where the form `invariantForm χ` on `P` degenerates; such a component contains a
ball that is neither far nor thin, and the polarisations form a cone. The sum of the symplectic
spaces `(P₁, χ_o [·, ·])` has a small symplectic basis (`SizeLE.exists_symplecticSum`).
`Lib.GradedDatum.Factor` continues from here.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, 2.26; Gao, Towards
the André-Oort conjecture for mixed Shimura varieties, 2017 (arXiv 1310.1302), Lemma 2.12.
-/

open Matrix Set LieLattice Pointwise

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} (D : GradedShimuraDatum n) {σ : GrowthScale} {s : ℕ} {K : Type} [Field K]

/-- The real linear form `χ` is a *polarisation*: `χ [v, [J, v]] > 0` for every nonzero `v ∈ P₁`
and the pure part `J` of every point of the domain. So `χ [·, ·]` is a Riemann form for all the
complex structures `2 ad J` on `P₁`. -/
def IsPolarization (χ : Fin n → ℝ) : Prop :=
  ∀ μ ∈ D.domain, ∀ v ∈ D.gradedPiece ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ⁅v, ⁅D.purePart μ, v⁆⁆

/-- The bracket form: the Gram matrix of the alternating form `(x, y) ↦ χ [x, y]` on `P₁`, extended
by zero on `P₀` and `P₂`, as a linear function of the linear form `χ`. -/
def bracketForm : (Fin n → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
  Fintype.linearCombination K fun k => (D.proj K 1)ᵀ * of (fun i j => (D.c i k j : K)) * D.proj K 1

/-- The *invariant form* `E` of `χ`: the orthogonal sum of the Killing form on `P₀`, the bracket
form of `χ` on `P₁` and the standard scalar product on `P₂`. The graded automorphisms preserve it.
Its determinant tells whether `χ [·, ·]` is nondegenerate on `P₁`. -/
def invariantForm (χ : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  (D.proj K 0)ᵀ * D.killing K * D.proj K 0 + D.bracketForm χ + (D.proj K 2)ᵀ * D.proj K 2

variable {D}

/-! ### The bracket form and the invariant form -/

section BracketForm

variable (χ : Fin n → K)

/-- The value of the bracket form at two vectors is `χ` of the bracket of their components in `P₁`.
-/
theorem dotProduct_bracketForm_mulVec (x x' : Fin n → K) :
    x ⬝ᵥ D.bracketForm χ *ᵥ x' = χ ⬝ᵥ ⁅D.proj K 1 *ᵥ x, D.proj K 1 *ᵥ x'⁆ := by
  simp only [bracketForm, Fintype.linearCombination_apply, sum_mulVec, dotProduct_sum, smul_mulVec,
    dotProduct_smul, dotProduct_transpose_mul_mul_mulVec]
  rw [← D.ad_mulVec, LieLattice.ad_eq_sum, sum_mulVec]
  simp only [smul_mulVec, dotProduct, Finset.sum_apply]
  rfl

/-- The bracket form is alternating. -/
theorem transpose_bracketForm : (D.bracketForm χ)ᵀ = -D.bracketForm χ :=
  ext_dotProduct_mulVec fun x x' => by
    rw [dotProduct_transpose_mulVec, neg_mulVec, dotProduct_neg, dotProduct_bracketForm_mulVec,
      dotProduct_bracketForm_mulVec, ← lie_skew, dotProduct_neg]

/-- The value of the invariant form at two vectors, in terms of their components. -/
theorem dotProduct_invariantForm_mulVec (x z : Fin n → K) : x ⬝ᵥ D.invariantForm χ *ᵥ z =
    D.proj K 0 *ᵥ x ⬝ᵥ D.killing K *ᵥ D.proj K 0 *ᵥ z + χ ⬝ᵥ ⁅D.proj K 1 *ᵥ x, D.proj K 1 *ᵥ z⁆ +
      D.proj K 2 *ᵥ x ⬝ᵥ D.proj K 2 *ᵥ z := by
  simp [invariantForm, add_mulVec, ← mulVec_mulVec, dotProduct_mulVec x _ᵀ, vecMul_transpose,
    dotProduct_bracketForm_mulVec]

variable [CharZero K]

/-- The bracket form commutes with extension of scalars from `ℚ`. -/
theorem map_bracketForm (χ : Fin n → ℚ) :
    (D.bracketForm χ).map ((↑) : ℚ → K) = D.bracketForm ((↑) ∘ χ) := by
  ext i j
  simp [bracketForm, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.mul_apply,
    ← map_proj (K := K)]

/-- The bracket form is the invariant form with the second vector projected to `P₁`. -/
theorem invariantForm_mul_proj : D.invariantForm χ * D.proj K 1 = D.bracketForm χ :=
  ext_dotProduct_mulVec fun x z => by
    simp [← mulVec_mulVec, dotProduct_invariantForm_mulVec, dotProduct_bracketForm_mulVec,
      degreeProj_mulVec (proj_mulVec_mem 1 z)]

/-- The invariant form commutes with extension of scalars from `ℚ`. -/
theorem map_invariantForm (χ : Fin n → ℚ) :
    (D.invariantForm χ).map ((↑) : ℚ → K) = D.invariantForm ((↑) ∘ χ) := by
  simp [invariantForm, Matrix.map_add, map_mul_ratCast, transpose_map, map_proj, map_bracketForm,
    ← D.map_killing (Rat.castHom K)]

variable {y : Fin n → K} (hy : y ∈ D.gradedPiece K 0)
  (central : ∀ s ∈ D.gradedPiece K 2, ⁅y, s⁆ = 0)
include hy central

/-- If `y ∈ P₀` centralises `P₂`, then `ad y` is skew-adjoint for the invariant form. -/
theorem semiconjBy_invariantForm : SemiconjBy (D.invariantForm χ) (-D.ad K y) (D.ad K y)ᵀ :=
  ext_dotProduct_mulVec fun x z => by
  suffices skew : ⁅y, x⁆ ⬝ᵥ D.invariantForm χ *ᵥ z = -(x ⬝ᵥ D.invariantForm χ *ᵥ ⁅y, z⁆) by
    simp [neg_mulVec, ← mulVec_mulVec, dotProduct_mulVec x _ᵀ, vecMul_transpose, skew]
  -- As `y` has degree zero, it acts on each component. The Killing form is invariant, and `P₂`
  -- contains the brackets of `P₁`.
  have abelian : ⁅⁅y, D.proj K 1 *ᵥ x⁆, D.proj K 1 *ᵥ z⁆ =
      -⁅D.proj K 1 *ᵥ x, ⁅y, D.proj K 1 *ᵥ z⁆⁆ := by
    rw [eq_neg_iff_add_eq_zero, ← leibniz_lie]
    exact central _ (lie_mem_degrees (proj_mulVec_mem 1 x) (proj_mulVec_mem 1 z))
  have toric (u) : ⁅y, D.proj K 2 *ᵥ u⁆ = 0 := central _ (proj_mulVec_mem 2 u)
  simp only [dotProduct_invariantForm_mulVec, proj_mulVec_lie_of_mem hy, sub_zero]
  rw [D.lie_dotProduct_killing, abelian, toric, toric, dotProduct_neg, dotProduct_zero,
    zero_dotProduct]
  ring

/-- If `y ∈ P₀` centralises `P₂`, then `ad y` is skew-adjoint for the bracket form. -/
theorem semiconjBy_bracketForm : SemiconjBy (D.bracketForm χ) (-D.ad K y) (D.ad K y)ᵀ :=
  invariantForm_mul_proj χ ▸ (semiconjBy_invariantForm χ hy central).mul_left
    (commute_ad_proj hy 1).symm.neg_right

end BracketForm

namespace IsGradedAut

variable {g : Matrix (Fin n) (Fin n) ℝ} (hg : D.IsGradedAut g) (χ : Fin n → ℝ)
include hg

/-- A graded automorphism does not change the coefficient of `w`. -/
theorem gradingCoeff_dotProduct (z) :
    (↑) ∘ D.gradingCoeff ⬝ᵥ g *ᵥ z = (↑) ∘ D.gradingCoeff ⬝ᵥ z := by
  rw [cast_gradingCoeff_dotProduct, cast_gradingCoeff_dotProduct,
    ← hg.isHom.mulVec_dotProduct_killing z _ hg.isUnit, hg.mulVec_w]

/-- A graded automorphism preserves the invariant form. -/
theorem transpose_mul_invariantForm_mul :
    gᵀ * D.invariantForm χ * g = D.invariantForm χ := ext_dotProduct_mulVec fun x z => by
  -- It acts on the components, keeps the Killing form and brackets, and fixes `P₂`.
  have bracket : ⁅D.proj ℝ 1 *ᵥ x, D.proj ℝ 1 *ᵥ z⁆ ∈ D.gradedPiece ℝ 2 :=
    lie_mem_degrees (proj_mulVec_mem 1 x) (proj_mulVec_mem 1 z)
  simp only [dotProduct_transpose_mul_mul_mulVec, dotProduct_invariantForm_mulVec,
    hg.proj_mulVec_mulVec, hg.isHom.mulVec_dotProduct_killing _ _ hg.isUnit,
    ← hg.isHom.mulVec_lie, hg.mulVec_eq _ bracket, hg.mulVec_eq _ (proj_mulVec_mem 2 _)]

/-- A graded automorphism preserves the bracket form. -/
theorem transpose_mul_bracketForm_mul : gᵀ * D.bracketForm χ * g = D.bracketForm χ := by
  rw [← invariantForm_mul_proj, ← mul_assoc, ← (hg.commute_proj 1).right_comm,
    hg.transpose_mul_invariantForm_mul]

end IsGradedAut

/-! ### The form at a pure point -/

section PurePoint

variable {χ J : Fin n → ℝ} (hJ : D.IsPurePoint (D.gradingElement ℝ) J)
include hJ

/-- At a pure point `J` the form `χ [·, [J, ·]]` on the components in `P₁` is symmetric. -/
theorem isHermitian_bracketForm_mul_ad : (D.bracketForm χ * D.ad ℝ J).IsHermitian := by
  -- The point is skew-adjoint for the alternating bracket form.
  simp [IsHermitian, transpose_bracketForm, ← (semiconjBy_bracketForm χ hJ.mem hJ.ad_eq_zero).eq]

/-- The value of this form at `x` is `χ [v, [J, v]]`, where `v` is the component of `x` in `P₁`. -/
theorem dotProduct_bracketForm_mul_ad_mulVec (x : Fin n → ℝ) :
    x ⬝ᵥ (D.bracketForm χ * D.ad ℝ J) *ᵥ x = χ ⬝ᵥ ⁅D.proj ℝ 1 *ᵥ x, ⁅J, D.proj ℝ 1 *ᵥ x⁆⁆ := by
  rw [← mulVec_mulVec, dotProduct_bracketForm_mulVec, ad_mulVec, proj_mulVec_lie_of_mem hJ.mem,
    sub_zero]

/-- If `χ [·, [J, ·]]` is positive definite on `P₁` at a pure point `J`, then the invariant form of
`χ` is nondegenerate on `P`. -/
theorem det_invariantForm_ne_zero (pos : ∀ v ∈ D.gradedPiece ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ⁅v, ⁅J, v⁆⁆) :
    (D.invariantForm χ).det ≠ 0 := by
  -- Let `x = y + v + s` be orthogonal to all vectors. Test with vectors `z` of one degree.
  rw [← separatingLeft_iff_det_ne_zero, separatingLeft_def]
  intro x orthogonal
  simp only [dotProduct_invariantForm_mulVec] at orthogonal
  have mem (k) : D.proj ℝ k *ᵥ x ∈ D.gradedPiece ℝ k := proj_mulVec_mem k x
  have x_eq := D.eq_proj_add_proj_add_proj x
  set y := D.proj ℝ 0 *ᵥ x
  set v := D.proj ℝ 1 *ᵥ x
  set s := D.proj ℝ 2 *ᵥ x
  have pure (z) (hz : z ∈ D.gradedPiece ℝ 0) : z ⬝ᵥ D.killing ℝ *ᵥ y = 0 := by
    simpa [degreeProj_mulVec hz, D.killing_comm z] using orthogonal z
  have abelian : χ ⬝ᵥ ⁅v, ⁅J, v⁆⁆ = 0 := by
    simpa [v, degreeProj_mulVec (j := 1) (lie_mem_degrees hJ.mem (mem 1))] using orthogonal ⁅J, v⁆
  have toric : s ⬝ᵥ s = 0 := by
    simpa [s, degreeProj_mulVec (mem 2), -mulVec_mulVec] using orthogonal s
  have y_eq : y = 0 := eq_zero_of_mem_killingPerp le_rfl
    (fun _ hz => lie_mem_degrees D.base_mem.mem hz) (mem 0) (mem_perp.2 pure)
    ((D.killing_comm ..).trans (pure _ self_mem_degreePart_zero))
  have v_eq : v = 0 := by_contra fun ne => (pos v (mem 1) ne).ne' abelian
  simpa [y_eq, v_eq, dotProduct_self_eq_zero.1 toric] using x_eq

end PurePoint

namespace IsPolarization

variable {χ : Fin n → ℝ} (hχ : D.IsPolarization χ)
include hχ

/-- At the pure part `J` of every point, the form `χ [·, [J, ·]]` on the components in `P₁` is
symmetric and positive semidefinite. -/
theorem posSemidef {μ} (hμ : μ ∈ D.domain) :
    (D.bracketForm χ * D.ad ℝ (D.purePart μ)).PosSemidef := by
  have pure := isPurePoint_purePart hμ
  refine .of_dotProduct_mulVec_nonneg (isHermitian_bracketForm_mul_ad pure) fun x => ?_
  rw [star_trivial, dotProduct_bracketForm_mul_ad_mulVec pure]
  obtain zero | ne := eq_or_ne (D.proj ℝ 1 *ᵥ x) 0
  · simp [zero]
  · exact (hχ μ hμ _ (proj_mulVec_mem 1 x) ne).le

omit hχ in
/-- The invariant form of a rational polarisation is nondegenerate. -/
theorem isUnit_det_invariantForm {χ : Fin n → ℚ} (hχ : D.IsPolarization ((↑) ∘ χ)) :
    IsUnit (D.invariantForm χ).det := by
  simpa [← map_invariantForm, ← Rat.cast_det] using
    det_invariantForm_ne_zero (isPurePoint_purePart basePoint_mem) (hχ _ basePoint_mem)

/-- A positive multiple of a polarisation is a polarisation. -/
theorem smul {c : ℝ} (pos : 0 < c) : D.IsPolarization (c • χ) := by
  simpa [IsPolarization, pos] using hχ

/-- A polarisation is only evaluated on `P₂`, so it stays one after the projection onto `P₂`. -/
theorem vecMul_proj : D.IsPolarization (χ ᵥ* D.proj ℝ 2) := fun μ hμ v hv ne => by
  have mem : ⁅v, ⁅D.purePart μ, v⁆⁆ ∈ D.gradedPiece ℝ 2 :=
    lie_mem_degrees (T := {1}) hv (lie_mem_degrees (isPurePoint_purePart hμ).mem hv)
  simpa only [← dotProduct_mulVec, degreeProj_mulVec mem, ↓reduceIte] using hχ μ hμ v hv ne

end IsPolarization

/-! ### Small polarisations -/

/-- Among the real linear forms whose invariant form is nondegenerate, some connected component
consists of polarisations. -/
theorem exists_connectedComponentIn_subset : ∃ χ₀ : Fin n → ℝ, (D.invariantForm χ₀).det ≠ 0 ∧
    connectedComponentIn {χ | (D.invariantForm χ).det ≠ 0} χ₀ ⊆ {χ | D.IsPolarization χ} := by
  -- Take `χ₀` positive at the base point `μ₀`, and move `(χ, μ)` from `(χ₀, μ₀)` in a connected
  -- set. The forms `χ [·, [J, ·]]` on `P₁` are symmetric and nondegenerate there, so they stay
  -- positive definite.
  obtain ⟨χ₀, pos⟩ := (isPurePoint_purePart D.basePoint_mem).exists_polarisation
  have nondegenerate := det_invariantForm_ne_zero (isPurePoint_purePart basePoint_mem) pos
  refine ⟨χ₀, nondegenerate, fun χ mem μ hμ v hv ne => ?_⟩
  set C := connectedComponentIn {χ | (D.invariantForm χ).det ≠ 0} χ₀
  have connected : IsPreconnected (C ×ˢ D.domain) :=
    isPreconnected_connectedComponentIn.prod isPreconnected_connectedComponentIn
  let A (p : (Fin n → ℝ) × (Fin n → ℂ)) := D.bracketForm p.1 * D.ad ℝ (D.purePart p.2)
  have continuous : Continuous A := by
    have := (D.bracketForm (K := ℝ)).continuous_of_finiteDimensional
    fun_prop
  have value (χ) {μ v} (hμ : μ ∈ D.domain) (hv : v ∈ D.gradedPiece ℝ 1) :
      v ⬝ᵥ A (χ, μ) *ᵥ v = χ ⬝ᵥ ⁅v, ⁅D.purePart μ, v⁆⁆ := by
    simp only [A, dotProduct_bracketForm_mul_ad_mulVec (isPurePoint_purePart hμ),
      degreeProj_mulVec hv, ↓reduceIte]
  have symm (p) (hp : p ∈ C ×ˢ D.domain) : (A p).IsSymm :=
    (isHermitian_bracketForm_mul_ad (isPurePoint_purePart hp.2)).isSymm
  have regular (p) (hp : p ∈ C ×ˢ D.domain) (v) (hv : v ∈ D.gradedPiece ℝ 1)
      (perp : ∀ u ∈ D.gradedPiece ℝ 1, u ⬝ᵥ A p *ᵥ v = 0) : v = 0 := by
    -- The vector `[J, v]` of `P₁` is orthogonal to all vectors for the invariant form, so zero.
    -- And `2 ad J` is a complex structure.
    have pure := isPurePoint_purePart hp.2
    have zero : ⁅D.purePart p.2, v⁆ = 0 := by
      refine eq_zero_of_mulVec_eq_zero (connectedComponentIn_subset _ _ hp.1)
        (dotProduct_eq_zero _ fun u => ?_)
      rw [dotProduct_comm, dotProduct_invariantForm_mulVec]
      simpa [A, ← mulVec_mulVec, dotProduct_bracketForm_mulVec, proj_mulVec_lie_of_mem pure.mem,
        degreeProj_mulVec (proj_mulVec_mem 1 u), degreeProj_mulVec hv]
        using perp _ (proj_mulVec_mem 1 u)
    simpa [sq, smul_mulVec, ← mulVec_mulVec, zero] using pure.sq_eq v hv
  have start : (χ₀, D.basePoint) ∈ C ×ˢ D.domain :=
    ⟨mem_connectedComponentIn nondegenerate, basePoint_mem⟩
  have base (v) (hv : v ∈ D.gradedPiece ℝ 1) (ne : v ≠ 0) : 0 < v ⬝ᵥ A (χ₀, D.basePoint) *ᵥ v :=
    value χ₀ basePoint_mem hv ▸ pos v hv ne
  rw [← value _ hμ hv]
  exact pos_of_isPreconnected connected continuous
    (fun p hp _ _ _ _ => (symm p hp).dotProduct_mulVec_comm) regular start ⟨mem, hμ⟩ base v hv ne

variable (hσ : σ.Absorbs id) (size : D.SizeLE (σ s))
include hσ size

/-- If the datum and the coordinates of `χ` have size at most `σ s`, the invariant form of `χ` has
size at most `σ (s + 200)`. -/
theorem SizeLE.ratSizeLE_invariantForm {χ : Fin n → ℚ}
    (small : ∀ i, χ i ∈ Size.smallPolyRoots (σ s) ∅) :
    (D.invariantForm χ).RatSizeLE (σ (s + 200)) := by
  rw [invariantForm, bracketForm, Fintype.linearCombination_apply, killing]
  small [size.dim_le, size.ratSizeLE_proj hσ 0, size.ratSizeLE_proj hσ 1, size.ratSizeLE_proj hσ 2,
    size.natAbs_le]

/-- Let the term `σ s` of a fast-growing sequence bound the dimension and heights of the datum. The
real `χ` whose invariant form is degenerate are the zeros of a polynomial with integer coefficients,
of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` (`smallPolysOver`), for the crude bound
`g = σ (s + 220)`. -/
theorem SizeLE.exists_mem_smallPolysOver_nondegenerate_iff :
    ∃ f ∈ Size.smallPolysOver (σ (s + 220)) ∅ (Fin n),
      ∀ χ : Fin n → ℝ, MvPolynomial.eval χ f ≠ 0 ↔ (D.invariantForm χ).det ≠ 0 := by
  -- Let `E none` and `E k` be the forms of `0` and of the unit vectors. The form is affine in `χ`.
  have n_le : n ≤ σ s := size.dim_le
  let E (o : Option (Fin n)) := D.invariantForm fun k => (1 : Matrix _ _ ℚ) o (some k)
  have affine (χ : Fin n → ℝ) : D.invariantForm χ =
      (E none).map (↑) + ∑ k, χ k • ((E k).map (↑) - (E none).map (↑)) := by
    simp only [E, map_invariantForm]
    simp [invariantForm, bracketForm, Fintype.linearCombination_apply, Matrix.one_apply, apply_ite,
      add_right_comm]
  -- Clear the denominator `q` of these forms, stacked into one matrix.
  obtain ⟨q, Z, q_pos, -, Z_eq, Z_le⟩ := RatSizeLE.exists_common_denominator_le hσ
    (α := of fun (o, i) => E o i)
    fun (o, i) => size.ratSizeLE_invariantForm hσ (ratSizeLE_one o <| some ·) i
  have value (o i j) : (Z (o, i) j : ℝ) = q * E o i j := mod_cast congrFun₂ Z_eq (o, i) j
  -- Put indeterminates for `χ`. The matrix `G` has small integer polynomials as entries, and its
  -- values are `q` times the invariant forms.
  let A := MvPolynomial (Fin n) ℝ
  let G := of fun i j => Z (none, i) j + ∑ k, (.X k : A) * (Z (some k, i) j - Z (none, i) j)
  have entry (i j) : G i j ∈ Size.smallPolysOver (σ (s + 210)) ∅ (Fin n) := by
    unfold G
    small
  refine ⟨G.det, by small, fun χ => ?_⟩
  have G_eq : (MvPolynomial.eval χ).mapMatrix G = (q : ℝ) • D.invariantForm χ := by
    ext i j
    simp [G, value, affine χ, Matrix.sum_apply, mul_add, mul_sub, Finset.mul_sum, mul_left_comm]
  rw [RingHom.map_det, G_eq, det_smul, mul_ne_zero_iff_left (by positivity)]

/-- **The cone of polarisations is wide near the origin.** If the datum has size at most `σ s`, some
closed unit ball with centre of norm at most `σ (s + 260)` consists of polarisations. -/
theorem SizeLE.exists_closedBall_subset_isPolarization : ∃ c : Fin n → ℝ, ‖c‖ ≤ σ (s + 260) ∧
    Metric.closedBall c 1 ⊆ {χ | D.IsPolarization χ} := by
  -- A component that consists of polarisations contains a ball that is neither far nor thin.
  -- Enlarge it by the factor `M`.
  obtain ⟨f, small, gram⟩ := size.exists_mem_smallPolysOver_nondegenerate_iff hσ
  obtain ⟨χ₀, nondegenerate, component⟩ := D.exists_connectedComponentIn_subset
  obtain ⟨x, x_le : ‖x‖ ≤ 2 ^ σ (s + 242),
      subset : Metric.closedBall x (2 ^ σ (s + 248))⁻¹ ⊆ connectedComponentIn _ χ₀⟩ :=
    Size.exists_closedBall_subset_connectedComponentIn small (by small [size.dim_le])
      ((gram χ₀).2 nondegenerate)
  simp only [gram] at subset
  let M : ℕ := 2 ^ σ (s + 248)
  refine ⟨(M : ℝ) • x, ?_, ?_⟩
  · grw [norm_smul, x_le, Real.norm_natCast]
    exact_mod_cast (by small : 2 ^ σ (s + 248) * 2 ^ σ (s + 242) ≤ σ (s + 260))
  have scaled : Metric.closedBall ((M : ℝ) • x) 1 =
      (M : ℝ) • Metric.closedBall x (2 ^ σ (s + 248))⁻¹ := by simp [M, smul_closedBall']
  rw [scaled]
  rintro _ ⟨χ, hχ, rfl⟩
  exact (component (subset hχ)).smul (by positivity)

/-- **Small polarisations span the dual of `P₂`.** If the datum has size at most `σ s`, there is a
rational matrix of size at most `σ (s + 300)` whose `n + 1` rows `χ o` are polarisations and factor
through the projection onto `P₂`, and the rows of this projection are integral combinations of
them. -/
theorem SizeLE.exists_polarizations_span_dual : ∃ χ : Matrix (Option (Fin n)) (Fin n) ℚ,
    (∀ o, D.IsPolarization ((↑) ∘ χ o)) ∧ χ * D.proj ℚ 2 = χ ∧ χ.RatSizeLE (σ (s + 300)) ∧
      ∃ ξ : Matrix (Fin n) (Option (Fin n)) ℤ, ξ.map ((↑) : ℤ → ℚ) * χ = D.proj ℚ 2 := by
  -- Round the centre of a unit ball of polarisations down to `a`. Take `a` and the `a + eᵢ`, whose
  -- differences are the coordinates, and restrict them to `P₂`.
  obtain ⟨c, c_le, ball⟩ := size.exists_closedBall_subset_isPolarization hσ
  let A : Matrix (Option (Fin n)) (Fin n) ℤ := of fun o i => ⌊c i⌋ + if o = i then 1 else 0
  have near (o i) : |A o i - c i| ≤ 1 := by
    simp only [A, of_apply]
    split_ifs <;> push_cast <;> grind [Int.floor_le (c i), Int.lt_floor_add_one (c i)]
  have A_small (o i) : |(A o i : ℝ)| ≤ σ (s + 265) := by
    rw [← sub_add_cancel (A o i : ℝ) (c i)]
    small [(near o i).trans (σ.one_le_cast s)]
  have rows (o) : D.IsPolarization (A.map (↑) o) :=
    ball ((dist_pi_le_iff zero_le_one).2 fun i => by simpa [Real.dist_eq] using near o i)
  let ξ : Matrix (Fin n) (Option (Fin n)) ℤ := of fun i => Pi.single (some i) 1 - Pi.single none 1
  have left : ξ * A = 1 := by
    ext i j
    simp [ξ, A, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  refine ⟨A.map ((↑) : ℤ → ℚ) * D.proj ℚ 2, fun o => ?_, ?_, ?_, ξ, ?_⟩
  · -- The row `o` of the product is that of `A`, restricted to `P₂`.
    convert (rows o).vecMul_proj using 1
    ext i
    simp [Matrix.mul_apply, vecMul, dotProduct, ← map_proj (K := ℝ)]
  · rw [Matrix.mul_assoc, proj_mul_self]
  · small [size.ratSizeLE_proj hσ 2, size.dim_le]
  · simp [← Matrix.mul_assoc, ← map_mul_intCast, left]

/-! ### The symplectic sum -/

variable (D) in
/-- A *symplectic sum* for `D`: polarisations `χ_o` that span the dual of `P₂`, and a symplectic
basis of the orthogonal sum `H` of the spaces `(P₁, χ_o [·, ·])`. It gives a symplectic
representation of `P₀`, as a symplectic embedding does for a Shimura datum of Hodge type. -/
structure SymplecticSum where
  /-- Half the dimension of `H`: the genus of the Siegel space in the ambient datum. -/
  g : ℕ
  /-- The `n + 1` rational polarisations `χ_o`, as rows. -/
  χ : Matrix (Option (Fin n)) (Fin n) ℚ
  /-- The symplectic basis of `H`, as columns. A vector of `H` has a component in `P₁ ⊆ P` for each
  `o`. -/
  basis : Matrix (Fin n × Option (Fin n)) (Fin g ⊕ Fin g) ℚ
  /-- The projection of the sum of the copies of `P` onto `H`, in the symplectic basis. -/
  coords : Matrix (Fin g ⊕ Fin g) (Fin n × Option (Fin n)) ℚ
  isPolarization : ∀ o, D.IsPolarization ((↑) ∘ χ o)
  /-- The forms `χ_o` vanish on `P₀ ⊕ P₁`. -/
  χ_mul_proj : χ * D.proj ℚ 2 = χ
  /-- The forms `χ_o` span the dual of `P₂`: the coordinates are integral combinations of them. -/
  exists_mul_χ : ∃ ξ : Matrix (Fin n) (Option (Fin n)) ℤ, ξ.map ((↑) : ℤ → ℚ) * χ = D.proj ℚ 2
  coords_mul_basis : coords * basis = 1
  /-- The basis spans the sum of the copies of `P₁`. -/
  basis_mul_coords : basis * coords = blockDiagonal fun _ => D.proj ℚ 1
  /-- The standard symplectic form is the orthogonal sum of the forms `χ_o [·, ·]`. -/
  symplectic : coordsᵀ * -J (Fin g) ℚ * coords = blockDiagonal fun o => D.bracketForm (χ o)

/-- A symplectic sum has size at most `b` if `b` bounds its genus and the heights of the entries of
its matrices. -/
structure SymplecticSum.SizeLE (e : D.SymplecticSum) (b : ℕ) : Prop where
  g_le : e.g ≤ b
  χ : e.χ.RatSizeLE b
  basis : e.basis.RatSizeLE b
  coords : e.coords.RatSizeLE b

omit hσ size in
theorem SymplecticSum.SizeLE.mono {e : D.SymplecticSum} {b b' : ℕ} (size : e.SizeLE b)
    (le : b ≤ b') : e.SizeLE b' :=
  ⟨size.g_le.trans le, size.χ.mono le, size.basis.mono le, size.coords.mono le⟩

omit hσ size in
theorem _root_.Matrix.RatSizeLE.blockDiagonal {ι κ O : Type} [DecidableEq O] {A : O → Matrix ι κ ℚ}
    (hA : ∀ o, (A o).RatSizeLE (σ s)) : (blockDiagonal A).RatSizeLE (σ s) := by
  intro i j
  rw [blockDiagonal_apply]
  split_ifs
  exacts [hA _ _ _, Size.zero_mem_smallPolyRoots]

omit hσ size in
theorem _root_.Matrix.ratSizeLE_J (ι : Type) [Fintype ι] [DecidableEq ι] :
    (J ι ℚ).RatSizeLE (σ s) := by
  rintro (_ | _) (_ | _) <;>
    simp [J, Size.zero_mem_smallPolyRoots, Size.neg_mem_smallPolyRoots, ratSizeLE_one _ _]

/-- **A small symplectic sum.** A datum of size at most `σ s` has a symplectic sum of size at most
`σ (s + 900)`. -/
theorem SizeLE.exists_symplecticSum : ∃ e : D.SymplecticSum, e.SizeLE (σ (s + 900)) := by
  -- Take small polarisations `χ`. The sum `ψ` of their bracket forms is `E p`, where the sum `E` of
  -- the invariant forms is invertible and `p` is the projection onto `H`.
  obtain ⟨χ, hχ, χ_mul_proj, small : χ.RatSizeLE (σ (s + 300)), spans⟩ :=
    size.exists_polarizations_span_dual hσ
  have n_le : n ≤ σ s := size.dim_le
  set ψ := blockDiagonal fun o => D.bracketForm (χ o) with ψ_eq
  set p := blockDiagonal fun _ : Option (Fin n) => D.proj ℚ 1 with p_eq
  let E := blockDiagonal fun o => D.invariantForm (χ o)
  have E_mul : E * p = ψ := by
    simp only [E, ψ_eq, p_eq, ← blockDiagonal_mul, invariantForm_mul_proj]
  have unit : IsUnit E.det := by
    simpa only [E, det_blockDiagonal, IsUnit.prod_univ_iff] using
      fun o => (hχ o).isUnit_det_invariantForm
  have E_small : E.RatSizeLE (σ (s + 500)) :=
    .blockDiagonal fun o => (size.mono (by small)).ratSizeLE_invariantForm hσ (small o)
  have p_small : p.RatSizeLE (σ (s + 100)) := .blockDiagonal fun _ => size.ratSizeLE_proj hσ 1
  -- It is the pull-back of `-J` by a matrix `C` with at most `rank ψ` rows.
  have skew : ψᵀ = -ψ := by simp [ψ_eq, transpose_bracketForm, ← blockDiagonal_neg, Pi.neg_def]
  obtain ⟨g, g_le, rank_ge : 2 * g ≤ ψ.rank, C, form : ψ = Cᵀ * -J (Fin g) ℚ * C, C_small⟩ :=
    exists_symplectic_basis (s := s + 540) hσ (by small) skew (E_mul ▸ by small)
  -- So `R = E⁻¹ Cᵀ (-J)` has `R C = p`. Then `C R = 1`, as `p` is idempotent of rank at least
  -- `2 g`.
  let R := E⁻¹ * (Cᵀ * -J (Fin g) ℚ)
  have mul_C : R * C = p := by
    rw [Matrix.mul_assoc, ← form, ← E_mul, nonsing_inv_mul_cancel_left _ _ unit]
  have rank_le : ψ.rank ≤ p.rank := E_mul ▸ rank_mul_le_right ..
  have C_mul : C * R = (1 : ℚ) • 1 := mul_eq_smul_one_of_card_le_rank
    (by simp only [mul_C, p_eq, ← blockDiagonal_mul, proj_mul_self, one_smul])
    (by simpa [mul_C, two_mul] using rank_ge.trans rank_le)
  have inverse_small : E⁻¹.RatSizeLE (σ (s + 550)) := (E_small.mono (by small)).inv (by small)
  have R_small : (E⁻¹ * (Cᵀ * -J (Fin g) ℚ)).RatSizeLE (σ (s + 900)) := by
    small [ratSizeLE_J (σ := σ) (s := s) (Fin g)]
  exact ⟨⟨g, χ, R, C, hχ, χ_mul_proj, spans, by simpa using C_mul, mul_C, form.symm⟩,
    g_le.trans (by small), small.mono (by small), R_small, C_small.mono (by small)⟩

end GradedShimuraDatum

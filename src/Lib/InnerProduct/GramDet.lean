import Lib.LinearAlgebra.Determinant.MaximalMinors
import Lib.LinearAlgebra.Determinant.Pivoting
import Lib.LinearAlgebra.PositiveForm.Determinant

/-!
# Gram determinants

This file collects identities and upper bounds for the Gram determinant `gramDet x = det ⟪x a, x b⟫`
of a finite family `x` in a complex inner product space `V`, the squared norm of the exterior
product of the family. It is positive exactly for independent families (`gramDet_pos_iff`), and a
change of the family by a matrix `g` multiplies it by `|det g|²` (`gramDet_sum_smul`). It is at most
`exp (∑ ‖x a‖² - n)` for `n` vectors (`gramDet_le_exp`), and it bounds determinants of inner
products with another family (`norm_det_inner_sq_le`). If the family is the image of the rows of a
matrix under a bounded linear map, it is bounded in terms of the largest maximal minor
(`gramDet_le_mul_norm_maximalMinor`): dividing by the submatrix of that minor gives vectors in the
unit ball. A last section finds, in a subspace of `𝕜ⁿ`, a vector of the unit ball with a large
coordinate. Gram determinants are the squared volumes in the curvature bounds for Hodge and Bergman
metrics, and appear in the Fubini–Study metric.
-/

open scoped InnerProductSpace

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Gram determinant `det ⟪x a, x b⟫` of a finite family. It is real and nonnegative, so it
equals its absolute value. It is the squared norm of the exterior product of the vectors `x a`. -/
noncomputable def gramDet (x : ι → V) : ℝ := ‖(Matrix.gram ℂ x).det‖

theorem gramDet_nonneg (x : ι → V) : 0 ≤ gramDet x := norm_nonneg _

/-- The Gram determinant is positive if and only if the family is linearly independent. -/
theorem gramDet_pos_iff {x : ι → V} : 0 < gramDet x ↔ LinearIndependent ℂ x :=
  norm_pos_iff.trans Matrix.det_gram_ne_zero_iff_linearIndependent

/-- The Gram determinant of a single vector is its squared norm. -/
theorem gramDet_unique [Unique ι] (x : ι → V) : gramDet x = ‖x default‖ ^ 2 := by
  simp [gramDet]

/-- A change of the family by a matrix `g` multiplies the Gram determinant by `|det g|²`. -/
theorem gramDet_sum_smul (g : Matrix ι ι ℂ) (x : ι → V) :
    gramDet (fun a ↦ ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * gramDet x := by
  have gram_eq : Matrix.gram ℂ (fun a ↦ ∑ b, g a b • x b) =
      g.transpose.conjTranspose * Matrix.gram ℂ x * g.transpose := by
    ext a b
    simp [Matrix.mul_apply, mul_comm]
  simp only [gramDet, gram_eq, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose,
    norm_mul, norm_star]
  ring

open Set Submodule in
omit [DecidableEq ι] in
/-- Let `u` lie in the span of a finite independent family. The span contains an orthonormal family
with the same index set which, if `u ≠ 0`, contains `u / ‖u‖`. -/
theorem exists_orthonormal_mem_span {x : ι → V} (hx : LinearIndependent ℂ x) {u : V}
    (hu : u ∈ span ℂ (range x)) : ∃ e : ι → V, Orthonormal ℂ e ∧
      (∀ a, e a ∈ span ℂ (range x)) ∧ (u ≠ 0 → ∃ a, e a = (‖u‖⁻¹ : ℂ) • u) := by
  -- The set `U` is empty or consists of `u / ‖u‖`. Extend it to an orthonormal basis of the span
  -- `S`.
  let S := span ℂ (range x)
  have : FiniteDimensional ℂ S := .span_of_finite ℂ (finite_range x)
  let U := {v : S | u ≠ 0 ∧ v = (‖u‖⁻¹ : ℂ) • ⟨u, hu⟩}
  have unit : Orthonormal ℂ ((↑) : U → S) :=
    ⟨by simp +contextual [U, norm_smul], by simp +contextual [Pairwise, U]⟩
  obtain ⟨B, b, subset, coe_b⟩ := unit.exists_orthonormalBasis_extension
  let i : ι ≃ B := Fintype.equivOfCardEq
    ((finrank_span_eq_card hx).symm.trans (Module.finrank_eq_card_basis b.toBasis))
  let e := S.subtype ∘ b ∘ i
  have orthonormal : Orthonormal ℂ e :=
    (b.orthonormal.comp i i.injective).comp_linearIsometry S.subtypeₗᵢ
  exact ⟨e, orthonormal, fun a ↦ (b (i a)).2,
    fun ne ↦ ⟨i.symm ⟨_, subset ⟨ne, rfl⟩⟩, by simp [e, coe_b]⟩⟩

/-- If the vectors `z a` lie in the span of the vectors `x b`, then `|det ⟪z a, x b⟫|²` is the
product of the Gram determinants of `z` and `x`. This is the case of equality in the Cauchy–Schwarz
inequality for determinants. -/
theorem norm_det_inner_sq_eq_of_mem_span {x z : ι → V}
    (hz : ∀ a, z a ∈ Submodule.span ℂ (Set.range x)) :
    ‖(Matrix.of fun a b ↦ ⟪z a, x b⟫_ℂ).det‖ ^ 2 = gramDet z * gramDet x := by
  choose g hg using fun a ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hz a)
  have inner_eq : (Matrix.of fun a b ↦ ⟪z a, x b⟫_ℂ) =
      (Matrix.of g).transpose.conjTranspose * Matrix.gram ℂ x := by
    ext a b
    simp [← hg, Matrix.mul_apply, mul_comm, Function.swap]
  have gramDet_eq : gramDet z = ‖(Matrix.of g).det‖ ^ 2 * gramDet x := by
    simp [← gramDet_sum_smul, hg]
  rw [inner_eq, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose, norm_mul, norm_star,
    ← gramDet, gramDet_eq]
  ring

/-! ### Upper bounds -/

open scoped ComplexOrder in
/-- The Gram determinant of `n` vectors is at most `exp (∑ ‖x a‖² - n)`, because the trace of the
Gram matrix is `∑ ‖x a‖²`. -/
theorem gramDet_le_exp (x : ι → V) : gramDet x ≤ Real.exp (∑ a, ‖x a‖ ^ 2 - Fintype.card ι) := by
  simpa [gramDet, Matrix.trace, ← Complex.ofReal_pow]
    using (Matrix.posSemidef_gram ℂ x).norm_det_le_exp_trace_sub_card

/-- For any two families of `n` vectors, `|det ⟪z a, x b⟫|²` is at most `exp (∑ ‖z a‖² - n)` times
the Gram determinant of `x`. This is a weak form of the Cauchy–Schwarz inequality for
determinants. -/
theorem norm_det_inner_sq_le (x z : ι → V) : ‖(Matrix.of fun a b ↦ ⟪z a, x b⟫_ℂ).det‖ ^ 2 ≤
    Real.exp (∑ a, ‖z a‖ ^ 2 - Fintype.card ι) * gramDet x := by
  -- Replace `z` by its orthogonal projection to the span of `x`.
  let S := Submodule.span ℂ (Set.range x)
  have : FiniteDimensional ℂ S := .span_of_finite ℂ (Set.finite_range x)
  have inner_eq (a b) : ⟪z a, x b⟫_ℂ = ⟪S.starProjection (z a), x b⟫_ℂ := by
    rw [S.inner_starProjection_left_eq_right,
      S.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨b, rfl⟩)]
  simp_rw [inner_eq]
  have nonneg := gramDet_nonneg x
  grw [norm_det_inner_sq_eq_of_mem_span fun a ↦ S.starProjection_apply_mem (z a), gramDet_le_exp,
    S.norm_starProjection_apply_le]

open Matrix in
/-- Let `A` be a matrix with `r = card ι` rows `A s`, and let `‖∑ c s x s‖ ≤ K ‖∑ c s A s‖` for all
coefficients `c`, with the maximum norm on rows. Then the Gram determinant of `x` is at most
`(K ^ r M)²`, where `M = ‖A.maximalMinor‖` is the largest absolute value of an `r × r` minor of
`A`. -/
theorem gramDet_le_mul_norm_maximalMinor {n : Type*} [Fintype n] {x : ι → V} {A : Matrix ι n ℂ}
    {K : ℝ} (hK : 0 ≤ K) (le : ∀ c : ι → ℂ, ‖∑ s, c s • x s‖ ≤ K * ‖∑ s, c s • A s‖) :
    gramDet x ≤ (K ^ Fintype.card ι * ‖A.maximalMinor‖) ^ 2 := by
  obtain zero | pos := (gramDet_nonneg x).eq_or_lt
  · exact zero ▸ sq_nonneg _
  -- Put `B = K A`. If `G` is a largest minor of `B`, the rows `G⁻¹ r ᵥ* B` of `G⁻¹ B` have norm at
  -- most one, and so do the vectors `G⁻¹ x`.
  let B := (K : ℂ) • A
  have le_B (c : ι → ℂ) : ‖∑ s, c s • x s‖ ≤ ‖c ᵥ* B‖ := by
    grw [le c, ← vecMul_eq_sum]
    simp [B, vecMul_smul, norm_smul, abs_of_nonneg hK]
  have rank : LinearIndependent ℂ B.row :=
    Fintype.linearIndependent_iff.2 fun c zero ↦ Fintype.linearIndependent_iff.1
      (gramDet_pos_iff.1 pos) c (by simpa [(vecMul_eq_sum c B).trans zero] using le_B c)
  obtain ⟨I, det_ne, small⟩ := B.exists_abs_inv_mul_le_one (NormedField.toAbsoluteValue ℂ) rank
  set G := B.submatrix id I
  have short (r) : ‖∑ s, G⁻¹ r s • x s‖ ≤ 1 :=
    (le_B _).trans ((pi_norm_le_iff_of_nonneg zero_le_one).2 (small r))
  calc gramDet x = ‖G.det‖ ^ 2 * gramDet fun r ↦ ∑ s, G⁻¹ r s • x s := by
        simp [gramDet_sum_smul, det_ne]
    _ ≤ ‖G.det‖ ^ 2 := by
        grw [gramDet_le_exp, short]
        simp
    _ ≤ ‖B.maximalMinor‖ ^ 2 := by grw [← norm_le_pi_norm B.maximalMinor I, maximalMinor]
    _ = _ := by
        rw [maximalMinor_smul]
        simp [norm_smul, abs_of_nonneg hK]

/-! ### A large coordinate in a subspace -/

open Module in
/-- A subspace `W` of the Euclidean space `𝕜ⁿ`, `n > 0`, contains a vector of norm at most one with
a coordinate of absolute value at least `dim W / n`. One can take a column of the orthogonal
projection onto `W`, whose trace is `dim W`. -/
theorem Submodule.exists_finrank_le_card_mul_norm {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [Nonempty ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    ∃ w ∈ W, ‖w‖ ≤ 1 ∧ ∃ i, (finrank 𝕜 W : ℝ) ≤ Fintype.card ι * ‖w i‖ := by
  let e := EuclideanSpace.basisFun ι 𝕜
  have isProj : LinearMap.IsProj W W.starProjection.toLinearMap :=
    ⟨W.starProjection_apply_mem, fun _ ↦ starProjection_eq_self_iff.2⟩
  have trace : (finrank 𝕜 W : 𝕜) = ∑ i, W.starProjection (e i) i := by
    simp [← isProj.trace, LinearMap.trace_eq_sum_inner _ e, e]
  obtain ⟨i, largest⟩ := Finite.exists_max fun i ↦ ‖W.starProjection (e i) i‖
  have large : (finrank 𝕜 W : ℝ) ≤ Fintype.card ι * ‖W.starProjection (e i) i‖ := by
    grw [← RCLike.norm_natCast (K := 𝕜), trace, norm_sum_le, largest]
    simp
  exact ⟨_, W.starProjection_apply_mem _,
    (W.norm_starProjection_apply_le _).trans (e.norm_eq_one i).le, i, large⟩

import Lib.LinearAlgebra.BlockMatrix.TensorPower
import Lib.LinearAlgebra.PositiveForm.Determinant
import Lib.LinearAlgebra.PositiveForm.IntegralVectors

/-!
# Comparable forms

This file follows the constant in an equivalence of two Euclidean norms through the constructions of
linear algebra. Two positive definite real matrices `H` and `H'` are comparable with the factor `c`
(`IsComparable c H H'`) if each of their quadratic forms is at most `c` times the other.

The factor is unchanged on passing to subspaces, orthogonal sums and dual forms. For tensor products
the factors multiply (`IsComparable.kronecker`), because a tensor product of positive semidefinite
matrices is positive semidefinite. Bounds for the diagonal entries of `H` and `H⁻¹` make `H`
comparable with the standard form (`PosDef.isComparable_one_of_diag_le_of_inv_diag_le`). The notion
is used to compare Hodge metrics with each other and with the standard form.
-/

open scoped Kronecker

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {H H' H'' : Matrix ι ι ℝ} {Q Q' : Matrix κ κ ℝ}
  {c c' : ℝ}

/-- The real matrices `H` and `H'` are comparable with the factor `c`: both are positive definite,
and each of their quadratic forms is at most `c` times the other. So the two norms agree up to the
factor `√c`. For example, a diagonal matrix with entries in `[1, c]` is comparable with `1`. -/
structure IsComparable (c : ℝ) (H H' : Matrix ι ι ℝ) : Prop where
  /-- The first form is positive definite. -/
  left : H.PosDef
  /-- The second form is positive definite. -/
  right : H'.PosDef
  /-- The factor is at least one; this is automatic except in dimension zero. -/
  one_le : 1 ≤ c
  /-- Each form is at most `c` times the other. -/
  le : ∀ v, v ⬝ᵥ H *ᵥ v ≤ c * (v ⬝ᵥ H' *ᵥ v) ∧ v ⬝ᵥ H' *ᵥ v ≤ c * (v ⬝ᵥ H *ᵥ v)

namespace IsComparable

variable (h : IsComparable c H H')
include h

theorem nonneg : 0 ≤ c := zero_le_one.trans h.one_le

theorem symm : IsComparable c H' H := ⟨h.right, h.left, h.one_le, fun v ↦ (h.le v).symm⟩

/-- Comparability is transitive, and the factors multiply. -/
theorem trans (h' : IsComparable c' H' H'') : IsComparable (c * c') H H'' := by
  obtain ⟨hc, hc'⟩ := And.intro h.nonneg h'.nonneg
  refine ⟨h.left, h'.right, one_le_mul_of_one_le_of_one_le h.one_le h'.one_le, fun v ↦ ⟨?_, ?_⟩⟩
  · grw [(h.le v).1, (h'.le v).1, mul_assoc]
  · grw [(h'.le v).2, (h.le v).2, mul_left_comm, mul_assoc]

theorem mono (le : c ≤ c') : IsComparable c' H H' := by
  refine ⟨h.left, h.right, h.one_le.trans le, fun v ↦ ?_⟩
  grw [← le]
  exacts [h.le v, h.right.posSemidef.dotProduct_mulVec_nonneg v,
    h.left.posSemidef.dotProduct_mulVec_nonneg v]

omit h in
/-- A positive definite form is comparable with itself, with any factor `c ≥ 1`. -/
theorem refl (pos : H.PosDef) (one_le : 1 ≤ c) : IsComparable c H H :=
  .mono ⟨pos, pos, le_rfl, by simp⟩ one_le

/-- Comparable forms stay comparable, with the same factor, on the subspace that has the columns of
`B` as a basis. -/
theorem transpose_mul_mul_of_injective {B : Matrix ι κ ℝ} (basis : Function.Injective B.mulVec) :
    IsComparable c (Bᵀ * H * B) (Bᵀ * H' * B) :=
  ⟨h.left.conjTranspose_mul_mul_same basis, h.right.conjTranspose_mul_mul_same basis, h.one_le,
    fun v ↦ by simpa only [dotProduct_transpose_mul_mul_mulVec] using h.le (B *ᵥ v)⟩

/-- Orthogonal sums of forms that are comparable with the factor `c` are comparable with the factor
`c`. -/
protected theorem fromBlocks (h' : IsComparable c Q Q') :
    IsComparable c (fromBlocks H 0 0 Q) (fromBlocks H' 0 0 Q') := by
  refine ⟨h.left.fromBlocks_zero h'.left, h.right.fromBlocks_zero h'.right, h.one_le, fun v ↦ ?_⟩
  simp only [fromBlocks_mulVec, dotProduct_block v, zero_mulVec, add_zero, zero_add, mul_add]
  exact ⟨add_le_add (h.le _).1 (h'.le _).1, add_le_add (h.le _).2 (h'.le _).2⟩

/-- The duals of comparable forms are comparable with the same factor. -/
protected theorem inv [DecidableEq ι] : IsComparable c H⁻¹ H'⁻¹ :=
  ⟨h.left.inv, h.right.inv, h.one_le, fun v ↦
    ⟨h.right.dotProduct_inv_mulVec_le_mul h.left h.nonneg (h.le · |>.2) v,
      h.left.dotProduct_inv_mulVec_le_mul h.right h.nonneg (h.le · |>.1) v⟩⟩

omit h in
/-- A form that is comparable with the standard form bounds the squares of the coordinates. -/
theorem sq_apply_le [DecidableEq ι] (h : IsComparable c H 1) (v : ι → ℝ) (i : ι) :
    v i ^ 2 ≤ c * (v ⬝ᵥ H *ᵥ v) :=
  .trans (by simpa using PosDef.one.sq_apply_le_inv_diag_mul_dotProduct_mulVec v i) (h.le v).2

/-- If `H` and `H'` are comparable with the factor `c`, then
`H'(v, v) ^ (-ε) ≤ c ^ ε H(v, v) ^ (-ε)` for `v ≠ 0` and `ε ≥ 0`. -/
theorem rpow_neg_le {v : ι → ℝ} (ne : v ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (v ⬝ᵥ H' *ᵥ v) ^ (-ε) ≤ c ^ ε * (v ⬝ᵥ H *ᵥ v) ^ (-ε) := by
  have pos : 0 < v ⬝ᵥ H *ᵥ v := h.left.dotProduct_mulVec_pos ne
  have hc := one_pos.trans_le h.one_le
  calc _ ≤ (c⁻¹ * (v ⬝ᵥ H *ᵥ v)) ^ (-ε) := Real.rpow_le_rpow_of_nonpos (by positivity)
        ((inv_mul_le_iff₀ hc).2 (h.le v).1) (neg_nonpos.2 hε)
    _ = _ := by rw [Real.mul_rpow (by positivity) pos.le, ← Real.rpow_neg_eq_inv_rpow, neg_neg]

/-- If `H` and `H'` are comparable with the factor `c`, then `c H' - H` is positive semidefinite. -/
theorem posSemidef : (c • H' - H).PosSemidef :=
  .of_dotProduct_mulVec_nonneg
    ((h.right.isHermitian.smul (.all c)).sub h.left.isHermitian) fun v ↦ by
    simpa [sub_mulVec, smul_mulVec] using (h.le v).1

/-- One half of the comparison of tensor products: the difference
`c c' H' ⊗ Q' - H ⊗ Q = (c H' - H) ⊗ c' Q' + H ⊗ (c' Q' - Q)` is positive semidefinite. -/
theorem kronecker_le (h' : IsComparable c' Q Q') (v : ι × κ → ℝ) :
    v ⬝ᵥ (H ⊗ₖ Q) *ᵥ v ≤ c * c' * (v ⬝ᵥ (H' ⊗ₖ Q') *ᵥ v) := by
  have pos := (h.posSemidef.kronecker (h'.right.posSemidef.smul h'.nonneg)).add
    (h.left.posSemidef.kronecker h'.posSemidef)
  have eq : (c • H' - H) ⊗ₖ (c' • Q') + H ⊗ₖ (c' • Q' - Q) = (c * c') • H' ⊗ₖ Q' - H ⊗ₖ Q := by
    ext
    simp
    ring
  simpa [eq, sub_mulVec, smul_mulVec] using pos.dotProduct_mulVec_nonneg v

/-- Tensor products of comparable forms are comparable, with the product of the factors. -/
protected theorem kronecker (h' : IsComparable c' Q Q') :
    IsComparable (c * c') (H ⊗ₖ Q) (H' ⊗ₖ Q') :=
  ⟨h.left.kronecker h'.left, h.right.kronecker h'.right,
    one_le_mul_of_one_le_of_one_le h.one_le h'.one_le, fun v ↦
      ⟨h.kronecker_le h' v, h.symm.kronecker_le h'.symm v⟩⟩

/-- The `r`-th tensor powers of forms that are comparable with the factor `c` are comparable with
the factor `c ^ r`. -/
protected theorem tensorPower [DecidableEq ι] (r : ℕ) :
    IsComparable (c ^ r) (H.tensorPower (Fin r)) (H'.tensorPower (Fin r)) := by
  induction r with
  | zero => simpa [piKronecker_zero] using refl .one le_rfl
  | succ r ih =>
    obtain ⟨A, -, basis, eq⟩ := exists_tensorPower_succ_eq_conj_kronecker ℝ ι r
    simpa only [eq, pow_succ'] using (h.kronecker ih).transpose_mul_mul_of_injective basis

/-! ### Comparison with the standard form -/

omit h in
/-- A change of basis near the identity changes a form little. Let `H` be comparable with the
standard form with the factor `c`, and let `c² tr (Nᵀ N) ≤ (η / 4)²` with `0 ≤ η ≤ 1`. Then
`(1 + N)ᵀ H (1 + N)` and `H` are comparable with the factor `1 + η`. -/
theorem transpose_one_add_mul_mul_of_trace_le [DecidableEq ι] (h : IsComparable c H 1)
    {N : Matrix ι ι ℝ} {η : ℝ} (hη : η ∈ Set.Icc 0 1)
    (small : c * (Nᵀ * N).trace * c ≤ (η / 4) ^ 2) :
    IsComparable (1 + η) ((1 + N)ᵀ * H * (1 + N)) H := by
  have hc := h.nonneg
  obtain ⟨hH, -, -, h⟩ := h
  have one_le : 1 ≤ 1 + η := by linarith [hη.1]
  set G := (1 + N)ᵀ * H * (1 + N)
  -- The form `G` is positive definite as soon as a multiple of it bounds `H`.
  suffices le : ∀ v, v ⬝ᵥ G *ᵥ v ≤ (1 + η) * (v ⬝ᵥ H *ᵥ v) ∧
      v ⬝ᵥ H *ᵥ v ≤ (1 + η) * (v ⬝ᵥ G *ᵥ v) by
    refine ⟨.of_dotProduct_mulVec_pos (isHermitian_conjTranspose_mul_mul _ hH.isHermitian)
      fun v ne ↦ ?_, hH, one_le, le⟩
    exact pos_of_mul_pos_right ((hH.dotProduct_mulVec_pos ne).trans_le (le v).2) (by positivity)
  intro v
  -- The vector `N v` is short, and Cauchy–Schwarz bounds the mixed term.
  have nonneg (w) : 0 ≤ w ⬝ᵥ H *ᵥ w := hH.posSemidef.dotProduct_mulVec_nonneg w
  have gram : (Nᵀ * N).PosSemidef := posSemidef_conjTranspose_mul_self N
  have short : N *ᵥ v ⬝ᵥ H *ᵥ N *ᵥ v ≤ (η / 4) ^ 2 * (v ⬝ᵥ H *ᵥ v) := by
    grw [(h _).1, ← dotProduct_transpose_mul_mul_mulVec, mul_one,
      PosDef.one.dotProduct_mulVec_le_trace_mul gram, (h v).2, ← small]
    · simp [mul_assoc]
    all_goals simp [nonneg, gram.trace_nonneg]
  have mixed : |v ⬝ᵥ H *ᵥ N *ᵥ v| ≤ η / 4 * (v ⬝ᵥ H *ᵥ v) := by
    refine abs_le_of_sq_le_sq ?_ (by bound [hη.1, nonneg v])
    grw [hH.posSemidef.dotProduct_mulVec_sq_le, short]
    exacts [le_of_eq (by ring), nonneg v]
  have symm : N *ᵥ v ⬝ᵥ H *ᵥ v = v ⬝ᵥ H *ᵥ N *ᵥ v := IsSymm.dotProduct_mulVec_comm hH.isHermitian
  simp only [G, dotProduct_transpose_mul_mul_mulVec, add_mulVec, one_mulVec, mulVec_add,
    add_dotProduct, dotProduct_add, symm]
  constructor <;>
    nlinarith [abs_le.1 mixed, mul_nonneg hη.1 (nonneg v), nonneg (N *ᵥ v), hη.1, hη.2]

end IsComparable

/-- The tensor powers of a positive definite real matrix are positive definite. -/
protected theorem PosDef.tensorPower [DecidableEq ι] (hH : H.PosDef) (r : ℕ) :
    (H.tensorPower (Fin r)).PosDef :=
  ((IsComparable.refl hH le_rfl).tensorPower r).left

/-- The squared length of a matrix `A`, as a map from the space of `H` to that of `H'`. -/
theorem PosDef.vec_dotProduct_kronecker [DecidableEq ι] (hH : H.PosDef) (A : Matrix ι ι ℝ) :
    vec A ⬝ᵥ (H⁻¹ ⊗ₖ H') *ᵥ vec A = (H⁻¹ * (Aᵀ * H' * A)).trace := by
  simp [kronecker_mulVec_vec, vec_dotProduct_vec, hH.inv.isHermitian.isSymm.eq, trace_mul_comm H⁻¹,
    mul_assoc]

/-- If the diagonal entries of a positive definite `n × n` matrix and of its inverse are at most
`c`, then it is comparable with the standard form with any factor `c' ≥ max (n c) 1`. -/
theorem PosDef.isComparable_one_of_diag_le_of_inv_diag_le [DecidableEq ι] (hH : H.PosDef)
    (le : ∀ i, H i i ≤ c) (inv_le : ∀ i, H⁻¹ i i ≤ c) (hc : Fintype.card ι * c ≤ c')
    (one_le : 1 ≤ c') : IsComparable c' H 1 := by
  have trace_le {A : Matrix ι ι ℝ} (le : ∀ i, A i i ≤ c) : A.trace ≤ c' :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ le i).trans (by simpa using hc)
  refine ⟨hH, .one, one_le, fun v ↦ ⟨?_, ?_⟩⟩
  · grw [PosDef.one.dotProduct_mulVec_le_trace_mul hH.posSemidef, inv_one, one_mul, trace_le le]
    exact PosSemidef.one.dotProduct_mulVec_nonneg v
  · grw [hH.dotProduct_mulVec_le_trace_mul .one, mul_one, trace_le inv_le]
    exact hH.posSemidef.dotProduct_mulVec_nonneg v

/-- If `H'` and `H''` are comparable and `aᵀ H' a = H` for an invertible integer matrix `a`, then
`H` and `aᵀ H'' a` are comparable with the same factor. -/
theorem IsComparable.of_gramCols_eq [DecidableEq ι] (h : IsComparable c H' H'') {a : GL ι ℤ}
    (isometry : H'.gramCols a.1 = H) : IsComparable c H (H''.gramCols a.1) :=
  isometry ▸ h.transpose_mul_mul_of_injective
    (mulVec_injective_of_isUnit (a.isUnit.map (Int.castRingHom ℝ).mapMatrix))

/-- A diagonal form with entries in `[1 / c, c]` is comparable with the standard form with the
factor `c`. -/
theorem isComparable_diagonal_one [DecidableEq ι] {d : ι → ℝ} (one_le : 1 ≤ c)
    (mem : ∀ i, d i ∈ Set.Icc c⁻¹ c) : IsComparable c (diagonal d) 1 := by
  have pos : 0 < c := one_pos.trans_le one_le
  refine ⟨.diagonal fun i ↦ (inv_pos.2 pos).trans_le (mem i).1, .one, one_le, fun v ↦ ?_⟩
  simp only [dotProduct, mulVec_diagonal, one_mulVec, Finset.mul_sum, mul_left_comm (v _), ← sq]
  constructor <;> refine Finset.sum_le_sum fun i _ ↦ ?_
  · grw [(mem i).2]
  · grw [← (mem i).1, mul_inv_cancel_left₀ pos.ne']

end Matrix

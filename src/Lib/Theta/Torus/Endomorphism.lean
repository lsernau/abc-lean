import Lib.LinearAlgebra.Denominator.Basic
import Lib.LinearAlgebra.Denominator.TraceProjection
import Lib.Theta.LineBundle.Family
import Lib.Theta.LineBundle.Schwarz
import Lib.Theta.Torus.Product

/-!
# Endomorphisms and projections of a principally polarised torus

This file draws consequences of the positivity of the Rosati involution. The torus of a point
`τ` of Siegel space is `ℝ^(2g) / ℤ^(2g)` with the complex structure `τ.complexStructure`, the matrix
of multiplication by `i`. Its endomorphisms are the integer matrices that commute with this matrix
(`endomorphismRing`), and the Rosati involution `q ↦ q†` is the adjoint for the standard symplectic
form.

A projection of level `n` (`IsProjection`) is an endomorphism `q` such that `q / n` is an orthogonal
projection. Every subtorus has one (Poincaré reducibility,
`isProjection_of_map_eq_smul_orthogonalProj`), so it is the identity component of the kernel of an
endomorphism (`exists_isComplexTorusHom_ker_eq`). The trace of `q` is positive unless `q = 0`
(`IsProjection.trace_pos`). As `q` lies between `0` and `n`, its entries are polynomially bounded in
`n` and the entries of the complex structure
(`IsProjection.natAbs_le_of_abs_complexStructure_le`). The form `tr (x y)` is nondegenerate on the
endomorphism ring, and on other rings that are closed under `†` and whose real span is stable under
conjugation by the complex structure (`eq_zero_of_forall_trace_mul_eq_zero`). The last two results
are used in `Lib.Abelian.Period`.

Reference: Birkenhake, Lange, Complex Abelian Varieties, 2nd ed., 2004 (Thm 5.3.7 for reducibility).
-/

open Matrix ProfiniteInt NumberField Module

noncomputable section

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s : ℕ}

/-! ### The endomorphism ring -/

variable (τ) in
/-- The endomorphism ring of the torus: its homomorphisms to itself, the integer matrices that
commute with the complex structure. -/
def endomorphismRing : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) where
  carrier := {r | IsComplexTorusHom τ.complexStructure τ.complexStructure r}
  mul_mem' := .mul
  one_mem' := isComplexTorusHom_one _
  add_mem' := .add
  zero_mem' := by simp [IsComplexTorusHom]
  neg_mem' hr := by simpa using hr.smul (-1)

/-! ### Projections -/

variable (τ) in
/-- The endomorphism `q` is a projection of level `n`: the quotient `q / n` is an orthogonal
projection for the polarisation. Such matrices describe the abelian subvarieties; an example is the
norm endomorphism of a subvariety of exponent `n`. -/
structure IsProjection (q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) (n : ℕ) : Prop where
  /-- The matrix `q` is an endomorphism of the complex torus. -/
  hom : IsComplexTorusHom τ.complexStructure τ.complexStructure q
  /-- The level is positive. -/
  pos : 0 < n
  /-- The Rosati involution fixes `q`. -/
  adjoint : q† = q
  /-- The quotient `q / n` is idempotent. -/
  mul_self : q * q = n • q

theorem isProjection_one : τ.IsProjection 1 1 :=
  ⟨isComplexTorusHom_one _, one_pos, symplecticAdjoint_one, by simp⟩

variable {q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} {n n' : ℕ} (hq : τ.IsProjection q n)
include hq

/-- If `q` is a projection of level `n`, so is its complement `n - q`. -/
theorem IsProjection.compl : τ.IsProjection (n • 1 - q) n :=
  ⟨((isComplexTorusHom_one _).smul n).sub hq.hom, hq.pos,
    by rw [map_sub, map_nsmul, symplecticAdjoint_one, hq.adjoint],
    by simp [mul_sub, sub_mul, hq.mul_self, smul_sub, -nsmul_eq_mul, -nsmul_one]⟩

/-- A projection `q` of level `n` annihilates the image of its complement `n - q`. -/
theorem IsProjection.mulVec_compl_mulVec (x : ι ⊕ ι → ℝ) :
    q.map (↑) *ᵥ (n • 1 - q).map (↑) *ᵥ x = 0 := by
  simp [← map_mul_intCast, mul_sub, hq.mul_self, -nsmul_eq_mul, -nsmul_one]

theorem IsProjection.nsmul (pos : 0 < n') : τ.IsProjection (n' • q) (n' * n) :=
  ⟨hq.hom.smul n', mul_pos pos hq.pos, by rw [map_nsmul, hq.adjoint],
    by rw [smul_mul_smul_comm, hq.mul_self, smul_smul, smul_smul, mul_right_comm]⟩

/-- A projection is positive semidefinite for the polarisation form `Q`, as `qᵀ Q q = n Q q`. -/
theorem IsProjection.posSemidef : (τ.polarizationForm * q.map ((↑) : ℤ → ℝ)).PosSemidef := by
  have pullback : (q.map ((↑) : ℤ → ℝ))ᵀ * τ.polarizationForm * q.map (↑) =
      (n : ℝ) • (τ.polarizationForm * q.map (↑)) := by
    rw [hq.hom.transpose_mul_polarizationForm, hq.adjoint, mul_assoc, ← map_mul_intCast,
      hq.mul_self, map_intCast_nsmul_eq_smul, mul_smul_comm]
  simpa [pullback, hq.pos.ne'] using
    (τ.posDef_polarizationForm.posSemidef.conjTranspose_mul_mul_same (q.map (↑))).smul
      (a := (n : ℝ)⁻¹) (by positivity)

/-- A nonzero projection `q` has positive trace, as `n tr q = tr (q q†)`. -/
theorem IsProjection.trace_pos (ne : q ≠ 0) : 0 < q.trace := by
  have pos : (0 : ℝ) < (q * q†).trace := by
    simpa [trace, Matrix.mul_apply] using τ.posDef_polarizationForm.trace_mul_adjoint_pos
      hq.hom.transpose_mul_polarizationForm (by simpa [← ext_iff] using ne)
  simpa [hq.adjoint, hq.mul_self, hq.pos, -nsmul_eq_mul] using pos

theorem IsProjection.trace_nonneg : 0 ≤ q.trace :=
  (eq_or_ne q 0).elim (by simp [·]) fun ne ↦ (hq.trace_pos ne).le

/-- The entries of a projection `q` are polynomially bounded in its level `n` and the entries of the
complex structure: if these are at most the term `σ s` of a growth scale, and `σ.dim s` bounds the
dimension, then the entries of `q` are at most `σ (s + 5)` in absolute value. -/
theorem IsProjection.natAbs_le_of_abs_complexStructure_le (card_le : Fintype.card ι ≤ σ.dim s)
    (entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ s) (n_le : n ≤ σ s) (i j) :
    (q i j).natAbs ≤ σ (s + 5) := by
  -- For the polarisation form `Q`, the matrix `M = Q q` lies between `0` and `n Q`. So its
  -- diagonal is small, and the diagonal of a semidefinite matrix bounds its entries.
  let Q := τ.polarizationForm
  let M := Q * q.map (↑)
  have semidef : M.PosSemidef := hq.posSemidef
  have M_le : ∀ a b, |M a b| ≤ σ (s + 1) := semidef.abs_apply_le fun a ↦ by
    have compl : M a a ≤ n * Q a a := by
      simpa [Matrix.map_sub, map_intCast_nsmul_eq_smul, mul_sub, -nsmul_eq_mul, -nsmul_one] using
        hq.compl.posSemidef.diag_nonneg (i := a)
    have form_le : Q a a ≤ σ s := le_of_abs_le (abs_polarizationForm_apply_le entry_le a a).1
    grw [compl, form_le]
    small
  have inv_le (a b) : |Q⁻¹ a b| ≤ σ s := (abs_polarizationForm_apply_le entry_le a b).2
  have := τ.posDef_polarizationForm.isUnit.invertible
  have eq : (q i j : ℝ) = (Q⁻¹ * M) i j := by simp [M, Q]
  rw [Int.natAbs_le_iff_abs_cast_le, eq, Matrix.mul_apply]
  small

omit hq

/-! ### Subtori -/

section Subtorus

variable {K : Submodule ℚ (ι ⊕ ι → ℚ)}
  (stable : ∀ x ∈ K.realSpan, τ.complexStructure *ᵥ x ∈ K.realSpan)
include stable

/-- The symplectic form `E` is nondegenerate on a rational subspace whose real span is a complex
subspace, because the polarisation form `E(i x, y) = E(x, -i y)` is positive definite. -/
theorem nondegenerateOn_J : (J ι ℚ).NondegenerateOn K := by
  have form : τ.polarizationForm = (-τ.complexStructure)ᵀ * (J ι ℚ).map (↑) := by
    rw [← Rat.coe_castHom, map_J]
    simp [transpose_complexStructure_mul_J, polarizationForm]
  -- So a vector that is orthogonal to `K` for `E` is orthogonal to `K` for the polarisation form.
  exact (τ.posDef_polarizationForm.sharesOrthogonalComplement form
    (by simpa [neg_mulVec] using stable)).nondegenerateOn

/-- **Poincaré reducibility.** Let `K` be a rational subspace whose real span is a complex subspace,
so that it defines a subtorus. Let `π` be the projection onto `K` that is orthogonal for the
symplectic form. Then an integer matrix `q = n π` with `n > 0` is a projection of level `n`. -/
theorem isProjection_of_map_eq_smul_orthogonalProj (pos : 0 < n)
    (eq : q.map (↑) = (n : ℚ) • (J ι ℚ).orthogonalProj K) : τ.IsProjection q n := by
  -- The projection `π` is complex linear, self-adjoint and idempotent, and `q / n` is `π`.
  set π := (J ι ℚ).orthogonalProj K
  have linear : Commute τ.complexStructure (π.map (↑)) :=
    map_orthogonalProj _ K ℝ ▸ commute_orthogonalProj_of_skew
      (by simpa using τ.transpose_complexStructure_mul_J) stable
  have adjoint : π† = π := symplecticAdjoint_eq_of_transpose_mul
    (transpose_orthogonalProj_mul (.inr (J_transpose ..)))
  have idempotent : π * π = π := isIdempotentElem_orthogonalProj ..
  have cast_inj := map_injective (m := ι ⊕ ι) (n := ι ⊕ ι) (Int.cast_injective (α := ℚ))
  refine ⟨?_, pos, cast_inj ?_, cast_inj ?_⟩
  · simpa only [IsComplexTorusHom, map_intCast_eq_smul_map eq] using (linear.smul_right _).eq
  · simp only [map_intCast_symplecticAdjoint, eq, map_smul, adjoint]
  · simp only [map_mul_intCast, map_intCast_nsmul_eq_smul, eq, smul_mul_smul, idempotent, smul_smul]

/-- A rational subspace whose real span is a complex subspace is the kernel of an endomorphism
acting on `ℚ^(2g)`. So every subtorus is the identity component of the kernel of an endomorphism. -/
theorem exists_isComplexTorusHom_ker_eq :
    ∃ φ, IsComplexTorusHom τ.complexStructure τ.complexStructure φ ∧
    LinearMap.ker (φ.map ((↑) : ℤ → ℚ)).mulVecLin = K := by
  -- Let `n` be the denominator of the projection `π` onto `K`. Then `n - n π` kills what `π` fixes.
  let π := (J ι ℚ).orthogonalProj K
  have hq : τ.IsProjection π.num π.den :=
    isProjection_of_map_eq_smul_orthogonalProj stable π.den_ne_zero.pos (map_num_eq_smul π)
  refine ⟨_, hq.compl.hom, Submodule.ext fun x ↦ ?_⟩
  calc _ ↔ π *ᵥ x = x := by
        simp [Matrix.map_sub, map_num_eq_smul, map_intCast_nsmul_eq_smul, sub_eq_zero, den_ne_zero,
          eq_comm, -nsmul_eq_mul, -nsmul_one]
    _ ↔ x ∈ K := (nondegenerateOn_J stable).orthogonalProj_eq_self_iff

end Subtorus

/-! ### The trace form -/

/-- For the complex structure `J`, the map `z ↦ J z J` sends endomorphisms to their real span: it
is `z ↦ -z` on them. -/
theorem mul_mul_mem_spanOver_endomorphismRing (z) (hz : z ∈ τ.endomorphismRing) :
    τ.complexStructure * z.map (↑) * τ.complexStructure ∈ spanOver ℤ ℝ τ.endomorphismRing := by
  rw [hz, mul_assoc, complexStructure_mul_self, mul_neg_one]
  exact neg_mem (Submodule.subset_span ⟨z, hz, rfl⟩)

/-- **The trace form is nondegenerate**, by the positivity of the Rosati involution. Let `J` be the
complex structure. Let a ring `C` of integer matrices, such as the endomorphism ring, be kept by
`z ↦ z†`, and let `z ↦ J z J` map it to its real span. Then `tr (x y)` is nondegenerate on `C`. -/
theorem eq_zero_of_forall_trace_mul_eq_zero {C : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)}
    (adjoint_mem : ∀ z ∈ C, z† ∈ C)
    (stable : ∀ z ∈ C, τ.complexStructure * z.map (↑) * τ.complexStructure ∈ spanOver ℤ ℝ C)
    (z) (hz : z ∈ C) (perp : ∀ w ∈ C, (z * w).trace = 0) : z = 0 := by_contra fun ne ↦ by
  -- The adjoint `b = -J z† J` of `z` for the polarisation form lies in the span of `C`.
  let Z : Matrix _ _ ℝ := z.map (↑)
  let b := -(τ.complexStructure * Z† * τ.complexStructure)
  have mem : b ∈ spanOver ℤ ℝ C :=
    neg_mem (by simpa only [map_intCast_symplecticAdjoint] using stable _ (adjoint_mem z hz))
  -- So `tr (z b)` is zero. But it is positive, as `z ≠ 0`.
  have zero : (Z * b).trace = 0 := by
    simpa using trace_mul_eq_of_mem_span (x := 0) (c := 0) (by simpa using perp) mem
  have pos : 0 < (Z * b).trace := τ.posDef_polarizationForm.trace_mul_adjoint_pos
    (τ.transpose_mul_polarizationForm τ Z) (by simpa [Z, ← ext_iff] using ne)
  exact pos.ne' zero

end SiegelSpace


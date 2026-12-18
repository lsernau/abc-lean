import Mathlib

/-!
# Matrices over an ultrametric ring

This file makes the square matrices over an ultrametric normed ring, such as `ℚ_p`, into an
ultrametric normed ring. The norm of a vector or a matrix is the largest norm of an entry. It is
submultiplicative because a sum is no larger than its largest term (`Matrix.norm_mul_le_mul`,
`Matrix.norm_mulVec_le_mul`). The instances are scoped in `Matrix.Norms.Elementwise`.

Users include `Lib.Padic.Exponential.Matrix` and `Lib.Hermitian.Adele.StrongApproximation`.
-/

namespace Matrix

open scoped Norms.Elementwise

variable {Λ ι κ μ : Type*} [NormedRing Λ] [Fintype ι] [Fintype κ] [Fintype μ]

variable [IsUltrametricDist Λ]

/-- Over an ultrametric ring the largest norm of an entry is submultiplicative. -/
theorem norm_mul_le_mul (A : Matrix ι κ Λ) (B : Matrix κ μ Λ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  (norm_le_iff (by positivity)).2 fun _ _ ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun _ _ ↦
      norm_mul_le_of_le A.norm_apply_le_norm B.norm_apply_le_norm

/-- Over an ultrametric ring, `‖A x‖ ≤ ‖A‖ ‖x‖`. -/
theorem norm_mulVec_le_mul (A : Matrix ι κ Λ) (x : κ → Λ) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa [← replicateCol_mulVec] using norm_mul_le_mul A (replicateCol Unit x)

namespace Norms.Elementwise

/-- The largest norm of an entry is an ultrametric norm on matrices over an ultrametric ring. -/
scoped instance isUltrametricDist : IsUltrametricDist (Matrix ι κ Λ) :=
  inferInstanceAs (IsUltrametricDist (ι → κ → Λ))

variable [DecidableEq ι]

/-- The square matrices over an ultrametric ring form a normed ring for the largest norm of an
entry. The topology and the uniform structure are those of the product. -/
noncomputable scoped instance normedRing : NormedRing (Matrix ι ι Λ) where
  __ := Matrix.instRing
  __ := (Matrix.normedAddCommGroup (m := ι) (n := ι) (α := Λ)).toMetricSpace.replaceUniformity
    (U := Matrix.instUniformSpace ..) rfl
  norm := Matrix.normedAddCommGroup.norm
  dist_eq := Matrix.normedAddCommGroup.dist_eq
  norm_mul_le := norm_mul_le_mul

/-- The square matrices over an ultrametric normed `K`-algebra form a normed `K`-algebra. -/
noncomputable scoped instance normedAlgebra {K : Type*} [NormedField K] [NormedAlgebra K Λ] :
    NormedAlgebra K (Matrix ι ι Λ) where
  norm_smul_le := Matrix.normedSpace.norm_smul_le

end Norms.Elementwise

end Matrix

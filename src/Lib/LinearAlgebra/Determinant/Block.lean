import Lib.LinearAlgebra.Determinant.Bounds

/-!
# Block triangular column operations

This file records how a determinant over a commutative ring changes under a block triangular column
operation. Multiply the first column by `a`, recombine the other columns by a square matrix `A`, and
add to them multiples of the original first column. The determinant is then multiplied by `a det A`
(`Matrix.det_of_cons_smul_add_vecMul`), because the operation is right multiplication by a block
triangular matrix with diagonal blocks `a` and `A`.

Users include `Lib.Derivation.Determinant` and `Lib.Complex.Holomorphic.Wronskian`.
-/

open Matrix

variable {R : Type*} [CommRing R]

/-- The matrix with first column `a x` and remaining columns `x bᵀ + M A` has determinant `a det A`
times that of the matrix with first column `x` and remaining columns `M`. -/
theorem Matrix.det_of_cons_smul_add_vecMul {N : ℕ} (x : Fin (N + 1) → R)
    (M : Fin (N + 1) → Fin N → R) (a : R) (b : Fin N → R) (A : Matrix (Fin N) (Fin N) R) :
    (of fun i => Fin.cons (x i * a) (x i • b + M i ᵥ* A) : Matrix _ (Fin (N + 1)) R).det =
      (of fun i => Fin.cons (x i) (M i) : Matrix _ (Fin (N + 1)) R).det * (a * A.det) := by
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    of (Fin.cons (Fin.cons a b) fun q => Fin.cons 0 (A q))
  have det_B : B.det = a * A.det := by
    have minor : B.submatrix Fin.succ Fin.succ = A := rfl
    simp [det_succ_column_zero, Fin.sum_univ_succ, minor, show B 0 0 = a from rfl,
      show ∀ q : Fin N, B q.succ 0 = 0 from fun _ => rfl]
  rw [← det_B, ← det_mul]
  congr 1
  ext i p
  cases p using Fin.cases <;> simp [B, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct]

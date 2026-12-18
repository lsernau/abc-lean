import Lib.InnerProduct.FrobeniusNorm
import Lib.LinearAlgebra.BaseChange.RealSpan
import Lib.LinearAlgebra.PositiveForm.Basic
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.Theta.SiegelSpace.Coordinates

/-!
# The Bergman metric of Siegel space

This file gives orthonormal coordinates for the invariant metric of Siegel space. A tangent vector
at a point `τ` with `Y = Im τ` is a complex symmetric matrix `B`, given by its entries on unordered
pairs of indices. Its *Bergman coordinates* (`bergmanCoord`) are the matrix `Y^{-1/2} B Y^{-1/2}`,
and its length is the Frobenius norm of this matrix.

The metric is used for its curvature (`Lib.Theta.SiegelSpace.BergmanCurvature`). The square root of
`Im τ` (`sqrtIm`) is also used in estimates for the derivatives of theta functions
(`Lib.Theta.Estimates.Wronskian`).

Reference: Siegel, Symplectic geometry, 1943.
-/

open Complex Matrix
open scoped ComplexOrder InnerProductSpace

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace SiegelSpace

variable (τ : SiegelSpace ι)

/-! ### The square root of the imaginary part -/

section Sqrt

open scoped MatrixOrder

/-- The positive definite square root of `Y = Im τ`, as a complex matrix. -/
def sqrtIm : Matrix ι ι ℂ := (CFC.sqrt τ.imPart).map ofReal

theorem sqrtIm_mul_self : τ.sqrtIm * τ.sqrtIm = τ.imPart.map ofReal := by
  rw [sqrtIm, ← map_ofReal_mul, CFC.sqrt_mul_sqrt_self τ.imPart τ.posDef_im.posSemidef.nonneg]

@[simp] theorem conjTranspose_sqrtIm : τ.sqrtImᴴ = τ.sqrtIm :=
  (CFC.sqrt_nonneg τ.imPart).posSemidef.isHermitian.map ofReal fun _ ↦ by simp

@[simp] theorem transpose_sqrtIm : τ.sqrtImᵀ = τ.sqrtIm :=
  IsSymm.map (CFC.sqrt_nonneg τ.imPart).posSemidef.isHermitian ofReal

open scoped Matrix.Norms.L2Operator in
theorem continuous_sqrtIm : Continuous (sqrtIm (ι := ι)) :=
  (CFC.continuousOn_sqrt.comp_continuous continuous_imPart
    fun τ ↦ τ.posDef_im.posSemidef.nonneg).matrix_map continuous_ofReal

end Sqrt

theorem norm_det_sqrtIm_sq : ‖τ.sqrtIm.det‖ ^ 2 = τ.imPart.det := by
  have det_ofReal : (τ.imPart.map ofReal).det = τ.imPart.det := (ofRealHom.map_det _).symm
  rw [← norm_pow, sq, ← det_mul, sqrtIm_mul_self, det_ofReal]
  exact Complex.norm_of_nonneg τ.posDef_im.det_pos.le

theorem det_sqrtIm_ne_zero : τ.sqrtIm.det ≠ 0 := by
  simpa using τ.norm_det_sqrtIm_sq.trans_ne τ.posDef_im.det_pos.ne'

instance : Invertible τ.sqrtIm := invertibleOfIsUnitDet _ τ.det_sqrtIm_ne_zero.isUnit

/-! ### The metric -/

/-- The Bergman coordinates `Y^{-1/2} B Y^{-1/2}` of a tangent vector `B` at `τ`, where `Y = Im τ`.
The Frobenius norm of this matrix is the length of `B` in Siegel's invariant metric, which is the
Bergman metric up to a constant factor. -/
def bergmanCoord : (Sym2 ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ :=
  .mulLeftRight ℂ (τ.sqrtIm⁻¹, τ.sqrtIm⁻¹) ∘ₗ ofSym2

theorem bergmanCoord_apply (B : Sym2 ι → ℂ) :
    τ.bergmanCoord B = τ.sqrtIm⁻¹ * ofSym2 B * τ.sqrtIm⁻¹ := rfl

theorem isSymm_bergmanCoord (B : Sym2 ι → ℂ) : (τ.bergmanCoord B).IsSymm := by
  simp [Matrix.IsSymm, bergmanCoord_apply, transpose_nonsing_inv, (isSymm_ofSym2 B).eq, mul_assoc]

theorem bergmanCoord_injective : Function.Injective τ.bergmanCoord := fun B B' eq ↦
  ofSym2_injective <| by
    simpa [bergmanCoord_apply, mul_assoc] using congr(τ.sqrtIm * $eq * τ.sqrtIm)

end SiegelSpace

end

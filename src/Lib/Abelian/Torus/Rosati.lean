import Lib.Abelian.Torus.Hom

/-!
# The Rosati involution

This file defines the Rosati involution of a principally polarized complex torus, and more generally
the adjoint of a homomorphism between two such tori, as an operation on matrices. With `J` the
standard symplectic matrix, the symplectic adjoint of a `2g' × 2g` matrix `φ` over any commutative
ring is `φ† = -J φᵀ J` (`symplecticAdjoint`).

Let `j` be the complex structure of a point of Siegel space (multiplication by `i` in the basis of
periods). As `j† = -j`, the adjoint of a homomorphism is a homomorphism. For the positive definite
polarization form `J j` the adjoint of a real matrix `a` is `-j a† j`
(`transpose_mul_polarizationForm`), which is `a†` for a homomorphism. So the involution is positive,
and only finitely many homomorphisms have a given norm (`finite_setOf_isComplexTorusHom_trace_eq`).
Adjoints are used in the theory of theta functions and of Galois conjugates of abelian varieties.

Reference: Mumford, Abelian Varieties, 1970, §§20-21; Gaudron, Rémond, Polarisations et isogénies,
2014, §2, Déf. 2.4 (the adjoint between two varieties).
-/

open Matrix

noncomputable section

namespace SiegelSpace

variable {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] {R : Type} [CommRing R]

/-- The adjoint `φ† = -J φᵀ J` of a matrix for the standard symplectic forms, as a linear map. On
the endomorphisms of a principally polarized torus it is the Rosati involution; for `2 × 2` matrices
it is the adjugate. -/
def symplecticAdjoint : Matrix (ι' ⊕ ι') (ι ⊕ ι) R →ₗ[R] Matrix (ι ⊕ ι) (ι' ⊕ ι') R where
  toFun φ := -J ι R * φᵀ * J ι' R
  map_add' _ _ := by rw [transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp

@[inherit_doc] scoped postfix:max "†" => symplecticAdjoint

section Algebra

variable (a : Matrix (ι ⊕ ι) (ι'' ⊕ ι'') R) (c : Matrix (ι' ⊕ ι') (ι ⊕ ι) R)

/-- The defining property of the adjoint: `E(x, c† y) = E(c x, y)` for the standard symplectic forms
`E`. -/
theorem J_mul_symplecticAdjoint : J ι R * c† = cᵀ * J ι' R := by
  simp [symplecticAdjoint, ← Matrix.mul_assoc, J_squared]

variable {c} in
/-- The adjoint `c†` is the only matrix `d` with `E(x, d y) = E(c x, y)` for the standard symplectic
forms `E`. -/
theorem symplecticAdjoint_eq_of_transpose_mul {d : Matrix (ι ⊕ ι) (ι' ⊕ ι') R}
    (adjoint : cᵀ * J ι' R = J ι R * d) : c† = d := by
  simpa [symplecticAdjoint, ← Matrix.mul_assoc, J_squared] using congr(-J ι R * $adjoint)

/-- The pull-back of the standard symplectic form along `c` is `E(x, c† c y)`. -/
theorem transpose_mul_neg_J_mul : cᵀ * -J ι' R * c = -J ι R * (c† * c) := by
  simp [← Matrix.mul_assoc, J_mul_symplecticAdjoint]

/-- The product `c† c` depends only on the pull-back of the standard symplectic form along `c`. -/
theorem symplecticAdjoint_mul_self : c† * c = -J ι R * (cᵀ * J ι' R * c) := by
  simp [symplecticAdjoint, Matrix.mul_assoc]

theorem symplecticAdjoint_symplecticAdjoint : c†† = c := by
  simp [symplecticAdjoint, Matrix.mul_assoc, J_squared, ← Matrix.mul_assoc (J ι' R) (J ι' R)]

theorem symplecticAdjoint_mul : (c * a)† = a† * c† := by
  simp [symplecticAdjoint, Matrix.mul_assoc, ← Matrix.mul_assoc (J ι R) (J ι R), J_squared]

theorem symplecticAdjoint_one : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R)† = 1 := by
  simp [symplecticAdjoint, J_squared]

theorem map_intCast_symplecticAdjoint (φ : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ) :
    φ†.map ((↑) : ℤ → R) = (φ.map (↑))† := by
  simp [symplecticAdjoint, Matrix.map_neg, map_mul_intCast, transpose_map, map_intCast_J]

/-- If `z` commutes with a symplectic matrix `γ`, so does `z†`. -/
theorem commute_symplecticAdjoint {γ : symplecticGroup ι R} {z} (hz : Commute γ.1 z) :
    Commute γ.1 z† := by
  -- Take adjoints in `γ z = z γ`. The adjoint `γ†` is, by definition, the inverse of `γ`.
  refine (Commute.units_inv_left_iff (u := (Submonoid.subtype _).toHomUnits γ)).1 ?_
  simpa only [symplecticAdjoint_mul] using! congr($hz.eq†).symm

end Algebra

/-! ### Adjoints of homomorphisms -/

variable (τ : SiegelSpace ι) (τ' : SiegelSpace ι')

/-- The complex structure is skew for the standard symplectic form. -/
theorem symplecticAdjoint_complexStructure : τ.complexStructure† = -τ.complexStructure :=
  symplecticAdjoint_eq_of_transpose_mul (by rw [transpose_complexStructure_mul_J, mul_neg])

/-- For the polarization forms of two points of Siegel space, with the complex structures `j` and
`j'`, the adjoint of a real matrix `a` is `-j a† j'`. -/
theorem transpose_mul_polarizationForm (a : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℝ) :
    aᵀ * τ'.polarizationForm =
      τ.polarizationForm * -(τ.complexStructure * a† * τ'.complexStructure) := by
  simp [polarizationForm, ← Matrix.mul_assoc, ← J_mul_symplecticAdjoint,
    mul_assoc _ τ.complexStructure, complexStructure_mul_self]

section Hom

variable {τ τ'} {φ : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ}
  (hφ : IsComplexTorusHom τ.complexStructure τ'.complexStructure φ)
include hφ

/-- The adjoint of a homomorphism between the tori of two points of Siegel space is a homomorphism
in the other direction. -/
theorem _root_.IsComplexTorusHom.symplecticAdjoint :
    IsComplexTorusHom τ'.complexStructure τ.complexStructure φ† := by
  -- Take adjoints in `j' φ = φ j`.
  simpa [IsComplexTorusHom, map_intCast_symplecticAdjoint, symplecticAdjoint_mul,
    symplecticAdjoint_complexStructure] using congr($hφ†).symm

/-- The adjoint of a homomorphism is also its adjoint for the polarization forms. -/
theorem _root_.IsComplexTorusHom.transpose_mul_polarizationForm :
    (φ.map ((↑) : ℤ → ℝ))ᵀ * τ'.polarizationForm = τ.polarizationForm * φ†.map ((↑) : ℤ → ℝ) := by
  rw [τ.transpose_mul_polarizationForm, ← map_intCast_symplecticAdjoint, hφ.symplecticAdjoint]
  simp [Matrix.mul_assoc, complexStructure_mul_self]

end Hom

/-- Only finitely many homomorphisms `φ` between the tori of two points of Siegel space have a given
squared norm `tr (φ† φ) = n`, as `√n` bounds their operator norm for the polarization forms. -/
theorem finite_setOf_isComplexTorusHom_trace_eq (n : ℤ) :
    {φ | IsComplexTorusHom τ.complexStructure τ'.complexStructure φ ∧
      (φ† * φ).trace = n}.Finite := by
  have posDef := τ'.posDef_polarizationForm
  refine (posDef.finite_setOf_int_form_mulVec_le τ.polarizationForm n).subset ?_
  rintro φ ⟨hφ, rfl⟩ v
  rw [trace_mul_comm]
  simpa [trace, Matrix.mul_apply] using τ.posDef_polarizationForm.form_mulVec_le_trace_mul
    posDef.posSemidef hφ.transpose_mul_polarizationForm v

end SiegelSpace

import Lib.LinearAlgebra.PositiveForm.Determinant
import Lib.Abelian.Torus.ComplexStructure
import Lib.Elimination.Tactic
import Lib.LinearAlgebra.Integral.Projection
import Lib.LinearAlgebra.Integral.IntegerMatrix
import Lib.LinearAlgebra.PositiveForm.IntegralVectors

/-!
# Complex tori in lattice coordinates

This file describes complex tori, their homomorphisms and their polarizations by matrices. A torus
is `ℝ^κ / ℤ^κ` with a complex structure, a real matrix `j` with `j² = -1`. A homomorphism is an
integer matrix that intertwines the complex structures (`IsComplexTorusHom`); a polarization is an
integral alternating matrix `E` with `jᵀ E` positive definite (`IsRiemannForm`). A quotient `ℂ^ι /
Λ` takes this form once a basis of `Λ` is chosen (`Lib.Abelian.Torus.Frame`).

The standard symplectic form is a Riemann form for every point of Siegel space
(`SiegelSpace.isRiemannForm_neg_J`). Theta functions and Siegel space as a Hermitian domain are
developed in this language.

Reference: Birkenhake, Lange, Complex Abelian Varieties, 2nd ed., 2004;
Mumford, Abelian Varieties, 1970.
-/

open Matrix

noncomputable section

/-! ### Homomorphisms and Riemann forms -/

section

variable {κ κ₂ κ₃ : Type} [Fintype κ] [Fintype κ₂] [Fintype κ₃]

/-- The integer matrix `φ` is a *homomorphism of complex tori*: it intertwines the complex
structures `j` of the source and `j₂` of the target. -/
def IsComplexTorusHom (j : Matrix κ κ ℝ) (j₂ : Matrix κ₂ κ₂ ℝ) (φ : Matrix κ₂ κ ℤ) : Prop :=
  j₂ * φ.map (Int.cast : ℤ → ℝ) = φ.map (Int.cast : ℤ → ℝ) * j

/-- `E` is a Riemann form, or polarization, of the complex torus `ℝ^κ / ℤ^κ` with the complex
structure `j`: the form `E(x, y) = xᵀ E y` is integral and alternating, and `E(j x, y)` is symmetric
and positive definite. We call `E(j x, y)` the symmetric form of `E`. -/
@[mk_iff] structure IsRiemannForm [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  /-- The form is alternating. -/
  transpose_eq : Eᵀ = -E
  /-- The form `E(j x, y)` is symmetric and positive definite. -/
  posDef : (jᵀ * E.map (Int.cast : ℤ → ℝ)).PosDef
  /-- The matrix `j` is a complex structure. -/
  mul_self : j * j = -1

variable {j : Matrix κ κ ℝ} {j₂ : Matrix κ₂ κ₂ ℝ} {j₃ : Matrix κ₃ κ₃ ℝ} {φ φ' : Matrix κ₂ κ ℤ}
  {ψ : Matrix κ₃ κ₂ ℤ}

theorem isComplexTorusHom_one [DecidableEq κ] (j : Matrix κ κ ℝ) : IsComplexTorusHom j j 1 := by
  simp [IsComplexTorusHom]

theorem IsComplexTorusHom.neg_complexStructure (hφ : IsComplexTorusHom j j₂ φ) :
    IsComplexTorusHom (-j) (-j₂) φ := by
  simpa [IsComplexTorusHom] using hφ

/-- A homomorphism that is both linear and antilinear is zero. -/
theorem IsComplexTorusHom.eq_zero_of_antilinear [DecidableEq κ₂] (linear : IsComplexTorusHom j j₂ φ)
    (antilinear : IsComplexTorusHom j (-j₂) φ) (mul_self : j₂ * j₂ = -1) : φ = 0 := by
  have zero : j₂ * φ.map ((↑) : ℤ → ℝ) = 0 := by
    simpa [Matrix.neg_mul, eq_neg_iff_add_eq_zero, ← two_smul ℝ] using linear.trans antilinear.symm
  refine map_injective (Int.cast_injective (α := ℝ)) ?_
  simpa [← Matrix.mul_assoc, mul_self] using congr(j₂ * $zero)

theorem IsComplexTorusHom.mul (hψ : IsComplexTorusHom j₂ j₃ ψ) (hφ : IsComplexTorusHom j j₂ φ) :
    IsComplexTorusHom j j₃ (ψ * φ) := by
  rw [IsComplexTorusHom, map_mul_intCast, ← Matrix.mul_assoc, hψ, Matrix.mul_assoc,
    hφ, Matrix.mul_assoc]

theorem IsComplexTorusHom.add (hφ : IsComplexTorusHom j j₂ φ) (hφ' : IsComplexTorusHom j j₂ φ') :
    IsComplexTorusHom j j₂ (φ + φ') := by
  rw [IsComplexTorusHom, Matrix.map_add _ Int.cast_add, Matrix.mul_add, Matrix.add_mul, hφ, hφ']

theorem IsComplexTorusHom.sub (hφ : IsComplexTorusHom j j₂ φ) (hφ' : IsComplexTorusHom j j₂ φ') :
    IsComplexTorusHom j j₂ (φ - φ') := by
  rw [IsComplexTorusHom, Matrix.map_sub _ Int.cast_sub, Matrix.mul_sub, Matrix.sub_mul, hφ, hφ']

theorem IsComplexTorusHom.smul (hφ : IsComplexTorusHom j j₂ φ) (n : ℤ) :
    IsComplexTorusHom j j₂ (n • φ) := by
  rw [IsComplexTorusHom, Matrix.map_smul _ _ (by simp), Matrix.mul_smul, Matrix.smul_mul, hφ]

theorem IsComplexTorusHom.sum_smul {α : Type} [Fintype α] {φ : α → Matrix κ₂ κ ℤ}
    (hφ : ∀ a, IsComplexTorusHom j j₂ (φ a)) (n : α → ℤ) :
    IsComplexTorusHom j j₂ (∑ a, n a • φ a) :=
  Finset.sum_induction _ _ (fun _ _ ↦ .add) (by simp [IsComplexTorusHom]) fun a _ ↦ (hφ a).smul _

/-- The kernel of a homomorphism on real vectors is a complex subspace. -/
theorem IsComplexTorusHom.mulVec_eq_zero (hφ : IsComplexTorusHom j j₂ φ) {w : κ → ℝ}
    (hw : φ.map (↑) *ᵥ w = 0) :
    φ.map (↑) *ᵥ j *ᵥ w = 0 := by
  rw [mulVec_mulVec, ← hφ, ← mulVec_mulVec, hw, mulVec_zero]

/-- If `ψ` and `ψ φ` are homomorphisms and `ψ` is injective on real vectors, then `φ` is a
homomorphism. -/
theorem IsComplexTorusHom.of_mul_left (hψ : IsComplexTorusHom j₂ j₃ ψ)
    (injective : Function.Injective (ψ.map (Int.cast : ℤ → ℝ)).mulVec)
    (hψφ : IsComplexTorusHom j j₃ (ψ * φ)) : IsComplexTorusHom j j₂ φ := by
  apply mul_left_cancel_of_mulVec_injective injective
  rw [← Matrix.mul_assoc, ← hψ]
  simpa only [IsComplexTorusHom, map_mul_intCast, Matrix.mul_assoc] using hψφ

/-- The inverse of an isomorphism of tori is a homomorphism. -/
theorem IsComplexTorusHom.of_mul_eq_one [DecidableEq κ] {j₂ : Matrix κ κ ℝ} {φ ψ : Matrix κ κ ℤ}
    (hφ : IsComplexTorusHom j j₂ φ) (inverse : φ * ψ = 1) : IsComplexTorusHom j₂ j ψ :=
  hφ.of_mul_left (bijective_mulVec_map_intCast (isUnit_det_of_right_inverse inverse).ne_zero).1
    (by simp [inverse, isComplexTorusHom_one])

/-- The adjugate of an isogeny is a homomorphism in the other direction. -/
theorem IsComplexTorusHom.adjugate [DecidableEq κ] {j₂ : Matrix κ κ ℝ} {φ : Matrix κ κ ℤ}
    (hφ : IsComplexTorusHom j j₂ φ) (det_ne : φ.det ≠ 0) : IsComplexTorusHom j₂ j φ.adjugate := by
  apply hφ.of_mul_left (bijective_mulVec_map_intCast det_ne).injective
  rw [mul_adjugate]
  exact (isComplexTorusHom_one j₂).smul _

/-- Pulling a form back along `ψ`, and then along `c` times the adjugate of `ψ`, multiplies it by
`(c det ψ)²`. -/
theorem Matrix.pullback_smul_adjugate_pullback [DecidableEq κ] (ψ E : Matrix κ κ ℤ) (c : ℤ) :
    (c • ψ.adjugate)ᵀ * (ψᵀ * E * ψ) * c • ψ.adjugate = (c * ψ.det).natAbs ^ 2 • E :=
  calc _ = (ψ * c • ψ.adjugate)ᵀ * E * (ψ * c • ψ.adjugate) := (pullback_mul ..).symm
    _ = (c * ψ.det) ^ 2 • E := by simp [mul_adjugate, smul_smul, sq, -zsmul_eq_mul, -zsmul_one]
    _ = _ := by rw [← Int.natAbs_sq, ← Nat.cast_pow, natCast_zsmul]

/-- A sublattice of finite index carries a complex structure that makes it an isogenous torus. -/
theorem exists_isComplexTorusHom_of_det_ne_zero [DecidableEq κ] (j : Matrix κ κ ℝ)
    {ψ : Matrix κ κ ℤ} (det_ne : ψ.det ≠ 0) : ∃ j₁, IsComplexTorusHom j₁ j ψ :=
  (isUnit_map_intCast ℝ det_ne).dvd

/-- The transpose of a homomorphism is a homomorphism between the dual tori. The dual of the torus
with the complex structure `j` has the complex structure `-jᵀ`. -/
theorem IsComplexTorusHom.transpose (hφ : IsComplexTorusHom j j₂ φ) :
    IsComplexTorusHom (-j₂ᵀ) (-jᵀ) φᵀ := by
  rw [IsComplexTorusHom, transpose_map, Matrix.neg_mul, Matrix.mul_neg,
    ← transpose_mul, ← transpose_mul,
    hφ]

/-- Passing from `E` to the form `E(j x, y)` commutes with pull-back along a homomorphism. -/
theorem IsComplexTorusHom.transpose_mul_map_transpose_mul_mul (hφ : IsComplexTorusHom j j₂ φ)
    (E : Matrix κ₂ κ₂ ℤ) :
    jᵀ * (φᵀ * E * φ).map Int.cast = (φ.map (Int.cast : ℤ → ℝ))ᵀ *
      (j₂ᵀ * E.map (Int.cast : ℤ → ℝ)) * φ.map (Int.cast : ℤ → ℝ) := by
  simp only [map_mul_intCast, transpose_map, ← Matrix.mul_assoc, ← transpose_mul]
  rw [hφ]

namespace IsRiemannForm

variable [DecidableEq κ] [DecidableEq κ₂] {E : Matrix κ κ ℤ} {E₂ : Matrix κ₂ κ₂ ℤ}

theorem det_ne_zero (hE : IsRiemannForm j E) : E.det ≠ 0 := fun zero ↦ by
  simpa [← Int.cast_det, zero] using hE.posDef.det_pos

/-- If the pull-back of a form along `ψ` is a Riemann form, then `ψ` is nonsingular. -/
theorem det_ne_zero_of_pullback {ψ : Matrix κ κ ℤ} (hE : IsRiemannForm j (ψᵀ * E * ψ)) :
    ψ.det ≠ 0 :=
  right_ne_zero_of_mul (det_mul _ ψ ▸ hE.det_ne_zero)

/-- A Riemann form is a homomorphism to the dual torus, whose complex structure is `-jᵀ`. -/
theorem isComplexTorusHom_dual (hE : IsRiemannForm j E) : IsComplexTorusHom j (-jᵀ) E := by
  have symm : (jᵀ * E.map (Int.cast : ℤ → ℝ))ᵀ = jᵀ * E.map Int.cast := hE.posDef.isHermitian
  rw [IsComplexTorusHom, Matrix.neg_mul, ← symm, transpose_mul, ← transpose_map, hE.transpose_eq]
  simp [Matrix.map_neg]

/-- The pull-back of a Riemann form along a homomorphism that is injective on real vectors is a
Riemann form. -/
theorem comap (hE : IsRiemannForm j₂ E₂) (hφ : IsComplexTorusHom j j₂ φ)
    (injective : Function.Injective (φ.map (Int.cast : ℤ → ℝ)).mulVec) :
    IsRiemannForm j (φᵀ * E₂ * φ) where
  transpose_eq := by simp [hE.transpose_eq, Matrix.mul_assoc]
  posDef := by
    rw [hφ.transpose_mul_map_transpose_mul_mul]
    exact hE.posDef.conjTranspose_mul_mul_same injective
  mul_self := mul_left_cancel_of_mulVec_injective injective <| calc
    φ.map ((↑) : ℤ → ℝ) * (j * j) = j₂ * j₂ * φ.map ((↑) : ℤ → ℝ) := by
      rw [← Matrix.mul_assoc, ← hφ, Matrix.mul_assoc, ← hφ, Matrix.mul_assoc]
    _ = _ := by simp [hE.mul_self]

/-- A form is a Riemann form if and only if a positive multiple of it is one. -/
theorem nsmul_iff {n : ℕ} (n_ne : n ≠ 0) : IsRiemannForm j (n • E) ↔ IsRiemannForm j E := by
  -- Cancel `n` in `n Eᵀ = -n E`; positive multiples keep positive definiteness.
  have scale {M : Matrix κ κ ℝ} : ((n : ℝ) • M).PosDef ↔ M.PosDef :=
    ⟨fun pos ↦ by simpa [n_ne] using pos.smul (a := (n : ℝ)⁻¹) (by positivity),
      (·.smul (by positivity))⟩
  simp only [isRiemannForm_iff, map_intCast_nsmul_eq_smul, Matrix.mul_smul, scale, transpose_smul,
    ← smul_neg, (smul_right_injective _ n_ne).eq_iff]

alias ⟨_, nsmul⟩ := nsmul_iff

/-- The form `-E` is a Riemann form of the complex conjugate torus. -/
protected theorem neg (hE : IsRiemannForm j E) : IsRiemannForm (-j) (-E) where
  transpose_eq := by simp [hE.transpose_eq]
  posDef := by simpa [Matrix.map_neg] using hE.posDef
  mul_self := by simp [hE.mul_self]

/-- The direct sum of two Riemann forms is a Riemann form of the product of the tori. -/
protected theorem fromBlocks (hE : IsRiemannForm j E) (hE₂ : IsRiemannForm j₂ E₂) :
    IsRiemannForm (fromBlocks j 0 0 j₂) (fromBlocks E 0 0 E₂) where
  transpose_eq := by simp [fromBlocks_transpose, fromBlocks_neg, hE.transpose_eq, hE₂.transpose_eq]
  posDef := by
    simpa [fromBlocks_transpose, fromBlocks_map, fromBlocks_multiply] using
      hE.posDef.fromBlocks_zero hE₂.posDef
  mul_self := by
    simp [fromBlocks_multiply, hE.mul_self, hE₂.mul_self, ← fromBlocks_one, fromBlocks_neg]

/-- A form `E` is a Riemann form if its pull-back along a homomorphism `ψ` between tori of the same
dimension is one. For `ψ` is then an isogeny, and its adjugate pulls the form back further to
`(det ψ)² E`. -/
theorem of_comap {ψ : Matrix κ κ ℤ} {j₁ : Matrix κ κ ℝ} (hψ : IsComplexTorusHom j₁ j ψ)
    (hE : IsRiemannForm j₁ (ψᵀ * E * ψ)) : IsRiemannForm j E :=
  have det_ne : ψ.det ≠ 0 := hE.det_ne_zero_of_pullback
  (nsmul_iff (by simpa)).1 <| pullback_smul_adjugate_pullback ψ E 1 ▸
    hE.comap ((hψ.adjugate det_ne).smul 1)
      (bijective_mulVec_map_intCast (by simp [det_adjugate, det_ne])).1

/-- **The dual polarization.** If `E C = n ≠ 0`, then `-C` is a Riemann form of the dual torus, as
`E` pulls it back to `n E`. -/
theorem dual (hE : IsRiemannForm j E) {C} {n : ℕ} (n_ne : n ≠ 0) (inverse : E * C = n • 1) :
    IsRiemannForm (-jᵀ) (-C) :=
  of_comap hE.isComplexTorusHom_dual (by simpa [hE.transpose_eq, inverse] using hE.nsmul n_ne)

end IsRiemannForm

open scoped Kronecker

/-- A multiplicative map of the entries commutes with the Kronecker product. -/
theorem Matrix.map_kronecker {R S κ μ κ' μ' : Type*} [Mul R] [Mul S] {f : R → S}
    (hf : ∀ a b, f (a * b) = f a * f b) (V : Matrix κ μ R) (V' : Matrix κ' μ' R) :
    (V ⊗ₖ V').map f = V.map f ⊗ₖ V'.map f :=
  ext fun _ _ ↦ hf _ _

/-- The direct sum `1 ⊗ E` of copies of a Riemann form `E` is a Riemann form of the corresponding
power of the torus. -/
theorem IsRiemannForm.one_kronecker [DecidableEq κ] {E : Matrix κ κ ℤ} (hE : IsRiemannForm j E)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsRiemannForm ((1 : Matrix ι ι ℝ) ⊗ₖ j) (1 ⊗ₖ E) where
  transpose_eq := by
    rw [← kroneckerMap_transpose, transpose_one, hE.transpose_eq, ← neg_one_smul ℤ E,
      kronecker_smul, neg_one_smul]
  posDef := by
    simpa [map_kronecker Int.cast_mul, ← kroneckerMap_transpose, ← mul_kronecker_mul] using
      PosDef.one.kronecker hE.posDef
  mul_self := by
    rw [← mul_kronecker_mul, hE.mul_self, ← neg_one_smul ℝ (1 : Matrix κ κ ℝ), kronecker_smul]
    simp

end

/-! ### The tori of the points of Siegel space -/

theorem Matrix.map_intCast_J {ι R : Type} [DecidableEq ι] [CommRing R] :
    (J ι ℤ).map (Int.cast : ℤ → R) = J ι R :=
  map_J ι (Int.castRingHom R)

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The standard symplectic form, with the matrix `-J`, is a Riemann form for every point of Siegel
space. -/
theorem isRiemannForm_neg_J (τ : SiegelSpace ι) : IsRiemannForm τ.complexStructure (-J ι ℤ) where
  transpose_eq := by rw [transpose_neg, J_transpose]
  posDef := by
    simpa [Matrix.map_neg, map_intCast_J, transpose_complexStructure_mul_J] using!
      τ.posDef_polarizationForm
  mul_self := τ.complexStructure_mul_self

/-- The matrix `γ` is a homomorphism from the torus of `τ` to that of `γ • τ`. -/
theorem isComplexTorusHom_smul (τ : SiegelSpace ι) (γ : symplecticGroup ι ℤ) :
    IsComplexTorusHom τ.complexStructure (γ • τ).complexStructure γ.1 :=
  τ.complexStructure_smul_mul γ

/-- If `γ ∈ Sp(2g, ℤ)` is a homomorphism from the torus of `τ` to that of `τ'`, then
`τ' = γ • τ`. -/
theorem eq_smul_of_isComplexTorusHom {τ τ' : SiegelSpace ι} {γ : symplecticGroup ι ℤ}
    (hγ : IsComplexTorusHom τ.complexStructure τ'.complexStructure γ.1) : τ' = γ • τ :=
  complexStructure_injective <|
    ((SymplecticGroup.isUnit γ).map (Int.castRingHom ℝ).mapMatrix).mul_right_cancel
      (Eq.trans hγ (τ.isComplexTorusHom_smul γ).symm)

end SiegelSpace

end

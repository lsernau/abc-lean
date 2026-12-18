import Lib.Group.Congruence
import Lib.LinearAlgebra.PositiveForm.IntegralVectors

/-!
# The Siegel upper half-space and theta functions with real characteristics

This file defines the Siegel upper half-space, the action of the symplectic group on it, and
Riemann's theta functions. The finite type `ι` has `g` elements, and `τ = X + i Y` is a symmetric
`g × g` matrix with `Y` positive definite. The map `(a, b) ↦ τ a + b` gives real coordinates on
`ℂ^g`, in which multiplication by `i` is a real matrix `J_τ`, the complex structure. We write `J`,
without index, for Mathlib's matrix `(0 -1; 1 0)`, and `E` for the standard symplectic form, the
bilinear form of `-J` (`Matrix.bilinForm`).

The form `E(J_τ x, y)` is symmetric and positive definite (`posDef_polarizationForm`), and every
complex structure with this property is `J_τ` for exactly one `τ` (`exists_complexStructure_eq`,
`complexStructure_injective`). So the symplectic group acts on Siegel space by conjugating `J_τ`.
The theta function `θ(τ; x; z)` with characteristic `x = (a, b)` is the classical one times
`exp(-πi a·b)`. Its values at `z = 0` for `x = c / M` are the theta nulls of level `M`
(`thetaNull`). The file also has the principal congruence subgroups of `Sp(2g, ℤ)`
(`congruenceSubgroup`) and the classes of characteristics modulo two (`ThetaChar.parity`). The
rest of `Lib.Theta` is built on these definitions.

Reference: Mumford, *Tata Lectures on Theta I*, 1983, Ch. II, §1; Igusa, *Theta Functions*, 1972.
-/

open Complex Matrix
open scoped Real

noncomputable section

variable {ι : Type} [Fintype ι]

variable (ι) in
/-- The Siegel upper half-space: symmetric complex matrices with positive definite imaginary part.
The point `τ` stands for the principally polarised torus `ℂ^g / (τ ℤ^g + ℤ^g)`. -/
@[ext]
structure SiegelSpace where
  /-- The period matrix. -/
  val : Matrix ι ι ℂ
  isSymm : val.IsSymm
  posDef_im : (val.map Complex.im).PosDef

/-! ### Real coordinates on a complex vector space -/

variable (ι) in
/-- The real basis of `ℂ^ι` whose coordinates are the imaginary parts and the real parts. -/
def Complex.imReBasis : Module.Basis (ι ⊕ ι) ℝ (ι → ℂ) := .ofEquivFun
  { toFun z := Sum.elim (im ∘ z) (re ∘ z)
    invFun x i := ⟨x (.inr i), x (.inl i)⟩
    map_add' := by simp [funext_iff]
    map_smul' := by simp [funext_iff]
    right_inv := Sum.elim_comp_inl_inr }

@[simp] theorem Complex.imReBasis_repr (z) :
    (imReBasis ι).repr z = Sum.elim (im ∘ z) (re ∘ z) := rfl

namespace LinearEquiv

variable [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V] (e : (ι → ℝ) ≃ₗ[ℝ] V)

/-- Multiplication by `i` in the coordinates `e`. -/
def complexStructure : Matrix ι ι ℝ :=
  (e.symm.conj ((LinearMap.lsmul ℂ V I).restrictScalars ℝ)).toMatrix'

/-- The coordinates `e` carry the matrix `e.complexStructure` to multiplication by `i`. -/
theorem apply_complexStructure_mulVec (x : ι → ℝ) : e (e.complexStructure *ᵥ x) = I • e x := by
  simp [complexStructure]

theorem complexStructure_mul_self : e.complexStructure * e.complexStructure = -1 := by
  refine ext_iff_mulVec.2 fun x => e.injective ?_
  simp [← mulVec_mulVec, apply_complexStructure_mulVec, smul_smul, neg_mulVec]

end LinearEquiv

/-! ### The bilinear form of an integer matrix -/

namespace Matrix

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {R : Type} [CommRing R] {E : Matrix κ κ ℤ}

open Classical in
/-- The bilinear form `E(x, y) = xᵀ E y` of an integer matrix `E` on vectors over `R`. This is
Mathlib's `Matrix.toBilin'` of the matrix over `R`, as an additive function of `E`. The standard
symplectic form is the case `E = -J` (`bilinForm_neg_J`). -/
def bilinForm : Matrix κ κ ℤ →+ LinearMap.BilinForm R (κ → R) :=
  toBilin'.toAddMonoidHom.comp (Int.castAddHom R).mapMatrix

theorem bilinForm_apply (x y : κ → R) : bilinForm E x y = x ⬝ᵥ E.map (↑) *ᵥ y := by
  simp [bilinForm, toBilin'_apply']

theorem bilinForm_transpose_mul_mul (φ : Matrix κ κ' ℤ) (x y : κ' → R) :
    bilinForm (φᵀ * E * φ) x y = bilinForm E (φ.map (↑) *ᵥ x) (φ.map (↑) *ᵥ y) := by
  simp only [bilinForm_apply, map_mul_intCast, transpose_map, ← mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose]

/-- The form of a skew-symmetric matrix is antisymmetric. -/
theorem bilinForm_swap (skew : Eᵀ = -E) (x y : κ → R) : bilinForm E x y = -bilinForm E y x := by
  rw [bilinForm_apply, dotProduct_mulVec, ← mulVec_transpose, ← transpose_map, skew,
    dotProduct_comm, ← bilinForm_apply]
  simp

/-- On integer vectors the form over `R` is the image of the one over `ℤ`. -/
theorem bilinForm_intCast (x y : κ → ℤ) :
    bilinForm E (Int.cast ∘ x : κ → R) (Int.cast ∘ y) = (bilinForm E x y : ℤ) := by
  simp [bilinForm_apply, dotProduct, mulVec]

/-- The form of `-J` is the standard symplectic form `E((a, b), (a', b')) = a·b' - b·a'`. -/
theorem bilinForm_neg_J [DecidableEq ι] (x y : ι ⊕ ι → R) :
    bilinForm (-J ι ℤ) x y = x ∘ .inl ⬝ᵥ y ∘ .inr - x ∘ .inr ⬝ᵥ y ∘ .inl := by
  simp [bilinForm_apply, J, dotProduct, mulVec, Matrix.one_apply, sub_eq_neg_add]

/-- Pairing with the row `t` of `-J` gives the coordinate `t`. -/
theorem bilinForm_neg_J_row [DecidableEq ι] (x : ι ⊕ ι → R) (t) :
    bilinForm (-J ι ℤ) x ((↑) ∘ (-J ι ℤ t)) = x t := by
  cases t <;> simp [bilinForm_apply, mulVec, J, dotProduct, Matrix.one_apply]

/-- To pull a form `F` back along `u v` is to pull it back along `u` and then along `v`. -/
theorem pullback_mul {μ : Type} (F : Matrix κ κ R) (u : Matrix κ κ' R) (v : Matrix κ' μ R) :
    (u * v)ᵀ * F * (u * v) = vᵀ * (uᵀ * F * u) * v := by
  simp only [transpose_mul, Matrix.mul_assoc]

end Matrix

/-! A similitude with multiplier `k` is a matrix `u` with `uᵀ J u = k J`. -/

section Similitude

variable [DecidableEq ι] {R : Type} [CommRing R] {u : Matrix (ι ⊕ ι) (ι ⊕ ι) R} {k : R}

/-- A ring homomorphism `f` carries a symplectic similitude with multiplier `k` to one with
multiplier `f k`. -/
theorem Matrix.similitude_map {S : Type} [CommRing S] (f : R →+* S)
    (similitude : uᵀ * J ι R * u = k • J ι R) :
    (u.map f)ᵀ * J ι S * u.map f = f k • J ι S := by
  rw [← map_J ι f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, similitude,
    map_smul' _ _ _ (map_mul f)]

end Similitude

namespace SiegelSpace

instance : TopologicalSpace (SiegelSpace ι) := .induced val inferInstance

/-! ### Real coordinates -/

section

variable (τ : SiegelSpace ι)

/-- The imaginary part `Y` of `τ = X + iY`. -/
def imPart : Matrix ι ι ℝ := τ.val.map Complex.im

end

variable [DecidableEq ι] (τ : SiegelSpace ι)

/-- The real period matrix `(Y 0; X 1)`. Its columns are the imaginary and real parts of the columns
of `(τ 1)`, which are a basis of the period lattice. -/
def realPeriodMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks τ.imPart 0 (τ.val.map re) 1

instance : Invertible τ.realPeriodMatrix :=
  (isUnit_fromBlocks_zero₁₂.2 ⟨τ.posDef_im.isUnit, isUnit_one⟩).invertible

/-- The real coordinates `(a, b) ↦ τ a + b` on `ℂ^ι`, in which the period lattice is `ℤ^ι × ℤ^ι`. On
imaginary and real parts the map is the real period matrix. -/
def periodMap : (ι ⊕ ι → ℝ) ≃ₗ[ℝ] (ι → ℂ) :=
  τ.realPeriodMatrix.toLinearEquiv' inferInstance ≪≫ₗ (imReBasis ι).equivFun.symm

/-- The point with the real coordinates `(a, b)` has the imaginary part `Y a` and the real part
`X a + b`. -/
theorem repr_periodMap (x : ι ⊕ ι → ℝ) :
    (imReBasis ι).repr (τ.periodMap x) = τ.realPeriodMatrix *ᵥ x :=
  (imReBasis ι).equivFun.apply_symm_apply _

/-- The point with the real coordinates `x = (a, b)` is `τ a + b`. -/
theorem periodMap_apply (x : ι ⊕ ι → ℝ) : τ.periodMap x =
    τ.val *ᵥ ofReal ∘ x ∘ .inl + ofReal ∘ x ∘ .inr :=
  (imReBasis ι).ext_elem <| by
    simp [↓repr_periodMap, realPeriodMatrix, imPart, mulVec, dotProduct, Matrix.one_apply]

/-- The symplectic form of `(a, b)` and `(a', b')` is `a·z' - a'·z`, where `z = τ a + b` and
`z' = τ a' + b'`, since `τ` is symmetric. -/
theorem bilinForm_neg_J_eq_periodMap (x y : ι ⊕ ι → ℝ) : (bilinForm (-J ι ℤ) x y : ℝ) =
    ofReal ∘ x ∘ .inl ⬝ᵥ τ.periodMap y - ofReal ∘ y ∘ .inl ⬝ᵥ τ.periodMap x := by
  rw [periodMap_apply, periodMap_apply, dotProduct_add, dotProduct_add,
    τ.isSymm.dotProduct_mulVec_comm]
  simp [↓bilinForm_neg_J, dotProduct, mul_comm (y _ : ℂ)]

/-- The real vector `(0, eⱼ)` is the complex unit vector `eⱼ`. -/
theorem periodMap_single (j : ι) : τ.periodMap (Pi.single (.inr j) 1) = Pi.single j 1 :=
  funext (by simp [periodMap_apply, mulVec, dotProduct, Pi.single_apply, apply_ite ofReal])

/-- The complex structure `J_τ` on `ℝ^ι × ℝ^ι`: multiplication by `i` read through `periodMap`. -/
def complexStructure : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := τ.periodMap.complexStructure

/-! ### The complex structure and the polarisation -/

/-- The period map carries the complex structure `J_τ` to multiplication by `i`. -/
theorem periodMap_complexStructure_mulVec (x : ι ⊕ ι → ℝ) :
    τ.periodMap (τ.complexStructure *ᵥ x) = I • τ.periodMap x :=
  τ.periodMap.apply_complexStructure_mulVec x

theorem complexStructure_mul_self : τ.complexStructure * τ.complexStructure = -1 :=
  τ.periodMap.complexStructure_mul_self

variable {τ} in
/-- **A real matrix that intertwines complex structures is complex linear.** Let `e` be real
coordinates on `ℂ^m`, and let the real matrix `φ` intertwine `J_τ` with the complex structure of
`e`. Then the image `e (φ x)` of `x = (a, b)` is a complex matrix times the point `τ a + b`. Its
column `j` is the image of `(0, eⱼ)`, which is the unit vector `eⱼ` of `ℂ^g`. -/
theorem eq_mulVec_periodMap_of_intertwines {κ m : Type} [Fintype κ] [DecidableEq κ]
    {e : (κ → ℝ) ≃ₗ[ℝ] (m → ℂ)} {φ : Matrix κ (ι ⊕ ι) ℝ}
    (hφ : e.complexStructure * φ = φ * τ.complexStructure) (x) :
    e (φ *ᵥ x) = (of fun k j ↦ e (φ *ᵥ Pi.single (.inr j) 1) k) *ᵥ τ.periodMap x := by
  -- The real linear map `L` given by `φ` commutes with `i`, so it is complex linear.
  let L := τ.periodMap.arrowCongr e φ.mulVecLin
  have hL (x) : e (φ *ᵥ x) = L (τ.periodMap x) := by simp [L]
  have map_I : ∀ z, L (I • z) = I • L z := τ.periodMap.surjective.forall.2 fun x ↦ by
    simp only [← LinearEquiv.apply_complexStructure_mulVec, ← hL, mulVec_mulVec, hφ,
      complexStructure]
  let L' : (ι → ℂ) →ₗ[ℂ] m → ℂ :=
    { L with map_smul' := fun ⟨a, b⟩ z ↦ by simp [mk_eq_add_mul_I, add_smul, mul_smul, map_I] }
  -- A complex linear map is multiplication by its matrix.
  simpa only [hL, periodMap_single] using! (L'.toMatrix'_mulVec _).symm

/-- On imaginary and real parts multiplication by `i` is the matrix `-J`, so the real period matrix
intertwines `J_τ` with `-J`. -/
theorem realPeriodMatrix_mul_complexStructure :
    τ.realPeriodMatrix * τ.complexStructure = -J ι ℝ * τ.realPeriodMatrix :=
  ext_iff_mulVec.2 fun x ↦ by
    simp [← mulVec_mulVec, ← repr_periodMap, periodMap_complexStructure_mulVec, J, neg_mulVec,
      fromBlocks_mulVec, funext_iff]

/-- The complex structure of `τ = X + i Y` is the block matrix
`(Y⁻¹ X, Y⁻¹; -(Y + X Y⁻¹ X), -X Y⁻¹)`. -/
theorem complexStructure_eq_fromBlocks {X Y : Matrix ι ι ℝ}
    (hX : τ.val.map re = X) (hY : τ.imPart = Y) :
    τ.complexStructure = fromBlocks (Y⁻¹ * X) Y⁻¹ (-(Y + X * Y⁻¹ * X)) (-(X * Y⁻¹)) := by
  -- Multiply by the inverse of the real period matrix.
  have : Invertible Y := hY ▸ τ.posDef_im.isUnit.invertible
  simpa [realPeriodMatrix, hX, hY, J, ← mul_assoc, fromBlocks_multiply, fromBlocks_neg, add_comm]
    using congr(fromBlocks Y⁻¹ 0 (-(X * Y⁻¹)) (1 : Matrix ι ι ℝ) *
      $τ.realPeriodMatrix_mul_complexStructure)

/-- The inverse of the real period matrix is an affine function of the complex structure: its
columns are the real coordinates `J_τ (0, eⱼ)` and `(0, eⱼ)` of the vectors `i eⱼ` and `eⱼ`. -/
theorem inv_realPeriodMatrix :
    τ.realPeriodMatrix⁻¹ = τ.complexStructure * fromBlocks 0 0 1 0 + fromBlocks 0 0 0 1 :=
  inv_eq_right_inv <| by
    rw [mul_add, ← mul_assoc, realPeriodMatrix_mul_complexStructure]
    simp [realPeriodMatrix, J, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add]

/-- The big period matrix: the `g × 2 g` matrix `(τ 1)`, whose columns are a basis of the period
lattice. -/
def bigPeriodMatrix : Matrix ι (ι ⊕ ι) ℂ := fromCols τ.val 1

/-- The period map is multiplication by the big period matrix `(τ 1)`. -/
theorem periodMap_eq (x : ι ⊕ ι → ℝ) : τ.periodMap x = τ.bigPeriodMatrix *ᵥ ofReal ∘ x := by
  simp [periodMap_apply, bigPeriodMatrix, fromCols_mulVec, Function.comp_def]

/-- The rows of `(τ 1)` are left eigenvectors of the complex structure `J_τ` for the eigenvalue
`i`. -/
theorem bigPeriodMatrix_mul_complexStructure :
    τ.bigPeriodMatrix * τ.complexStructure.map ofReal = I • τ.bigPeriodMatrix := by
  ext i j
  simpa [periodMap_eq, Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, apply_ite ofReal,
    -Fintype.sum_sum_type] using congrFun (τ.periodMap_complexStructure_mulVec (Pi.single j 1)) i

/-- The polarization form: the Gram matrix of the positive definite form `E(J_τ x, y)` on `ℝ^{2g}`,
for the standard symplectic form `E` and the complex structure `J_τ`. It is the flat metric of the
torus in real coordinates. -/
def polarizationForm : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := J ι ℝ * τ.complexStructure

/-- With `τ = X + i Y`, the polarization form of `(a, b)` and `(a', b')` is
`a Y a' + (X a + b) Y⁻¹ (X a' + b')`. -/
theorem polarizationForm_eq_conj_fromBlocks_imPart : τ.polarizationForm =
    (fromBlocks 1 0 (τ.val.map re) 1)ᵀ * fromBlocks τ.imPart 0 0 τ.imPart⁻¹ *
      fromBlocks 1 0 (τ.val.map re) 1 := by
  simp [polarizationForm, τ.complexStructure_eq_fromBlocks rfl rfl, J, fromBlocks_transpose,
    fromBlocks_multiply, (τ.isSymm.map re).eq, add_comm]

/-- **Riemann's bilinear relations**: the form `E(J_τ x, y)` is symmetric and positive definite. -/
theorem posDef_polarizationForm : τ.polarizationForm.PosDef := by
  rw [polarizationForm_eq_conj_fromBlocks_imPart]
  exact (τ.posDef_im.fromBlocks_zero τ.posDef_im.inv).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit (isUnit_fromBlocks_zero₁₂.2 ⟨isUnit_one, isUnit_one⟩))

/-- `J_τ` lies in the symplectic Lie algebra. -/
theorem transpose_complexStructure_mul_J :
    τ.complexStructureᵀ * J ι ℝ = -(J ι ℝ * τ.complexStructure) := by
  have symm : τ.polarizationFormᵀ = τ.polarizationForm := τ.posDef_polarizationForm.isHermitian
  simpa [polarizationForm, J_transpose, neg_eq_iff_eq_neg] using symm

/-- **Siegel space consists of the positive complex structures**: every real matrix `j` with
`j² = -1` for which `J j` is symmetric and positive semidefinite is the complex structure of some
`τ`. -/
theorem exists_complexStructure_eq {j : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (nonneg : (J ι ℝ * j).PosSemidef)
    (square : j * j = -1) : ∃ τ : SiegelSpace ι, τ.complexStructure = j := by
  -- The form is invertible, so definite.
  have posDef : (J ι ℝ * j).PosDef := nonneg.posDef_iff_isUnit.2 <|
    .of_mul_eq_one (j * J ι ℝ) (by simp [mul_assoc, ← mul_assoc j, square, J_squared])
  -- For `j = (C D; A B)` take `τ = D⁻¹ C + i D⁻¹`.
  obtain ⟨C, D, A, B, rfl⟩ : ∃ C D A B, j = fromBlocks C D A B :=
    ⟨_, _, _, _, (fromBlocks_toBlocks j).symm⟩
  replace posDef : (fromBlocks (-A) (-B) C D).PosDef := by
    simpa [J, fromBlocks_multiply] using posDef
  have hD : D.PosDef := posDef.submatrix Sum.inr_injective
  have := hD.isUnit.invertible
  obtain ⟨-, -, symm : Cᵀ = -B, -⟩ := isHermitian_fromBlocks_iff.1 posDef.isHermitian
  obtain ⟨left, right, -⟩ : C * C + D * A = -1 ∧ C * D + D * B = 0 ∧ _ := by
    simpa only [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero,
      fromBlocks_inj] using square
  obtain rfl : A = -(D⁻¹ + D⁻¹ * C * C) := by
    simpa [mul_add, mul_assoc, sub_eq_neg_add] using congr(D⁻¹ * $(eq_sub_of_add_eq' left))
  obtain rfl : B = -(D⁻¹ * C * D) := by
    simpa [mul_assoc] using congr(D⁻¹ * $(eq_neg_of_add_eq_zero_right right))
  have symmY : D⁻¹.IsSymm := hD.inv.isHermitian
  have symmX : (D⁻¹ * C).IsSymm := by simp [Matrix.IsSymm, symmY.eq, symm]
  let τ : SiegelSpace ι :=
    { val := .of fun i k ↦ ⟨(D⁻¹ * C) i k, D⁻¹ i k⟩
      isSymm := .ext fun i k ↦ Complex.ext (symmX.apply i k) (symmY.apply i k)
      posDef_im := hD.inv }
  exact ⟨τ, by simp [τ.complexStructure_eq_fromBlocks (X := D⁻¹ * C) (Y := D⁻¹) rfl rfl, mul_assoc]⟩

/-- **Descent of a complex structure.** Let `j` be a complex structure on `ℝ^κ`, and let `R` map
`ℝ^κ` onto `ℝ^{2g}`. If the form `E(R j y, R x)`, with the matrix `Rᵀ J R j`, is symmetric and
positive semidefinite, then `R` intertwines `j` with the complex structure of some `τ`. -/
theorem exists_complexStructure_mul_eq {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}
    (mul_self : j * j = -1) {R : Matrix (ι ⊕ ι) κ ℝ} (onto : R.mulVec.Surjective)
    (nonneg : (Rᵀ * J ι ℝ * R * j).PosSemidef) :
    ∃ τ : SiegelSpace ι, τ.complexStructure * R = R * j := by
  -- Let `R S = 1`, let `G` be the matrix of the form, and push `j` forward to `j' = R j S`.
  obtain ⟨S, inverse⟩ := mulVec_surjective_iff_exists_right_inverse.1 onto
  set G := Rᵀ * J ι ℝ * R * j
  let j' := R * j * S
  have cancel : Sᵀ * G = J ι ℝ * (R * j) := by
    simp [G, ← Matrix.mul_assoc, ← transpose_mul, inverse]
  -- The form `J j'` is the pull-back `Sᵀ G S` of `G` along `S`, so it is semidefinite.
  have semidef : (J ι ℝ * j').PosSemidef := by
    simpa [cancel, j', ← Matrix.mul_assoc] using nonneg.conjTranspose_mul_mul_same S
  -- The matrix `G` is symmetric, so it ends in `R` and is fixed by `S R`.
  have symm : jᵀ * Rᵀ * -J ι ℝ * R = G := by
    simpa [G, J_transpose, Matrix.mul_assoc] using nonneg.isHermitian.eq
  have fixed : G * S * R = G := by rw [← symm, Matrix.mul_assoc _ R, inverse, Matrix.mul_one]
  -- So `J j' R = J R j`, and `J` cancels, having the inverse `-J`.
  have hom : j' * R = R * j := mul_right_injective_of_inv (-J ι ℝ) _ (by simp [J_squared]) <|
    calc J ι ℝ * (j' * R) = Sᵀ * (G * S * R) := by simp only [j', ← Matrix.mul_assoc, cancel]
      _ = J ι ℝ * (R * j) := by rw [fixed, cancel]
  have square : j' * j' = -1 :=
    calc j' * j' = R * (j * j) * S := by simp only [j', ← Matrix.mul_assoc, hom]
      _ = -1 := by simp [mul_self, inverse]
  obtain ⟨τ, hτ : τ.complexStructure = j'⟩ := exists_complexStructure_eq semidef square
  exact ⟨τ, by rw [hτ, hom]⟩

/-- A point of Siegel space is determined by its complex structure. -/
theorem complexStructure_injective : Function.Injective (complexStructure : SiegelSpace ι → _) := by
  intro τ τ' eq
  have parts : τ.realPeriodMatrix = τ'.realPeriodMatrix :=
    inv_inj (by simp only [inv_realPeriodMatrix, eq]) (isUnit_det_of_invertible _)
  ext a b : 2
  exact Complex.ext congr($parts (.inr a) (.inl b)) congr($parts (.inl a) (.inl b))

/-! ### The action of the symplectic group -/

/-- A symplectic matrix is invertible. -/
theorem _root_.SymplecticGroup.isUnit {R : Type} [CommRing R] (γ : symplecticGroup ι R) :
    IsUnit γ.1 :=
  (Group.isUnit γ).map (Submonoid.subtype _)

variable {k : Type} [CommRing k] [Algebra k ℝ] (γ : symplecticGroup ι k)

/-- A symplectic matrix `γ` intertwines `J_τ` with the complex structure of some point of Siegel
space. The entries of `γ` lie in a ring `k` that maps to `ℝ`, such as `ℤ` or `ℝ`. -/
theorem exists_complexStructure_mul_eq_mul : ∃ τ' : SiegelSpace ι,
    τ'.complexStructure * γ.1.map (algebraMap k ℝ) =
      γ.1.map (algebraMap k ℝ) * τ.complexStructure := by
  set G := γ.1.map (algebraMap k ℝ)
  have mem : G ∈ symplecticGroup ι ℝ := SymplecticGroup.map_mem γ.2 _
  -- As `γ` preserves `E`, the form `E(γ J_τ y, γ x)` is the polarization form, so is positive.
  have form : τ.polarizationForm = Gᵀ * J ι ℝ * G * τ.complexStructure := by
    rw [SymplecticGroup.mem_iff'.1 mem, polarizationForm]
  exact exists_complexStructure_mul_eq τ.complexStructure_mul_self
    (mulVec_surjective_iff_isUnit.2 (SymplecticGroup.isUnit ⟨G, mem⟩))
    (form ▸ τ.posDef_polarizationForm.posSemidef)

/-- The symplectic group over a ring that maps to `ℝ` acts on the complex structures by
conjugation. So `γ = (A B; C D)` takes `τ` to `(D τ - C) (A - B τ)⁻¹`, which is Siegel's action of
the inverse transpose of `γ`; `(1 1; 0 1)` takes `τ` to `τ / (1 - τ)`. Up to this twist it is the
analogue of Mathlib's `UpperHalfPlane.SLAction`. -/
instance : SMul (symplecticGroup ι k) (SiegelSpace ι) :=
  ⟨fun γ τ => (τ.exists_complexStructure_mul_eq_mul γ).choose⟩

/-- The matrix `γ` intertwines the complex structures of `τ` and `γ τ`. -/
theorem complexStructure_smul_mul : (γ • τ).complexStructure * γ.1.map (algebraMap k ℝ) =
    γ.1.map (algebraMap k ℝ) * τ.complexStructure :=
  (τ.exists_complexStructure_mul_eq_mul γ).choose_spec

/-- The complex structure of `γ τ` is `γ J_τ γ⁻¹`. -/
theorem complexStructure_smul : (γ • τ).complexStructure =
    γ.1.map (algebraMap k ℝ) * τ.complexStructure * γ⁻¹.1.map (algebraMap k ℝ) := by
  simp [← complexStructure_smul_mul, mul_assoc, ← Matrix.map_mul, ← Submonoid.coe_mul]

instance : MulAction (symplecticGroup ι k) (SiegelSpace ι) where
  one_smul _ := complexStructure_injective (by simp [complexStructure_smul])
  mul_smul _ _ _ := complexStructure_injective (by simp [complexStructure_smul, mul_assoc])

/-- The matrix `γ` is an isometry from the polarization form of `τ` to that of `γ τ`. -/
theorem polarizationForm_smul :
    (γ.1.map (algebraMap k ℝ))ᵀ * (γ • τ).polarizationForm * γ.1.map (algebraMap k ℝ) =
      τ.polarizationForm := by
  simp only [polarizationForm, mul_assoc, complexStructure_smul_mul]
  rw [← mul_assoc, ← mul_assoc, SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem γ.2 _)]

/-- For real `γ` the polarization form of `γ⁻¹ τ` is the pull-back under `γ` of that of `τ`. -/
theorem polarizationForm_inv_smul (γ : symplecticGroup ι ℝ) : (γ⁻¹ • τ).polarizationForm =
    γ.1ᵀ * τ.polarizationForm * γ.1 := by
  simpa using ((γ⁻¹ • τ).polarizationForm_smul γ).symm

/-- The tangent map of `γ = (A B; C D)`: the matrix `(γτ) B + D` of the automorphism of `ℂ^g` that
is `γ` in the real coordinates of `τ` and `γ τ`. For integral `γ` it induces the isomorphism from
the torus of `τ` to that of `γ τ`. -/
def tangentMap : Matrix ι ι ℂ :=
  ((γ • τ).bigPeriodMatrix * (γ.1.map (algebraMap k ℝ)).map ofReal).toCols₂

/-- The period maps of `τ` and `γ τ` carry the action of `γ` on `ℝ^{2g}` to that of its tangent map
on `ℂ^g`. -/
theorem periodMap_smul (x : ι ⊕ ι → ℝ) : (γ • τ).periodMap (γ.1.map (algebraMap k ℝ) *ᵥ x) =
    τ.tangentMap γ *ᵥ τ.periodMap x := by
  -- The columns of the tangent map are the images of the vectors `(0, eⱼ)`.
  simpa only [periodMap_eq, mulVec_single_one] using!
    eq_mulVec_periodMap_of_intertwines (τ.complexStructure_smul_mul γ) x

/-- The big period matrices of `τ` and `γ τ` satisfy `(γτ 1) γ = R (τ 1)`, where `R` is the tangent
map of `γ`. -/
theorem bigPeriodMatrix_smul : (γ • τ).bigPeriodMatrix * (γ.1.map (algebraMap k ℝ)).map ofReal =
    τ.tangentMap γ * τ.bigPeriodMatrix := by
  -- Read `periodMap_smul` at the unit vectors.
  ext i j
  simpa [periodMap_eq, Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, apply_ite ofReal,
    -Fintype.sum_sum_type] using congrFun (τ.periodMap_smul γ (Pi.single j 1)) i

/-! ### Theta functions -/

/-- The term of index `u = n + a` of the theta series with characteristic `x = (a, b)`, namely
`exp(πi (u·τu + 2 u·(z + b) - a·b))`. -/
def thetaTerm (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (n : ι → ℤ) : ℂ :=
  let a : ι → ℂ := fun j => x (.inl j)
  let b : ι → ℂ := fun j => x (.inr j)
  let u : ι → ℂ := fun j => n j + a j
  exp (π * I * (u ⬝ᵥ τ.val *ᵥ u + 2 * (u ⬝ᵥ (z + b)) - a ⬝ᵥ b))

/-- The theta function with real characteristic `x = (a, b)`:
`θ(τ; x; z) = e(-a·b/2) ∑_{u ∈ ℤ^ι + a} e(u·τu/2 + u·(z + b))`, `e(t) = exp(2πi t)`. -/
def theta (x : ι ⊕ ι → ℝ) (z : ι → ℂ) : ℂ := ∑' n, τ.thetaTerm x z n

omit [DecidableEq ι] in
/-- In genus zero the theta series has the single term `1`. -/
theorem theta_eq_one [IsEmpty ι] (x : ι ⊕ ι → ℝ) (z : ι → ℂ) : τ.theta x z = 1 := by
  simp [theta, thetaTerm]

end SiegelSpace

/-! ### Congruence subgroups -/

namespace Matrix.symplecticGroup

variable [DecidableEq ι]

variable (ι) in
/-- The principal congruence subgroup of level `N`: the integral symplectic matrices congruent to
`1` modulo `N`. -/
abbrev congruenceSubgroup (N : ℕ) : Subgroup (symplecticGroup ι ℤ) :=
  (symplecticGroup ι ℤ).subtype.congruenceSubgroup N

end Matrix.symplecticGroup

/-! ### Theta functions of level `M` -/

variable (ι) in
/-- The characteristics of level `M`: a vector `c` in `(ℤ/M)^{2g}` stands for the theta
characteristic `c / M`. -/
abbrev ThetaChar (M : ℕ) : Type := ι ⊕ ι → ZMod M

/-- The real characteristic `c / M` with entries in `[0, 1)`. -/
def ThetaChar.toReal {M : ℕ} (c : ThetaChar ι M) : ι ⊕ ι → ℝ := fun s => (c s).val / M

namespace SiegelSpace

variable (τ : SiegelSpace ι) (M : ℕ)

/-- The theta nulls, or theta constants, of level `M`: the values `θ(τ; c/M; 0)`. -/
def thetaNull (c : ThetaChar ι M) : ℂ := τ.theta c.toReal 0

end SiegelSpace

/-! ### Characteristics modulo two

A product of theta nulls with a factor of level `4` from each class of characteristics modulo `2` is
a cusp form. On the closure of the image of Siegel space, the common zeros of these products are
the boundary. -/

variable {M N : ℕ}

/-- The primitive root of unity `ζ = exp(2πi / 2M²)`; the Fourier coefficients of the theta nulls of
level `M` lie in `ℤ[ζ]`. -/
def thetaRootOfUnity (M : ℕ) : ℂ := cexp (2 * π * I / (2 * M ^ 2 : ℕ))

/-- The root of unity of level `M` has order exactly `2 M²`. -/
theorem isPrimitiveRoot_thetaRootOfUnity [NeZero M] :
    IsPrimitiveRoot (thetaRootOfUnity M) (2 * M ^ 2) :=
  Complex.isPrimitiveRoot_exp _ (NeZero.ne _)

namespace ThetaChar

/-- The parity class of a characteristic of even level: its class modulo `2`, a vector in
`(ℤ/2)^{2g}`. This is not the classical sign, even or odd, of a characteristic. -/
def parity (c : ThetaChar ι M) : ThetaChar ι 2 := ZMod.cast ∘ c

/-- The characteristic `c / N` written with denominator `M`, for `N ∣ M`. -/
def raiseLevel (M : ℕ) (c : ThetaChar ι N) : ThetaChar ι M := fun s => ((c s).val * (M / N) : ℕ)

omit [Fintype ι] in
/-- Passing to a multiple of the level does not change the real characteristic `c / N`. -/
theorem toReal_raiseLevel [NeZero M] (dvd : N ∣ M) (c : ThetaChar ι N) :
    (c.raiseLevel M).toReal = c.toReal := by
  obtain ⟨k, rfl⟩ := dvd
  obtain ⟨N_ne, k_ne⟩ := mul_ne_zero_iff.1 (NeZero.ne (N * k))
  have : NeZero N := ⟨N_ne⟩
  ext s
  have lt : (c s).val * k < N * k := Nat.mul_lt_mul_of_pos_right (c s).val_lt k_ne.bot_lt
  rw [toReal, toReal, raiseLevel, k.mul_div_cancel_left N_ne.bot_lt, ZMod.val_natCast_of_lt lt]
  simp [field, -ZMod.natCast_val]

end ThetaChar

variable (ι M) in
/-- The sets of characteristics of level `M` that contain, for each class modulo `2`, a
characteristic of level `4` in that class, written with denominator `M`. For `4 ∣ M` the product of
the theta nulls over such a set is a cusp form. -/
def cuspSupports : Set (Finset (ThetaChar ι M)) :=
  {T | ∀ s, ∃ c : ThetaChar ι 4, c.parity = s ∧ c.raiseLevel M ∈ T}

/-- A property holds on all of some set in `cuspSupports` if and only if each class modulo `2`
contains a characteristic of level `4` that has it, when written with denominator `M`. -/
theorem exists_mem_cuspSupports_iff [NeZero M] {P : ThetaChar ι M → Prop} :
    (∃ T ∈ cuspSupports ι M, ∀ c ∈ T, P c) ↔
    ∀ s, ∃ c : ThetaChar ι 4, c.parity = s ∧ P (c.raiseLevel M) := by
  classical
  exact ⟨fun ⟨T, meets, hT⟩ s => (meets s).imp fun _ => .imp_right (hT _),
    fun hP => ⟨.filter P .univ, by simpa [cuspSupports], by simp⟩⟩

end

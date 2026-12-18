import Lib.Analysis.Normed.Auerbach
import Lib.GeometryOfNumbers.Reduction
import Lib.Theta.Transformation.ConstantBound

/-!
# Siegel reduction

This file moves a point `τ` of Siegel space of genus `g` into a good position by `Sp(2g, ℤ)`. Call
`τ` *reduced* (`IsReduced`) if the entries of `Re τ` lie in `[-1/2, 1/2]` and the form `Im τ` is
bounded below by a positive constant that depends only on `g`; this is weaker than Siegel-reduced.

Every orbit contains a reduced point (`exists_isReduced_smul`): make `det Im τ` almost maximal on
the orbit, reduce the quadratic form `Im τ`, and subtract an integer matrix. At a reduced point the
entries of the complex structure are bounded linearly in `det Im τ`
(`IsReduced.abs_complexStructure_le`). Reduced points are used in the estimates for theta constants.

Reference: Siegel, Symplectic geometry, 1943; Igusa, Theta Functions, 1972, V.4 (as cited in Pazuki,
Theta height and Faltings height, 2012, §2.1).
-/

open Complex Matrix

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace SiegelSpace

/-- A reduced point of Siegel space: the entries of the real part lie in `[-1/2, 1/2]`, and the
imaginary part is bounded below by a constant that depends only on the genus. This is weaker than
lying in Siegel's fundamental domain, and suffices for estimates of theta functions. -/
structure IsReduced (τ : SiegelSpace ι) : Prop where
  /-- The entries of `Re τ` lie in `[-1/2, 1/2]`. -/
  abs_re_le : ∀ i j, |(τ.val i j).re| ≤ 1 / 2
  /-- The eigenvalues of `Im τ` are at least `1 / (2 reductionConstant g)`. -/
  dotProduct_le : ∀ v, v ⬝ᵥ v ≤ 2 * reductionConstant (Fintype.card ι) * (v ⬝ᵥ τ.imPart *ᵥ v)

variable (τ : SiegelSpace ι)

/-! ### Reduction -/

/-- For a symplectic matrix `γ = (P 0; C D)` we have `γ⁻¹ τ = Pᵀ (τ P + C)`. -/
theorem val_inv_smul {k : Type} [CommRing k] [Algebra k ℝ] [Algebra k ℂ] [IsScalarTower k ℝ ℂ]
    {γ : symplecticGroup ι k} {P C D} (blocks : γ.1 = fromBlocks P 0 C D) :
    (γ⁻¹ • τ).val =
      Pᵀ.map (algebraMap k ℂ) * (τ.val * P.map (algebraMap k ℂ) + C.map (algebraMap k ℂ)) := by
  -- The periods satisfy `(τ 1) γ = D (γ⁻¹ τ 1)`, and `Pᵀ` undoes `D`.
  obtain ⟨-, -, inverse⟩ := SymplecticGroup.fromBlocks_mem_iff.1 (blocks ▸ γ.2)
  have law : τ.val * P.map (algebraMap k ℂ) + C.map (algebraMap k ℂ) =
      D.map (algebraMap k ℂ) * (γ⁻¹ • τ).val := by
    simpa [tangentMap, blocks, bigPeriodMatrix, fromBlocks_map, fromCols_mul_fromBlocks,
      IsScalarTower.algebraMap_eq k ℝ ℂ] using congrArg toCols₁ ((γ⁻¹ • τ).bigPeriodMatrix_smul γ)
  simp [law, ← Matrix.mul_assoc, ← Matrix.map_mul, show Pᵀ * D = 1 by simpa using inverse]

/-- For `P` in `GL(g, ℤ)` and a symmetric integer matrix `S`, there is a `γ` in `Sp(2g, ℤ)` with
`γτ = Pᵀ τ P + S`. -/
theorem exists_val_smul_eq_transpose_mul_mul_add (P : GL ι ℤ) {S : Matrix ι ι ℤ} (symm : S.IsSymm) :
    ∃ γ : symplecticGroup ι ℤ,
      (γ • τ).val = P.1ᵀ.map (↑) * τ.val * P.1.map (↑) + S.map (↑) := by
  -- The inverse of `(P 0; 0 P⁻ᵀ)` changes the basis, the inverse of `(1 0; S 1)` adds `S`.
  let β : symplecticGroup ι ℤ :=
    ⟨fromBlocks P.1 0 0 P⁻¹.1ᵀ, by simp [SymplecticGroup.fromBlocks_mem_iff, ← transpose_mul]⟩
  let δ : symplecticGroup ι ℤ :=
    ⟨fromBlocks 1 0 S 1, by simp [SymplecticGroup.fromBlocks_mem_iff, symm.eq]⟩
  use δ⁻¹ * β⁻¹
  calc ((δ⁻¹ * β⁻¹) • τ).val = (β⁻¹ • τ).val + S.map (↑) := by
        simp [mul_smul, val_inv_smul _ (γ := δ) rfl]
    _ = P.1ᵀ.map (↑) * τ.val * P.1.map (↑) + S.map (↑) := by
        simp [val_inv_smul _ (γ := β) rfl, mul_assoc]

/-- For a primitive integer vector `p` and an integer `k`, some `γ` in `Sp(2g, ℤ)` divides
`det Im τ` by `|pᵀτp + k|²`. -/
theorem exists_det_imPart_eq_mul_det_imPart_smul {p a : ι → ℤ} (primitive : p ⬝ᵥ a = 1) (k : ℤ) :
    ∃ γ : symplecticGroup ι ℤ,
      τ.imPart.det = ‖(↑) ∘ p ⬝ᵥ τ.val *ᵥ (↑) ∘ p + k‖ ^ 2 * (γ • τ).imPart.det := by
  -- Write `k = 1 + pᵀb`. The inverse of `(A B; C D)` divides `det Im τ` by `|det (τB + D)|²`. For
  -- the symplectic transvection along `(p, b)`, `τB + D` is `1` plus a matrix of rank one.
  obtain ⟨b, rfl⟩ : ∃ b, 1 + p ⬝ᵥ b = k := ⟨(k - 1) • a, by simp [primitive, -zsmul_eq_mul]⟩
  let γ : symplecticGroup ι ℤ :=
    ⟨fromBlocks (1 - vecMulVec p b) (vecMulVec p p) (-vecMulVec b b) (1 + vecMulVec b p), by
      simp [SymplecticGroup.fromBlocks_mem_iff, mul_add, add_mul, mul_sub, sub_mul,
        vecMulVec_mul_vecMulVec, dotProduct_comm b, neg_add_eq_sub, -zsmul_eq_mul]⟩
  have back : γ • γ⁻¹ • τ = τ := smul_inv_smul γ τ
  have rank_one : (γ⁻¹ • τ).tangentMap γ =
      1 + vecMulVec (τ.val *ᵥ (↑) ∘ p + (↑) ∘ b) ((↑) ∘ p) := by
    rw [tangentMap, back]
    ext i j
    simp [γ, bigPeriodMatrix, Matrix.mul_apply, vecMulVec_apply, Matrix.one_apply,
      mulVec, dotProduct, add_mul, Finset.sum_mul, mul_assoc, add_left_comm]
  use γ⁻¹
  rw [← back, det_imPart_smul, rank_one, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, back]
  simp [dotProduct, mul_add, Finset.sum_add_distrib, add_left_comm]

/-- If `det Im τ` is maximal on the orbit of `τ` up to the factor `2`, then `mᵀ (Im τ) m ≥ 1/2`
for every integer vector `m ≠ 0`. -/
theorem one_le_two_mul_imPart_of_forall_det_le
    (det_le : ∀ γ : symplecticGroup ι ℤ, (γ • τ).imPart.det ≤ 2 * τ.imPart.det) (m : ι → ℤ)
    (ne : m ≠ 0) : 1 ≤ 2 * ((↑) ∘ m ⬝ᵥ τ.imPart *ᵥ (↑) ∘ m) := by
  -- Pass to a primitive vector `p`, and let `z` be `pᵀτp` minus the integer nearest to its real
  -- part. Maximality gives `|z|² ≥ 1/2`, so that `pᵀ (Im τ) p = Im z ≥ 1/2`.
  obtain ⟨p, a, primitive, shorter⟩ := τ.posDef_im.posSemidef.exists_dotProduct_eq_one_le ne
  let t := (↑) ∘ p ⬝ᵥ τ.val *ᵥ (↑) ∘ p
  let z := t + (-round t.re : ℤ)
  have im_eq : (↑) ∘ p ⬝ᵥ τ.imPart *ᵥ (↑) ∘ p = z.im := by simp [z, t, imPart, dotProduct, mulVec]
  have im_nonneg : 0 ≤ z.im := im_eq ▸ τ.posDef_im.posSemidef.dotProduct_mulVec_nonneg _
  have re_le : |z.re| ≤ 1 / 2 := by simpa [z] using! abs_sub_round t.re
  obtain ⟨γ, det_eq⟩ : ∃ γ : symplecticGroup ι ℤ, τ.imPart.det = ‖z‖ ^ 2 * (γ • τ).imPart.det :=
    τ.exists_det_imPart_eq_mul_det_imPart_smul primitive _
  have le_norm_sq : 1 ≤ 2 * ‖z‖ ^ 2 := by
    have det_pos : 0 < (γ • τ).imPart.det := (γ • τ).posDef_im.det_pos
    exact le_of_mul_le_mul_right (by linarith [det_le γ]) det_pos
  have le_im : 1 ≤ 2 * z.im := by
    rw [Complex.sq_norm, normSq_apply] at le_norm_sq
    nlinarith [abs_le.1 re_le]
  grw [le_im, ← im_eq, imPart, shorter]

/-- **Siegel reduction.** Every orbit of `Sp(2g, ℤ)` contains a reduced point. -/
theorem exists_isReduced_smul : ∃ γ : symplecticGroup ι ℤ, (γ • τ).IsReduced := by
  -- Make `det Im` almost maximal on the orbit, then reduce the imaginary and the real part.
  obtain ⟨γ, -, almost_max⟩ := Real.exists_forall_lt_two_mul
    ⟨_, fun γ _ ↦ τ.det_imPart_smul_le_thetaMax_pow_mul_det γ⟩ (Set.mem_univ 1)
    (posDef_im _).det_pos
  have det_le (δ : symplecticGroup ι ℤ) : (δ • γ • τ).imPart.det ≤ 2 * (γ • τ).imPart.det := by
    simpa [mul_smul] using (almost_max (δ * γ) trivial).le
  set τ' := γ • τ
  obtain ⟨P, lower⟩ := PosDef.exists_dotProduct_le (Q := τ'.imPart) τ'.posDef_im zero_le_two
    (τ'.one_le_two_mul_imPart_of_forall_det_le det_le)
  let Z := P.1ᵀ.map (↑) * τ'.val * P.1.map (↑)
  have symm : Z.IsSymm := by simp [Z, Matrix.IsSymm, τ'.isSymm.eq, transpose_map, mul_assoc]
  obtain ⟨δ, val_eq : _ = Z + _⟩ :=
    τ'.exists_val_smul_eq_transpose_mul_mul_add P (symm.map fun z => -round z.re)
  have im_eq : (δ • τ').imPart = τ'.imPart.gramCols P.1 :=
    Matrix.ext fun i j => by simp [imPart, gramCols, val_eq, Z, Matrix.mul_apply]
  refine ⟨δ * γ, fun i j => ?_, by rwa [mul_smul, im_eq]⟩
  rw [mul_smul, val_eq]
  simpa [sub_eq_add_neg] using abs_sub_round (Z i j).re

/-! ### Reduced points -/

variable {τ} (hτ : τ.IsReduced)
include hτ

local notation "g" => Fintype.card ι
local notation "c" => (2 * reductionConstant g : ℝ)

/-- At a reduced point the entries of the complex structure are at most `c^g det Im τ + c g` in
absolute value, where `c = 2 reductionConstant g`. -/
theorem IsReduced.abs_complexStructure_le (i j : ι ⊕ ι) :
    |τ.complexStructure i j| ≤ c ^ g * τ.imPart.det + c * g := by
  -- Up to sign they are the entries of the polarisation form `Q`, which are at most the largest
  -- diagonal entry. For `τ = X + iY` we have `Q(a, b) = Y(a) + Y⁻¹(X a + b)`.
  set Y := τ.imPart
  have posDef : Y.PosDef := τ.posDef_im
  have det_pos := posDef.det_pos
  suffices ∀ k, τ.polarizationForm k k ≤ c ^ g * Y.det + c * g by
    have entry_le := τ.posDef_polarizationForm.posSemidef.abs_apply_le this i.swap j
    cases i <;> simpa [polarizationForm, Matrix.mul_apply, J, Matrix.one_apply] using entry_le
  -- The eigenvalues of `Y` are at least `1 / c`. As their product is `det Y`, they are at most
  -- `c ^ g det Y`; those of `Y⁻¹` are at most `c`.
  have Y_le (k) : Y k k ≤ c ^ g * Y.det := by
    simpa [abs_of_pos det_pos] using posDef.posSemidef.dotProduct_mulVec_le_pow_mul_det
      (mod_cast Nat.mul_pos two_pos (reductionConstant_pos _)) hτ.dotProduct_le (Pi.single k 1)
  have inv_le {v : ι → ℝ} (small : ∀ l, |v l| ≤ 1) : v ⬝ᵥ Y⁻¹ *ᵥ v ≤ c * g :=
    calc _ ≤ c * v ⬝ᵥ v := by
          simpa using PosDef.one.dotProduct_inv_mulVec_le_mul posDef (by positivity)
            (by simpa using hτ.dotProduct_le) v
      _ ≤ _ := by grw [le_of_abs_le (abs_dotProduct_le_card_mul small small), mul_one, mul_one]
  rw [polarizationForm_eq_conj_fromBlocks_imPart]
  rintro (k | k)
  · let x (l) := (τ.val l k).re
    calc _ = Y k k + x ⬝ᵥ Y⁻¹ *ᵥ x := by
          simp [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_assoc]
          rfl
      _ ≤ _ := by grw [Y_le, inv_le fun l ↦ (hτ.abs_re_le l k).trans one_half_lt_one.le]
  · calc _ = Pi.single k 1 ⬝ᵥ Y⁻¹ *ᵥ Pi.single k 1 := by
          simp [fromBlocks_transpose, fromBlocks_multiply, Y]
      _ ≤ _ := (inv_le (by grind)).trans (le_add_of_nonneg_left (by positivity))

end SiegelSpace

end

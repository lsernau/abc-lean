import Lib.Automorphic.Series.Vector
import Lib.Automorphic.Wronskian.CovariantWord

/-!
# Scalar forms from vector-valued forms

This file makes scalar automorphic forms out of vector-valued forms, by products and by derivatives.
The datum `D` consists of a Lie algebra `𝔤` with lattice `ℤⁿ` and a hermitian symmetric domain for
it, of dimension `N`; `Γ` is a group of integral automorphisms, with factor of automorphy `j`. A
*matrix form* of weight `w` is an `n × n` matrix `M` of holomorphic functions of polynomial growth
with `M(γ y) = j(γ, y) ^ w γ M(y)` (`IsMatrixForm`). The covariant derivatives of
`Wronskian.CovariantWord` commute with `Γ`, so they take matrix forms to matrix forms
(`IsMatrixForm.map_covariantDeriv`). The Killing form is `Γ`-invariant, so its values on the columns
of two matrix forms are scalar forms (`IsMatrixForm.killing_mem_formSpace`).

A vector-valued form is a pair `(F, T)` of a matrix form (`isMatrixForm_matrix`) and `N + 1` scalar
forms (`scalarForm_mem_formSpace`); its congruence for the vector `ν` plays no part here.
`New.Shimura.ZilberPink.Counting.QuotientsOfForms` reads the differential system of `F / T₀` from
these.
-/

open Derivation Matrix Module

noncomputable section

namespace HermitianDatum

variable {n k : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut}

/-! ### Matrix forms -/

variable (D) in
/-- A *matrix form* of weight `w` for `Γ`: a matrix `M` of holomorphic functions of polynomial
growth with `M(γ y) = j(γ, y) ^ w γ M(y)`. Its columns are automorphic forms with values in
`𝔤_ℂ`. -/
structure IsMatrixForm (Γ : Subgroup D.aut) (w : ℕ) (M : Matrix (Fin n) (Fin n) D.holomorphic) :
    Prop where
  /-- The entries are of polynomial growth. -/
  moderateGrowth (i j) : M i j ∈ D.moderateGrowthToHolomorphic.range
  /-- The slash of the entries by `γ` multiplies the matrix by `γ`. -/
  map_slashHom : ∀ γ ∈ Γ, M.map ((isRealAut_coe γ).slashHom w) = γ.1.1.map (↑) * M

namespace IsMatrixForm

variable {d w w' : ℕ} {M M' : Matrix (Fin n) (Fin n) D.holomorphic}

/-- **Covariant derivatives of matrix forms.** Let the `a_i` be forms of weight `k > 0` with the
Wronskian `W`. The covariant derivative `W ^ k ∂/∂a_l`, applied to the entries of a matrix form of
weight `k d`, gives a matrix form of weight `k (d + (N + 1) k)`. -/
theorem map_covariantDeriv (hM : D.IsMatrixForm Γ (k * d) M) (c : D.Chart) (pos : 0 < k) {a}
    (ha : ∀ i, a i ∈ D.formSpace Γ k) (l) :
    D.IsMatrixForm Γ (k * (d + (D.dim + 1) * k))
      (M.map (covariantDeriv k c.derivation a d l)) := by
  simp only [mem_formSpace_iff] at ha
  refine ⟨fun i j ↦ covariantDeriv_mem (ha · |>.1)
    (fun q _ ↦ c.derivation_mem_range_moderateGrowthToHolomorphic q)
      (hM.moderateGrowth i j), fun γ hγ ↦ ?_⟩
  -- The derivative `P` is linear, and it commutes with the slash operators, as these fix the `a_i`.
  set P := covariantDeriv k c.derivation a d l
  have aut := isRealAut_coe γ
  let g : Matrix _ _ D.holomorphic := γ.1.1.map (↑)
  have fixed : aut.slashHom k ∘ a = a := funext fun i ↦ (ha i).2 γ hγ
  calc _ = (M.map (aut.slashHom (k * d))).map P :=
        Matrix.ext fun i j ↦ by simp only [map_apply, P, c.slashHom_covariantDeriv aut pos, fixed]
    _ = (g * M).map P := by rw [hM.map_slashHom γ hγ]
    _ = g * M.map P := Matrix.ext fun i j ↦ by simp [g, Matrix.mul_apply, ← zsmul_eq_mul]

/-- **Killing products are forms.** Let `B` be the matrix of the Killing form. For matrix forms `M`
and `M'` the entries of `Mᵀ B M'` are scalar forms, and the weights add. -/
theorem killing_mem_formSpace (hM : D.IsMatrixForm Γ w M) (hM' : D.IsMatrixForm Γ w' M') (i j) :
    (Mᵀ * D.killing D.holomorphic * M') i j ∈ D.formSpace Γ (w + w') := by
  set B := D.killing D.holomorphic
  refine mem_formSpace_iff.2 ⟨?_, fun γ hγ ↦ ?_⟩
  · -- The functions of polynomial growth form a ring, and `B` has integer entries.
    exact mul_apply_mem (mul_apply_mem (fun i j ↦ hM.moderateGrowth j i) fun _ _ ↦ intCast_mem _ _)
      hM'.moderateGrowth i j
  -- The slash by `γ` is multiplicative and fixes the constant `B`. It multiplies both `M` and `M'`
  -- by `γ`, which preserves the Killing form.
  have aut := isRealAut_coe γ
  let g : Matrix _ _ D.holomorphic := γ.1.1.map (↑)
  let J := (D.fixedChart.autJacobian aut).det
  have slash_eq (e) (N : Matrix (Fin n) (Fin n) _) :
      N.map (aut.slashHom e) = J ^ e • N.map aut.pullback.toRingHom :=
    Matrix.ext fun _ _ ↦ D.fixedChart.slashHom_eq aut _
  have preserves : gᵀ * B * g = B :=
    (γ.2.1.map (Int.castRingHom D.holomorphic)).transpose_mul_killing_mul
      (γ.1.isUnit.map (RingHom.mapMatrix _))
  have invariant := calc (Mᵀ * B * M').map (aut.slashHom (w + w'))
    _ = (M.map (aut.slashHom w))ᵀ * B * M'.map (aut.slashHom w') := by
        simp only [slash_eq, B, Matrix.map_mul, D.map_killing, transpose_smul, transpose_map,
          smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, add_comm w]
    _ = (g * M)ᵀ * B * (g * M') := by rw [hM.map_slashHom γ hγ, hM'.map_slashHom γ hγ]
    _ = Mᵀ * (gᵀ * B * g) * M' := by simp only [transpose_mul, mul_assoc]
    _ = Mᵀ * B * M' := by rw [preserves]
  exact congrFun₂ invariant i j

end IsMatrixForm

/-! ### The entries of a vector-valued form -/

namespace vectorValuedForms

variable {ν : Fin n → ℂ} (l : Dual ℂ D.MatrixVectorPair) (f : D.vectorValuedForms ν Γ k)

/-- The composite of a vector-valued form with a linear form `l` on its values, such as an entry of
the matrix or the vector, as a member of the ring of holomorphic functions. -/
def entry : D.vectorValuedForms ν Γ k →ₗ[ℂ] D.holomorphic where
  toFun f := D.moderateGrowthToHolomorphic ⟨l ∘ f, f.2.moderateGrowth l⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ l.map_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ l.map_smul ..)

@[simp] theorem entry_apply (y : D.domain) : (entry l f).1 y = l (f.1 y) := rfl

/-- The entry `T_i` of a vector-valued form `(F, T)`, on which the group acts trivially. -/
abbrev scalarForm (i : Fin (D.dim + 1)) :=
  entry (.proj i ∘ₗ .vecCons (.fst ..) (.snd ..) ∘ₗ .snd ..) f

/-- The matrix `F` of a vector-valued form `(F, T)`. -/
abbrev matrix := of fun i j ↦ entry (entryLinearMap ℂ ℂ i j ∘ₗ .fst ..) f

/-- Let `f = (F, T)` be a vector-valued form, `l` a linear form on its values, and `γ ∈ Γ`. The
slash of the scalar function `l (F, T)` by `γ` is `l (γ F, T)`. -/
theorem slashHom_entry {γ} (hγ : γ ∈ Γ) : (isRealAut_coe γ).slashHom k (entry l f) =
    entry (l ∘ₗ .mulLeft ℂ (γ.1.1.map (↑), 1)) f := by
  -- By invariance `(γ, 1) f(y) = j ^ (-k) f(γ y)`. Apply `l`.
  ext y
  let g := γ.1.1.map ((↑) : ℤ → ℂ)
  let j := D.automorphyFactor g y
  have unit : IsUnit g := γ.1.isUnit.map (Int.castRingHom ℂ).mapMatrix
  have law : (g, 1) * f.1 y = (j ^ k)⁻¹ • f.1 (γ • y.1) := by
    rw [← f.2.invariant γ hγ y.2, (isTranslate_act γ y.2).mul_vectorSlash unit]
  calc _ = l (f.1 (γ • y.1)) / j ^ k := IsRealAut.slashHom_apply ..
    _ = l ((g, 1) * f.1 y) := by simp [law, div_eq_inv_mul]

/-- The entries `T_i` of a vector-valued form of weight `k` are forms of weight `k`. -/
theorem scalarForm_mem_formSpace (i) : scalarForm f i ∈ D.formSpace Γ k :=
  mem_formSpace_iff.2 ⟨⟨_, rfl⟩, fun γ hγ ↦ by
    ext
    simp [slashHom_entry _ f hγ]⟩

/-- The matrix `F` of a vector-valued form `(F, T)` is a matrix form of the same weight. -/
theorem isMatrixForm_matrix : D.IsMatrixForm Γ k (matrix f) where
  moderateGrowth _ _ := ⟨_, rfl⟩
  map_slashHom γ hγ := by
    ext
    simp [slashHom_entry _ f hγ, Matrix.mul_apply]

end vectorValuedForms

end HermitianDatum

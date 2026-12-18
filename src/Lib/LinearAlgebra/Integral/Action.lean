import Definitions.Shimura.LieLattice
import Lib.LinearAlgebra.Denominator.Basic

/-!
# Integral and rational matrices act on real and complex vectors

This file sets up the notation `γ • y` for the product of an invertible matrix and a column vector
with entries in a larger ring. Let `ι` be a finite index set and `K` a field. The group `GL ι ℤ`
acts on the vectors `ι → K` (`Matrix.intAction`), and `GL ι ℚ` on the real vectors `ι → ℝ`
(`Matrix.ratAction`): map the entries of the matrix into the field, and multiply. Both groups act on
sets of vectors too, and `GL ι ℤ` on subspaces. On real vectors an integer matrix acts as the
rational matrix that it defines (`Matrix.toRat_smul`). Arithmetic groups and the rational matrices
of Hecke correspondences act on hermitian symmetric domains in this way; the file is imported by
`Lib.Hermitian.Basic` and `Lib.GradedDatum.Basic`.
-/

namespace Matrix

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

/-- Invertible rational matrices act on real vectors: cast the entries, and multiply. -/
noncomputable instance ratAction : DistribMulAction (GL ι ℚ) (ι → ℝ) :=
  .compHom _ (GeneralLinearGroup.map (Rat.castHom ℝ))

-- Shortcuts, which take precedence over the action of the units of `Matrix.Module.matrixModule`.
instance : MulAction (GL ι ℤ) (ι → K) := intAction.toMulAction
instance : SMul (GL ι ℤ) (ι → K) := intAction.toSMul
noncomputable instance : MulAction (GL ι ℚ) (ι → ℝ) := ratAction.toMulAction
noncomputable instance : SMul (GL ι ℚ) (ι → ℝ) := ratAction.toSMul
instance : MulAction (GL ι ℤ) (Set (ι → K)) := Set.mulActionSet
instance : SMul (GL ι ℤ) (Set (ι → K)) := Set.smulSet
noncomputable instance : MulAction (GL ι ℚ) (Set (ι → ℝ)) := Set.mulActionSet
noncomputable instance : SMul (GL ι ℚ) (Set (ι → ℝ)) := Set.smulSet

instance : SMulCommClass (GL ι ℤ) K (ι → K) := ⟨fun _ c y ↦ mulVec_smul _ c y⟩

/-- Invertible integer matrices act on subspaces: `γ • U` is the image of `U`. -/
instance : MulAction (GL ι ℤ) (Submodule K (ι → K)) :=
  Submodule.pointwiseDistribMulAction.toMulAction

theorem int_smul_def {γ : GL ι ℤ} {y : ι → K} : γ • y = γ.1.map (↑) *ᵥ y := rfl

theorem int_smul_eq_map {γ : GL ι ℤ} {U : Submodule K (ι → K)} :
    γ • U = U.map (γ.1.map (↑)).mulVecLin := rfl

theorem rat_smul_def {α : GL ι ℚ} {y : ι → ℝ} : α • y = α.1.map (↑) *ᵥ y := rfl

/-- An integer matrix acts as the rational matrix that it defines. -/
@[simp] theorem toRat_smul (γ : GL ι ℤ) (y : ι → ℝ) : γ.toRat • y = γ • y := by
  simp [int_smul_def, rat_smul_def, Function.comp_def]

@[simp] theorem toRat_smul_set (γ : GL ι ℤ) (S : Set (ι → ℝ)) : γ.toRat • S = γ • S :=
  Set.image_congr' (toRat_smul γ)

end Matrix

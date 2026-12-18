import Lib.LinearAlgebra.PositiveForm.Determinant
import Lib.GeometryOfNumbers.Minkowski
import Lib.Theta.Identities.Level

/-!
# The complex structure and the polarization form on Siegel space

This file compares a point `τ` of the Siegel upper half-space with two real `2g × 2g` matrices
attached to it. The complex structure `j` is multiplication by `i` on `ℂ^g`, in the coordinates
given by the periods `(τ 1)`. The polarization form `S = J j`, where `J` is the standard symplectic
matrix, is the Gram matrix of the positive definite form `E(j x, y)` for the standard symplectic
form `E`, whose matrix is `-J`.

The map `τ ↦ j` is a closed embedding (`isClosedEmbedding_complexStructure`): `τ` is a continuous
function of `j`, and the image is cut out by the closed conditions that `j² = -1` and
that `J j` is positive semidefinite. This is used to identify Siegel space with a Hermitian domain
and for the properness of the map given by theta constants.
-/

open Matrix

noncomputable section

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι)

@[fun_prop]
theorem continuous_complexStructure : Continuous (complexStructure (ι := ι)) := by
  have continuous_re := (continuous_val (ι := ι)).matrix_map Complex.continuous_re
  have continuous_inv : Continuous fun τ : SiegelSpace ι => τ.imPart⁻¹ :=
    continuous_imPart.matrix_inv fun τ => τ.posDef_im.det_pos.ne'
  rw [funext fun τ : SiegelSpace ι => τ.complexStructure_eq_fromBlocks rfl rfl]
  fun_prop

open Complex in
/-- Sending `τ` to its complex structure identifies Siegel space with a closed subspace of the real
`2g × 2g` matrices. -/
theorem isClosedEmbedding_complexStructure :
    Topology.IsClosedEmbedding (complexStructure (ι := ι)) where
  injective := complexStructure_injective
  eq_induced := by
    -- The real period matrix is the inverse of an affine function of the complex structure. So it
    -- is continuous for the induced topology, and so are its blocks `Re τ` and `Im τ`.
    refine le_antisymm continuous_complexStructure.le_induced ?_
    let : TopologicalSpace (SiegelSpace ι) := .induced complexStructure inferInstance
    have induced : Continuous (complexStructure (ι := ι)) := continuous_induced_dom
    have inverse : Continuous fun τ : SiegelSpace ι => τ.realPeriodMatrix⁻¹ := by
      simp only [inv_realPeriodMatrix]
      fun_prop
    have parts : Continuous (realPeriodMatrix (ι := ι)) := by
      simpa using! inverse.matrix_inv fun τ => (isUnit_det_of_invertible _).ne_zero
    exact continuous_iff_le_induced.1 <| continuous_matrix fun a b =>
      equivRealProdCLM.symm.continuous.comp
        ((parts.matrix_elem (.inr a) (.inl b)).prodMk (parts.matrix_elem (.inl a) (.inl b)))
  isClosed_range := by
    have range_eq : Set.range complexStructure = {j | (J ι ℝ * j).PosSemidef} ∩ {j | j * j = -1} :=
      subset_antisymm (Set.range_subset_iff.2 fun τ =>
        ⟨τ.posDef_polarizationForm.posSemidef, τ.complexStructure_mul_self⟩)
        fun _ => And.elim exists_complexStructure_eq
    rw [range_eq]
    exact (isClosed_setOfPred_posSemidef.preimage
      (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

instance : ContinuousConstSMul (symplecticGroup ι ℤ) (SiegelSpace ι) where
  continuous_const_smul γ := isClosedEmbedding_complexStructure.isInducing.continuous_iff.2 <|
    .congr (by fun_prop) fun τ => (τ.complexStructure_smul γ).symm

/-- The inverse of the polarization form `J j` is `j J`, where `j` is the complex structure. -/
theorem inv_polarizationForm : τ.polarizationForm⁻¹ = τ.complexStructure * J ι ℝ :=
  inv_eq_right_inv <| by simp [polarizationForm, mul_assoc, ← mul_assoc τ.complexStructure,
    complexStructure_mul_self, J_squared]

/-- The polarization form is symplectic, so the diagonal of its inverse is its own diagonal with the
two blocks exchanged. -/
theorem inv_polarizationForm_apply_self (i) :
    τ.polarizationForm⁻¹ i i = τ.polarizationForm i.swap i.swap := by
  rw [inv_polarizationForm]
  cases i <;> simp [polarizationForm, J, Matrix.mul_apply, Matrix.one_apply]

variable {τ} in
/-- The entries of the polarization form `J j` and of its inverse `j J` are those of the complex
structure `j` up to sign, so they have the same bounds. -/
theorem abs_polarizationForm_apply_le {t : ℝ} (small : ∀ a b, |τ.complexStructure a b| ≤ t) (a b) :
    |τ.polarizationForm a b| ≤ t ∧ |τ.polarizationForm⁻¹ a b| ≤ t := by
  rw [inv_polarizationForm]
  cases a <;> cases b <;> simp [polarizationForm, Matrix.mul_apply, J, Matrix.one_apply, small]

end SiegelSpace

import Lib.Field.LinearDisjointness.RegularExtension
import Lib.Field.PointSpecialization
import Lib.Padic.Exponential.Matrix
import Lib.Padic.Place.Basic
import Lib.Valuation.LinearAlgebra.CongruenceSubgroup
import Lib.Valuation.Place.Conjugate

/-!
# The decomposition group of a place

This file defines the decomposition group of a place `v` of `ℂ` over the prime `l`, that is, of an
isomorphism `ℂ ≃ ℂ_l`. It is the group of the automorphisms of `ℂ` that preserve the `l`-adic
absolute value (`PadicPlace.decompositionGroup`), and takes the part of the local Galois group at
`l` in the files on Galois images and denominators under `New.Period`.

The embedding of `ℚ_l` in `ℂ` given by `v` is an isometry, so it also preserves the sup norm of a
matrix, the largest absolute value of an entry (`matrixNorm_map_ofPadic`).
-/

noncomputable section

namespace PadicPlace

variable {l : ℕ} [Fact l.Prime] (v : PadicPlace l)

/-- The decomposition group of the place: the automorphisms of `ℂ` that preserve its absolute
value. -/
def decompositionGroup : Subgroup (ℂ ≃+* ℂ) where
  carrier := {ρ | ∀ a, v.abs (ρ a) = v.abs a}
  mul_mem' hρ hρ' a := (hρ _).trans (hρ' a)
  one_mem' _ := rfl
  inv_mem' {ρ} hρ a := by simpa using (hρ (ρ⁻¹ a)).symm

/-- A matrix over `ℚ_l` has the same sup norm as its image in `ℂ` has at the place. -/
theorem matrixNorm_map_ofPadic {ι κ : Type} (A : Matrix ι κ ℚ_[l]) :
    v.abs.matrixNorm (A.map v.ofPadic) = (padicAbs l).matrixNorm A :=
  iSup_congr fun _ ↦ v.abs_ofPadic _

/-- The entries of an invertible matrix over `ℚ_l` and of its inverse have absolute value at most
`b` if and only if the same holds at the place for its image in `ℂ`. -/
theorem isBoundedWithInverse_map_ofPadic {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι ℚ_[l]}
    {b : ℝ} : v.abs.IsBoundedWithInverse b (Matrix.GeneralLinearGroup.map v.ofPadic g) ↔
      (padicAbs l).IsBoundedWithInverse b g :=
  have eq := v.matrixNorm_map_ofPadic (ι := ι) (κ := ι)
  ⟨fun h ↦ ⟨(eq _).ge.trans h.le, (eq _).ge.trans h.inv_le⟩,
    fun h ↦ ⟨(eq _).trans_le h.le, (eq _).trans_le h.inv_le⟩⟩

end PadicPlace

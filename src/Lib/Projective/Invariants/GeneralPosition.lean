import Lib.Field.LinearDisjointness.FibrePower
import Lib.LinearAlgebra.Determinant.Cramer
import Lib.Projective.Invariants.Bracket

/-!
# Independent generic points are in general position

This file shows that independent generic points of a variety are in general linear position.
Let `R` be the function field of a geometrically integral variety over a field `E` of characteristic
zero. Independent generic points are embeddings `ι l : R → L` over `E` whose images are
algebraically independent of each other (`IsFreeFamily`).

If `ψ₁, …, ψᵣ ∈ R` are linearly independent, any `r` of the vectors `(ι l ψ₁, …, ι l ψᵣ)` are a
basis (`IsFreeFamily.inGeneralPosition`): the coordinates of one vector are linearly independent
over the field of the others, which contains their cofactors.
`Lib.Pluricanonical` uses this to construct moduli.
-/

open Set Matrix

namespace FunctionField

open IntermediateField Function

variable {E R L I : Type} [Field E] [Field R] [Field L] [Algebra E R] [Algebra E L] [CharZero E]
  [IsIntegrallyClosedIn E R] {r : ℕ} {ι : I → R →ₐ[E] L} {ψ : Fin r → R}

/-- The values of `r` linearly independent functions at independent generic points are in general
position: any `r` of these vectors are a basis. -/
theorem IsFreeFamily.inGeneralPosition (free : IsFreeFamily E ι) (hψ : LinearIndependent E ψ) :
    InGeneralPosition (ι · ∘ ψ) := by
  -- Expand the determinant along the first point. Its coordinates are independent over the field
  -- `F` of the other points. The cofactors lie in `F`, and by induction they are not zero.
  induction r with
  | zero => simp [InGeneralPosition, bracket]
  | succ r ih =>
    intro t ht zero
    let F := adjoin E (⋃ a, range (ι (t (Fin.succ a))))
    have disjoint : (ι (t 0)).fieldRange.LinearDisjoint F :=
      free.linearDisjoint_adjoin (by simp [ht.eq_iff])
    have independent : LinearIndependent F (ι (t 0) ∘ ψ) := by
      simpa [comp_def] using disjoint.linearIndependent_left
        (hψ.map' _ (ι (t 0)).equivFieldRange.toLinearEquiv.ker)
    let minor (b : Fin (r + 1)) : F := ⟨bracket (ι · ∘ ψ ∘ b.succAbove) (t ∘ Fin.succ),
      det_mem_of_forall_mem fun a _ ↦ subset_adjoin E _ (mem_iUnion_of_mem a ⟨_, rfl⟩)⟩
    have expansion : ∑ b : Fin (r + 1), ((-1) ^ b.val * minor b) • ι (t 0) (ψ b) = 0 := by
      rw [← zero, bracket, det_succ_row_zero]
      exact Fintype.sum_congr _ _ fun b ↦ mul_right_comm ..
    have vanishes : minor 0 = 0 := by
      simpa using Fintype.linearIndependent_iff.1 independent _ expansion 0
    exact ih (hψ.comp _ (Fin.succAbove_right_injective)) _ (ht.comp (Fin.succ_injective r))
      (congrArg Subtype.val vanishes)

end FunctionField

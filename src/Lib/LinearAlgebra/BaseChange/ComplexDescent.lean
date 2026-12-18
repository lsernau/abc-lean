import Lib.Field.Automorphism.Complex
import Lib.LinearAlgebra.BaseChange.Basic
import Lib.LinearAlgebra.BaseChange.RealSpan

/-!
# Galois descent from `ℂ`

This file descends subspaces from `ℂ` to `ℚ` by means of the group `Aut ℂ` of all field
automorphisms of `ℂ`, which acts on the coordinates of `ℂ ^ ι`, with `ι` finite. A complex subspace
that is stable under `Aut ℂ` is the span of a rational subspace (`Submodule.exists_complexSpan_eq`).
-/

namespace Submodule

/-- **Galois descent from `ℂ`.** A subspace that is stable under `Aut ℂ` is the complex span of a
rational subspace. -/
theorem exists_complexSpan_eq {ι : Type*} [Finite ι] {V : Submodule ℂ (ι → ℂ)}
    (stable : ∀ φ : ℂ ≃+* ℂ, ∀ z ∈ V, φ ∘ z ∈ V) :
    ∃ U : Submodule ℚ (ι → ℚ), U.complexSpan = V := by
  -- The rational points of `V` span it, since the fixed field of `Aut ℂ` is `ℚ`.
  refine ⟨(V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft ι),
    le_antisymm (piBaseChange_le.2 fun _ ↦ id) ?_⟩
  exact le_of_stable_of_forall_algebraMap_comp_mem (fun σ : ℂ ≃ₐ[ℚ] ℂ ↦ (σ : ℂ →+ ℂ))
    (fun _ fixed ↦ IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (by simpa using fixed))
    (stable ·.toRingEquiv) fun q hq ↦ subset_span ⟨q, hq, rfl⟩

end Submodule

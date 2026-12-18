import Lib.Chevalley.Hodge.Displacement
import Lib.Chevalley.Hodge.Faithful
import Lib.Hermitian.Datum.Product
import Lib.Lie.Norm.Basic

/-!
# Projections onto a minuscule Chevalley lattice

This file defines the maps that identify the part of a Lie algebra on which a grading element acts
with a split Lie algebra in standard form. Let `L` be a Lie algebra structure on `ℤⁿ`, extended to a
commutative ring `R`. Let `H` be a *minuscule Chevalley lattice*: a split semisimple Lie algebra
over `ℤ` with a Chevalley basis, graded in degrees `-1`, `0`, `1` by a minuscule cocharacter `μ`,
like `𝔰𝔭_{2g}` for Siegel space. A *Hodge projection* (`IsHodgeProjection`) writes `L ⊗ R` as the
direct sum of `H ⊗ R` and another ideal, so that `μ` corresponds to a given element `ν`.

The notion is given by equations, so it is unchanged under embeddings of rings
(`isHodgeProjection_map_iff`), and it is transported by isomorphisms (`IsHodgeProjection.mul`).
`Lib.Hermitian.SymmetricSpace.HodgeFrame` uses it to identify the noncompact part of the Lie
algebra of a hermitian symmetric domain with a split one.
-/

open Matrix

namespace LieLattice

variable {n m d : ℕ} {L : LieLattice n} {H : MinusculeChevalleyLattice m d} {R : Type}
    [CommRing R]
  {ν : Fin n → R} {E : Matrix (Fin m) (Fin n) R} {S : Matrix (Fin n) (Fin m) R}

variable (L H ν E S) in
/-- Let `L` be a Lie algebra over `ℤ`, `ν` an element of `L ⊗ R`, and `H` a split Lie algebra with
its grading cocharacter `μ`. The matrix `E` is a *Hodge projection* if it projects `L ⊗ R` onto a
direct factor `H ⊗ R` whose inclusion `S` takes `μ` to `ν`. So `ad ν` grades this factor as `μ` does
and is zero on the other. In use, `ν` defines the Hodge grading at a point of a hermitian symmetric
domain. -/
@[mk_iff] structure IsHodgeProjection : Prop extends L.IsDirectFactor H.toLieLattice E S where
  /-- The inclusion takes `μ`, as an element of the Cartan subalgebra of `H`, to `ν`. -/
  mulVec_coweight : S *ᵥ H.coweight R H.μ = ν

/-- The pair `E`, `S` is a Hodge projection for `ν` if and only if its image under an injective ring
homomorphism `f` is one for the image of `ν`, as the conditions are equations. -/
theorem isHodgeProjection_map_iff {R' : Type} [CommRing R'] {f : R →+* R'}
    (hf : Function.Injective f) :
    L.IsHodgeProjection H (f ∘ ν) (E.map f) (S.map f) ↔ L.IsHodgeProjection H ν E S := by
  have inverse : E.map f * S.map f = 1 ↔ E * S = 1 := by simp [← (map_injective hf).eq_iff]
  have central : S.map f * E.map f ∈ L.centroid R' ↔ S * E ∈ L.centroid R := by
    simp [mem_centroid_iff, ← (map_injective hf).eq_iff, Function.comp_def]
  have graded : S.map f *ᵥ H.coweight R' H.μ = f ∘ ν ↔ S *ᵥ H.coweight R H.μ = ν := by
    rw [← H.comp_coweight f, ← f.comp_mulVec, hf.comp_left.eq_iff]
  simp only [isHodgeProjection_iff, isDirectFactor_iff, isHom_map_iff f hf, inverse, central,
    graded]

namespace IsHodgeProjection

variable (h : L.IsHodgeProjection H ν E S)
include h

/-- The projection takes `ν` to `μ`. -/
theorem mulVec_eq : E *ᵥ ν = H.coweight R H.μ := by
  rw [← h.mulVec_coweight, mulVec_mulVec, h.mul_eq_one, one_mulVec]

/-- The element `ν` lies in the factor: the idempotent `S E` fixes it. -/
theorem mul_mulVec : (S * E) *ᵥ ν = ν := by rw [← mulVec_mulVec, h.mulVec_eq, h.mulVec_coweight]

/-- Let `P` be an isomorphism from `L'` onto `L` that takes `ν'` to `ν`. Then `E P` is a Hodge
projection of `L'` for `ν'`, with the inclusion `P⁻¹ S`. -/
theorem mul {L' : LieLattice n} {P : GL (Fin n) R} (hP : L'.IsHom L P.1) {ν'}
    (eq : P.1 *ᵥ ν' = ν) : L'.IsHodgeProjection H ν' (E * P.1) (P⁻¹.1 * S) where
  toIsDirectFactor := .trans ⟨hP, P.mul_inv, by simp [one_mem]⟩ h.toIsDirectFactor
  mulVec_coweight := by rw [← mulVec_mulVec, h.mulVec_coweight, ← eq, P.inv_mulVec_mulVec]

end IsHodgeProjection

end LieLattice

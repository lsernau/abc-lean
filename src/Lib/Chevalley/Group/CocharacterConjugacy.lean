import Lib.Chevalley.RootSystem.Subalgebra
import Lib.Chevalley.Hodge.Parabolic
import Lib.Lie.Norm.Basic

/-!
# The stabiliser of the conjugacy class of the Hodge cocharacter

Let `H` be a minuscule Chevalley lattice: a split semisimple Lie algebra over `ℤ` with a Chevalley
basis and a minuscule cocharacter `μ`. Let `M` be the centraliser of `μ` among all automorphisms
(`levi`). Over a local ring of large characteristic, every automorphism that preserves the conjugacy
class of `μ` (`conjClassStabilizer`) is a product of exponentials times an element of `M`
(`exists_elementaryGroup_mul_levi_eq`). Over a field of characteristic zero these are the
automorphisms that take `μ` to an inner conjugate (`mem_conjClassStabilizer_iff`). They form the
group that acts on the vertices of `Lib.Chevalley.Building.PadicGroup`.
-/

open Matrix MulAction

noncomputable section

namespace MinusculeChevalleyLattice

open ChevalleyLattice

variable {n d : ℕ} {H : MinusculeChevalleyLattice n d} {R : Type} [CommRing R]
    {u : GL (Fin n) R}

variable (H R) in
/-- The automorphisms that preserve the conjugacy class of the Hodge cocharacter `μ`. This group
can be larger than the identity component: it also contains the diagram automorphisms that fix
`μ`. -/
abbrev conjClassStabilizer : Subgroup (GL (Fin n) R) := H.classStabilizer R (.perp H.μ)

theorem opposite_conjClassStabilizer :
    H.opposite.conjClassStabilizer R = H.conjClassStabilizer R := by
  simp only [conjClassStabilizer, AddSubgroup.perp_neg]

/-- Over a local ring of large characteristic, every element of the stabiliser of the class of `μ`
is a product `a m`, with `a` a product of exponentials and `m` an automorphism that centralises
`μ`. -/
theorem exists_elementaryGroup_mul_levi_eq [IsLocalRing R] (hR : H.IsLargeCharacteristic R)
    (hu : u ∈ H.conjClassStabilizer R) : ∃ a ∈ H.elementaryGroup ⊤, ∃ m ∈ H.levi R H.μ, a * m = u :=
  exists_mul_eq_of_mem_sup
    (hR.mem_elementaryGroup_sup_gradedAut (IsLocalRing.residue R) hu.1 (hu.2 _ _))

variable {K : Type} [Field K] [CharZero K] {g : GL (Fin n) K}

/-- In characteristic zero an automorphism keeps the class of `μ` if and only if it takes `μ` to a
conjugate under the elementary group. -/
theorem mem_conjClassStabilizer_iff : g ∈ H.conjClassStabilizer K ↔ g ∈ H.autGroup K ∧
    g.1 *ᵥ H.coweight _ H.μ ∈ orbit (H.elementaryGroup (R := K) ⊤) (H.coweight K H.μ) := by
  refine ⟨fun hg ↦ ⟨hg.1, ?_⟩, fun ⟨hg, ⟨u, hu⟩, (eq : u.1 *ᵥ _ = _)⟩ ↦ ?_⟩
  · obtain ⟨u, hu, a, ha, rfl⟩ :=
      exists_elementaryGroup_mul_levi_eq H.isLargeCharacteristic_of_charZero hg
    rw [Units.val_mul, ← mulVec_mulVec, (mem_levi_iff.1 ha).2]
    exact ⟨⟨u, hu⟩, rfl⟩
  · have levi : u⁻¹ * g ∈ H.levi K H.μ := mem_levi_iff.2
      ⟨mul_mem (inv_mem (H.elementaryGroup_le_autGroup hu)) hg,
        by rw [Units.val_mul, ← mulVec_mulVec, ← eq, u.inv_mulVec_mulVec]⟩
    simpa using mul_mem (identityComponent_le_classStabilizer
      (H.elementaryGroup_le_identityComponent hu)) (gradedAut_le_classStabilizer levi)

end MinusculeChevalleyLattice

import Lib.LinearAlgebra.Subspace.Independent

/-!
# Averaging over a finite group

This file draws two consequences from the fact that the sum of the translates `g v` of a vector is
invariant. Let `ρ` be a representation of a finite group `G` on a vector space `V` over a field of
characteristic zero. First, `V` is spanned by the invariants and the differences `v - g v`
(`mem_of_sub_apply_mem`). Second, let the translates of `v ≠ 0` be eigenvectors of an endomorphism,
and let those with the same eigenvalue as `v` be equal to `v`. Then their sum is not zero, so there
is a nonzero invariant (`eigenvector_eq_zero_of_invariants_eq_bot`). Both are applied to a Weyl
group in `New.Period.GaloisImage.ShortGrading.WeylInvariant`.
-/

open Submodule

namespace Representation

variable {K G V : Type} [Field K] [CharZero K] [Group G] [Fintype G] [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} {v : V}

/-- **Averaging.** A subspace that contains the invariants and all differences `v - g v` contains
`v`. -/
theorem mem_of_sub_apply_mem {M : Submodule K V} (le : ρ.invariants ≤ M)
    (near : ∀ g, v - ρ g v ∈ M) : v ∈ M := by
  have sum : ∑ g, (v - ρ g v) + ρ.norm v ∈ M :=
    add_mem (sum_mem fun g _ ↦ near g) (le (ρ.self_norm_apply · v))
  simpa [norm, ← Nat.cast_smul_eq_nsmul K, smul_mem_iff] using sum

/-- Let the representation have no nonzero invariant vector (`free`). Suppose that each translate
`g v` lies in the eigenspace of an endomorphism `T` for a scalar `t g`, and that `g v = v` whenever
`t g = t 1`. Then `v = 0`. This imitates the fact that a representation induced from a trivial one
has a nonzero invariant, the sum of the translates. -/
theorem eigenvector_eq_zero_of_invariants_eq_bot {T : Module.End K V} {t : G → K}
    (free : ρ.invariants = ⊥) (eigen : ∀ g, T (ρ g v) = t g • ρ g v)
    (fixes : ∀ g, t g = t 1 → ρ g v = v) : v = 0 := by
  -- The sum of the translates is zero. So is its part in each eigenspace, and the part in that of
  -- `v` is a multiple of `v`.
  classical
  have sum : ∑ g, ρ g v = ∑ _ : G, 0 := by simpa [norm] using free.le (ρ.self_norm_apply · v)
  have part : ∑ g with t g = t 1, ρ g v = 0 := by
    simpa using T.eigenspaces_iSupIndep.sum_filter_eq (t := t) (by simp [eigen]) (by simp) sum (t 1)
  rw [Finset.sum_eq_card_nsmul fun g hg ↦ fixes g (by simpa using hg),
    ← Nat.cast_smul_eq_nsmul K] at part
  exact (smul_eq_zero_iff_right (mod_cast Finset.card_ne_zero.2 ⟨1, by simp⟩)).1 part

end Representation

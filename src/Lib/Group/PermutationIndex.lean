import Mathlib

/-!
# The index of a permutation

This file compares the index of a permutation of a finite set with the number of values of an
invariant function. The index is the number of points minus the number of cycles, fixed points
included. It is written here as the sum of `length - 1` over the cycles,
`(π.cycleType.map (· - 1)).sum`.

A function that is constant on the cycles takes at most as many values as there are cycles
(`ncard_range_add_sum_cycleType_le`). In `Lib.NumberField.Discriminant.Index` this is applied to an
inertia element permuting the embeddings of a number field, to bound the exponent of a prime in the
discriminant from below.
-/

open Function

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If `f` is invariant under the permutation `π`, then the number of values of `f` plus the index
of `π`, the sum of `length - 1` over its cycles, is at most the number of points. -/
theorem ncard_range_add_sum_cycleType_le {π : Perm α} {β : Type*} {f : α → β}
    (hf : ∀ a, f (π a) = f a) :
    (Set.range f).ncard + (π.cycleType.map (· - 1)).sum ≤ Fintype.card α := by
  -- Every value is taken at a fixed point or at a chosen point of a nontrivial cycle.
  obtain ⟨point⟩ := Basis.nonempty π
  let chosen : fixedPoints π ⊕ π.cycleFactorsFinset → α := Sum.elim (↑) point
  have subset : Set.range f ⊆ Set.range (f ∘ chosen) := by
    rintro _ ⟨a, rfl⟩
    obtain fixed | ⟨c, -, k, rfl⟩ := point.mem_fixedPoints_or_exists_zpow_eq a
    · exact ⟨.inl ⟨a, fixed⟩, rfl⟩
    · obtain ⟨k, hk⟩ := (show π.SameCycle (point c) _ from ⟨k, rfl⟩).exists_nat_pow_eq
      exact ⟨.inr c, hk ▸ congrFun (iterate_invariant (funext hf) k).symm _⟩
  have values : (Set.range f).ncard ≤ Fintype.card (fixedPoints π) + π.cycleType.card := by
    simpa [cycleType_def] using (Set.ncard_le_ncard subset).trans (Finite.card_range_le _)
  -- The index is the number of moved points minus the number of nontrivial cycles.
  have index : (π.cycleType.map (· - 1)).sum + π.cycleType.card = π.cycleType.sum := by
    simpa using congrArg Multiset.sum <| Multiset.map_congr rfl fun k (hk : k ∈ π.cycleType) ↦
      Nat.sub_add_cancel (one_lt_of_mem_cycleType hk).le
  grind [π.card_fixedPoints, π.sum_cycleType_le]

/-- A permutation has index zero if and only if it is the identity. -/
theorem sum_cycleType_sub_one_eq_zero {π : Perm α} : (π.cycleType.map (· - 1)).sum = 0 ↔ π = 1 := by
  rw [Multiset.sum_eq_zero_iff, Multiset.forall_mem_map_iff, ← cycleType_eq_zero,
    Multiset.eq_zero_iff_forall_notMem]
  exact forall₂_congr fun k hk ↦
    iff_false_intro (Nat.sub_ne_zero_of_lt (one_lt_of_mem_cycleType hk))

end Equiv.Perm

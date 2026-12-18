import Mathlib

/-!
# Sums in independent subspaces

This file shows that an equality of two finite sums can be split along independent submodules. Let
`W a` be submodules of a module `V` whose sum is direct, such as the eigenspaces of an endomorphism.
If two finite sums of vectors, each assigned to some `W a` that contains it, are equal, then for
each `a` the terms assigned to `W a` have equal sums (`iSupIndep.sum_filter_eq`). The reason is that
a vector has at most one decomposition along the `W a`. This is applied to generalised eigenspaces
in `Lib.Recurrence.PowerSum` and to eigenspaces in `Lib.Representation.Averaging`.
-/

variable {K V A ι κ : Type*} [Ring K] [AddCommGroup V] [Module K V] [DecidableEq A] [Fintype ι]
  [Fintype κ] {W : A → Submodule K V} {s : ι → A} {t : κ → A} {v : ι → V} {w : κ → V}

/-- Let the subspaces `W a` be independent, let `v i` lie in `W (s i)` and `w j` in `W (t j)`. If
the `v i` and the `w j` have the same sum, then so do those assigned to any one `W a`. -/
theorem iSupIndep.sum_filter_eq (independent : iSupIndep W) (hv : ∀ i, v i ∈ W (s i))
    (hw : ∀ j, w j ∈ W (t j)) (eq : ∑ i, v i = ∑ j, w j) (a : A) :
    ∑ i with s i = a, v i = ∑ j with t j = a, w j := by
  -- The sums are equal in the direct sum of the `W a`, which embeds in `V`. Compare components.
  have embeds : Function.Injective (DirectSum.coeLinearMap W) := independent.dfinsupp_lsum_injective
  have direct : ∑ i, DirectSum.of (W ·) (s i) ⟨v i, hv i⟩ =
      ∑ j, DirectSum.of (W ·) (t j) ⟨w j, hw j⟩ := embeds (by simpa using eq)
  simpa [Finset.sum_filter, DirectSum.coe_of_apply, apply_ite Subtype.val] using
    congr(($direct a : V))

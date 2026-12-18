import Lib.Valuation.LinearAlgebra.MaxValue
import Lib.Valuation.Polynomial.Basic

/-!
# Elementary symmetric functions and the largest absolute value

This file computes the largest absolute value in a finite set from its elementary symmetric
functions. Let `v` be a valuation on a commutative ring `R`, written multiplicatively like an
absolute value, and let `eⱼ` be the `j`-th elementary symmetric function of a finite set `s ⊆ R`.
Then all `v a`, `a ∈ s`, are at most `γ` if and only if `v(eⱼ) ≤ γ ^ j` for all `j`
(`Valuation.forall_le_iff_map_esymm_le`). One direction is the ultrametric inequality. For the
other, substitute a member of `s` in `∏ (X - a)`: the sum vanishes, so some other term is at least
as large as the leading one.

The file also proves algebraic properties of the `eⱼ` (degree in a graded ring, invariance).
-/

open Finset

/-! ### Elementary symmetric functions -/

namespace Finset

variable {R : Type*} [CommRing R] {s : Finset R}

/-- The `j`-th elementary symmetric function of a finite set is the sum of the products of its
subsets with `j` elements. -/
theorem esymm_val (s : Finset R) (j : ℕ) :
    s.val.esymm j = ∑ t ∈ s.powersetCard j, ∏ x ∈ t, x := by
  simpa using esymm_map_val id s j

/-- Let the ring map `f` take the members of `s` to elements of degree `d` of a graded or filtered
ring `A`. Then it takes their `j`-th elementary symmetric function to an element of degree `d * j`.
Examples are forms of degree `d` and the powers `I ^ d` of an ideal. -/
theorem map_esymm_mem_graded {S σ : Type*} [CommRing S] [SetLike σ S] [AddSubmonoidClass σ S]
    (A : ℕ → σ) [SetLike.GradedMonoid A] (f : R →+* S) {d : ℕ} (mem : ∀ x ∈ s, f x ∈ A d) (j : ℕ) :
    f (s.val.esymm j) ∈ A (d * j) := by
  simp only [esymm_val, map_sum, map_prod]
  refine sum_mem fun t ht ↦ ?_
  obtain ⟨subset, rfl⟩ := mem_powersetCard.1 ht
  simpa [mul_comm] using SetLike.prod_mem_graded A _ f fun x hx ↦ mem x (subset hx)

/-- An automorphism that maps a finite set into itself fixes its elementary symmetric functions. -/
theorem smul_esymm {G : Type*} [Group G] [MulSemiringAction G R] (g : G)
    (mapsTo : ∀ x ∈ s, g • x ∈ s) (j : ℕ) : g • s.val.esymm j = s.val.esymm j := by
  have permutes : s.map (MulAction.toPerm g).toEmbedding = s :=
    map_eq_of_subset (by simpa [subset_iff, -mem_map_equiv] using mapsTo)
  conv_rhs => rw [← permutes, map_val, esymm_map_val]
  simp [esymm_val, smul_sum, smul_prod']

end Finset

/-! ### The largest absolute value -/

namespace Valuation

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)

open Polynomial in
/-- Each member `x` of a multiset `s` satisfies `v x ^ j ≤ v eⱼ` for some `1 ≤ j ≤ s.card`, where
`eⱼ` is the `j`-th elementary symmetric function of `s`. -/
theorem exists_pow_le_map_esymm {s : Multiset R} {x : R} (mem : x ∈ s) :
    ∃ j ∈ Icc 1 s.card, v x ^ j ≤ v (s.esymm j) := by
  obtain zero | pos := eq_zero_or_pos (v x)
  · exact ⟨1, mem_Icc.2 ⟨le_rfl, Multiset.card_pos_iff_exists_mem.2 ⟨x, mem⟩⟩, by simp [zero]⟩
  -- Expand `∏ (x - a) = 0` by Vieta's formulas. Otherwise the leading term `x ^ n` would be larger
  -- than all the others.
  by_contra! lt
  set n := s.card
  let t (i) := (-1) ^ (i + 1) * (s.esymm (i + 1) * x ^ (n - (i + 1)))
  have root : (s.map (X - C ·)).prod.IsRoot x :=
    dvd_iff_isRoot.1 (Multiset.dvd_prod (Multiset.mem_map_of_mem _ mem))
  have vieta : ∑ i ∈ range n, t i = -x ^ n := by
    simpa [s.prod_X_sub_X_eq_sum_esymm, eval_finsetSum, sum_range_succ', add_eq_zero_iff_eq_neg]
      using root
  have small (i) (hi : i ∈ range n) : v (t i) < v x ^ n := by
    simpa [t, pow_mul_pow_sub _ (mem_range.1 hi)] using
      mul_lt_mul_of_pos_right (lt (i + 1) (by simpa using hi)) (pow_pos pos (n - (i + 1)))
  simpa [vieta] using v.map_sum_lt (pow_pos pos n).ne' small

/-- All members of a multiset `s` have absolute value at most `γ` if and only if, for each `j`, the
`j`-th elementary symmetric function of `s` has absolute value at most `γ ^ j`. -/
theorem forall_le_iff_map_esymm_le {s : Multiset R} {γ : Γ} :
    (∀ x ∈ s, v x ≤ γ) ↔ ∀ j : ℕ, v (s.esymm j) ≤ γ ^ j := by
  refine ⟨fun le (j : ℕ) ↦ multiset_sum_mem (S := v.leAddSubgroup (γ ^ j)) _ ?_,
    fun le x mem ↦ ?_⟩
  · -- By the ultrametric inequality the elements of absolute value at most `γ ^ j` form a subgroup.
    -- Each term of the sum is a product of `j` members, so it lies in this subgroup.
    simp only [Multiset.forall_mem_map_iff, Multiset.mem_powersetCard]
    rintro t ⟨sub, rfl⟩
    simpa [map_multiset_prod] using Multiset.prod_le_pow_card (t.map v) γ
      (by simpa using fun x hx ↦ le x (Multiset.mem_of_le sub hx))
  · obtain ⟨j, hj, bound⟩ := v.exists_pow_le_map_esymm mem
    exact le_of_pow_le_pow_left₀ (by grind) zero_le (bound.trans (le j))

end Valuation

import Lib.Hermitian.BoundedDomain.Bounds

/-!
# Congruence subgroups: free action and index

This file shows that a principal congruence subgroup of level at least three acts freely on a
hermitian symmetric domain (`eq_one_of_act_eq`). The domain `D.domain` lies in the real Lie algebra
`ℝⁿ` of a Lie algebra over `ℤ`; `D.aut` is the group of integral automorphisms that preserve it, and
`D.congruenceSubgroup M` is its principal congruence subgroup of level `M`.

An element that fixes `y` is an isometry of the positive definite Hodge form of `y`; if its level is
at least three, it is `1` by Minkowski's lemma. Freeness makes the domain a covering space of the
image of a model. The index of the level `M` is at most `M ^ (n ^ 2)`. The effective estimates
read this on a scale `τ`: increasing sequences `τ.dim s ≤ τ s`, where a step in `s` allows doubling
`τ.dim s` and raising `τ s` to the power `τ.dim s` (`index_congruenceSubgroup_le`).

Reference: Milne, Introduction to Shimura varieties, 2017, Prop. 3.1 (cf. Prop. 3.5); for level
three, Minkowski, Zur Theorie der positiven quadratischen Formen, 1887.
-/

open Matrix Topology

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {γ : D.aut} {M : ℕ}

/-- The integral automorphisms act on the domain, a stable subset of `ℝⁿ`. -/
instance instMulActionSubtypeGeneralLinearGroupFinIntMemSubgroupAutElemForallRealDomain :
    MulAction D.aut D.domain :=
  SubMulAction.mulAction ⟨D.domain, fun γ _ => act_mem_domain γ⟩

/-! ### Groups of level at least three -/

/-- The principal congruence subgroup of level `M ≥ 3` acts freely on the domain: an element with a
fixed point is `1`. -/
theorem eq_one_of_act_eq (hM : 3 ≤ M) (hγ : γ ∈ D.congruenceSubgroup M) (hy : y ∈ D.domain)
    (fixed : γ • y = y) : γ = 1 := by
  refine Subtype.ext <| Units.ext <|
    (posDef_hodgeForm hy).eq_one_of_isometry_of_map_eq_one hM hγ ?_
  simpa only [fixed] using! transpose_mul_hodgeForm_act_mul (y := y) γ

/-- The principal congruence subgroup of level `M ≥ 1` has finite index. -/
theorem finiteIndex_congruenceSubgroup (hM : 0 < M) : (D.congruenceSubgroup M).FiniteIndex :=
  have := NeZero.of_pos hM
  inferInstance

/-- The principal congruence subgroup of level `M ≥ 1` has index at most `M ^ (n ^ 2)`. -/
theorem index_congruenceSubgroup_le_pow (hM : 0 < M) :
    (D.congruenceSubgroup M).index ≤ M ^ n ^ 2 :=
  (MonoidHom.index_congruenceSubgroup_mem_Icc hM).2.trans_eq (by simp)

variable {Γ : Subgroup D.aut} {τ : GrowthScale} {s : ℕ} (dim_le : n ≤ τ.dim s)
  (hM : M ∈ Set.Ioc 0 (τ s))
include dim_le hM

/-- If `n ≤ τ.dim s` and `0 < M ≤ τ s`, then the principal congruence subgroup of level `M` has
index at most `τ (s + 2)`. -/
theorem index_congruenceSubgroup_le : (D.congruenceSubgroup M).index ≤ τ (s + 2) := by
  refine (index_congruenceSubgroup_le_pow hM.1).trans ?_
  rw [sq, pow_mul]
  small [hM.2]

/-- Let `n ≤ τ.dim s` and `0 < M ≤ τ s`. If `Γ` has index at most `τ s`, then its intersection with
the principal congruence subgroup of level `M` has index at most `τ (s + 3)`. -/
theorem index_inf_congruenceSubgroup_le (hΓ : Γ.index ≤ τ s) :
    (Γ ⊓ D.congruenceSubgroup M).index ≤ τ (s + 3) :=
  have := D.index_congruenceSubgroup_le dim_le hM
  Subgroup.index_inf_le.trans (by small)

end HermitianDatum

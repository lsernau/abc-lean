import Mathlib

/-!
# Condensation points

This file proves the basic facts on condensation points in the language of filters. A point `c` is a
*condensation point* of a set `A` if each neighbourhood of `c` meets `A` in an uncountable set. With
`cocountable` the filter of sets with countable complement, this is written
`∃ᶠ z in 𝓝 c ⊓ cocountable, z ∈ A`.

In a hereditarily Lindelöf space, such as a second countable one, every uncountable set contains a
condensation point of itself (`Filter.Frequently.exists_clusterPt`, stated for any filter that
is closed under countable intersections). In a metric space, if `c` is not a condensation point of
`A`, then there are arbitrarily small spheres around `c` that miss `A`
(`Filter.Eventually.exists_sphere`), since the points of `A` near `c` lie at only countably many
distances from `c`. These facts are used in `Lib.Complex.AnalyticSet` and
`Lib.Khovanskii.LimitSet`.
-/

open Filter Metric Set Topology

instance {α : Type*} : CountableInterFilter (cocountable : Filter α) :=
  cardinalInterFilter_aleph_one_iff.1 inferInstance

/-- Under an injective map the preimage of a set with countable complement has countable
complement. -/
theorem Function.Injective.tendsto_cocountable {α β : Type*} {f : α → β} (hf : f.Injective) :
    Tendsto f cocountable cocountable :=
  fun _ hs ↦ mem_cocountable.2 ((mem_cocountable.1 hs).preimage hf)

/-- A set meets every set with countable complement if and only if it is uncountable. -/
theorem Filter.frequently_mem_cocountable {α : Type*} {S : Set α} :
    (∃ᶠ z in cocountable, z ∈ S) ↔ ¬S.Countable :=
  mem_cocountable.not.trans (by simp [compl_def])

/-- **Existence of condensation points.** Let `l` be a filter on a hereditarily Lindelöf space that
is closed under countable intersections, and let `P` be true frequently along `l`. Then some point
`c` with `P c` is a cluster point of `l` on the set where `P` is true. For `l = cocountable`: an
uncountable set contains a condensation point of itself. -/
theorem Filter.Frequently.exists_clusterPt {X : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X]
    {l : Filter X} [CountableInterFilter l] {P : X → Prop} (often : ∃ᶠ z in l, P z) :
    ∃ c, P c ∧ ClusterPt c (l ⊓ 𝓟 {z | P z}) :=
  have := frequently_iff_neBot.1 often
  HereditarilyLindelofSpace.isLindelof _ inf_le_right

/-- If `P` is true at all but countably many points of a neighbourhood of `c`, then each
neighbourhood `U` of `c` contains a closed ball around `c` of radius `r > 0` such that `P` is true
on the whole sphere of radius `r`. -/
theorem Filter.Eventually.exists_sphere {X : Type*} [PseudoMetricSpace X] {c : X} {P : X → Prop}
    (h : ∀ᶠ z in 𝓝 c ⊓ cocountable, P z) {U : Set X} (hU : U ∈ 𝓝 c) :
    ∃ r > 0, closedBall c r ⊆ U ∧ ∀ z ∈ sphere c r, P z := by
  -- Let `P` be true on `N` off the countable set `Gᶜ`. Take a radius that is not the distance from
  -- `c` to a point of this set.
  obtain ⟨N, hN, G, hG, holds : ∀ z ∈ N ∩ G, P z⟩ := eventually_inf.1 h
  obtain ⟨ε, pos, small : closedBall c ε ⊆ U ∩ N⟩ :=
    nhds_basis_closedBall.mem_iff.1 (inter_mem hU hN)
  let distances := (dist · c) '' Gᶜ
  have countable : distances.Countable := (mem_cocountable.1 hG).image _
  obtain ⟨r, off : r ∉ distances, r_pos : 0 < r, r_lt : r < ε⟩ :=
    (countable.dense_compl ℝ).exists_between pos
  have inside : closedBall c r ⊆ U ∩ N := (closedBall_subset_closedBall r_lt.le).trans small
  refine ⟨r, r_pos, inside.trans inter_subset_left, fun z (hz : dist z c = r) ↦ ?_⟩
  have mem_N : z ∈ N := (inside hz.le).2
  have mem_G : z ∈ G := by_contra fun notMem ↦ off ⟨z, notMem, hz⟩
  exact holds z ⟨mem_N, mem_G⟩

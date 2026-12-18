import Lib.Topology.ProperCovering

/-!
# Principal coverings

This file is about lifts to principal (regular) coverings. Throughout, a group `G` acts on
a space `Z` and `q : Z → X` is a principal covering with group `G`: the action is by homeomorphisms,
`q` is its quotient map, and each point has a neighbourhood whose translates are disjoint
(`IsQuotientCoveringMap`).

Two lifts of a map from a connected space differ by an element of `G`
(`exists_eq_smul_of_comp_eq`). So an invariant map from a simply connected, locally path connected
space, on which a group acts by homeomorphisms, has an equivariant lift
(`exists_equivariant_lift`). These facts are used for monodromy along arcs and for period maps.

Reference: Hatcher, Algebraic Topology, 2002, §1.3, Propositions 1.34 and 1.40.
-/

open Filter Function Set Topology

variable {G Z X : Type*} [Group G] [MulAction G Z] [TopologicalSpace Z] [TopologicalSpace X]
  {q : Z → X}

namespace IsQuotientCoveringMap

/-- Two continuous maps from a connected space to a principal covering that have the same projection
to the base differ by the action of one element of the group. -/
theorem exists_eq_smul_of_comp_eq (hq : IsQuotientCoveringMap q G) {A : Type*} [TopologicalSpace A]
    [ConnectedSpace A] {τ τ' : A → Z} (hτ : Continuous τ) (hτ' : Continuous τ')
    (comp_eq : q ∘ τ' = q ∘ τ) : ∃ g : G, ∀ a, τ' a = g • τ a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (congrFun comp_eq a₀)
  have lifts : q ∘ τ' = q ∘ fun a ↦ g • τ a := by
    simpa only [comp_def, hq.map_smul] using comp_eq
  exact ⟨g, congrFun <| hq.isCoveringMap.eq_of_comp_eq hτ'
    ((hq.continuous_const_smul g).comp hτ) lifts a₀ hg.symm⟩

/-- **Monodromy.** Let the group `H` act by homeomorphisms on a simply connected, locally path
connected space `Y`, and let `g` be a continuous invariant map from `Y` to the base of a principal
covering. Then `g` has a lift through any given point, and the lift is equivariant for a
homomorphism `ρ : H → G`. -/
theorem exists_equivariant_lift (hq : IsQuotientCoveringMap q G) {H Y : Type*} [Group H]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] [MulAction H Y]
    [ContinuousConstSMul H Y] (g : C(Y, X)) (invariant : ∀ (h : H) y, g (h • y) = g y) {y₀ z₀}
    (start : q z₀ = g y₀) : ∃ (F : C(Y, Z)) (ρ : H →* G), F y₀ = z₀ ∧ q ∘ F = g ∧
      ∀ h y, F (h • y) = ρ h • F y := by
  -- A translate of the lift is a lift, so it differs by some `ρ h`. The action of `G` is free.
  obtain ⟨F, ⟨rfl, lifts⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts g y₀ z₀ start
  choose ρ moves using fun h : H ↦ hq.exists_eq_smul_of_comp_eq F.continuous
    (τ' := fun y ↦ F (h • y)) (by fun_prop) (funext fun y ↦ by simpa [← lifts] using invariant h y)
  have map_mul (h h') : ρ (h * h') = ρ h * ρ h' :=
    hq.isCancelSMul.right_cancel _ _ (F y₀) (by simp only [mul_smul, ← moves])
  exact ⟨F, .mk' ρ map_mul, rfl, lifts, moves⟩

end IsQuotientCoveringMap

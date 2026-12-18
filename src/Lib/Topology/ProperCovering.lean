import Mathlib

/-!
# Criteria for covering maps

This file gives criteria for a continuous map `p : X → E` of topological spaces to be a covering,
over all of `E` or over a subset `s` (`IsCoveringMapOn p s`).

A continuous, open, locally injective map is a local homeomorphism, and a proper local homeomorphism
from a Hausdorff space is a covering (`IsLocalHomeomorph.isCoveringMapOn_of_isProperMap`). If `p` is
locally injective, `X` is Hausdorff, and lifts of a connected open piece of `E` pass through all
points above it, then each point of the piece is evenly covered (`IsEvenlyCovered.of_lifts`). The
criteria are applied to solutions of holomorphic equations with parameters, to Riemann surfaces and
to finite coverings of complex varieties.

Reference: Forster, Lectures on Riemann Surfaces, 1981, §4; cf. Hatcher, Algebraic Topology, 2002.
-/

open Filter Set Topology

variable {X E E' : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace E'] {p : X → E} {s : Set E}

/-! ### Local homeomorphisms -/

/-- A continuous, open, locally injective map is a local homeomorphism. -/
theorem IsLocallyInjective.isLocalHomeomorph (inj : IsLocallyInjective p)
    (continuous : Continuous p) (isOpenMap : IsOpenMap p) : IsLocalHomeomorph p := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x ↦ ?_
  obtain ⟨N, isOpen, mem, injOn⟩ := inj x
  exact ⟨N, isOpen.mem_nhds mem, .of_continuous_injective_isOpenMap
    (continuous.comp continuous_subtype_val) injOn.injective
    (isOpenMap.comp isOpen.isOpenMap_subtype_val)⟩

/-- A compact fibre of a local homeomorphism is finite, since it is discrete. -/
theorem IsLocalHomeomorph.finite_fiber (hp : IsLocalHomeomorph p) {y : E}
    (compact : IsCompact (p ⁻¹' {y})) : (p ⁻¹' {y}).Finite :=
  compact.finite <| hp.isLocalHomeomorphOn.isDiscrete_of_image
    (subsingleton_singleton.anti (image_preimage_subset ..)).isDiscrete

/-- **Proper local homeomorphisms are coverings.** Let the local homeomorphism `p` from a Hausdorff
space have its values in the open set `s`, and be proper as a map to `s`. Then it is a covering over
`s`, possibly with empty fibres. -/
theorem IsLocalHomeomorph.isCoveringMapOn_of_isProperMap [T2Space X] (hp : IsLocalHomeomorph p)
    (isOpen : IsOpen s) (mem : ∀ x, p x ∈ s) (proper : IsProperMap (s.codRestrict p mem)) :
    IsCoveringMapOn p s :=
  -- The map to `s` is closed, and its fibres are compact.
  have locally : IsLocalHomeomorph (s.codRestrict p mem) := .of_comp (g := Subtype.val) hp
    isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph proper.continuous
  .of_isCoveringMap_subtype isOpen _ <| isCoveringMap_iff_isCoveringMapOn_univ.2 <|
    proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun _ _ ↦ locally.finite_fiber (proper.isCompact_preimage isCompact_singleton))
      locally.isLocalHomeomorphOn

/-! ### Coverings and lifts -/

/-- The source of a continuous separated map to a Hausdorff space is Hausdorff. -/
theorem IsSeparatedMap.t2Space [T2Space E] (sep : IsSeparatedMap p) (hp : Continuous p) :
    T2Space X where
  t2 x y hxy := by
    by_cases same_fiber : p x = p y
    · exact sep x y same_fiber hxy
    · exact separated_by_continuous hp same_fiber

/-- A map that is a covering over a set containing its image is a local homeomorphism. -/
theorem IsCoveringMapOn.isLocalHomeomorph (hp : IsCoveringMapOn p s)
    (mem : ∀ x, p x ∈ s) : IsLocalHomeomorph p :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (hp.isLocalHomeomorphOn.mono fun x _ ↦ mem x)

/-- Let `p` be continuous and locally injective on a Hausdorff space, and `e : E' → E` an open
embedding of a connected space. If a continuous lift of `e` passes through every point above the
image of `e`, then each point `e w` is evenly covered by `p`. -/
theorem IsEvenlyCovered.of_lifts [T2Space X] [PreconnectedSpace E'] (hp : Continuous p)
    (inj : IsLocallyInjective p) {e : E' → E} (he : IsOpenEmbedding e)
    (lifts : ∀ x w, p x = e w → ∃ σ : C(E', X), p ∘ σ = e ∧ σ w = x) (w : E') :
    IsEvenlyCovered p (e w) (p ⁻¹' {e w}) := by
  -- The lifts of `e`, indexed by a discrete space `I`, together form a homeomorphism `T`.
  let I := {σ : C(E', X) // p ∘ σ = e}
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have above (σ : I) (v) : p (σ.1 v) = e v := congrFun σ.2 v
  let T (v : E' × I) : p ⁻¹' range e := ⟨v.2.1 v.1, v.1, (above ..).symm⟩
  have injective : T.Injective := fun (v, σ) (v', τ) eq ↦ by
    obtain rfl : v = v' := he.injective (by simpa only [T, above] using congr(p $eq))
    -- Two lifts that agree at one point are equal.
    have same : ⇑σ.1 = τ.1 := (T2Space.isSeparatedMap p).eq_of_comp_eq inj
      σ.1.continuous τ.1.continuous (σ.2.trans τ.2.symm) v congr($eq)
    exact Prod.ext rfl (Subtype.ext (DFunLike.coe_injective same))
  have surjective : T.Surjective := fun ⟨x, v, hx⟩ ↦ by
    obtain ⟨σ, hσ, rfl⟩ := lifts x v hx.symm
    exact ⟨(v, ⟨σ, hσ⟩), rfl⟩
  have continuous : Continuous T :=
    continuous_prod_of_discrete_right.2 fun σ ↦ σ.1.continuous.subtype_mk _
  -- A lift `σ` is open. As `p` is injective near `σ v`, compare neighbourhoods after applying `p`:
  -- those of `v` go to all those of `e v`, and `p` is continuous.
  have sheet (σ : I) : IsOpenMap σ.1 := .of_nhds_le fun v ↦ by
    obtain ⟨N, hN, injOn⟩ := isLocallyInjective_iff_nhds.1 inj (σ.1 v)
    refine (map_le_map_iff_of_injOn hN (σ.1.continuousAt v hN) injOn).1 ?_
    rw [map_map, σ.2, he.map_nhds_eq]
    exact hp.tendsto' _ _ (above σ v)
  have isOpenMap : IsOpenMap T :=
    isOpenMap_prod_of_discrete_right.2 fun σ ↦ (sheet σ).subtype_mk _
  let T' := IsHomeomorph.homeomorph T ⟨continuous, isOpenMap, injective, surjective⟩
  have base (x) : e (T'.symm x).1 = p x := (above ..).symm.trans congr(p $(T'.apply_symm_apply x))
  exact to_isEvenlyCovered_preimage
    ⟨‹_›, range e, ⟨w, rfl⟩, he.isOpen_range, he.isOpen_range.preimage hp,
    T'.symm.trans (he.toHomeomorph.prodCongr (.refl I)), base⟩

/-- Let `p` be a covering over `s`, and `U` a convex subset of a normed space. A map `f` that is
continuous on `U` and sends `U` into `s` has a continuous lift on `U`, with any prescribed value `y`
above `f a` at one point `a` of `U`. -/
theorem IsCoveringMapOn.exists_continuousOn_lift {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] (hp : IsCoveringMapOn p s) {U : Set T} (convex : Convex ℝ U) {f : T → E}
    (hf : ContinuousOn f U) (maps : MapsTo f U s) {a : T} (ha : a ∈ U) {y : X} (hy : p y = f a) :
    ∃ τ : T → X, ContinuousOn τ U ∧ (∀ x ∈ U, p (τ x) = f x) ∧ τ a = y := by
  -- A convex set is simply connected and locally path connected.
  have := convex.contractibleSpace ⟨a, ha⟩
  have := convex.locallyPathConnectedSpace
  obtain ⟨t, ⟨through, lifts⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩ (a₀ := ⟨a, ha⟩) hy fun x ↦ maps x.2
  obtain ⟨τ, τ_eq : U.domRestrict τ = t⟩ := Subtype.exists_pi_extension (ne := fun _ ↦ ⟨y⟩) t
  have continuous := t.continuous
  rw [← τ_eq] at through lifts continuous
  exact ⟨τ, continuousOn_iff_continuous_domRestrict.2 continuous,
    fun x hx ↦ congrFun lifts ⟨x, hx⟩, through⟩

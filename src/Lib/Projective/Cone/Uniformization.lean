import Lib.Projective.Cone.Basic
import Lib.Topology.PrincipalCovering

/-!
# Uniformizations of subsets of projective space

This file gives a criterion for a map to projective space to be a covering of its image, as for
modular forms that embed a quotient of a symmetric domain. A group `Γ` acts on a topological space
`Y`, and `θ : Y → ℂ^κ` lists homogeneous coordinates. Two vectors are `Proportional` if they differ
by a nonzero scalar. The map `θ` is a *uniformization* (`IsUniformization`) if the map from `Y` onto
its image in projective space is a covering with group `Γ`.

The main result (`IsUniformization.of_isSemiproperAt`) is that this is so if `θ` is continuous, the
action is free and continuous, the fibres are the orbits, and the map is locally injective and
*semiproper*: near each of its points, the cone over the image comes from a compact subset of `Y`
(`IsSemiproperAt`). This compactness makes the map onto the image a quotient map. Continuous maps to
the image lift to `Y` from a convex subset of a real normed space (`exists_continuousOn_lift`) and,
if they lift to the cone, from a simply connected, locally path-connected space
(`exists_equivariant_lift`). A lift from a connected space is determined by one value
(`eq_of_proportional`). The file is
used in `Lib.Complex.LocalEmbedding`, `Lib.Theta.NullCone.Uniformization` and
`New.Shimura.GaloisOrbit.UniformizedModel.Basic`.
-/

open Filter Set Topology

variable {Γ Y κ : Type} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y] {θ : Y → κ → ℂ} {x : Y}

/-- The class of a vector up to nonzero scalars. The classes of the nonzero vectors are the points
of projective space, with its usual topology. -/
abbrev projectiveClass := Quotient.mk (MulAction.orbitRel ℂˣ (κ → ℂ))

@[simp] theorem projectiveClass_eq_iff {v w : κ → ℂ} :
    projectiveClass v = projectiveClass w ↔ Proportional v w :=
  eq_comm.trans Units.mk_eq_mk_iff

omit [TopologicalSpace Y] in
/-- The cone over a set consists of the vectors whose class lies in the image of the set. -/
theorem coneOver_eq_preimage (N : Set Y) :
    coneOver θ N = projectiveClass ⁻¹' (projectiveClass ∘ θ '' N) := by
  simp [Set.ext_iff, coneOver]

variable (Γ θ) in
/-- The homogeneous coordinates `θ` uniformize their image: the map from `Y` onto its image in
projective space is a covering with group `Γ`. An example is a lattice acting on `ℂ^g`, with theta
functions that embed the torus. -/
structure IsUniformization : Prop where
  continuous_θ : Continuous θ
  /-- The coordinates have no common zero, so they define a map to projective space. -/
  ne_zero : ∀ x, θ x ≠ 0
  /-- The map from `Y` onto its image is a covering with group `Γ`. -/
  isQuotientCoveringMap : IsQuotientCoveringMap (rangeFactorization (projectiveClass ∘ θ)) Γ

namespace IsUniformization

local notation "π" => rangeFactorization (projectiveClass ∘ θ)

/-- Let `θ` be continuous and semiproper at each point of its image. Then the image in
projective space has the quotient topology. -/
theorem isQuotientMap_of_isSemiproperAt (continuous : Continuous θ)
    (proper : ∀ x, IsSemiproperAt θ univ (θ x)) : IsQuotientMap π := by
  have onto : (π).Surjective := rangeFactorization_surjective
  have continuous_π : Continuous π := (continuous_quot_mk.comp continuous).rangeFactorization
  refine isQuotientMap_iff_isClosed.2 ⟨onto, fun V => ⟨(·.preimage continuous_π), fun closed => ?_⟩⟩
  -- Let `V` have a closed preimage `C` and the image of `x` in its closure. Then `θ x` lies in the
  -- closure of the cone over `C`, as the passage to classes is open.
  refine isClosed_of_closure_subset (onto.forall.2 fun x mem => ?_)
  set C := π ⁻¹' V
  have near : θ x ∈ closure (coneOver θ C) := by
    rw [coneOver_eq_preimage, ← coe_comp_rangeFactorization (_ ∘ θ), image_comp,
      onto.image_preimage]
    exact isOpenMap_quotient_mk'_mul.preimage_closure_subset_closure_preimage
      (closure_subtype.1 mem)
  -- On `C`, a closed union of fibres, `θ` is still semiproper. So this cone contains `θ x`.
  have saturated {p q} (hp : p ∈ C) (same : Proportional (θ q) (θ p)) : q ∈ C := by
    rwa [mem_preimage, show π q = π p by simpa [Subtype.ext_iff]]
  have on_C : IsSemiproperAt θ C (θ x) := by
    obtain ⟨ne, K, -, compact, over_K⟩ := proper x
    refine ⟨ne, K ∩ C, inter_subset_right, compact.inter_right closed, ?_⟩
    filter_upwards [over_K] with v over_K p hp line
    obtain ⟨q, hq, same⟩ := over_K p trivial line
    exact ⟨q, ⟨hq, saturated hp same⟩, same⟩
  obtain ⟨p, hp, same⟩ := on_C.mem_coneOver_of_mem_closure continuous.continuousOn
    (fun p _ => (proper p).point_ne_zero) near
  exact saturated hp same.symm

/-- **Criterion for a uniformization.** Let `θ` be continuous and semiproper: near
each of its points, the cone over the image is the cone over the image of a compact set. Let `Γ` act
on `Y` freely and by continuous maps. If `θ`, as a map to projective space, is locally injective and
has the orbits as its fibres, then it is a uniformization. -/
theorem of_isSemiproperAt [ContinuousConstSMul Γ Y] (continuous : Continuous θ)
    (proper : ∀ x, IsSemiproperAt θ univ (θ x))
    (injective : ∀ x, ∀ᶠ p in 𝓝 x ×ˢ 𝓝 x, Proportional (θ p.1) (θ p.2) → p.1 = p.2)
    (fibres : ∀ x x', Proportional (θ x) (θ x') ↔ ∃ γ : Γ, x' = γ • x)
    (free : ∀ (x : Y) (γ : Γ), γ • x = x → γ = 1) : IsUniformization Γ θ := by
  -- If `y` and `γ • y` are near `x`, they have one image, so are equal, and `γ = 1`.
  have disjoint (x : Y) : ∃ V ∈ 𝓝 x, ∀ γ : Γ, ((γ • ·) '' V ∩ V).Nonempty → γ = 1 := by
    obtain ⟨V, hV, on_V⟩ := mem_prod_self_iff.1 (injective x)
    refine ⟨V, hV, fun γ ⟨_, ⟨y, hy, rfl⟩, hγy⟩ => free y γ ?_⟩
    exact (on_V (mk_mem_prod hy hγy) ((fibres ..).2 ⟨γ, rfl⟩)).symm
  have orbits {x x'} : π x = π x' ↔ x ∈ MulAction.orbit Γ x' := eq_comm.trans <| by
    simp [Subtype.ext_iff, fibres, MulAction.mem_orbit_iff, eq_comm (a := x)]
  exact ⟨continuous, (proper · |>.point_ne_zero),
    isQuotientMap_of_isSemiproperAt continuous proper, ‹_›, orbits, disjoint⟩

variable (h : IsUniformization Γ θ)
include h

/-- The fibres of the map to projective space are the orbits. -/
theorem proportional_iff (x x') : Proportional (θ x) (θ x') ↔ ∃ γ : Γ, x' = γ • x := by
  simpa [Subtype.ext_iff, MulAction.mem_orbit_iff, eq_comm (a := x')] using
    eq_comm.trans h.isQuotientCoveringMap.apply_eq_iff_mem_orbit

/-- Given a neighbourhood `N` of `x`, the points of the image near that of `x` come from `N`. -/
theorem eventually_mem_coneOver (x w) (hw : Proportional (θ x) w) (N) (hN : N ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 w, v ∈ coneOver θ univ → v ∈ coneOver θ N := by
  -- The covering is open, so the image of `N` is a neighbourhood within the whole image.
  have image : projectiveClass ∘ θ '' N ∈ 𝓝[range (projectiveClass ∘ θ)] (π x).1 := by
    rw [← map_nhds_subtype_val, ← h.isQuotientCoveringMap.isOpenQuotientMap.map_nhds_eq]
    exact image_mem_map (m := projectiveClass ∘ θ) hN
  -- Take preimages under the passage to classes, which is continuous.
  suffices coneOver θ N ∈ 𝓝[coneOver θ univ] w from eventually_nhdsWithin_iff.1 this
  rw [coneOver_eq_preimage, coneOver_eq_preimage, image_univ]
  exact continuous_quot_mk.continuousWithinAt.preimage_mem_nhdsWithin'' image
    (projectiveClass_eq_iff.2 hw)

/-- **Uniqueness of lifts.** Two continuous maps from a connected space to `Y` that have the same
image in projective space and agree at one point are equal. -/
theorem eq_of_proportional {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {f g : Z → Y}
    (hf : Continuous f) (hg : Continuous g) (same : ∀ z, Proportional (θ (f z)) (θ (g z))) {z₀}
    (start : f z₀ = g z₀) : f = g :=
  h.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq hf hg
    (by simpa [funext_iff, Subtype.ext_iff]) z₀ start

/-- **Existence of lifts.** Let `g` map a convex set `Ω` to the cone over the image, and let it be
continuous as a map to projective space. Then `g` has, up to scalars, a continuous lift to `Y`
through any given point. -/
theorem exists_continuousOn_lift {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ω : Set Z} (hΩ : Convex ℝ Ω) {g : Z → κ → ℂ} (hg : ContinuousOn (projectiveClass ∘ g) Ω)
    (above : ∀ z ∈ Ω, g z ∈ coneOver θ univ)
    {z₀} (mem : z₀ ∈ Ω) (start : Proportional (θ x) (g z₀)) :
    ∃ f : Z → Y, ContinuousOn f Ω ∧ (∀ z ∈ Ω, Proportional (θ (f z)) (g z)) ∧ f z₀ = x := by
  -- On `Ω` the classes of `g` are points `c` of the image. Lift this map.
  have : Nonempty Y := ⟨x⟩
  have point (z) (hz : z ∈ Ω) : ∃ c : range (projectiveClass ∘ θ), c = projectiveClass (g z) := by
    simpa [coneOver] using above z hz
  choose! c hc using point
  have continuous : ContinuousOn c Ω := IsInducing.subtypeVal.continuousOn_iff.2 (hg.congr hc)
  have same {y z} (hz : z ∈ Ω) : π y = c z ↔ Proportional (θ y) (g z) := by
    simp [Subtype.ext_iff, hc z hz]
  simpa +contextual only [same] using
    h.isQuotientCoveringMap.isCoveringMap.isCoveringMapOn.exists_continuousOn_lift hΩ continuous
      (mapsTo_univ ..) mem ((same mem).2 start)

/-- **Monodromy.** Let the group `H` act by continuous maps on a simply connected, locally
path-connected space `Z`, and let `g` be a continuous invariant map from `Z` to the cone over the
image. Then `g` has, up to scalars, a lift to `Y` through any given point, and the lift is
equivariant for a homomorphism `H → Γ`. -/
theorem exists_equivariant_lift {H Z : Type*} [Group H] [TopologicalSpace Z]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] [MulAction H Z] [ContinuousConstSMul H Z]
    {g : Z → κ → ℂ} (hg : Continuous g) (invariant : ∀ (γ : H) z, g (γ • z) = g z)
    (above : ∀ z, g z ∈ coneOver θ univ) {z₀} (start : Proportional (θ x) (g z₀)) :
    ∃ (F : C(Z, Y)) (ρ : H →* Γ), F z₀ = x ∧ (∀ γ z, F (γ • z) = ρ γ • F z) ∧
      ∀ z, Proportional (θ (F z)) (g z) := by
  -- Lift the map from `Z` to the image that `g` defines.
  let point (z) : range (projectiveClass ∘ θ) :=
    ⟨projectiveClass (g z), by simpa [coneOver] using above z⟩
  have continuous : Continuous point := (continuous_quot_mk.comp hg).subtype_mk _
  obtain ⟨F, ρ, through, lifts, moves⟩ := h.isQuotientCoveringMap.exists_equivariant_lift
    (H := H) ⟨_, continuous⟩ (by simp [point, invariant]) (by simpa [point, Subtype.ext_iff])
  exact ⟨F, ρ, through, moves, by simpa [point, funext_iff, Subtype.ext_iff] using lifts⟩

end IsUniformization

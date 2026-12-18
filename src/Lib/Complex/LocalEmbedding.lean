import Lib.Complex.ChartedSet
import Lib.Complex.Variety.ProperImmersion
import Lib.Projective.Cone.Uniformization

/-!
# Local embeddings in projective space

This file inverts a map from a complex manifold to projective space locally, and lifts holomorphic
maps through it. The example is a bounded symmetric domain `X` mapped onto an embedded quotient
`Γ \ X`. In general `X` is a subset of a real normed space, with a complex chart `c o` centred at
each point `o`, and the map has finitely many homogeneous coordinates `θ p i`. It is a local
embedding if it is a holomorphic immersion (`IsLocalEmbedding`), which can be tested in one
parametrisation of `X` (`IsLocalEmbedding.of_comp`). Two vectors are `Proportional` if they differ
by a nonzero scalar, and `coneOver θ S` is the set of nonzero multiples of the `θ p` with `p ∈ S`.

Let one convex open set parametrise `X` (`HasGlobalChart`). Being an immersion, the map has
holomorphic local left inverses (`exists_holomorphic_local_leftInverse`). Composing with them shows
that a continuous map to `X` is holomorphic if its image in projective space is
(`IsProjectivelyHolomorphicOn`, `isHolomorphicMap`). If the map is semiproper
(`IsSemiproperAt`) and its fibres are the orbits of a free continuous action, then `X` is a
covering space of its image (`isUniformization`), and a map
from a convex open set to the image lifts to `X` if it is given by vectors that are analytic on the
whole set (`exists_lift`). This is used for arithmetic quotients and period maps.
-/

open Filter Set Topology

section

variable {X E κ : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ]
  {θ : X → κ → ℂ} {f : E → X} {Ω : Set E}

variable (θ f Ω) in
/-- Let `θ` be homogeneous coordinates on a space `X`. A map `f` from a complex normed space to `X`
is holomorphic on `Ω` in these coordinates: at each point of `Ω` it is continuous, and its composite
with `θ` is holomorphic as a map to projective space. This needs no complex structure on `X`. -/
structure IsProjectivelyHolomorphicOn : Prop where
  continuousAt : ∀ z ∈ Ω, ContinuousAt f z
  /-- Near `z` the image of `f w` has homogeneous coordinates `g w` that are analytic in `w`. -/
  exists_analyticAt : ∀ z ∈ Ω, ∃ g, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, Proportional (θ (f w)) (g w)

/-- The affine coordinates of a holomorphic map in a chart `θ_c ≠ 0` that contains its values are
analytic. -/
theorem IsProjectivelyHolomorphicOn.analyticOnNhd_div (hf : IsProjectivelyHolomorphicOn θ f Ω) {c}
    (ne : ∀ z ∈ Ω, θ (f z) c ≠ 0) (i) : AnalyticOnNhd ℂ (fun w ↦ θ (f w) i / θ (f w) c) Ω := by
  intro z hz
  obtain ⟨g, analytic, near⟩ := hf.exists_analyticAt z hz
  have quotient : AnalyticAt ℂ (fun w ↦ g w i / g w c) z :=
    (analyticAt_pi_iff.1 analytic i).div (analyticAt_pi_iff.1 analytic c)
      (near.self_of_nhds.apply_ne_zero (ne z hz))
  exact quotient.congr (near.mono fun _ h ↦ h.div_eq i c)

end

namespace ChartedSet

variable {P E V κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype κ] {X S : Set P}
  {c : P → P → V} {θ : P → κ → ℂ} {p : P} {f : E → P} {Ω : Set E} {z : E}
  {w : κ → ℂ}

/-- Let a nonempty set `S` have a chart of dimension `d` in which `θ` is an immersion in projective
space. Then the cone over its image is the image of a connected open set of dimension `d + 1` under
an analytic immersion. -/
theorem Chart.isImmersed_coneOver {d : ℕ} (χ : Chart S c d) (hp : p ∈ S)
    (immersion : ∀ v ∈ χ.target, IsProjectiveImmersionAt (θ ∘ χ.point) v) :
    (coneOver θ S).IsImmersed (d + 1) := by
  simpa [← coneOver_image, χ.bijOn_point.image_eq] using _root_.isImmersed_coneOver χ.isOpen_target
    (χ.convex_target.isConnected ⟨_, χ.coord_mem hp⟩) immersion

/-- A finite family of holomorphic functions is analytic along a holomorphic map. -/
theorem IsHolomorphicMap.analyticOnNhd_pi (hf : IsHolomorphicMap X c f Ω)
    (hθ : ∀ i, IsHolomorphic X c (θ · i)) : AnalyticOnNhd ℂ (θ ∘ f) Ω :=
  .pi fun i ↦ (hθ i).analyticOnNhd_comp hf

variable (X c θ) in
/-- The homogeneous coordinates `θ` define a holomorphic immersion of `X` in projective space. Such
a map is locally injective, but need not be injective: a covering map onto a submanifold is an
example. -/
structure IsLocalEmbedding : Prop where
  /-- Each coordinate is a holomorphic function on `X`. -/
  isHolomorphic : ∀ i, IsHolomorphic X c (θ · i)
  /-- The coordinates have no common zero on `X`. -/
  ne_zero : ∀ p ∈ X, θ p ≠ 0
  /-- The map to projective space is an immersion: for a holomorphic map `f` to `X`, if the
  derivative of `θ ∘ f` at `z` along `v` is a multiple of `θ (f z)`, then that of `f` is zero. -/
  immersion : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → P} {Ω : Set E}
    {z v : E}, IsHolomorphicMap X c f Ω → z ∈ Ω →
      fderiv ℂ (θ ∘ f) z v ∈ ℂ ∙ θ (f z) → fderiv ℝ f z v = 0

namespace IsLocalEmbedding

/-- Let `π` parametrise `X`: it is real differentiable and has a holomorphic section `ψ` on `X`.
Holomorphic coordinates `θ` are a local embedding if `θ ∘ π` is an immersion in projective space
at the parameter of each point. -/
theorem of_comp {π : E → P} {ψ : P → E} (hθ : ∀ i, IsHolomorphic X c (θ · i))
    (hψ : IsHolomorphic X c ψ) (hπ : ∀ p ∈ X, DifferentiableAt ℝ π (ψ p))
    (inverse : ∀ p ∈ X, π (ψ p) = p)
    (immersion : ∀ p ∈ X, IsProjectiveImmersionAt (θ ∘ π) (ψ p)) : IsLocalEmbedding X c θ where
  isHolomorphic := hθ
  ne_zero p hp := inverse p hp ▸ (immersion p hp).ne_zero
  immersion {_ _ _ f _ z v} hf hz stationary := by
    -- Near `z` the map `f` is `π ∘ g`, with `g = ψ ∘ f` holomorphic. As `θ ∘ π` is an immersion,
    -- the derivative of `g` along `v` is zero.
    let g := ψ ∘ f
    have hg : DifferentiableAt ℂ g z := (hψ.analyticOnNhd_comp hf z hz).differentiableAt
    have factor : f =ᶠ[𝓝 z] π ∘ g :=
      (hf.eventually_mem z hz).mono fun _ mem ↦ (inverse _ mem).symm
    have at_z : IsProjectiveImmersionAt (θ ∘ π) (g z) := immersion _ (hf.mapsTo hz)
    rw [(factor.fun_comp θ).fderiv_eq, ← Function.comp_assoc,
      fderiv_comp z at_z.analyticAt.differentiableAt hg, factor.eq_of_nhds] at stationary
    rw [factor.fderiv_eq,
      ((hπ _ (hf.mapsTo hz)).hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)).fderiv]
    simp [at_z.eq_zero (fderiv ℂ g z v) stationary]

variable (h : IsLocalEmbedding X c θ)
include h

/-! ### Immersion -/

/-- In a chart `χ` of a subset of `X`, the map `θ` is analytic and nonzero, and the map to
projective space that it defines has injective differential. -/
theorem isProjectiveImmersionAt {d : ℕ} (χ : Chart S c d) (subset : S ⊆ X) {v}
    (hv : v ∈ χ.target) : IsProjectiveImmersionAt (θ ∘ χ.point) v := by
  have hχ := χ.isHolomorphicMap_point.mono_right subset
  refine ⟨hχ.analyticOnNhd_pi h.isHolomorphic v hv, h.ne_zero _ (hχ.mapsTo hv),
    fun _ stationary ↦ (map_eq_zero_iff _ (χ.injective_fderiv_point hv)).1 ?_⟩
  exact h.immersion hχ hv stationary

/-! ### Local inverses -/

variable [HasGlobalChart X c]

/-- Let `p ∈ X` and let `w` be a nonzero multiple of `θ p`. There is a map `β` to `X`, holomorphic
at `w`, such that `β w' = x` for every `x ∈ X` near `p` and every nonzero multiple `w'` of `θ x`. -/
theorem exists_holomorphic_local_leftInverse (hp : p ∈ X) (hw : Proportional (θ p) w) :
    ∃ β : (κ → ℂ) → P, IsHolomorphicMap X c β {w} ∧
      ∀ᶠ x in 𝓝[X] p, ∀ w', Proportional (θ x) w' → β w' = x := by
  -- In a chart `χ` the map `θ` is a projective immersion, so it has a local left inverse `ψ` with
  -- values in the coordinates. Take for `β` the point with these coordinates.
  obtain ⟨d, ⟨χ⟩⟩ := HasGlobalChart.exists_globalChart X c
  have mem : χ.coord p ∈ χ.target := χ.coord_mem hp
  obtain ⟨ψ, -, analytic,
      inverse : ∀ᶠ v in 𝓝 (χ.coord p), ∀ w', Proportional (θ (χ.point v)) w' → ψ w' = v⟩ :=
    (h.isProjectiveImmersionAt χ subset_rfl mem).exists_analyticAt_local_leftInverse
  have above : Proportional (θ (χ.point (χ.coord p))) w := by rwa [χ.point_coord hp]
  have ψ_eq : ψ w = χ.coord p := inverse.self_of_nhds w above
  refine ⟨χ.point ∘ ψ, χ.isHolomorphicMap_point.comp (forall_eq.2 (analytic w above))
    (mapsTo_singleton.2 (ψ_eq ▸ mem)), ?_⟩
  filter_upwards [(χ.analyticOnNhd_coord.continuousOn p hp).eventually inverse,
    self_mem_nhdsWithin] with x inverse_x hx w' proportional
  have coord : ψ w' = χ.coord x := inverse_x w' (by rwa [χ.point_coord hx])
  rw [Function.comp_apply, coord, χ.point_coord hx]

/-- The map to projective space is locally injective: two points of `X` near `p` with proportional
coordinates are equal. -/
theorem eventually_eq_of_proportional (hp : p ∈ X) :
    ∀ᶠ q in 𝓝[X] p ×ˢ 𝓝[X] p, Proportional (θ q.1) (θ q.2) → q.1 = q.2 := by
  obtain ⟨β, -, inverse⟩ := h.exists_holomorphic_local_leftInverse hp .rfl
  filter_upwards [inverse.prod_mk inverse] with q ⟨first, second⟩ proportional
  rw [← first _ proportional, second _ .rfl]

/-- **A continuous lift of an analytic map is holomorphic.** A map to `X` that is holomorphic in the
homogeneous coordinates `θ` is holomorphic in the charts of `X`. -/
theorem isHolomorphicMap {f : E → X} (hf : IsProjectivelyHolomorphicOn (fun x : X ↦ θ x) f Ω) :
    IsHolomorphicMap X c (f ·) Ω := by
  -- Near `z` it is `β ∘ g`, for a local left inverse `β` of `θ`.
  refine .of_locally fun z hz ↦ ?_
  obtain ⟨g, hg, above⟩ := hf.exists_analyticAt z hz
  obtain ⟨β, hβ, inverse⟩ := h.exists_holomorphic_local_leftInverse (f z).2 above.self_of_nhds
  refine ⟨β ∘ g, hβ.comp (forall_eq.2 hg) (mapsTo_singleton.2 rfl), ?_⟩
  filter_upwards [hf.continuousAt z hz ((map_nhds_subtype_val (f z)).le inverse), above]
    with z' inverse using inverse _

/-! ### Lifting -/

variable {Γ : Type} [Group Γ] [MulAction Γ X]

/-- Let the fibres of the immersion `θ` be the orbits of a free continuous action. Near each of its
points let the cone over the image come from a compact subset of `X` (`IsSemiproperAt`). Then `X`
covers its image in projective space (`IsUniformization`). -/
theorem isUniformization [ContinuousConstSMul Γ X]
    (proper : ∀ w ∈ coneOver θ X, IsSemiproperAt θ X w)
    (fibres : ∀ x x' : X, Proportional (θ x) (θ x') ↔ ∃ γ : Γ, x' = γ • x)
    (free : ∀ (x : X) (γ : Γ), γ • x = x → γ = 1) :
    IsUniformization Γ fun x : X ↦ θ x := by
  -- Semiproperness and local injectivity pass from the subset `X` to the subtype.
  have semiproper (x : X) : IsSemiproperAt (fun x : X ↦ θ x) univ (θ x) :=
    (IsInducing.subtypeVal.isSemiproperAt_comp_iff (by simp)).2 (proper _ ⟨x, x.2, .rfl⟩)
  have injective (x : X) :
      ∀ᶠ p : X × X in 𝓝 x ×ˢ 𝓝 x, Proportional (θ p.1) (θ p.2) → p.1 = p.2 := by
    simpa [← map_nhds_subtype_val, prod_map_map_eq, Subtype.ext_iff] using
      h.eventually_eq_of_proportional x.2
  exact .of_isSemiproperAt (continuous_pi fun i ↦ (h.isHolomorphic i).continuousOn.domRestrict)
    semiproper injective fibres free

variable (uniform : IsUniformization Γ fun x : X ↦ θ x)
include uniform

open Submodule in
/-- **Lifting.** Let `X` cover its image in projective space (`IsUniformization`), and let `Ω` be
open and convex. Let a map from `Ω` to the image be given by analytic vectors `u y l` that
span the line of a point of the image for each `y ∈ Ω`. It lifts to a holomorphic map `f : Ω → X`,
with any value `f z = p` above the image of `z`. -/
theorem exists_lift (hΩ : IsOpen Ω) (convex : Convex ℝ Ω) {ρ : Type} {u : E → ρ → κ → ℂ}
    (analytic : ∀ l, AnalyticOnNhd ℂ (u · l) Ω)
    (maps : ∀ y ∈ Ω, ∃ w ∈ coneOver θ X, span ℂ (range (u y)) = ℂ ∙ w)
    (hz : z ∈ Ω) {p : X} (start : span ℂ (range (u z)) = ℂ ∙ θ p) :
    ∃ f, IsHolomorphicMap X c f Ω ∧ f z = p ∧ ∀ y ∈ Ω, span ℂ (range (u y)) = ℂ ∙ θ (f y) := by
  -- A vector `u y l ≠ 0` stays nonzero near `y`, so gives analytic coordinates for the lines `w`.
  choose! w cone spans using maps
  have coordinates (y) (hy : y ∈ Ω) :
      ∃ g, AnalyticAt ℂ g y ∧ ∀ᶠ y' in 𝓝 y, Proportional (w y') (g y') := by
    obtain ⟨x, hx, above⟩ := cone y hy
    obtain ⟨l, ne⟩ : ∃ l, u y l ≠ 0 := by simpa [← spans y hy] using
      (span_singleton_eq_bot (R := ℂ)).not.2 (above.ne_zero (h.ne_zero _ hx))
    refine ⟨(u · l), analytic l y hy, ?_⟩
    filter_upwards [hΩ.mem_nhds hy, (analytic l y hy).continuousAt.eventually_ne ne] with y' hy' ne
    exact .of_mem_span ((spans y' hy').le (subset_span ⟨l, rfl⟩)) ne
  -- So the lines vary continuously, and have a continuous lift `f` through `p`.
  have continuous (y) (hy : y ∈ Ω) : ContinuousAt (projectiveClass ∘ w) y := by
    obtain ⟨g, hg, same⟩ := coordinates y hy
    refine (continuous_quot_mk.continuousAt.comp hg.continuousAt).congr ?_
    filter_upwards [same] with y' same using projectiveClass_eq_iff.2 same.symm
  obtain ⟨f, hf, lift : ∀ y ∈ Ω, Proportional (θ (f y)) (w y), through⟩ :=
    uniform.exists_continuousOn_lift convex (x := p)
      (continuousOn_of_forall_continuousAt continuous) (by simpa [coneOver] using cone)
      hz (proportional_iff_span_eq.2 (start.symm.trans (spans z hz)))
  -- It is holomorphic, as it has the same analytic coordinates.
  have holomorphic : IsHolomorphicMap X c (f ·) Ω := by
    refine h.isHolomorphicMap ⟨fun y hy ↦ hf.continuousAt (hΩ.mem_nhds hy), fun y hy ↦ ?_⟩
    obtain ⟨g, hg, same⟩ := coordinates y hy
    refine ⟨g, hg, ?_⟩
    filter_upwards [hΩ.mem_nhds hy, same] with y' hy' using (lift y' hy').trans
  exact ⟨_, holomorphic, congr($through),
    fun y hy ↦ (spans y hy).trans (proportional_iff_span_eq.1 (lift y hy)).symm⟩

end IsLocalEmbedding

end ChartedSet

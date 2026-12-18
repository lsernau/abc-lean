import Lib.Complex.RiemannDomain.Defs
import Lib.Topology.PrincipalCovering
import Lib.Topology.ProperCovering

/-!
# Sheets and sections of a Riemann domain

This file collects the topological facts about local inverses of the projection of a Riemann domain,
that is, of a local homeomorphism `p : X → E`. The sheet `p.sheet x` is a chosen local inverse of
`p` that sends `p x` to `x`. A section over `B ⊆ E` is a map `s`, continuous on `B`, with
`p ∘ s = id` on `B` (`IsSectionOn`).

Near a point, every continuous lift of a map runs on one sheet (`eventuallyEq_sheet_comp`). In
particular a section over a neighbourhood of `ξ` agrees near `ξ` with the sheet through `s ξ`, so a
local property defined by sheets can be tested on any section. If `p` is a covering over a convex
set `B` of a real normed space, each point above `B` lies on a section over `B`
(`exists_isSectionOn_of_isCoveringMapOn`). The calculus on Riemann domains, from
`Lib.Complex.RiemannDomain.Holomorphic` on, rests on these facts.
-/

open Filter Metric Set Topology

namespace RiemannDomain

section Topology

variable {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] (p : RiemannDomain X E)

theorem continuous : Continuous p := p.isLocalHomeomorph.continuous

theorem isOpenMap : IsOpenMap p := p.isLocalHomeomorph.isOpenMap

/-- The sheet through `x` sends `p x` to `x`. -/
@[simp] theorem sheet_apply_self (x : X) : p.sheet x (p x) = x :=
  p.isLocalHomeomorph.localInverseAt_apply_self

/-- The sheet through `x` is defined at `p x`. -/
theorem mem_sheet_source (x : X) : p x ∈ (p.sheet x).source :=
  p.isLocalHomeomorph.apply_self_mem_localInverseAt_source

/-- The point `x` lies in the image of the sheet through `x`. -/
theorem mem_sheet_target (x : X) : x ∈ (p.sheet x).target :=
  p.isLocalHomeomorph.self_mem_localInverseAt_target

/-- The sheet through `x` is defined on a neighbourhood of `p x`. -/
theorem sheet_source_mem_nhds (x : X) : (p.sheet x).source ∈ 𝓝 (p x) :=
  (p.sheet x).open_source.mem_nhds (p.mem_sheet_source x)

/-- A sheet is a right inverse of the projection on its domain of definition. -/
theorem apply_sheet {x : X} {ξ : E} (hξ : ξ ∈ (p.sheet x).source) : p (p.sheet x ξ) = ξ :=
  p.isLocalHomeomorph.apply_localInverseAt_of_mem hξ

/-- The sheet through `x` is a right inverse of the projection near `p x`. -/
theorem eventually_apply_sheet (x : X) : ∀ᶠ ξ in 𝓝 (p x), p (p.sheet x ξ) = ξ :=
  eventually_of_mem (p.sheet_source_mem_nhds x) fun _ ↦ p.apply_sheet

/-- The sheet through `x` is a left inverse of the projection near `x`. -/
theorem eventually_sheet_apply (x : X) : ∀ᶠ y in 𝓝 x, p.sheet x (p y) = y := by
  simpa [sheet] using (p.sheet x).eventually_right_inverse (p.mem_sheet_target x)

theorem continuousAt_sheet (x : X) : ContinuousAt (p.sheet x) (p x) :=
  (p.sheet x).continuousAt (p.mem_sheet_source x)

/-- The sheet through `x` maps the neighbourhood filter of `p x` to that of `x`. -/
theorem map_sheet_nhds (x : X) : Filter.map (p.sheet x) (𝓝 (p x)) = 𝓝 x := by
  simpa using (p.sheet x).map_nhds_eq (p.mem_sheet_source x)

/-- A property holds near `x` if and only if it holds on the sheet near `p x`. -/
theorem eventually_nhds_iff_eventually_sheet {P : X → Prop} {x : X} :
    (∀ᶠ y in 𝓝 x, P y) ↔ ∀ᶠ ξ in 𝓝 (p x), P (p.sheet x ξ) := by
  rw [← p.map_sheet_nhds, eventually_map]

/-- If two functions agree near `x`, their composites with the sheet through `x` agree near
`p x`. -/
theorem comp_sheet_congr {f g : X → F} {x : X} (h : f =ᶠ[𝓝 x] g) :
    f ∘ p.sheet x =ᶠ[𝓝 (p x)] g ∘ p.sheet x :=
  p.eventually_nhds_iff_eventually_sheet.1 h

/-- Continuity at `x` can be read on the sheet through `x`. -/
theorem continuousAt_of_comp_sheet [TopologicalSpace F] {f : X → F} {x : X}
    (hf : ContinuousAt (f ∘ p.sheet x) (p x)) : ContinuousAt f x := by
  simpa [ContinuousAt, ← p.map_sheet_nhds x] using hf

/-- The composite of `g ∘ p` with the sheet through `x` agrees with `g` near `p x`. -/
theorem comp_comp_sheet (g : E → F) (x : X) : (g ∘ p) ∘ p.sheet x =ᶠ[𝓝 (p x)] g :=
  (p.eventually_apply_sheet x).mono fun _ hξ ↦ congrArg g hξ

/-- The inverses of the sheets are charts of `X` with values in `E`. -/
noncomputable abbrev chartedSpace : ChartedSpace E X :=
  ⟨_, fun x ↦ (p.sheet x).symm, p.mem_sheet_target, mem_range_self⟩

include p in
/-- A Riemann domain over a locally compact space is locally compact. -/
theorem locallyCompactSpace [LocallyCompactSpace E] : LocallyCompactSpace X :=
  let _ := p.chartedSpace
  ChartedSpace.locallyCompactSpace E X

include p in
/-- A Riemann domain over a locally path connected space is locally path connected. -/
theorem locallyPathConnectedSpace [LocallyPathConnectedSpace E] : LocallyPathConnectedSpace X :=
  let _ := p.chartedSpace
  ChartedSpace.locallyPathConnectedSpace E X

/-! ### Lifts and sections -/

variable {T : Type*} [TopologicalSpace T] {β : T → X} {ψ : T → E} {w : T}

/-- **Lifts are locally unique.** Let `β` be continuous at `w` and lie over `ψ` near `w`. Then near
`w` it is `ψ` followed by the sheet through `β w`. -/
theorem eventuallyEq_sheet_comp (hβ : ContinuousAt β w) (lifts : p ∘ β =ᶠ[𝓝 w] ψ) :
    β =ᶠ[𝓝 w] p.sheet (β w) ∘ ψ := by
  filter_upwards [hβ.eventually (p.eventually_sheet_apply (β w)), lifts] with t on_sheet above
  exact on_sheet.symm.trans (congrArg _ above)

/-- A continuous lift `β` of an open map is open: it sends the neighbourhoods of `w` to
neighbourhoods of `β w`. -/
theorem nhds_le_map_of_lifts (hβ : ContinuousAt β w) (lifts : p ∘ β =ᶠ[𝓝 w] ψ) (hψ : IsOpenMap ψ) :
    𝓝 (β w) ≤ map β (𝓝 w) :=
  calc 𝓝 (β w) = map (p.sheet (β w)) (𝓝 (ψ w)) := lifts.eq_of_nhds ▸ (p.map_sheet_nhds _).symm
    _ ≤ map (p.sheet (β w)) (map ψ (𝓝 w)) := map_mono (hψ.nhds_le w)
    _ = map β (𝓝 w) := (map_congr (p.eventuallyEq_sheet_comp hβ lifts)).symm

/-- `s` is a continuous section of the projection `p` over `B`: it is continuous on `B`, and
`p (s ξ) = ξ` for `ξ ∈ B`. Its values outside `B` play no role. -/
structure IsSectionOn (s : E → X) (B : Set E) : Prop where
  continuousOn : ContinuousOn s B
  /-- The point `s ξ` lies above `ξ`. -/
  apply_eq : ∀ ξ ∈ B, p (s ξ) = ξ

/-- A sheet is a continuous section over its domain of definition. -/
theorem isSectionOn_sheet (x : X) : p.IsSectionOn (p.sheet x) (p.sheet x).source where
  continuousOn := (p.sheet x).continuousOn
  apply_eq _ := p.apply_sheet

namespace IsSectionOn

variable {p} {s t : E → X} {B B' : Set E} {ξ : E}

theorem mono (hs : p.IsSectionOn s B) (h : B' ⊆ B) : p.IsSectionOn s B' where
  continuousOn := hs.continuousOn.mono h
  apply_eq ξ hξ := hs.apply_eq ξ (h hξ)

/-- A continuous section `s` over a neighbourhood of `ξ` agrees near `ξ` with the sheet through
`s ξ`. -/
theorem eventuallyEq_sheet (hs : p.IsSectionOn s B) (hξ : B ∈ 𝓝 ξ) : s =ᶠ[𝓝 ξ] p.sheet (s ξ) :=
  p.eventuallyEq_sheet_comp (hs.continuousOn.continuousAt hξ) (eventually_of_mem hξ hs.apply_eq)

/-- On a Hausdorff Riemann domain, two continuous sections over a connected set that agree at one of
its points agree on the whole set. -/
theorem eqOn [T2Space X] (hs : p.IsSectionOn s B) (ht : p.IsSectionOn t B)
    (hB : IsPreconnected B) {ξ : E} (hξ : ξ ∈ B) (h : s ξ = t ξ) : EqOn s t B :=
  (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn p.isLocalHomeomorph.isLocallyInjective hB
    hs.continuousOn ht.continuousOn (fun η hη ↦ (hs.apply_eq η hη).trans (ht.apply_eq η hη).symm)
    hξ h

end IsSectionOn

end Topology

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : RiemannDomain X E)

/-- If `p` is a covering over a convex set `B`, then through each point above `B` there is a
continuous section over `B`. -/
theorem exists_isSectionOn_of_isCoveringMapOn {Ω B : Set E} (hp : IsCoveringMapOn p Ω)
    (convex : Convex ℝ B) (hBΩ : B ⊆ Ω) {x : X} (hx : p x ∈ B) :
    ∃ s, p.IsSectionOn s B ∧ s (p x) = x :=
  have ⟨s, continuousOn, apply_eq, through⟩ :=
    hp.exists_continuousOn_lift convex continuousOn_id hBΩ hx rfl
  ⟨s, ⟨continuousOn, apply_eq⟩, through⟩

end RiemannDomain

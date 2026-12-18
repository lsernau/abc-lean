import Lib.Topology.Monodromy
import Lib.Topology.ProperCovering

/-!
# The universal covering

This file constructs the universal covering of a space `Y`, for use in the uniformisation theorem
(`Lib.Complex.Uniformization.Covering`) and for multivalued functions
(`Lib.Complex.Multivalued.Basic`). A connected manifold has a simply connected covering space
(`exists_simplyConnectedSpace_isCoveringMap`), and so has each connected open part of it
(`IsOpen.exists_simplyConnectedSpace_isCoveringMapOn`). Fixed paths from a base point close each
path to a loop. The loops of short paths, within simply connected neighbourhoods, are a cocycle with
values in the fundamental group, and the universal covering is the covering space of this cocycle.

Reference: Hatcher, Algebraic Topology, 2002, §1.3; Steenrod, The Topology of Fibre Bundles, 1951,
§14.
-/

open CategoryTheory Filter Set Topology unitInterval Path.Homotopic

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {x y : Y}

/-- Two paths in a simply connected set with the same ends are homotopic. -/
theorem IsSimplyConnected.homotopic (hU : IsSimplyConnected U) {γ δ : Path x y} (hγ : range γ ⊆ U)
    (hδ : range δ ⊆ U) : γ.Homotopic δ := by
  have := hU.simplyConnectedSpace
  let inside {η : Path x y} (hη : range η ⊆ U) :
      Path (⟨x, hγ γ.source_mem_range⟩ : U) ⟨y, hγ γ.target_mem_range⟩ :=
    { toFun t := ⟨η t, hη (mem_range_self t)⟩, source' := by simp, target' := by simp }
  exact (SimplyConnectedSpace.paths_homotopic (inside hγ) (inside hδ)).map
    ⟨_, continuous_subtype_val⟩

variable (Y) in
/-- In a path connected space the classes of paths between any two points are identified with one
group, the fundamental group, so that concatenation becomes multiplication. For this close each path
to a loop, by fixed paths from a base point. -/
theorem FundamentalGroupoid.exists_equiv_map_trans [PathConnectedSpace Y] :
    ∃ (G : Type) (_ : Group G) (loop : ∀ {x y : Y}, Path.Homotopic.Quotient x y ≃ G),
      ∀ {x y z} (c : Path.Homotopic.Quotient x y) (d : Path.Homotopic.Quotient y z),
        loop (c.trans d) = loop c * loop d := by
  -- The classes are the morphisms of the fundamental groupoid. Send `c : x ⟶ y` to the loop
  -- `(p x)⁻¹ c (p y)` at `o`, where `p x` is a fixed class from `x` to `o`.
  obtain ⟨o⟩ : Nonempty Y := inferInstance
  let p (x) := asIso (fromPath (.mk (PathConnectedSpace.somePath x o)))
  exact ⟨mk o ⟶ mk o, inferInstance, fun {x y} ↦ (p x).homCongr (p y),
    fun {x y z} ↦ (p x).homCongr_comp (p y) (p z)⟩

/-- Let `Y` be path connected and locally path connected, and let its points have simply connected
neighbourhoods. Then there are classes `β a x` of paths from `a` to `x` with two properties. They
are a cocycle: `β a x` followed by `β x y` is `β a y`, for `x` near `a` and `y` near `x`. And the
piece of any path `γ` from a time `s` to a nearby time `t` has the class `β (γ s) (γ t)`. -/
theorem Path.Homotopic.exists_cocycle [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (locally : ∀ y : Y, ∃ U ∈ 𝓝 y, IsSimplyConnected U) :
    ∃ β : ∀ a x : Y, Path.Homotopic.Quotient a x,
      (∀ a, ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, (β a x).trans (β x y) = β a y) ∧
      ∀ {x y} (γ : Path x y) (s : I), ∀ᶠ t in 𝓝 s, β (γ s) (γ t) = .mk (γ.subpath s t) := by
  -- Take the class of a path `δ a x` from `a` to `x` in the neighbourhood `U a`.
  choose U near simple using locally
  have (a x : Y) : Nonempty (Path a x) := PathConnectedSpace.joined a x
  choose! δ inside using fun a ↦ (simple a).isPathConnected.joinedIn a (mem_of_mem_nhds (near a))
  simp only [← range_subset_iff] at inside
  let β (a x) : Path.Homotopic.Quotient a x := .mk (δ a x)
  have short {a x} (γ : Path a x) (hγ : range γ ⊆ U a) : β a x = .mk γ :=
    Quotient.eq.2 ((simple a).homotopic (inside a x (hγ γ.target_mem_range)) hγ)
  refine ⟨β, fun a ↦ ?cocycle, fun γ s ↦ ?pieces⟩
  case cocycle =>
    -- Go from `a` to `x`, and on to `y`, without leaving `U a`.
    filter_upwards [near a, eventually_mem_nhds_iff.2 (near a)] with x mem inner
    filter_upwards [pathComponentIn_mem_nhds (inter_mem inner (near x))] with y ⟨γ, hγ⟩
    obtain ⟨in_a, in_x⟩ := subset_inter_iff.1 (range_subset_iff.2 hγ)
    rw [short γ in_x, ← Quotient.mk_trans,
      short ((δ a x).trans γ) (by simp [Path.trans_range, in_a, inside a x mem])]
  case pieces =>
    have stays : ∀ᶠ t in 𝓝 s, uIcc s t ⊆ γ ⁻¹' U (γ s) :=
      (tendsto_const_nhds.uIcc tendsto_id).eventually <|
        eventually_smallSets_subset.2 (γ.continuous.continuousAt (near _))
    exact stays.mono fun t stays ↦ short _ (by simpa)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Y]
include E

/-- Each point of a manifold has a simply connected neighbourhood: a ball in a chart. -/
theorem ChartedSpace.exists_isSimplyConnected (y : Y) : ∃ U ∈ 𝓝 y, IsSimplyConnected U := by
  let e := chartAt E y
  obtain ⟨r, pos, small⟩ := Metric.mem_nhds_iff.1 (chart_target_mem_nhds E y)
  have := Metric.contractibleSpace_ball (x := e y) pos
  have := (e.symm.homeomorphOfImageSubsetSource small rfl).symm.contractibleSpace
  refine ⟨e.symm '' Metric.ball (e y) r, ?_, .ofContractible _⟩
  simpa [e] using e.symm.image_mem_nhds (mem_chart_target E y) (Metric.ball_mem_nhds _ pos)

variable (Y) in
/-- **The universal covering**: a connected manifold has a simply connected covering space. -/
theorem exists_simplyConnectedSpace_isCoveringMap [ConnectedSpace Y] :
    ∃ (S : Type) (_ : TopologicalSpace S) (π : S → Y), SimplyConnectedSpace S ∧
      IsCoveringMap π ∧ π.Surjective := by
  -- Take the covering of the cocycle given by the loops of short paths.
  have := ChartedSpace.locallyPathConnectedSpace E Y
  have : PathConnectedSpace Y := .of_locallyPathConnectedSpace
  obtain ⟨G, _, loop, loop_trans⟩ := FundamentalGroupoid.exists_equiv_map_trans Y
  obtain ⟨β, cocycle, short⟩ :=
    exists_cocycle (ChartedSpace.exists_isSimplyConnected (Y := Y) E)
  obtain ⟨topology, covering, transport⟩ :=
    exists_isCoveringMap_of_mul_cocycle (κ := fun a x ↦ loop (β a x))
      (by simpa only [← loop_trans, loop.injective.eq_iff] using cocycle)
  -- Along a lift `Γ` of `γ` the second coordinate is multiplied by the loop of `γ`, since this
  -- holds for the short pieces.
  have ends {x y} {e e' : Y × G} (γ : Path x y) (Γ : Path e e')
      (lifts : ∀ t, (Γ t).1 = γ t) : e'.2 = e.2 * loop (.mk γ) := by
    have piece (s) : ∀ᶠ t in 𝓝 s, (Γ t).2 = (Γ s).2 * loop (.mk (γ.subpath s t)) := by
      filter_upwards [short γ s, (Γ.continuousAt s).eventually (transport _)] with t short moved
      rwa [← short, ← lifts, ← lifts]
    have constant : IsLocallyConstant fun t ↦ (Γ t).2 * loop (.mk (γ.subpath t 1)) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun s ↦ (piece s).mono fun t eq ↦ ?_
      rw [eq, mul_assoc, ← loop_trans]
      exact congr(_ * loop $(mk_subpath_trans_mk_subpath γ s t 1))
    calc e'.2 = (Γ 1).2 * loop (.mk (γ.subpath 1 1)) := by rw [← (piece 1).self_of_nhds, Γ.target]
      _ = (Γ 0).2 * loop (.mk (γ.subpath 0 1)) := constant.apply_eq_of_preconnectedSpace 1 0
      _ = e.2 * loop (.mk γ) := by
          obtain ⟨f, rfl, rfl⟩ := γ
          simp
  -- So two points are joined by the lift of a path whose loop is the quotient of their coordinates.
  have joined (e e' : Y × G) : Joined e e' := by
    obtain ⟨γ, hγ⟩ : ∃ γ : Path e.1 e'.1, loop (.mk γ) = e.2⁻¹ * e'.2 :=
      loop.surjective.comp Quotient.mk_surjective _
    obtain ⟨Γ, lifts, start⟩ := covering.exists_path_lifts γ e γ.source
    refine ⟨Γ, start, Prod.ext ?_ ?_⟩
    · exact (congrFun lifts 1).trans γ.target
    · simpa [hγ] using ends γ ⟨Γ, start, rfl⟩ (congrFun lifts)
  -- The ends of a path determine the class of its projection, on which a covering is injective.
  refine ⟨_, topology, _, ?_, covering, Prod.fst_surjective⟩
  refine simply_connected_iff_paths_homotopic'.2 ⟨⟨inferInstance, joined⟩, fun Γ Γ' ↦ ?_⟩
  have same : loop (.mk (Γ.map covering.continuous)) = loop (.mk (Γ'.map covering.continuous)) := by
    simpa using (ends (Γ.map covering.continuous) Γ fun _ ↦ rfl).symm.trans
      (ends (Γ'.map covering.continuous) Γ' fun _ ↦ rfl)
  exact Quotient.eq.1 (covering.injective_path_homotopic_map _ _ (loop.injective same))

/-- A connected open part `U` of a Hausdorff manifold has a simply connected Hausdorff covering
space. -/
theorem IsOpen.exists_simplyConnectedSpace_isCoveringMapOn [T2Space Y] (hU : IsOpen U)
    (connected : IsConnected U) : ∃ (S : Type) (_ : TopologicalSpace S) (π : S → Y),
      SimplyConnectedSpace S ∧ T2Space S ∧ IsCoveringMapOn π U ∧ range π = U := by
  let V : TopologicalSpace.Opens Y := ⟨U, hU⟩
  have : ConnectedSpace V := isConnected_iff_connectedSpace.1 connected
  obtain ⟨S, _, c, simple, hc, onto⟩ := exists_simplyConnectedSpace_isCoveringMap V E
  exact ⟨S, _, Subtype.val ∘ c, simple, hc.isSeparatedMap.t2Space hc.continuous,
    .of_isCoveringMap_subtype hU (fun z ↦ (c z).2) hc, (onto.range_comp _).trans Subtype.range_val⟩

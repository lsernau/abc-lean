import Lib.Complex.Holomorphic.ZeroSet
import Lib.Complex.Holomorphic.LeftInverse
import Lib.Topology.Condensation

/-!
# Uncountable subsets of analytic sets

This file proves two facts on complex analytic sets that the Ax–Schanuel theorem needs, without
local parametrisation at singular points. Let `E` be a complex vector space of finite dimension; an
*analytic set* in `Ω ⊆ E` is the set of common zeros of holomorphic functions on `Ω`. The first fact
is that an uncountable part of any uncountable set lies on a *patch*, a holomorphic image of a
convex open set in a complex normed space, so densely that no nonzero holomorphic function on that
open set vanishes on it (`exists_patch`, stated for filters). The proof is by induction on the
dimension, with the implicit function theorem.

The second is a weak identity theorem: if one holomorphic function vanishes at `c` and has no other
zero on an analytic set `Z` in `Ω` near `c`, then each analytic set in `Ω` with uncountably many
points of `Z` close enough to `c` contains `c` (`IsAnalyticIn.identity_theorem`). It follows from a
weak form of the proper mapping theorem for one function
(`IsAnalyticIn.countable_image_inter_ball`), which rests on the open mapping theorem on a patch
(`IsAnalyticIn.countable_image_sdiff_interior`).
`Lib.AxSchanuel.Closure` uses the patches, and `Lib.AxSchanuel.Theorem` the identity theorem.

Reference: Remmert, Projektionen analytischer Mengen, 1956, and Holomorphe und meromorphe
Abbildungen komplexer Räume, 1957; Demailly, Complex analytic and differential geometry, 2012, II
Thms 4.19, 8.8.
-/

open Filter Metric Module Set Topology

namespace SeveralVariables

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Filter E}
    {O Ω Y Z : Set E} {c : E}

/-! ### Analytic sets -/

variable (Ω Z) in
/-- The part of `Z` in `Ω` is an analytic set with global equations: it is the set of common zeros
of a family of holomorphic functions on `Ω`. -/
def IsAnalyticIn : Prop :=
  ∃ (ι : Type) (f : ι → E → ℂ),
    (∀ i, AnalyticOnNhd ℂ (f i) Ω) ∧ ∀ z ∈ Ω, z ∈ Z ↔ ∀ i, f i z = 0

theorem IsAnalyticIn.inter (hY : IsAnalyticIn Ω Y) (hZ : IsAnalyticIn Ω Z) :
    IsAnalyticIn Ω (Y ∩ Z) := by
  obtain ⟨ι, f, hf, mem_Y⟩ := hY
  obtain ⟨κ, g, hg, mem_Z⟩ := hZ
  exact ⟨ι ⊕ κ, Sum.elim f g, Sum.rec hf hg, fun z hz ↦ by simp [mem_Y z hz, mem_Z z hz]⟩

/-- An analytic set in `Ω` meets each compact subset of `Ω` in a compact set. -/
theorem IsAnalyticIn.isCompact_inter (hZ : IsAnalyticIn Ω Z) {K} (hK : IsCompact K)
    (subset : K ⊆ Ω) :
    IsCompact (Z ∩ K) := by
  -- A limit point `z` lies in `K`, and each equation `f i` of `Z` holds at it by continuity.
  obtain ⟨ι, f, hf, mem_iff⟩ := hZ
  refine hK.of_isClosed_subset (isClosed_of_closure_subset fun z hz ↦ ?_) inter_subset_right
  have mem : z ∈ K := hK.isClosed.closure_subset (closure_mono inter_subset_right hz)
  refine ⟨(mem_iff z (subset mem)).2 fun i ↦ ?_, mem⟩
  exact (hf i z (subset mem)).continuousAt.continuousWithinAt.eq_const_of_mem_closure hz fun w hw ↦
    (mem_iff w (subset hw.2)).1 hw.1 i

/-! ### Patches -/

/-- A convex open set `T` in a complex vector space of finite dimension, with a filter that plays
the part of a generic point: each holomorphic function other than zero is nonzero there. Examples
are a disc with the complements of countable sets, and a ball with the sets of full measure. It is
the parameter space of a patch (`exists_patch`). -/
structure GenericDomain where
  /-- The complex normed space that contains the domain. -/
  F : Type
  [normedAddCommGroup : NormedAddCommGroup F]
  [normedSpace : NormedSpace ℂ F]
  [finiteDimensional : FiniteDimensional ℂ F]
  /-- The domain, a convex open set. -/
  T : Set F
  isOpen : IsOpen T
  convex : Convex ℝ T
  /-- The filter of the properties that hold at the generic point. -/
  generic : Filter T
  [neBot : generic.NeBot]
  [countableInterFilter : CountableInterFilter generic]
  /-- A holomorphic function on the domain that frequently vanishes along the filter is zero. -/
  eqOn_zero {g : F → ℂ} : AnalyticOnNhd ℂ g T → (∃ᶠ t : T in generic, g t = 0) → EqOn g 0 T

attribute [instance] GenericDomain.normedAddCommGroup GenericDomain.normedSpace
  GenericDomain.finiteDimensional GenericDomain.neBot GenericDomain.countableInterFilter

/-- A holomorphic map to `Ω` that takes the generic point of its domain into an analytic set in `Ω`
takes the whole domain into it. -/
theorem IsAnalyticIn.mapsTo_of_generic (hZ : IsAnalyticIn Ω Z) {D : GenericDomain} {φ : D.F → E}
    (hφ : AnalyticOnNhd ℂ φ D.T) (inside : MapsTo φ D.T Ω)
    (mem : ∀ᶠ t : D.T in D.generic, φ t ∈ Z) : MapsTo φ D.T Z := by
  obtain ⟨ι, f, hf, mem_iff⟩ := hZ
  refine fun t ht ↦ (mem_iff _ (inside ht)).2 fun i ↦ ?_
  have generic : ∀ᶠ s : D.T in D.generic, f i (φ s) = 0 :=
    mem.mono fun s hs ↦ (mem_iff _ (inside s.2)).1 hs i
  exact D.eqOn_zero ((hf i).comp hφ inside) generic.frequently ht

variable [FiniteDimensional ℂ E]

/-- **The implicit function theorem**, one half of it.
Near `c`, the level set through `c` of an analytic function
`g` lies on an analytic graph over the kernel of the derivative at `c`: there are a linear map `π`
to that kernel and an analytic map `ψ` back with `ψ (π z) = z` on the level set. -/
theorem _root_.AnalyticAt.exists_graph {g : E → ℂ} (hg : AnalyticAt ℂ g c) :
    ∃ (π : E →L[ℂ] (fderiv ℂ g c).ker) (ψ : _ → E), AnalyticAt ℂ ψ (π c) ∧
      ∀ᶠ z in 𝓝 c, g z = g c → ψ (π z) = z := by
  -- For a projection `π` onto the kernel, the map `(g, π)` is an immersion.
  obtain ⟨π, projects⟩ := Submodule.ClosedComplemented.of_finiteDimensional (fderiv ℂ g c).ker
  have derivative := hg.differentiableAt.hasFDerivAt.prodMk π.hasFDerivAt
  have injective : Function.Injective ((fderiv ℂ g c).prod π) := (injective_iff_map_eq_zero _).2
    fun v zero ↦ congrArg Subtype.val ((projects ⟨v, congr($zero.1)⟩).symm.trans congr($zero.2))
  obtain ⟨Ψ, hΨ, inverse⟩ :=
    (hg.prod (π.analyticAt c)).exists_leftInverse (derivative.fderiv ▸ injective)
  exact ⟨π, fun s ↦ Ψ (g c, s), hΨ.curry_right, inverse.mono fun z eq level ↦ level ▸ eq⟩

/-- **Existence of patches.** Let the filter `l` be closed under countable intersections, and let an
open set `O` meet all its members. Then there is a *patch* for `l` in `O`: a holomorphic map `φ`
from a domain to `O` along which the generic point tends to `l`. If `l` consists of the sets that
contain all but countably many points of a set `A`, then the generic point of the patch lies in `A`.
A patch takes the place of a local parametrisation of an analytic set at a smooth point. -/
theorem exists_patch [CountableInterFilter l] (hO : IsOpen O) (often : ∃ᶠ z in l, z ∈ O) :
    ∃ (D : GenericDomain) (φ : D.F → E), AnalyticOnNhd ℂ φ D.T ∧ MapsTo φ D.T O ∧
      Tendsto (fun t : D.T ↦ φ t) D.generic l := by
  -- Induct on the dimension.
  induction hn : finrank ℂ E using Nat.strong_induction_on generalizing E with | _ n ih
  by_cases! flat : ∀ g : E → ℂ, ∀ᶠ z in l ⊓ 𝓟 O, AnalyticAt ℂ g z → g z = 0 → fderiv ℂ g z = 0
  · -- If simple zeros are rare for all functions, so are all zeros of finite order. Restrict the
    -- filter to a ball in `O` about a condensation point.
    obtain ⟨c, hc, cluster⟩ := often.exists_clusterPt
    obtain ⟨r, pos, subset⟩ := Metric.isOpen_iff.1 hO c hc
    have germ (g : E → ℂ) : ∀ᶠ z in l, z ∈ O → AnalyticAt ℂ g z → g z = 0 → g =ᶠ[𝓝 z] 0 :=
      eventually_inf_principal.1 (eventually_eventuallyEq_zero flat g)
    have : (comap (↑) l : Filter (ball c r)).NeBot := comap_neBot_iff_frequently.2
      (((cluster.mono inf_le_left).frequently (ball_mem_nhds c pos)).mono fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩)
    let D : GenericDomain :=
      { T := ball c r
        isOpen := isOpen_ball
        convex := convex_ball c r
        generic := comap (↑) l
        eqOn_zero {g} hg zero :=
          have ⟨t, zero, germ⟩ := (zero.and_eventually ((germ g).comap _)).exists
          hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball t.2
            (germ (subset t.2) (hg t t.2) zero)
        .. }
    exact ⟨D, id, analyticOnNhd_id, subset, tendsto_comap⟩
  -- Otherwise the simple zeros of some `g` in `O` accumulate at one of them, `c`. Near it they lie
  -- on the graph of `ψ`.
  obtain ⟨g, simple⟩ := flat
  let Simple (z) := z ∈ O ∧ AnalyticAt ℂ g z ∧ g z = 0 ∧ fderiv ℂ g z ≠ 0
  obtain ⟨c, ⟨-, hg, zero, ne⟩ : Simple c, cluster : ClusterPt c (l ⊓ 𝓟 {z | Simple z})⟩ :=
    (frequently_inf_principal.1 simple).exists_clusterPt
  obtain ⟨π, ψ, hψ, graph : ∀ᶠ z in 𝓝 c, g z = g c → ψ (π z) = z⟩ := hg.exists_graph
  -- Pull the filter back by `ψ`. Its members meet the open set `O'`.
  let O' := {s | AnalyticAt ℂ ψ s} ∩ ψ ⁻¹' O
  have isOpen : IsOpen O' := ContinuousOn.isOpen_inter_preimage
    (fun _ h ↦ h.continuousAt.continuousWithinAt) (isOpen_analyticAt ℂ ψ) hO
  have often' : ∃ᶠ s in comap ψ l, s ∈ O' := by
    have analytic : ∀ᶠ z in 𝓝 c, AnalyticAt ℂ ψ (π z) :=
      π.continuous.continuousAt hψ.eventually_analyticAt
    refine frequently_comap.2
      ((frequently_inf_principal.1 (cluster.frequently (graph.and analytic))).mono ?_)
    rintro z ⟨⟨hz, -, level, -⟩, graph, analytic⟩
    have eq : ψ (π z) = z := graph (level.trans zero.symm)
    exact ⟨π z, eq, analytic, mem_preimage.2 (mem_of_eq_of_mem eq hz)⟩
  -- Compose `ψ` with a patch in the base, which has smaller dimension.
  have smaller : finrank ℂ (fderiv ℂ g c).ker < n :=
    hn ▸ Submodule.finrank_lt (by simpa [DFunLike.ext_iff] using ne)
  obtain ⟨D, φ, analytic, mapsTo, tendsto⟩ := ih _ smaller isOpen often' rfl
  exact ⟨D, ψ ∘ φ, fun t ht ↦ (mapsTo ht).1.comp (analytic t ht), fun t ht ↦ (mapsTo ht).2,
    tendsto_comap_iff.1 tendsto⟩

/-! ### Proper maps and the identity theorem -/

/-- Let a closed subset of `ℂ` have only countably many boundary points in an open disc, and let it
omit the centre. Then it meets the disc in a countable set. -/
theorem _root_.IsClosed.countable_inter_ball {A : Set ℂ} (hA : IsClosed A) {a : ℂ} {r : ℝ}
    (pos : 0 < r) (ha : a ∉ A) (boundary : ((A ∩ ball a r) \ interior A).Countable) :
    (A ∩ ball a r).Countable := by
  -- The disc is homeomorphic to the plane, so it stays connected without these points.
  set F := (A ∩ ball a r) \ interior A
  let e := OpenPartialHomeomorph.univBall (E := ℂ) a r
  have bijOn : BijOn e univ (ball a r) := by
    simpa [e, OpenPartialHomeomorph.univBall_target a pos] using e.bijOn
  have connected : IsPreconnected (ball a r \ F) := by
    have plane : IsConnected (e ⁻¹' F)ᶜ :=
      (boundary.preimage (injOn_univ.1 bijOn.injOn)).isConnected_compl_of_one_lt_rank (by simp)
    rw [← bijOn.image_eq, ← image_sdiff_preimage, ← compl_eq_univ_sdiff]
    exact plane.isPreconnected.image e (OpenPartialHomeomorph.continuous_univBall a r).continuousOn
  -- The rest is covered by the interior of `A` and the complement, which contains the centre.
  have outside : ball a r \ F ⊆ Aᶜ :=
    connected.subset_right_of_subset_union isOpen_interior hA.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (by grind) ⟨a, by simp [F, pos, ha]⟩
  exact boundary.mono fun w hw ↦ by_contra fun off ↦ outside ⟨hw.2, off⟩ hw.1

namespace IsAnalyticIn

variable (hZ : IsAnalyticIn Ω Z)
include hZ

/-- **The open mapping theorem** on an analytic set `Z` in `Ω`, up to countable sets. For a
holomorphic function `h` and an open set `O ⊆ Ω`, all but countably many points of the image of
`Z ∩ O` are interior points of it. -/
theorem countable_image_sdiff_interior (hO : IsOpen O) (subset : O ⊆ Ω) {h : E → ℂ}
    (hh : AnalyticOnNhd ℂ h Ω) : (h '' (Z ∩ O) \ interior (h '' (Z ∩ O))).Countable := by
  -- Otherwise take a patch `φ` in `O` for the points of `Z` above the exceptions. It lies in `Z`,
  -- and at its generic point `h` avoids each given value and the interior of the image `A`.
  set A := h '' (Z ∩ O)
  by_contra many
  let l := comap h cocountable ⊓ 𝓟 {z ∈ Z | h z ∉ interior A}
  have often : ∃ᶠ z in l, z ∈ O := by
    refine frequently_inf_principal.2
      (frequently_comap.2 ((frequently_mem_cocountable.2 many).mono ?_))
    rintro _ ⟨⟨z, ⟨in_Z, in_O⟩, rfl⟩, off⟩
    exact ⟨z, rfl, ⟨in_Z, off⟩, in_O⟩
  obtain ⟨D, φ, hφ, in_O, tendsto⟩ := exists_patch hO often
  obtain ⟨moves : Tendsto (fun t : D.T ↦ h (φ t)) D.generic cocountable, generic, boundary⟩ := by
    simpa [l, tendsto_inf] using tendsto
  have in_Ω : MapsTo φ D.T Ω := in_O.mono_right subset
  have in_Z : MapsTo φ D.T Z := hZ.mapsTo_of_generic hφ in_Ω generic
  -- On it `h` is constant or open, and both are absurd.
  obtain ⟨w, constant⟩ | isOpen := (hh.comp hφ in_Ω).is_constant_or_isOpen D.convex.isPreconnected
  · obtain ⟨t, ne : h (φ t) ≠ w⟩ := (moves.eventually (eventually_cocardinal_ne w)).exists
    exact ne (constant t t.2)
  · obtain ⟨t, off : h (φ t) ∉ interior A⟩ := boundary.exists
    have image : (h ∘ φ) '' D.T ⊆ A := ((mapsTo_image ..).comp (in_Z.inter in_O)).image_subset
    exact off (interior_maximal image (isOpen _ subset_rfl D.isOpen) ⟨t, t.2, rfl⟩)

/-- **The proper mapping theorem** for one holomorphic function `h`, in a weak form. Let `Z` be an
analytic set in `Ω` and `K ⊆ Ω` compact. Suppose that every point of `Z ∩ K` at which the value of
`h` lies in a given open disc is an interior point of `K`. If the image of `Z ∩ K` omits the centre,
then it meets the disc in a countable set. -/
theorem countable_image_inter_ball {K} (hK : IsCompact K) (subset : K ⊆ Ω) {h : E → ℂ}
    (hh : AnalyticOnNhd ℂ h Ω) {a r} (pos : 0 < r) (omits : a ∉ h '' (Z ∩ K))
    (proper : ∀ z ∈ Z ∩ K, h z ∈ ball a r → z ∈ interior K) :
    (h '' (Z ∩ K) ∩ ball a r).Countable := by
  -- The image is closed. Its boundary points in the disc come from the interior of `K`, so they are
  -- countably many.
  have closed : IsClosed (h '' (Z ∩ K)) :=
    ((hZ.isCompact_inter hK subset).image_of_continuousOn
      (hh.continuousOn.mono fun _ hz ↦ subset hz.2)).isClosed
  refine closed.countable_inter_ball pos omits <|
    (hZ.countable_image_sdiff_interior isOpen_interior (interior_subset.trans subset) hh).mono ?_
  rintro _ ⟨⟨⟨z, hz, rfl⟩, inside⟩, off⟩
  grw [← interior_subset (s := K)] at off
  exact ⟨⟨z, ⟨hz.1, proper z hz inside⟩, rfl⟩, off⟩

/-- Let `Z` be an analytic set in `Ω` and `K ⊆ Ω` compact. If `Z ∩ K` lies in the interior of `K`,
then it is countable. -/
theorem countable_inter {K} (hK : IsCompact K) (subset : K ⊆ Ω) (inside : Z ∩ K ⊆ interior K) :
    (Z ∩ K).Countable := by
  -- The values of a linear form are bounded, so they lie in a disc about a number `a` that is not
  -- among them. Hence they are countably many.
  have values (f : E →L[ℂ] ℂ) : (f '' (Z ∩ K)).Countable := by
    have compact : IsCompact (f '' (Z ∩ K)) := (hZ.isCompact_inter hK subset).image f.continuous
    obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).1 compact.ne_univ
    obtain ⟨r, pos, bounded⟩ := compact.isBounded.subset_ball_lt 0 a
    rw [← inter_eq_left.2 bounded]
    exact hZ.countable_image_inter_ball hK subset (f.analyticOnNhd Ω) pos ha fun z hz _ ↦ inside hz
  -- Finitely many of them determine the point.
  let b := finBasis ℂ E
  have tuples := countable_univ_pi fun i ↦ values (b.coord i).toContinuousLinearMap
  refine (tuples.preimage b.equivFun.injective).mono ?_
  exact fun z hz i _ ↦ ⟨z, hz, rfl⟩

/-- **The identity theorem for analytic curves**, in a weak form.
Let `Ω` be a neighbourhood of `c`, and let the
holomorphic function `ℓ` on `Ω` vanish at `c` and at no other point of the analytic set `Z` near
`c`, so that `Z` is at most a curve there. Then `c` has a neighbourhood `O` such that each analytic
set in `Ω` that holds uncountably many points of `Z ∩ O` contains `c`. -/
theorem identity_theorem (hΩ : Ω ∈ 𝓝 c) {ℓ : E → ℂ} (hℓ : AnalyticOnNhd ℂ ℓ Ω) (zero : ℓ c = 0)
    (isolated : ∀ᶠ z in 𝓝 c, z ∈ Z → ℓ z = 0 → z = c) :
    ∃ O ∈ 𝓝 c, ∀ Y, IsAnalyticIn Ω Y → ¬(Z ∩ O ∩ Y).Countable → c ∈ Y := by
  -- Take a compact neighbourhood `K`. At the points of `Z` on its frontier `|ℓ|` is at least some
  -- `δ > 0`. Let `O` be the part of `K` where `|ℓ| < δ`.
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, hK, inside, compact⟩ := local_compact_nhds (inter_mem hΩ isolated)
  obtain ⟨subset, alone : ∀ z ∈ K, z ∈ Z → ℓ z = 0 → z = c⟩ := subset_inter_iff.1 inside
  obtain ⟨δ, pos, far⟩ : ∃ δ > 0, ∀ z ∈ (Z ∩ K) \ interior K, δ ≤ ‖ℓ z‖ := by
    refine ((hZ.isCompact_inter compact subset).diff isOpen_interior).exists_forall_le'
      (hℓ.continuousOn.norm.mono fun _ hz ↦ subset hz.1.2)
      fun z ⟨⟨in_Z, in_K⟩, rim⟩ ↦ norm_pos_iff.2 fun eq ↦ ?_
    obtain rfl : z = c := alone z in_K in_Z eq
    exact rim (mem_interior_iff_mem_nhds.2 hK)
  have proper (z) (hz : z ∈ Z ∩ K) (lt : ℓ z ∈ ball 0 δ) : z ∈ interior K :=
    by_contra fun rim ↦ (far z ⟨hz, rim⟩).not_gt (mem_ball_zero_iff.1 lt)
  have small : ℓ ⁻¹' ball 0 δ ∈ 𝓝 c :=
    (hℓ c (mem_of_mem_nhds hΩ)).continuousAt (by simpa [zero] using ball_mem_nhds 0 pos)
  -- The fibres of `ℓ` on `Z ∩ O` are compact analytic sets, so they are countable.
  have fibre (a) (ha : a ∈ ball 0 δ) : (Z ∩ {z | ℓ z = a} ∩ K).Countable := by
    have analytic : IsAnalyticIn Ω {z | ℓ z = a} :=
      ⟨Unit, fun _ z ↦ ℓ z - a, fun _ ↦ hℓ.sub analyticOnNhd_const, by simp [sub_eq_zero]⟩
    refine (hZ.inter analytic).countable_inter compact subset ?_
    rintro z ⟨⟨in_Z, rfl⟩, in_K⟩
    exact proper z ⟨in_Z, in_K⟩ ha
  refine ⟨K ∩ ℓ ⁻¹' ball 0 δ, inter_mem hK small, fun Y hY ↦ not_imp_comm.1 fun off ↦ ?_⟩
  -- If `c ∉ Y`, then `ℓ` omits the value `0` on `Z ∩ Y ∩ K`, so it has countably many small values.
  have few : (ℓ '' (Z ∩ Y ∩ K) ∩ ball 0 δ).Countable :=
    (hZ.inter hY).countable_image_inter_ball compact subset hℓ pos
      (fun ⟨z, ⟨⟨in_Z, in_Y⟩, in_K⟩, eq⟩ ↦ off (alone z in_K in_Z eq ▸ in_Y))
      fun z hz ↦ proper z (hz.imp_left And.left)
  -- Their fibres cover `Z ∩ O ∩ Y`.
  refine (few.biUnion fun a ha ↦ fibre a ha.2).mono ?_
  rintro z ⟨⟨in_Z, in_K, lt⟩, in_Y⟩
  exact mem_biUnion ⟨mem_image_of_mem ℓ ⟨⟨in_Z, in_Y⟩, in_K⟩, lt⟩ ⟨⟨in_Z, rfl⟩, in_K⟩

end IsAnalyticIn

end SeveralVariables

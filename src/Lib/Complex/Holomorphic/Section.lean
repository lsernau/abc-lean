import Lib.Complex.Holomorphic.LeftInverse
import Lib.Complex.Holomorphic.ZeroSet
import Lib.Topology.ProperCovering
import Lib.Topology.Ultralimit

/-!
# Holomorphic lifts through a proper immersion

This file solves the equation `f ∘ v = u` for a holomorphic map `v`, which is called a *lift* of
`u`. Here `f : E → F` and `u : T → F` are holomorphic maps of complex normed spaces, and `E` and `F`
have finite dimension. Let `Ω ⊆ T` be convex and open, let `f` be entire and an immersion at all
points of the fibres `f⁻¹(u x)`, `x ∈ Ω`, and let these fibres be bounded by a continuous function
of `x`. Then a lift near one point `t ∈ Ω` gives a lift on all of `Ω` with the same value at `t`
(`AnalyticAt.exists_analyticOnNhd_lift`).

Near a point where `f` is an immersion it has a left inverse `Ψ`, so the only candidate for a lift
is `Ψ ∘ u`. By the identity theorem this is a lift if it is one on some open set close by
(`AnalyticAt.exists_lift`). It follows that the germs of lifts, the pairs near which the equation
is solvable (`SolvableNear`), form a covering space of `Ω` (`isCoveringMapOn_solvableNear`), which
has a section as `Ω` is simply connected. The results are
used to solve systems of integer equations with parameters
(`Lib.Elimination.Specialization.Spread`, `Lib.Elimination.Specialization.Moved`,
`New.Shimura.SmallForms.Deformation.Family`).
-/

open Set Topology Filter Metric Function

variable {T E F : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : E → F} {u : T → F} {t : T} {e : E}

variable (f u t e) in
/-- The equation `f z = u y` is solvable near `(t, e)`: for each neighbourhood `N` of `e` and all
`y` close to `t` it has a solution `z ∈ N`. For a holomorphic immersion `f` and a holomorphic `u`
this says that `u` has a holomorphic lift `v` near `t` with `v t = e` (`AnalyticAt.exists_lift`). -/
def SolvableNear : Prop := Tendsto u (𝓝 t) (map f (𝓝 e))

/-- The equation is solvable near the points of the graph of a lift. -/
theorem AnalyticAt.eventually_solvableNear {v : T → E} (hv : AnalyticAt ℂ v t)
    (lifts : f ∘ v =ᶠ[𝓝 t] u) : ∀ᶠ x in 𝓝 t, SolvableNear f u x (v x) := by
  filter_upwards [hv.eventually_analyticAt, lifts.eventually_nhds] with x hv lifts
  exact (tendsto_map.comp hv.continuousAt).congr' lifts

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℂ E] in
theorem SolvableNear.eq (h : SolvableNear f u t e) (hf : AnalyticAt ℂ f e) (hu : AnalyticAt ℂ u t) :
    f e = u t :=
  tendsto_nhds_unique (h.mono_right hf.continuousAt) hu.continuousAt

variable [FiniteDimensional ℂ F]

namespace AnalyticAt

variable (hf : AnalyticAt ℂ f e) (immersion : Injective (fderiv ℂ f e))
include hf immersion

/-- A holomorphic immersion is injective near the point, so that lifts are locally unique. -/
theorem exists_injOn : ∃ N ∈ 𝓝 e, InjOn f N :=
  have ⟨_, _, inverse⟩ := hf.exists_leftInverse immersion
  ⟨_, inverse, LeftInvOn.injOn fun _ ↦ id⟩

/-- **Local lifts.** Let `f` be a holomorphic immersion at `e`, let `u` be holomorphic at `t`, and
let `f e = u t`. If the equation `f z = u y` is solvable near pairs arbitrarily close to `(t, e)`,
then `u` has a holomorphic lift near `t` with the value `e` at `t`. -/
theorem exists_lift (hu : AnalyticAt ℂ u t) (eq : f e = u t)
    (solvable : ∃ᶠ p in 𝓝 (t, e), SolvableNear f u p.1 p.2) :
    ∃ v, AnalyticAt ℂ v t ∧ v t = e ∧ f ∘ v =ᶠ[𝓝 t] u := by
  -- The candidate `Ψ ∘ u` is a lift near points `x` close to `t`, so near `t` by the identity
  -- theorem.
  obtain ⟨Ψ, hΨ, inverse : ∀ᶠ z in 𝓝 e, Ψ (f z) = z⟩ := hf.exists_leftInverse immersion
  have hv := hΨ.comp_of_eq hu eq.symm
  have through : Ψ (u t) = e := eq ▸ inverse.self_of_nhds
  have lifts : ∃ᶠ x in 𝓝 t, f ∘ Ψ ∘ u =ᶠ[𝓝 x] u := by
    refine continuousAt_fst.frequently (solvable.mp ?_)
    filter_upwards [continuousAt_snd inverse.eventually_nhds] with p inverse solvable
    have on_image : ∀ᶠ w in map f (𝓝 p.2), f (Ψ w) = w := inverse.mono fun _ ↦ congrArg f
    exact solvable on_image
  have := FiniteDimensional.completeSpace ℂ F
  exact ⟨_, hv, through,
    (hf.comp_of_eq hv through).eventuallyEq_of_frequently_eventuallyEq hu lifts⟩

end AnalyticAt

variable {Ω : Set T} (isOpen : IsOpen Ω) (hf : ∀ e, AnalyticAt ℂ f e) (hu : AnalyticOnNhd ℂ u Ω)
  {M : T → ℝ} (hM : ContinuousOn M Ω)
  (fibre : ∀ x ∈ Ω, ∀ e, f e = u x → Injective (fderiv ℂ f e) ∧ ‖e‖ ≤ M x)
include isOpen hf hu hM fibre

/-- **The germs of lifts form a covering.** Let `f` be entire, `u` holomorphic on the open set `Ω`
and `M` continuous on `Ω`. At each solution `e` of `f e = u x`, `x ∈ Ω`, let `f` be an immersion and
`‖e‖ ≤ M x`. Then the pairs `(x, e)` with `x ∈ Ω` near which the equation is solvable form a
covering of `Ω` under the first projection. -/
theorem isCoveringMapOn_solvableNear :
    IsCoveringMapOn ({p : T × E | p.1 ∈ Ω ∧ SolvableNear f u p.1 p.2}.domRestrict Prod.fst) Ω := by
  -- A pair `p` has the base point `π p` and the value `ε p`. We show that `π` is a proper local
  -- homeomorphism.
  let S := {p : T × E | p.1 ∈ Ω ∧ SolvableNear f u p.1 p.2}
  let π : C(S, T) := ⟨_, continuous_subtype_val.fst⟩
  let ε : C(S, E) := ⟨_, continuous_subtype_val.snd⟩
  have mem (p : S) : π p ∈ Ω := p.prop.left
  have solves (p : S) : f (ε p) = u (π p) := p.prop.right.eq (hf _) (hu _ (mem p))
  choose immersion norm_le using fun p ↦ fibre (π p) (mem p) (ε p) (solves p)
  -- Near a given pair the base point determines the value, as `f` is injective there.
  have injective : IsLocallyInjective π := isLocallyInjective_iff_nhds.2 fun p ↦ by
    obtain ⟨N, hN, injOn⟩ := (hf (ε p)).exists_injOn (immersion p)
    refine ⟨ε ⁻¹' N, ε.continuousAt p hN, fun a ha b hb (same_base : π a = π b) ↦ ?_⟩
    have same_image : f (ε a) = f (ε b) := by rw [solves, solves, same_base]
    exact Subtype.ext (Prod.ext same_base (injOn ha hb same_image))
  -- A lift `v` passes through each pair, and its graph lies in `S`. So `π` is open.
  have isOpenMap : IsOpenMap π := .of_nhds_le fun p ↦ by
    obtain ⟨v, hv, through : v (π p) = ε p, lifts⟩ := (hf _).exists_lift (immersion p)
      (hu _ (mem p)) (solves p) fun never ↦ never.self_of_nhds p.prop.right
    have value : Tendsto v (𝓝 (π p)) (𝓝 (ε p)) := through ▸ hv.continuousAt
    have graph : Tendsto (fun x ↦ (x, v x)) (𝓝 (π p)) (𝓝[S] p) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_id.prodMk_nhds value,
        (isOpen.eventually_mem (mem p)).and (hv.eventually_solvableNear lifts)⟩
    -- The first projection inverts the graph map.
    rw [← map_nhds_subtype_val] at graph
    exact (le_map_of_right_inverse (mab := Prod.fst) .rfl graph).trans_eq map_map
  -- If the base points converge in `Ω` along an ultrafilter, the values are bounded, so they
  -- converge, and the limit is the value of a lift. Thus the pairs converge, and `π` is proper.
  have proper : IsProperMap (Ω.codRestrict π mem) := by
    refine isProperMap_iff_ultrafilter_of_t2.2 ⟨by fun_prop, fun 𝒰 ⟨x, hx⟩ base ↦ ?_⟩
    replace base : Tendsto π 𝒰 (𝓝 x) := tendsto_subtype_rng.1 base
    obtain ⟨C, M_le : ∀ᶠ p in 𝒰, M (π p) ≤ C⟩ :=
      ((hM.continuousAt (isOpen.mem_nhds hx)).tendsto.comp base).isBoundedUnder_le
    have bounded : ∀ᶠ p in 𝒰, ‖ε p‖ ≤ C := M_le.mono fun p ↦ (norm_le p).trans
    obtain ⟨e, value⟩ : ∃ e, Tendsto ε 𝒰 (𝓝 e) := ⟨_, 𝒰.tendsto_limUnder_of_norm_le bounded⟩
    have eq : f e = u x := tendsto_nhds_unique
      (((hf e).continuousAt.tendsto.comp value).congr solves)
        ((hu x hx).continuousAt.tendsto.comp base)
    obtain ⟨v, hv, rfl, lifts⟩ := (hf e).exists_lift (fibre x hx e eq).1 (hu x hx) eq
      ((base.prodMk_nhds value).frequently (.of_forall (·.prop.right)))
    exact ⟨⟨(x, v x), hx, (hv.eventually_solvableNear lifts).self_of_nhds⟩,
      (tendsto_subtype_rng (f := id)).2 (base.prodMk_nhds value)⟩
  exact (injective.isLocalHomeomorph π.continuous isOpenMap).isCoveringMapOn_of_isProperMap isOpen
    mem proper

/-- **Continuation of lifts.** Let `f` be entire, `u` holomorphic on the convex open set `Ω` and `M`
continuous on `Ω`. At each solution `e` of `f e = u x`, `x ∈ Ω`, let `f` be an immersion and
`‖e‖ ≤ M x`. If `φ` is a holomorphic lift of `u` near `t ∈ Ω`, then `u` has a holomorphic lift on
all of `Ω` with the value `φ t` at `t`. -/
theorem AnalyticAt.exists_analyticOnNhd_lift {φ : T → E} (hφ : AnalyticAt ℂ φ t)
    (lifts : f ∘ φ =ᶠ[𝓝 t] u) (mem : t ∈ Ω) (convex : Convex ℝ Ω) :
    ∃ v, AnalyticOnNhd ℂ v Ω ∧ v t = φ t ∧ EqOn (f ∘ v) u Ω := by
  -- Over a convex set the covering has a section `τ`. Let `v` be its value.
  obtain ⟨τ, hτ, above : ∀ x ∈ Ω, (τ x).1.1 = x, start⟩ :=
    (isCoveringMapOn_solvableNear isOpen hf hu hM fibre).exists_continuousOn_lift convex
      continuousOn_id (mapsTo_id Ω) mem
      (y := ⟨(t, φ t), mem, (hφ.eventually_solvableNear lifts).self_of_nhds⟩) rfl
  let v (x) := (τ x).1.2
  have hv : ContinuousOn v Ω := continuous_subtype_val.snd.comp_continuousOn hτ
  have solves (x) (hx : x ∈ Ω) : f (v x) = u x := by
    simpa [above x hx] using (τ x).prop.right.eq (hf _) (hu _ (τ x).prop.left)
  refine ⟨v, fun x hx ↦ ?_, congr($start.1.2), solves⟩
  -- Near `x` it is `Ψ ∘ u`, for a left inverse `Ψ` of `f`, so it is holomorphic.
  obtain ⟨Ψ, hΨ, inverse⟩ := (hf _).exists_leftInverse (fibre x hx _ (solves x hx)).1
  refine (hΨ.comp_of_eq (hu x hx) (solves x hx).symm).congr ?_
  have near := isOpen.mem_nhds hx
  filter_upwards [near, (hv.continuousAt near).eventually inverse] with y hy eq
  rwa [solves y hy] at eq

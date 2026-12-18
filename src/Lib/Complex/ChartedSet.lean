import Lib.Complex.Holomorphic.LeftInverse
import Lib.Complex.Holomorphic.Montel
import Lib.Complex.Holomorphic.VanishingOrder
import Lib.Complex.Holomorphic.ZeroSet
import Lib.Complex.RiemannDomain.Sheet

/-!
# Complex manifolds inside a real vector space

This file defines holomorphic maps and functions for a complex manifold given as a subset `X` of a
real normed space `P`, such as a Hermitian symmetric domain inside its real Lie algebra. The complex
structure comes from coordinates `c o : P → V` with values in a complex normed space, one centred at
each point `o`. We call `(X, c)` a charted set. A real analytic map to `X` is holomorphic
(`IsHolomorphicMap`) if near each point it is complex analytic in the coordinate centred at its
value.

A chart (`Chart`) parametrises the whole of `X` by a convex open subset of `ℂ^d`. So the identity
theorem holds on a set with a chart (`Chart.eqOn_zero`). The
examples are the period domains and their linear sections (`Lib.Lie.ShortGrading.PeriodDomain`).
-/

open Complex Filter Set Topology

noncomputable section

namespace ChartedSet

variable {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {E E' V V' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V']

section Definitions

variable (X : Set P) (c : P → P → V)

/-- The map `f` is a holomorphic map to `X` near each point of `Ω`: it is real analytic, and complex
analytic in the coordinate `c (f z)` centred at its value. The set `Ω` need not be open; for
`Ω = {z}` this is a condition on the germ of `f` at `z`. -/
structure IsHolomorphicMap (f : E → P) (Ω : Set E) : Prop where
  /-- Near each point of `Ω` the values lie in `X`. -/
  eventually_mem : ∀ z ∈ Ω, ∀ᶠ w in 𝓝 z, f w ∈ X
  /-- The map to the ambient space is real analytic near each point of `Ω`. -/
  analyticOnNhd : AnalyticOnNhd ℝ f Ω
  /-- At each `z ∈ Ω` the map is complex analytic in the coordinate centred at `f z`. -/
  analyticAt_coord : ∀ z ∈ Ω, AnalyticAt ℂ (c (f z) ∘ f) z

/-- A holomorphic function on `X`, with values in a complex normed space: it is complex analytic
along every holomorphic map to `X`. On a set with a chart this is the usual notion
(`Chart.isHolomorphic_iff`). -/
structure IsHolomorphic (F : P → V') : Prop where
  /-- The composition with a holomorphic map `f` is complex analytic near each point of `Ω`. -/
  analyticOnNhd_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → P} {Ω : Set E} :
    IsHolomorphicMap X c f Ω → AnalyticOnNhd ℂ (F ∘ f) Ω

/-- A chart of `X`: a holomorphic parametrisation of all of `X` by a convex open subset of `ℂ^d`,
with a holomorphic inverse. An example is the parametrisation of a linear section of a ball. -/
structure Chart (d : ℕ) where
  /-- The parameter domain. -/
  target : Set (Fin d → ℂ)
  /-- The parametrisation. -/
  point : (Fin d → ℂ) → P
  /-- The inverse of the parametrisation on `X`, extended to the ambient space. -/
  coord : P → Fin d → ℂ
  isOpen_target : IsOpen target
  convex_target : Convex ℝ target
  /-- The parametrisation is a holomorphic map to `X`. -/
  isHolomorphicMap_point : IsHolomorphicMap X c point target
  coord_mem {p} : p ∈ X → coord p ∈ target
  coord_point {v} : v ∈ target → coord (point v) = v
  point_coord {p} : p ∈ X → point (coord p) = p
  /-- The extended inverse is real analytic near every point of `X`. -/
  analyticOnNhd_coord : AnalyticOnNhd ℝ coord X
  /-- The inverse is holomorphic. -/
  isHolomorphic_coord : IsHolomorphic X c coord

/-- The set `X` has a chart (`Chart`): it is parametrised holomorphically by one convex open
subset of some `ℂ^d`. -/
class HasGlobalChart (X : Set P) (c : P → P → V) : Prop where
  exists_globalChart (X c) : ∃ d, Nonempty (Chart X c d)

end Definitions

variable {X S : Set P} {c : P → P → V} {X' : Set P'} {c' : P' → P' → V'} {f : E → P}
  {Ω : Set E} {z : E} {F G : P → ℂ} {o p : P}

/-! ### Holomorphic maps -/

theorem isHolomorphicMap_const (hp : p ∈ X) : IsHolomorphicMap X c (fun _ : E => p) Ω where
  eventually_mem _ _ := .of_forall fun _ => hp
  analyticOnNhd := analyticOnNhd_const
  analyticAt_coord _ _ := analyticAt_const

namespace IsHolomorphicMap

theorem mapsTo (hf : IsHolomorphicMap X c f Ω) : MapsTo f Ω X :=
  fun z hz => (hf.eventually_mem z hz).self_of_nhds

theorem mono_right (hf : IsHolomorphicMap S c f Ω) (subset : S ⊆ X) : IsHolomorphicMap X c f Ω :=
  { hf with eventually_mem z hz := (hf.eventually_mem z hz).mono fun _ => @subset _ }

theorem restrict (hf : IsHolomorphicMap X c f Ω) (hΩ : IsOpen Ω) (mapsTo : MapsTo f Ω S) :
    IsHolomorphicMap S c f Ω :=
  { hf with eventually_mem _ hz := eventually_of_mem (hΩ.mem_nhds hz) mapsTo }

/-- Being holomorphic is a local property: a map is holomorphic on `Ω` if it agrees near each point
of `Ω` with a map that is holomorphic at that point. -/
theorem of_locally (h : ∀ z ∈ Ω, ∃ φ, IsHolomorphicMap X c φ {z} ∧ φ =ᶠ[𝓝 z] f) :
    IsHolomorphicMap X c f Ω := by
  choose φ hφ eq using h
  exact
    { eventually_mem z hz := (eq z hz).rw (fun _ p => p ∈ X) ((hφ z hz).eventually_mem z rfl)
      analyticOnNhd z hz := ((hφ z hz).analyticOnNhd z rfl).congr (eq z hz)
      analyticAt_coord z hz := (eq z hz).eq_of_nhds ▸
        ((hφ z hz).analyticAt_coord z rfl).congr ((eq z hz).fun_comp _) }

theorem continuousOn (hf : IsHolomorphicMap X c f Ω) : ContinuousOn f Ω :=
  hf.analyticOnNhd.continuousOn

/-- A holomorphic map to `X`, composed with a complex analytic change of parameters, is
holomorphic. -/
theorem comp {β : E → P} (hβ : IsHolomorphicMap X c β Ω) {f : E' → E} {Ω' : Set E'}
    (hf : AnalyticOnNhd ℂ f Ω') (mapsTo : MapsTo f Ω' Ω) : IsHolomorphicMap X c (β ∘ f) Ω' where
  eventually_mem z hz := (hf z hz).continuousAt.eventually (hβ.eventually_mem _ (mapsTo hz))
  analyticOnNhd := hβ.analyticOnNhd.comp hf.restrictScalars mapsTo
  analyticAt_coord z hz := (hβ.analyticAt_coord _ (mapsTo hz)).comp (hf z hz)

/-- A holomorphic map to `X` tends to its value within `X`. -/
theorem tendsto (hf : IsHolomorphicMap X c f Ω) (hz : z ∈ Ω) : Tendsto f (𝓝 z) (𝓝[X] f z) :=
  tendsto_nhdsWithin_iff.2 ⟨(hf.analyticOnNhd z hz).continuousAt, hf.eventually_mem z hz⟩

/-- If a function on `X` vanishes to order at least `t` at `f z`, then its composition with the
holomorphic map `f` vanishes to order at least `t` at `z`. -/
theorem vanishesToOrder_comp (hf : IsHolomorphicMap X c f Ω) (hz : z ∈ Ω) {t : ℕ}
    (order : VanishesToOrder F (f z) t (𝓝[X] f z)) : VanishesToOrder (F ∘ f) z t :=
  order.comp (hf.tendsto hz) (hf.analyticOnNhd z hz).differentiableAt.isBigO_sub

/-- Let `φ : X → X'` be real analytic and be given in the centred coordinates by one complex linear
map `A`. Then `φ` carries holomorphic maps to `X` into holomorphic maps to `X'`. -/
theorem linear_comp (hf : IsHolomorphicMap X c f Ω) {φ : P → P'} (hφ : AnalyticOnNhd ℝ φ X)
    (mapsTo : MapsTo φ X X') (A : V →L[ℂ] V')
    (linear : ∀ o ∈ X, ∀ p ∈ X, c' (φ o) (φ p) = A (c o p)) : IsHolomorphicMap X' c' (φ ∘ f) Ω where
  eventually_mem z hz := (hf.eventually_mem z hz).mono fun _ => @mapsTo _
  analyticOnNhd := hφ.comp hf.analyticOnNhd hf.mapsTo
  analyticAt_coord z hz := ((A.analyticAt _).comp (hf.analyticAt_coord z hz)).congr <|
    (hf.eventually_mem z hz).mono fun _ hw => (linear _ (hf.mapsTo hz) _ hw).symm

end IsHolomorphicMap

/-! ### Holomorphic functions -/

theorem isHolomorphic_const (a : ℂ) : IsHolomorphic X c fun _ => a :=
  ⟨fun _ => analyticOnNhd_const⟩

namespace IsHolomorphic

theorem congr {F G : P → V'} (hF : IsHolomorphic X c F) (eq : EqOn F G X) : IsHolomorphic X c G :=
  ⟨fun hf z hz => (hF.analyticOnNhd_comp hf z hz).congr
    ((hf.eventually_mem z hz).mono fun _ => @eq _)⟩

theorem mono {F : P → V'} (hF : IsHolomorphic X c F) (subset : S ⊆ X) : IsHolomorphic S c F :=
  ⟨fun hf => hF.analyticOnNhd_comp (hf.mono_right subset)⟩

theorem linear_comp [FiniteDimensional ℂ E] {F : P → E} (hF : IsHolomorphic X c F)
    (φ : E →ₗ[ℂ] E') : IsHolomorphic X c (φ ∘ F) :=
  ⟨fun hf => φ.toContinuousLinearMap.comp_analyticOnNhd (hF.analyticOnNhd_comp hf)⟩

theorem add (hF : IsHolomorphic X c F) (hG : IsHolomorphic X c G) : IsHolomorphic X c (F + G) :=
  ⟨fun hf => (hF.analyticOnNhd_comp hf).add (hG.analyticOnNhd_comp hf)⟩

theorem mul (hF : IsHolomorphic X c F) (hG : IsHolomorphic X c G) : IsHolomorphic X c (F * G) :=
  ⟨fun hf => (hF.analyticOnNhd_comp hf).mul (hG.analyticOnNhd_comp hf)⟩

/-- Let `g` be a map from a Riemann domain to `X`, holomorphic in the local coordinates at every
point. Its composite with a holomorphic function on `X` is holomorphic on the Riemann domain. -/
theorem holomorphic_comp {Y : Type} [TopologicalSpace Y] {q : RiemannDomain Y E} {g : Y → P}
    (hF : IsHolomorphic X c F) (hg : ∀ y, IsHolomorphicMap X c (g ∘ q.sheet y) (q.sheet y).source) :
    q.Holomorphic (F ∘ g) :=
  fun y => hF.analyticOnNhd_comp (hg y) _ (q.mem_sheet_source y)

theorem exp (hF : IsHolomorphic X c F) : IsHolomorphic X c fun p => Complex.exp (F p) :=
  ⟨fun hf => (hF.analyticOnNhd_comp hf).cexp⟩

end IsHolomorphic

/-- A polynomial in holomorphic functions is holomorphic. -/
theorem isHolomorphic_eval {κ : Type*} {θ : P → κ → ℂ} (hθ : ∀ i, IsHolomorphic X c fun p => θ p i)
    (F : MvPolynomial κ ℂ) : IsHolomorphic X c fun p => MvPolynomial.eval (θ p) F :=
  ⟨fun hf => .aeval_mvPolynomial (fun i => (hθ i).analyticOnNhd_comp hf) F⟩

/-! ### Charts -/

namespace Chart

variable {d : ℕ} (χ : Chart S c d)

theorem point_mem {v} (hv : v ∈ χ.target) : χ.point v ∈ S := χ.isHolomorphicMap_point.mapsTo hv

theorem invOn : InvOn χ.coord χ.point χ.target S :=
  ⟨fun _ => χ.coord_point, fun _ => χ.point_coord⟩

theorem bijOn_point : BijOn χ.point χ.target S :=
  χ.invOn.bijOn (fun _ => χ.point_mem) fun _ => χ.coord_mem

theorem bijOn_coord : BijOn χ.coord S χ.target := χ.bijOn_point.symm χ.invOn.symm

/-- A function on `S` is a function of the coordinates. -/
theorem eqOn_comp : EqOn F ((F ∘ χ.point) ∘ χ.coord) S :=
  fun _ hp => congrArg F (χ.point_coord hp).symm

/-- The parametrisation tends to `p` within `S` as the parameter tends to the coordinates of `p`. -/
theorem tendsto_point (hp : p ∈ S) : Tendsto χ.point (𝓝 (χ.coord p)) (𝓝[S] p) := by
  simpa only [χ.point_coord hp] using χ.isHolomorphicMap_point.tendsto (χ.coord_mem hp)

/-- A function that vanishes to order at least `t` at `p` in a chart of `S` does so along `S`. -/
theorem vanishesToOrder_of_comp_point (hp : p ∈ S) {t : ℕ}
    (order : VanishesToOrder (F ∘ χ.point) (χ.coord p) t) : VanishesToOrder F p t (𝓝[S] p) :=
  have coord : DifferentiableWithinAt ℝ χ.coord S p :=
    (χ.analyticOnNhd_coord p hp).differentiableWithinAt
  χ.eqOn_comp.eventuallyEq_nhdsWithin.trans_isBigO
    (order.comp coord.continuousWithinAt coord.isBigO_sub)

/-- The parametrisation is an immersion, as the coordinates are an analytic left inverse. -/
theorem injective_fderiv_point {v : Fin d → ℂ} (hv : v ∈ χ.target) :
    Function.Injective (fderiv ℝ χ.point v) := by
  have leftInverse : χ.coord ∘ χ.point =ᶠ[𝓝 v] id :=
    eventuallyEq_of_mem (χ.isOpen_target.mem_nhds hv) fun _ => χ.coord_point
  have chain : fderiv ℝ χ.coord (χ.point v) ∘L fderiv ℝ χ.point v = .id ℝ _ := by
    rw [← fderiv_comp v
      (χ.analyticOnNhd_coord _ (χ.point_mem hv)).differentiableAt
      (χ.isHolomorphicMap_point.analyticOnNhd v hv).differentiableAt,
      leftInverse.fderiv_eq, fderiv_id]
  exact Function.LeftInverse.injective (g := fderiv ℝ χ.coord _) (DFunLike.congr_fun chain)

/-- A complex analytic function of the coordinates is holomorphic on `S`. -/
theorem isHolomorphic_comp_coord {A : (Fin d → ℂ) → ℂ} (hA : AnalyticOnNhd ℂ A χ.target) :
    IsHolomorphic S c (A ∘ χ.coord) :=
  ⟨fun hf => hA.comp (χ.isHolomorphic_coord.analyticOnNhd_comp hf) fun _ hz =>
    χ.coord_mem (hf.mapsTo hz)⟩

/-- A function is holomorphic on `S` if and only if it is complex analytic in the chart. -/
theorem isHolomorphic_iff : IsHolomorphic S c F ↔ AnalyticOnNhd ℂ (F ∘ χ.point) χ.target :=
  ⟨fun hF => hF.analyticOnNhd_comp χ.isHolomorphicMap_point, fun hF =>
    (χ.isHolomorphic_comp_coord hF).congr χ.eqOn_comp.symm⟩

include χ

/-- A holomorphic function on `S` is real analytic within `S`, as it is so in the chart. -/
theorem analyticOn (hF : IsHolomorphic S c F) : AnalyticOn ℝ F S :=
  ((χ.isHolomorphic_iff.1 hF).restrictScalars.comp χ.analyticOnNhd_coord
    fun _ => χ.coord_mem).analyticOn.congr χ.eqOn_comp

/-- **The identity theorem.** Let `S` have a chart. A holomorphic function on `S` that vanishes on a
neighbourhood in `S` of a point of `S` vanishes on all of `S`. -/
theorem eqOn_zero (hF : IsHolomorphic S c F) (hp : p ∈ S) (zero : ∀ᶠ q in 𝓝[S] p, F q = 0) :
    EqOn F 0 S := by
  have near : F ∘ χ.point =ᶠ[𝓝 (χ.coord p)] 0 := (χ.tendsto_point hp).eventually zero
  rw [← χ.bijOn_point.image_eq, EqOn, forall_mem_image]
  exact (χ.isHolomorphic_iff.1 hF).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    χ.convex_target.isPreconnected (χ.coord_mem hp) near

end Chart

/-- If `X` has a global chart, it is enough that `F` is complex differentiable along the holomorphic
maps from open subsets of the spaces `ℂ^m`. -/
theorem IsHolomorphic.of_differentiableOn [HasGlobalChart X c]
    (h : ∀ {m} {f : (Fin m → ℂ) → P} {Ω}, IsOpen Ω → IsHolomorphicMap X c f Ω →
      DifferentiableOn ℂ (F ∘ f) Ω) : IsHolomorphic X c F :=
  have ⟨_, ⟨χ⟩⟩ := HasGlobalChart.exists_globalChart X c
  χ.isHolomorphic_iff.2 <|
    (h χ.isOpen_target χ.isHolomorphicMap_point).analyticOnNhd_of_finiteDimensional χ.isOpen_target

/-- Let the holomorphic function `G` have its values in a set `A`, not necessarily open, on which
`φ` is analytic. Then `φ ∘ G` is holomorphic. -/
theorem IsHolomorphic.analyticOn_comp {G : P → E} (hG : IsHolomorphic X c G) {φ : E → ℂ} {A}
    (hφ : AnalyticOn ℂ φ A) (maps : MapsTo G X A) : IsHolomorphic X c (φ ∘ G) where
  analyticOnNhd_comp {_ _ _ f _} hf z hz :=
    -- The composite is analytic within `f ⁻¹' X`, which is a neighbourhood of `z`.
    have within : AnalyticWithinAt ℂ (φ ∘ G ∘ f) (f ⁻¹' X) z :=
      (hφ _ (maps (hf.mapsTo hz))).comp (f := G ∘ f)
        (hG.analyticOnNhd_comp hf z hz).analyticWithinAt fun _ => @maps _
    analyticWithinAt_univ.1 <|
      within.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hf.eventually_mem z hz))

theorem IsHolomorphic.differentiableOn [HasGlobalChart X c] (hF : IsHolomorphic X c F) :
    DifferentiableOn ℝ F X :=
  have ⟨_, ⟨χ⟩⟩ := HasGlobalChart.exists_globalChart X c
  (χ.analyticOn hF).differentiableOn

theorem IsHolomorphic.continuousOn [HasGlobalChart X c] (hF : IsHolomorphic X c F) :
    ContinuousOn F X :=
  hF.differentiableOn.continuousOn

/-- **Normally convergent series.** Let `X` have a chart. If the finite sums of the absolute values
of holomorphic functions are at most a continuous function `b`, then their series is holomorphic,
and in each chart its derivative is the sum of those of the terms. -/
theorem isHolomorphic_tsum [HasGlobalChart X c] {ι : Type*} {F : ι → P → ℂ} {b : P → ℝ}
    (hF : ∀ i, IsHolomorphic X c (F i)) (hb : ContinuousOn b X)
    (le : ∀ p ∈ X, ∀ S : Finset ι, ∑ i ∈ S, ‖F i p‖ ≤ b p) :
    IsHolomorphic X c (∑' i, F i ·) ∧ ∀ {d} (χ : Chart X c d), ∀ z ∈ χ.target, ∀ v,
      HasSum (fun i => fderiv ℂ (F i ∘ χ.point) z v) (fderiv ℂ ((∑' i, F i ·) ∘ χ.point) z v) := by
  -- In each chart `χ` the sum is analytic at each point `z`, and its derivative is taken termwise.
  have chart {d} (χ : Chart X c d) z (hz : z ∈ χ.target) :
      AnalyticAt ℂ ((∑' i, F i ·) ∘ χ.point) z ∧ _ :=
    SeveralVariables.analyticAt_tsum (χ.isOpen_target.mem_nhds hz)
      (fun i => (χ.isHolomorphic_iff.1 (hF i)).differentiableOn)
      (hb.comp χ.isHolomorphicMap_point.continuousOn fun _ => χ.point_mem)
      fun _ mem => le _ (χ.point_mem mem)
  obtain ⟨_, ⟨χ⟩⟩ := HasGlobalChart.exists_globalChart X c
  exact ⟨χ.isHolomorphic_iff.2 fun z hz => (chart χ z hz).1, fun χ z hz => (chart χ z hz).2⟩

end ChartedSet

import Lib.Complex.ChartedSet
import Lib.Lie.ShortGrading.Basic
import Lib.LinearAlgebra.BaseChange.ComplexDescent
import Lib.LinearAlgebra.BaseChange.MatrixSpan

/-!
# Period domains

This file defines one notion of domain that covers both hermitian symmetric domains and the domains
of mixed Shimura varieties. Let `𝔤` be a complex Lie algebra with a basis (`LieBasis`). A short
grading is a `μ ∈ 𝔤` with `(ad μ)³ = ad μ`, and its step `F⁰` is the sum of the eigenspaces of `ad
μ` for `0` and `1`. Here a period domain (`PeriodDomain`) is a subset `X` of a real normed space
with a short grading `μ p` that is real analytic in the point `p`. Seen from a centre `o ∈ X`, the
step `F⁰` of `p` is `exp (ad Z)` applied to that of `o`, for one `Z` of degree `-1` for `μ o`. This
Harish-Chandra coordinate `Z` must map `X` bijectively, with real analytic inverse, onto the unit
ball of a seminorm. It is analytic in `μ p` (`LieBasis.analyticAt_harishChandraCoord`), so these
charts make `X` a complex manifold: holomorphy of a map to `X` can be tested in any one of them
(`isHolomorphicMap_of_analyticOnNhd`).

The points whose gradings differ from `μ p` by a vector of a rational subalgebra form a `slice`. If
`μ p` normalises the subalgebra (`IsStable`), a further axiom makes the slice a linear section of
the chart (`IsStable.mem_slice_iff`), so it is determined by its tangent space
(`IsStable.slice_subset_iff`) and parametrised by a convex open set (`IsStable.nonempty_sliceChart`)
of a dimension that depends on the subalgebra only (`sliceDim`). The Ax–Schanuel theorem
(`Lib.AxSchanuel`) and the point counts for the Zilber–Pink conjecture use these notions.
-/

open ChartedSet Cocharacter Filter Matrix Module Set Topology

noncomputable section

/-- A finite-dimensional complex Lie algebra with a basis, given as a Lie bracket on `ℂ^ι`. The
basis singles out the rational subspaces, which are those of `ℚ^ι`, and its structure constants are
rational. A rational subalgebra is a rational subspace whose complex span is a subalgebra. -/
structure LieBasis where
  /-- The indices of the basis. -/
  ι : Type
  [fintype : Fintype ι]
  [decidableEq : DecidableEq ι]
  /-- The bracket. -/
  lie : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ι → ℂ
  /-- The bracket is alternating. -/
  lie_self : ∀ a, lie a a = 0
  /-- The Jacobi identity, in Leibniz form. -/
  leibniz : ∀ a b c, lie a (lie b c) = lie (lie a b) c + lie b (lie a c)
  /-- The structure constants are rational: the bracket commutes with all automorphisms of `ℂ`. -/
  comp_lie : ∀ (φ : ℂ ≃+* ℂ) a b, φ ∘ lie a b = lie (φ ∘ a) (φ ∘ b)

attribute [instance] LieBasis.fintype LieBasis.decidableEq

namespace LieBasis

variable (𝔤 : LieBasis)

instance : LieRing (𝔤.ι → ℂ) where
  bracket a b := 𝔤.lie a b
  add_lie := 𝔤.lie.map_add₂
  lie_add a := (𝔤.lie a).map_add
  lie_self := 𝔤.lie_self
  leibniz_lie := 𝔤.leibniz

instance : LieAlgebra ℂ (𝔤.ι → ℂ) where
  lie_smul c a := (𝔤.lie a).map_smul c

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The adjoint representation, by matrices. -/
def adjoint : (𝔤.ι → ℂ) →ₗ⁅ℂ⁆ Matrix 𝔤.ι 𝔤.ι ℂ := lieEquivMatrix'.toLieHom.comp (LieAlgebra.ad ℂ _)

@[simp] theorem adjoint_mulVec (a b : 𝔤.ι → ℂ) : 𝔤.adjoint a *ᵥ b = ⁅a, b⁆ :=
  LinearMap.toMatrix'_mulVec ..

variable {𝔤} in
/-- The normaliser of the complex span of a rational subspace `N` is the complex span of a rational
subspace. -/
theorem exists_complexSpan_eq_normalizer (N : Submodule ℚ (𝔤.ι → ℚ)) :
    ∃ N' : Submodule ℚ (𝔤.ι → ℚ), N'.complexSpan = N.complexSpan.normalizer := by
  -- It is stable under `Aut ℂ`, since the bracket and `N_ℂ` are.
  refine Submodule.exists_complexSpan_eq fun φ a ha b hb => ?_
  obtain ⟨b, rfl⟩ := φ.surjective.comp_left b
  rw [← φ.coe_toRingHom, Submodule.ringHom_comp_mem_piBaseChange_iff] at hb
  exact (𝔤.comp_lie φ a b).subst (Submodule.ringEquiv_comp_mem_complexSpan (ha b hb) φ)

/-- The adjoint representation commutes with the automorphisms of `ℂ`. -/
theorem adjoint_comp (φ : ℂ ≃+* ℂ) (a : 𝔤.ι → ℂ) : 𝔤.adjoint (φ ∘ a) = (𝔤.adjoint a).map φ :=
  ext_iff_mulVec.2 <| φ.surjective.comp_left.forall.2 fun b => funext fun i => by
    rw [adjoint_mulVec, ← φ.coe_toRingHom, ← RingHom.map_mulVec, adjoint_mulVec]
    exact congrFun (𝔤.comp_lie φ a b).symm i

variable {𝔤} in
/-- The Harish-Chandra coordinate centred at `o`, as a function on the whole Lie algebra, is complex
analytic at each `ν` transversal to `o`. -/
theorem analyticAt_harishChandraCoord {o ν : 𝔤.ι → ℂ} (h : IsTransversal o ν) :
    AnalyticAt ℂ (harishChandraCoord o) ν := by
  -- It solves a linear system `T μ` with coefficients polynomial in `μ`, and `T ν` is invertible.
  let e := End.toContinuousLinearMap (𝕜 := ℂ) (𝔤.ι → ℂ)
  let π (μ : 𝔤.ι → ℂ) := e (tangentProj μ)
  let T (μ : 𝔤.ι → ℂ) := e (LieAlgebra.ad ℂ _ o + 1) + π μ
  have coord_eq (μ) : harishChandraCoord o μ = Ring.inverse (T μ) (-π μ o) :=
    congr($(map_ringInverse e (LieAlgebra.ad ℂ _ o + 1 + tangentProj μ)) _)
  have ad := 𝔤.lie.toContinuousBilinearMap.analyticAt ν
  have proj : AnalyticAt ℂ π ν := ((ad.mul ad).sub ad).const_smul (c := (2⁻¹ : ℂ))
  have unit : IsUnit (T ν) := h.isUnit_ad_add_one_add_tangentProj.map e
  have inverse : AnalyticAt ℂ (fun μ => Ring.inverse (T μ)) ν :=
    (analyticOnNhd_inverse _ unit).comp (analyticAt_const.add proj)
  rw [funext coord_eq]
  exact (inverse.contDiffAt.clm_apply (proj.contDiffAt.clm_apply contDiffAt_const).neg).analyticAt

end LieBasis

/-- A period domain for Hodge structures whose adjoint degrees are `-1, 0, 1`: a set `X` of points,
each with a Hodge cocharacter `μ p ∈ 𝔤` such that `(ad μ p)³ = ad μ p`. The Borel embedding `p ↦ F⁰`
into the flag variety makes it a complex manifold. An example is a hermitian symmetric domain in
`𝔤_ℝ`, with `μ y = -i y`. -/
structure PeriodDomain (𝔤 : LieBasis) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (X : Set P) where
  /-- The Hodge cocharacter of a point. -/
  μ : P → 𝔤.ι → ℂ
  nonempty : X.Nonempty
  /-- The cocharacters of any two points are transversal short gradings: the part of degree `-1` of
  each meets `F⁰` of the other only in zero. -/
  isTransversal {o p} : o ∈ X → p ∈ X → IsTransversal (μ o) (μ p)
  /-- The cocharacter is a real analytic function of the point. -/
  analyticOnNhd_μ : AnalyticOnNhd ℝ μ X
  /-- A seminorm for each centre. For a hermitian symmetric domain it is the spectral norm; for a
  mixed domain it vanishes along the fibres. -/
  norm : P → Seminorm ℂ (𝔤.ι → ℂ)
  /-- The coordinate centred at `o` maps `X` onto the open unit ball of the tangent space at `o`. -/
  image_coord {o} : o ∈ X →
    (harishChandraCoord (μ o) <| μ ·) '' X = {Z ∈ tangent (μ o) | norm o Z < 1}
  /-- The coordinate has a real analytic inverse. -/
  exists_leftInvOn {o} : o ∈ X → ∃ g, AnalyticOnNhd ℝ g ((harishChandraCoord (μ o) <| μ ·) '' X) ∧
    LeftInvOn g (harishChandraCoord (μ o) <| μ ·) X
  /-- Let `μ o` normalise a rational subalgebra `U` (`IsStableAt`). If the coordinate of `p` centred
  at `o` lies in `U_ℂ`, then so does `μ p - μ o`. The converse holds for all transversal
  gradings. -/
  sub_mem {U : Submodule ℚ (𝔤.ι → ℚ)} {o p} : IsStableAt X μ U.complexSpan o → p ∈ X →
    harishChandraCoord (μ o) (μ p) ∈ U.complexSpan → μ p - μ o ∈ U.complexSpan

namespace PeriodDomain

variable {𝔤 : LieBasis} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X : Set P}
  (𝒳 : PeriodDomain 𝔤 X)

/-! ### The complex structure -/

/-- The coordinate of `p` in the chart centred at `o`: the tangent vector `Z` at `o` such that
`exp (ad Z)` carries the filtration of `o` to that of `p`. -/
abbrev coord (o p : P) : 𝔤.ι → ℂ := Cocharacter.harishChandraCoord (𝒳.μ o) (𝒳.μ p)

variable {𝒳} {U : Submodule ℚ (𝔤.ι → ℚ)} {o p q : P} {S : Set P}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → P} {Ω : Set E} {z : E}

theorem isShort (hp : p ∈ X) : IsShort (𝒳.μ p) := (𝒳.isTransversal hp hp).left

section Chart

variable (ho : o ∈ X)
include ho

theorem coord_mem_tangentSpace (hp : p ∈ X) : 𝒳.coord o p ∈ tangent (𝒳.μ o) :=
  (𝒳.isTransversal ho hp).harishChandraCoord_mem_tangent

/-- The coordinate is a real analytic function of the point. -/
theorem analyticOnNhd_coord : AnalyticOnNhd ℝ (𝒳.coord o) X := fun p hp =>
  (𝔤.analyticAt_harishChandraCoord (𝒳.isTransversal ho hp)).restrictScalars.comp
    (𝒳.analyticOnNhd_μ p hp)

/-- The centre of a chart is the only point with the coordinate zero. -/
theorem coord_eq_zero_iff (hp : p ∈ X) : 𝒳.coord o p = 0 ↔ p = o := by
  obtain ⟨_, -, inverse⟩ := 𝒳.exists_leftInvOn ho
  rw [← inverse.injOn.eq_iff hp ho, harishChandraCoord_self]

/-- A map to `X` that is complex analytic at `z` in the coordinate centred at `o` is so in the
coordinate centred at any other point `p`. -/
theorem analyticAt_coord_comp (hp : p ∈ X) (mem : ∀ᶠ w in 𝓝 z, f w ∈ X)
    (analytic : AnalyticAt ℂ (𝒳.coord o ∘ f) z) : AnalyticAt ℂ (𝒳.coord p ∘ f) z := by
  -- The grading `μ o + Z`, where `Z` is the coordinate of `x` at `o`, has the filtration of `x`. So
  -- it has the coordinate of `x` at `p`, which is thus an analytic function of `Z`.
  have moved {x} (hx : x ∈ X) : IsTransversal (𝒳.μ p) (𝒳.μ o + 𝒳.coord o x) :=
    (𝒳.isTransversal ho hx).add_harishChandraCoord (𝒳.isTransversal hp ho) (𝒳.isTransversal hp hx)
  have coord_eq {x} (hx : x ∈ X) :
      harishChandraCoord (𝒳.μ p) (𝒳.μ o + 𝒳.coord o x) = 𝒳.coord p x :=
    (𝒳.isTransversal ho hx).harishChandraCoord_add_harishChandraCoord (𝒳.isTransversal hp ho)
      (𝒳.isTransversal hp hx)
  exact ((𝔤.analyticAt_harishChandraCoord (moved mem.self_of_nhds)).comp_of_eq
    (analyticAt_const.add analytic) rfl).congr (mem.mono fun _ => coord_eq)

/-- The coordinate centred at any point `o` is holomorphic. -/
theorem isHolomorphic_coord : IsHolomorphic X 𝒳.coord (𝒳.coord o) :=
  ⟨fun hf z hz => 𝒳.analyticAt_coord_comp (hf.mapsTo hz) ho (hf.eventually_mem z hz)
    (hf.analyticAt_coord z hz)⟩

/-- A map with values in `X` near each point of `Ω` is holomorphic there if its coordinate centred
at one point `o` is complex analytic. -/
theorem isHolomorphicMap_of_analyticOnNhd (near : ∀ z ∈ Ω, ∀ᶠ w in 𝓝 z, f w ∈ X)
    (holomorphic : AnalyticOnNhd ℂ (𝒳.coord o ∘ f) Ω) : IsHolomorphicMap X 𝒳.coord f Ω := by
  -- The map is real analytic, since the inverse `g` of the coordinate is.
  obtain ⟨g, analytic_g, inverse⟩ := 𝒳.exists_leftInvOn ho
  have mapsTo : MapsTo f Ω X := fun z hz => (near z hz).self_of_nhds
  have analytic : AnalyticOnNhd ℝ (g ∘ 𝒳.coord o ∘ f) Ω :=
    analytic_g.comp holomorphic.restrictScalars ((mapsTo_image (𝒳.coord o) X).comp mapsTo)
  exact ⟨near, fun z hz => (analytic z hz).congr ((near z hz).mono fun _ => @inverse _),
    fun z hz => 𝒳.analyticAt_coord_comp ho (mapsTo hz) (near z hz) (holomorphic z hz)⟩

variable {W : Submodule ℂ (𝔤.ι → ℂ)} (mem_iff : ∀ p, p ∈ S ↔ p ∈ X ∧ 𝒳.coord o p ∈ W)
include mem_iff

/-- **Lifting to a linear section.** Let `S` be the set of the points whose coordinate centred at
`o` lies in a subspace `W`, and let `g` be a left inverse of this coordinate on `X`. If `v` is a
complex analytic map from an open set to `W` and to the unit ball of the tangent space at `o`, then
`g ∘ v` is a holomorphic map to `S` with the coordinate `v`. -/
theorem isHolomorphicMap_comp {g} (inverse : LeftInvOn g (𝒳.coord o) X) (isOpen : IsOpen Ω) {v}
    (analytic : AnalyticOnNhd ℂ v Ω)
    (small : MapsTo v Ω {Z ∈ tangent (𝒳.μ o) | 𝒳.norm o Z < 1}) (mem : MapsTo v Ω W) :
    IsHolomorphicMap S 𝒳.coord (g ∘ v) Ω ∧ EqOn v (𝒳.coord o ∘ g ∘ v) Ω := by
  -- The values of `v` are coordinates of points of `X`, and `g` gives these points.
  have onto : MapsTo v Ω (𝒳.coord o '' X) := small.mono_right (𝒳.image_coord ho).ge
  have mapsTo : MapsTo (g ∘ v) Ω X := (inverse.mapsTo (surjOn_image ..)).comp onto
  have coord_eq : EqOn v (𝒳.coord o ∘ g ∘ v) Ω :=
    fun _ hw => (inverse.rightInvOn_image (onto hw)).symm
  have holomorphic : IsHolomorphicMap X 𝒳.coord (g ∘ v) Ω :=
    isHolomorphicMap_of_analyticOnNhd ho (fun _ hw => eventually_of_mem (isOpen.mem_nhds hw) mapsTo)
      (analytic.congr isOpen coord_eq)
  exact ⟨holomorphic.restrict isOpen fun _ hw =>
    (mem_iff _).2 ⟨mapsTo hw, (coord_eq hw).subst (mem hw)⟩, coord_eq⟩

/-- **A linear section of `X` has a chart.** Let `S` be the set of the points whose coordinate
centred at `o` lies in a subspace `W`, and let `e` be linear coordinates on the tangent vectors at
`o` in `W`. Then `S` has a chart onto the unit ball, whose coordinates are those centred at `o` read
through `e`; they are a linear function `r` of the latter. -/
theorem exists_chart_of_linear_section {d : ℕ} (e : (Fin d → ℂ) ≃ₗ[ℂ] ↥(W ⊓ tangent (𝒳.μ o))) :
    ∃ χ : Chart S 𝒳.coord d, χ.target = {v | 𝒳.norm o (e v) < 1} ∧
      (∀ p ∈ S, e (χ.coord p) = 𝒳.coord o p) ∧ ∃ r : _ →ₗ[ℂ] _, χ.coord = r ∘ 𝒳.coord o := by
  -- The ball `U` is open, because a seminorm is convex, so continuous in finite dimension.
  let c := 𝒳.coord o
  let ι := Submodule.subtype _ ∘ₗ e.toLinearMap
  let N := (𝒳.norm o).comp ι
  let U := {v | N v < 1}
  have isOpen : IsOpen U := isOpen_lt N.convexOn.locallyLipschitz.continuous continuous_const
  have subset : S ⊆ X := fun p hp => ((mem_iff p).1 hp).1
  -- Let `g` be the inverse of the coordinate `c`. It lifts `ι` to a holomorphic map on `U`.
  obtain ⟨g, -, inverse : LeftInvOn g c X⟩ := 𝒳.exists_leftInvOn ho
  obtain ⟨holomorphic, c_g : EqOn ι (c ∘ g ∘ ι) U⟩ := isHolomorphicMap_comp ho mem_iff inverse
    isOpen (ι.toContinuousLinearMap.analyticOnNhd U) (fun v hv => ⟨(e v).2.2, hv⟩)
    fun v _ => (e v).2.1
  -- Extend `e⁻¹` to a linear map `r`. Then `r ∘ c` is the inverse of `g ∘ ι`.
  obtain ⟨r, extend⟩ := e.symm.toLinearMap.exists_extend
  have r_ι (v) : r (ι v) = v := (LinearMap.congr_fun extend (e v)).trans (e.symm_apply_apply v)
  have ι_r (p) (hp : p ∈ S) : ι (r (c p)) = c p := by
    obtain ⟨v, hv⟩ := e.surjective ⟨_, ((mem_iff p).1 hp).2, coord_mem_tangentSpace ho (subset hp)⟩
    rw [show c p = ι v from congrArg Subtype.val hv.symm, r_ι]
  let χ : Chart S 𝒳.coord d :=
    { target := U
      point := g ∘ ι
      coord := r ∘ c
      isOpen_target := isOpen
      convex_target := by simpa [U] using N.convexOn.convex_lt 1
      isHolomorphicMap_point := holomorphic
      coord_mem hp := (congrArg (𝒳.norm o) (ι_r _ hp)).trans_lt
        ((𝒳.image_coord ho).le ⟨_, subset hp, rfl⟩).2
      coord_point hv := (congrArg r (c_g hv).symm).trans (r_ι _)
      point_coord hp := by simp [ι_r _ hp, inverse (subset hp)]
      analyticOnNhd_coord := (r.toContinuousLinearMap.restrictScalars ℝ).comp_analyticOnNhd
        ((𝒳.analyticOnNhd_coord ho).mono subset)
      isHolomorphic_coord := ((𝒳.isHolomorphic_coord ho).mono subset).linear_comp r }
  exact ⟨χ, rfl, ι_r, r, rfl⟩

end Chart

/-- A period domain is parametrised by one convex open subset of some `ℂ^d`. -/
instance hasGlobalChart : HasGlobalChart X 𝒳.coord :=
  ⟨_, (exists_chart_of_linear_section 𝒳.nonempty.some_mem (W := ⊤) (by simp)
    (finBasis ℂ _).equivFun.symm).nonempty⟩

/-! ### Slices -/

variable (𝒳 U p) in
/-- `U` is a rational subalgebra whose complex span is normalised by the cocharacter of the point
`p`; it is thus a Hodge substructure at `p`. -/
abbrev IsStable : Prop := IsStableAt X 𝒳.μ U.complexSpan p

variable (𝒳 U p) in
/-- The slice through `p` in the direction `U`: the points of the domain whose cocharacter differs
from that of `p` by a vector of `U_ℂ`. For `U` stable at `p` (`IsStable`) this is the weakly special
subdomain through `p` in the direction `U`. -/
abbrev slice : Set P := sliceOf X 𝒳.μ U.complexSpan p

variable (𝒳 U) in
/-- The largest dimension of the space of tangent vectors in `U_ℂ` at a point of the domain. It is
attained at each `p` at which `U` is stable (`IsStable.sliceDim_eq`), so it is the common complex
dimension of the weakly special subdomains in the direction `U`. -/
def sliceDim : ℕ := ⨆ q : X, finrank ℂ ↥(U.complexSpan ⊓ tangent (𝒳.μ q))

/-- The tangent vectors in `U_ℂ` at any point of the domain are at most `sliceDim U` in
dimension. -/
theorem finrank_le_sliceDim (hq : q ∈ X) :
    finrank ℂ ↥(U.complexSpan ⊓ tangent (𝒳.μ q)) ≤ 𝒳.sliceDim U :=
  le_ciSup_of_le ⟨_, forall_mem_range.2 fun _ => Submodule.finrank_le _⟩ ⟨q, hq⟩ le_rfl

theorem sliceDim_mono {V} (le : U ≤ V) : 𝒳.sliceDim U ≤ 𝒳.sliceDim V := ciSup_le' fun q =>
  (Submodule.finrank_mono (inf_le_inf_right _ (Submodule.piBaseChange_mono le))).trans
    (𝒳.finrank_le_sliceDim q.2)

/-- The dimension of a slice is at most that of the Lie algebra. -/
theorem sliceDim_le_card : 𝒳.sliceDim U ≤ Fintype.card 𝔤.ι := ciSup_le' fun _ =>
  (Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card ℂ)

/-- **All weakly special slices of `U` have one dimension.** If `U` is stable at `p`, no point `q`
has more tangent vectors in `U_ℂ` than `p`, as the tangent space at `q` meets `F⁰` at `p` in
zero. -/
theorem IsStable.sliceDim_eq (hU : 𝒳.IsStable U p) :
    𝒳.sliceDim U = finrank ℂ ↥(U.complexSpan ⊓ tangent (𝒳.μ p)) :=
  le_antisymm
    (ciSup_le' fun q => (𝒳.isTransversal q.2 hU.mem).finrank_inf_tangent_le hU.lie_mem)
    (𝒳.finrank_le_sliceDim hU.mem)

/-- If `U` is stable at `p`, the slice through `p` is a linear section of the domain in the chart
centred at `p`. -/
theorem IsStable.mem_slice_iff (hU : 𝒳.IsStable U p) :
    q ∈ 𝒳.slice U p ↔ q ∈ X ∧ 𝒳.coord p q ∈ U.complexSpan :=
  and_congr_right fun hq =>
    ⟨(𝒳.isTransversal hU.mem hq).harishChandraCoord_mem_of_sub_mem hU.isSubalgebra hU.lie_mem,
      𝒳.sub_mem hU hq⟩

/-- If `U` and `V` are stable at `p`, then the slice of `U` through `p` lies in that of `V` if and
only if its tangent space at `p`, the space of tangent vectors in `U_ℂ`, lies in `V_ℂ`. -/
theorem IsStable.slice_subset_iff {V} (hU : 𝒳.IsStable U p) (hV : 𝒳.IsStable V p) :
    𝒳.slice U p ⊆ 𝒳.slice V p ↔ U.complexSpan ⊓ tangent (𝒳.μ p) ≤ V.complexSpan := by
  constructor
  · rintro subset Z ⟨mem, hZ⟩
    -- A small multiple of `Z` is the coordinate of a point, which lies on both slices.
    have absorbent := (𝒳.norm p).absorbent_ball_zero one_pos
    obtain ⟨c, small, hc : c ≠ 0⟩ :=
      ((absorbent.eventually_nhdsNE_zero Z).and eventually_mem_nhdsWithin).exists
    obtain ⟨q, hq, coord_eq : 𝒳.coord p q = c • Z⟩ :=
      (𝒳.image_coord hU.mem).ge ⟨Submodule.smul_mem _ c hZ, by simpa using small⟩
    have on_slice : q ∈ 𝒳.slice U p := by
      rw [hU.mem_slice_iff, coord_eq]
      exact ⟨hq, Submodule.smul_mem _ c mem⟩
    rw [← Submodule.smul_mem_iff _ hc, ← coord_eq]
    exact (hV.mem_slice_iff.1 (subset on_slice)).2
  · intro le q hq
    rw [hV.mem_slice_iff]
    exact ⟨hq.1, le ⟨(hU.mem_slice_iff.1 hq).2, coord_mem_tangentSpace hU.mem hq.1⟩⟩

/-- If `U` and `V` are stable at `p` and `[μ p, U_ℂ] ⊆ V_ℂ`, then the slice of `U` through `p` lies
in that of `V`, as a tangent vector `Z` equals `-[μ p, Z]`. -/
theorem IsStable.slice_subset_of_lie_mem {V} (hU : 𝒳.IsStable U p) (hV : 𝒳.IsStable V p)
    (le : ∀ b ∈ U.complexSpan, ⁅𝒳.μ p, b⁆ ∈ V.complexSpan) : 𝒳.slice U p ⊆ 𝒳.slice V p :=
  (hU.slice_subset_iff hV).2 fun Z ⟨mem, hZ⟩ => by simpa [mem_tangent_iff.1 hZ] using le Z mem

/-- If `U` is stable at `p`, the slice through `p` has a chart whose dimension is that of the space
of tangent vectors at `p` in `U_ℂ`. -/
theorem IsStable.nonempty_sliceChart (hU : 𝒳.IsStable U p) :
    Nonempty (Chart (𝒳.slice U p) 𝒳.coord (𝒳.sliceDim U)) :=
  hU.sliceDim_eq ▸ (exists_chart_of_linear_section hU.mem (fun _ => hU.mem_slice_iff)
    (finBasis ℂ _).equivFun.symm).nonempty

/-- **Linear discs.** Let `U` be stable at `p` (`IsStable`). Let `q` lie in the slice of `U` through
`p`, with the coordinate `Z` centred at `p`, and let `Z` have norm at most `r ρ`, where `r > 0` and
`ρ ≤ 1`. The points with the coordinates `(w / r) Z`, `|w| < 1`, form a holomorphic disc `f` in the
slice with `f 0 = p` and `f r = q`, and these coordinates have norm at most `ρ`. -/
theorem IsStable.exists_disc (hU : 𝒳.IsStable U p) (hq : q ∈ 𝒳.slice U p) {r ρ : ℝ} (pos : 0 < r)
    (le_one : ρ ≤ 1) (le : 𝒳.norm p (𝒳.coord p q) ≤ r * ρ) :
    ∃ f, IsHolomorphicMap (𝒳.slice U p) 𝒳.coord f (Metric.ball (0 : ℂ) 1) ∧ f 0 = p ∧ f r = q ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        𝒳.coord p (f w) = (w / r) • 𝒳.coord p q ∧ 𝒳.norm p (𝒳.coord p (f w)) ≤ ρ := by
  -- Lift the line `v` through `Z` by the inverse `g` of the coordinate.
  obtain ⟨g, -, inverse⟩ := 𝒳.exists_leftInvOn hU.mem
  let v (w : ℂ) := (w / r) • 𝒳.coord p q
  have nonneg : 0 ≤ ρ := nonneg_of_mul_nonneg_right ((apply_nonneg ..).trans le) pos
  have norm_le (w : ℂ) : 𝒳.norm p (v w) ≤ ‖w‖ * ρ := by
    grw [map_smul_eq_mul, norm_div, Complex.norm_of_nonneg pos.le, le, ← mul_assoc,
      div_mul_cancel₀ _ pos.ne']
  have small : MapsTo v (Metric.ball 0 1) {Z ∈ tangent (𝒳.μ p) | 𝒳.norm p Z < 1} := fun w hw =>
    ⟨Submodule.smul_mem _ _ (coord_mem_tangentSpace hU.mem hq.1),
      by grw [norm_le, le_one, mul_one, mem_ball_zero_iff.1 hw]⟩
  obtain ⟨holomorphic, coord_eq : EqOn v (𝒳.coord p ∘ g ∘ v) _⟩ :=
    isHolomorphicMap_comp hU.mem (fun _ => hU.mem_slice_iff) inverse Metric.isOpen_ball
      (fun _ _ => by fun_prop) small fun _ _ => Submodule.smul_mem _ _ (hU.mem_slice_iff.1 hq).2
  refine ⟨g ∘ v, holomorphic, by simpa [v] using inverse hU.mem,
    by simpa [v, pos.ne'] using inverse hq.1, fun w hw => ⟨(coord_eq hw).symm, ?_⟩⟩
  calc _ = 𝒳.norm p (v w) := congrArg _ (coord_eq hw).symm
    _ ≤ ρ := by grw [norm_le, mem_ball_zero_iff.1 hw, one_mul]

end PeriodDomain

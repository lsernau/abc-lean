import Lib.Lie.ShortGrading.PeriodDomain
import Lib.Optimal.Projective.CoordinateRing

/-!
# Analytic subsets of a period domain

This file defines the analytic subsets of a period domain and gives two sources of them. Let `𝒳` be
a period domain for Hodge structures of adjoint degrees `-1, 0, 1` (`PeriodDomain`), such as a
hermitian symmetric domain. A set is *analytic* (`IsAnalytic`) if, within the domain, it is the
common zero set of functions that are holomorphic on the whole domain. Such a set contains each real
analytic curve in the domain of which it contains an arc (`IsAnalytic.mem_of_eventually_mem`).

A *slice* is the subdomain through a point in the direction of a rational Lie subalgebra that the
point normalises, like the diagonal in `ℍ × ℍ`; it is also called a weakly special subdomain. It is
linear in a chart, so analytic (`IsStable.isAnalytic_slice`). The preimage of a Zariski closed set
under a map to projective space with homogeneous coordinates that are holomorphic on the whole
domain is analytic too, even if the map is followed by a field automorphism of `ℂ`
(`QuasiProjectiveModel.IsClosed.isAnalytic_preimage`). `Lib.Hermitian.Slice.Irreducible` uses
analytic sets to define generic points, and `Lib.AxSchanuel.Theorem` in the Ax–Schanuel theorem.
-/

open ChartedSet MvPolynomial Set Topology

namespace PeriodDomain

variable {𝔤 : LieBasis} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {X : Set A}
  {𝒳 : PeriodDomain 𝔤 X}

variable (𝒳) in
/-- The set `Z` is analytic: within the domain, it is the common zero set of a family of holomorphic
functions on the whole domain. Unlike the usual local notion, this asks for global equations. -/
def IsAnalytic (Z : Set A) : Prop :=
  ∃ (ι : Type) (g : ι → A → ℂ),
    (∀ i, IsHolomorphic X 𝒳.coord (g i)) ∧ ∀ z ∈ X, z ∈ Z ↔ ∀ i, g i z = 0

/-- An analytic set is closed in the domain. -/
theorem IsAnalytic.mem_of_mem_closure {Z y} (hZ : 𝒳.IsAnalytic Z) (subset : Z ⊆ X) (hy : y ∈ X)
    (mem : y ∈ closure Z) : y ∈ Z := by
  have := 𝒳.hasGlobalChart
  obtain ⟨_, g, hg, mem_iff⟩ := hZ
  refine (mem_iff y hy).2 fun i ↦ ?_
  have continuous : ContinuousWithinAt (g i) Z y := ((hg i).continuousOn y hy).mono subset
  exact continuous.eq_const_of_mem_closure mem fun z hz ↦ (mem_iff z (subset hz)).1 hz i

/-- An analytic subset of a closed domain is closed. -/
theorem IsAnalytic.isClosed {Z} (hZ : 𝒳.IsAnalytic Z) (subset : Z ⊆ X) (closed : IsClosed X) :
    IsClosed Z :=
  isClosed_of_closure_subset fun _ hy ↦
    hZ.mem_of_mem_closure subset (closure_minimal subset closed hy) hy

/-- **Analytic continuation.** A real analytic curve in the domain that lies in an analytic set at
all small times lies in it at all times. -/
theorem IsAnalytic.mem_of_eventually_mem {Z} (hZ : 𝒳.IsAnalytic Z) {f : ℝ → A}
    (hf : ∀ t, AnalyticAt ℝ f t) (mem : ∀ t, f t ∈ X) (near : ∀ᶠ t in 𝓝 0, f t ∈ Z) (t) :
    f t ∈ Z := by
  -- An equation `g i` of `Z` is real analytic, so the identity theorem applies to `g i ∘ f`.
  obtain ⟨_, g, hg, mem_iff⟩ := hZ
  obtain ⟨_, ⟨χ⟩⟩ := 𝒳.hasGlobalChart
  refine (mem_iff _ (mem t)).2 fun i ↦ ?_
  have analytic : AnalyticOnNhd ℝ (g i ∘ f) univ := analyticOn_univ.1 <|
    (χ.analyticOn (hg i)).comp (fun s _ ↦ (hf s).analyticWithinAt) fun s _ ↦ mem s
  have zero : g i ∘ f =ᶠ[𝓝 0] 0 := near.mono fun s hs ↦ (mem_iff _ (mem s)).1 hs i
  exact congrFun (analytic.eq_of_eventuallyEq analyticOnNhd_const zero) t

/-- Let `U` be a rational subalgebra that the Hodge cocharacter of the point `o` normalises. Then
the slice (weakly special subdomain) through `o` in the direction `U` is analytic. -/
theorem IsStable.isAnalytic_slice {U o} (hU : 𝒳.IsStable U o) : 𝒳.IsAnalytic (𝒳.slice U o) := by
  -- In the chart centred at `o` the slice is linear. The equations are the forms that kill `U_ℂ`.
  refine ⟨U.complexSpan.dualAnnihilator, fun φ ↦ φ.1 ∘ 𝒳.coord o,
    fun φ ↦ (𝒳.isHolomorphic_coord hU.mem).linear_comp φ.1, fun z hz ↦ ?_⟩
  rw [hU.mem_slice_iff, and_iff_right hz, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  exact Subtype.forall'

/-- The preimage of a Zariski closed set under a map with global holomorphic homogeneous
coordinates, or a conjugate of one, is analytic. Let `Q` be a set with homogeneous coordinates whose
image in projective space is locally closed, and let `p` map the domain to `Q`. Let the coordinates
of `p z` be a nonzero multiple of `σ (f z)`, with `f` a holomorphic vector and `σ` a field
automorphism of `ℂ`; the case `σ ≠ 1` allows for Galois conjugates of a variety. Then the
preimage of a Zariski closed set `V` is analytic. -/
theorem _root_.QuasiProjectiveModel.IsClosed.isAnalytic_preimage {Q : QuasiProjectiveModel A} {V}
    (hV : Q.IsClosed V) {σ : ℂ ≃+* ℂ} {f : A → Q.κ → ℂ}
    (hf : ∀ i, IsHolomorphic X 𝒳.coord (f · i)) {p : A → A} (mem : MapsTo p X Q.carrier)
    (same : ∀ z ∈ X, Proportional (σ ∘ f z) (Q.coords (p z))) :
    𝒳.IsAnalytic (p ⁻¹' V) := by
  -- The equations are the functions `G (f z)`, for `σ G` an equation of `V`. They are holomorphic,
  -- and `G` vanishes at `f z` if and only if `σ G` does at `σ (f z)`.
  refine ⟨(Q.ideal V).comap (map (σ : ℂ →+* ℂ)), fun G z ↦ eval (f z) G,
    fun G ↦ isHolomorphic_eval hf _, fun z hz ↦ ⟨fun image G ↦ ?_, fun zero ↦ ?_⟩⟩
  · exact (eval_comp_map_eq_zero_iff σ).1 (G.2 _ ⟨p z, image, (same z hz).symm⟩)
  · refine hV.mem_of_proportional_of_mem_zeroLocus (mem hz) (same z hz).symm fun F hF ↦ ?_
    obtain ⟨G, rfl⟩ := map_surjective (σ : ℂ →+* ℂ) σ.surjective F
    exact (eval_comp_map_eq_zero_iff σ).2 (zero ⟨G, hF⟩)

end PeriodDomain

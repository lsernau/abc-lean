import Lib.Complex.Holomorphic.Montel
import Lib.Complex.RiemannDomain.Holomorphic

/-!
# Locally bounded families of holomorphic maps

This file proves weak forms of the theorems of Vitali and Montel, without locally uniform
convergence, on a Riemann domain `p : X → E` over a finite-dimensional complex space. They concern a
family of holomorphic maps `f i` whose norms are at most one function `h`, which is bounded above
near each point. No countability is assumed.

If such a family converges at every point, its limit is holomorphic (`holomorphic_of_tendsto`). This
is local, so it follows from the case of `E` through the local inverses `p.sheet x` of `p`. Along an
ultrafilter, vectors of holomorphic functions with bounded square sums tend pointwise to the
coordinates of a holomorphic map to `ℓ²` (`exists_holomorphic_lp`). These facts are used to take
limits of holomorphic functions on infinite covers.

Reference: the classical theorems of Montel and Vitali.
-/

open Filter Set Topology SeveralVariables
open scoped lp

variable {X E F ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {p : RiemannDomain X E} {h : X → ℝ}
  {f : ι → X → F} {l : Filter ι}

namespace RiemannDomain

variable (hh : ∀ x, IsBoundedUnder (· ≤ ·) (𝓝 x) h)
include hh

/-- **A weak form of Vitali's theorem.** Let almost all of some holomorphic maps from a Riemann
domain to a Banach space have norms at most one function `h`, which is locally bounded above. Then a
pointwise limit of them is holomorphic. -/
theorem holomorphic_of_tendsto [CompleteSpace F] [l.NeBot] {g : X → F}
    (hf : ∀ i, p.Holomorphic (f i)) (le : ∀ᶠ i in l, ∀ x, ‖f i x‖ ≤ h x)
    (lim : ∀ x, Tendsto (f · x) l (𝓝 (g x))) : p.Holomorphic g := by
  -- On the sheet `s` through `x` the `f i` are holomorphic and at most `h`.
  intro x
  let s := p.sheet x
  have holomorphic (i) : DifferentiableOn ℂ (f i ∘ s) s.source := fun z hz ↦
    ((hf i).analyticAt_comp_sheet hz).differentiableWithinAt
  have family : IsLocallyBoundedFamily (f · ∘ s) l (p x) := .of_norm_le (p.sheet_source_mem_nhds x)
    ((s.continuousAt (p.mem_sheet_source x)).isBoundedUnder_comp (hh _))
    (le.mono fun i le ↦ ⟨holomorphic i, fun _ _ ↦ le _⟩)
  exact (family.analyticAt_of_tendsto (.of_forall fun _ ↦ lim _)).1

/-- **A pointwise form of Montel's theorem in `ℓ²`.** Let `u k` be vectors of holomorphic functions,
and `h` locally bounded above. For each finite set of coordinates let `h` bound the root of the
square sum of `u k`, for almost all `k` along an ultrafilter. Then the coordinates tend pointwise to
those of a holomorphic map `Φ` to `ℓ²`, and `‖Φ‖ ≤ h`. -/
theorem exists_holomorphic_lp {κ : Type*} {𝒰 : Ultrafilter κ} {u : κ → X → ι → ℂ}
    (hu : ∀ i k, p.Holomorphic (u k · i))
    (sum_le : ∀ S : Finset ι, ∀ᶠ k in 𝒰, ∀ x, √(∑ i ∈ S, ‖u k x i‖ ^ 2) ≤ h x) :
    ∃ Φ : X → ℓ²(ι, ℂ), p.Holomorphic Φ ∧
      (∀ i x, Tendsto (u · x i) 𝒰 (𝓝 (Φ x i))) ∧ ∀ x, ‖Φ x‖ ≤ h x := by
  -- The coordinates are bounded, so they have holomorphic limits `f i`, with the same bound.
  classical
  have le (i) : ∀ᶠ k in 𝒰, ∀ x, ‖u k x i‖ ≤ h x := by simpa using sum_le {i}
  let f (i x) := limUnder 𝒰 (u · x i)
  have tends (i x) : Tendsto (u · x i) 𝒰 (𝓝 (f i x)) :=
    𝒰.tendsto_limUnder_of_norm_le ((le i).mono fun _ ↦ (· x))
  have hf (i) : p.Holomorphic (f i) := holomorphic_of_tendsto hh (hu i) (le i) (tends i)
  replace sum_le (x S) : √(∑ i ∈ S, ‖f i x‖ ^ 2) ≤ h x := le_of_tendsto
    (tendsto_finsetSum S fun i _ ↦ (tends i x).norm.pow 2).sqrt ((sum_le S).mono fun _ ↦ (· x))
  -- Their vector `Φ` is the limit of its finite truncations, which are holomorphic and bounded.
  have mem (x : X) : Memℓp (f · x) 2 :=
    memℓp_gen' (C := h x ^ 2) fun S ↦ by simpa using (Real.sqrt_le_iff.mp (sum_le x S)).2
  let Φ (x : X) : ℓ²(ι, ℂ) := ⟨(f · x), mem x⟩
  let truncation (S : Finset ι) (x : X) : ℓ²(ι, ℂ) := ∑ i ∈ S, lp.single 2 i (f i x)
  have holomorphic (S : Finset ι) : p.Holomorphic (truncation S) :=
    .sum fun i _ ↦ (hf i).comp_left fun _ ↦
      (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).analyticAt _
  have norm_le (S : Finset ι) (x : X) : ‖truncation S x‖ ≤ h x := by
    have norm_sq : ‖truncation S x‖ ^ 2 = ∑ i ∈ S, ‖f i x‖ ^ 2 := by
      simpa using lp.norm_sum_single (p := 2) (by norm_num) (f · x) S
    exact (Real.le_sqrt_of_sq_le norm_sq.le).trans (sum_le x S)
  have lim (x : X) : Tendsto (truncation · x) atTop (𝓝 (Φ x)) :=
    lp.hasSum_single ENNReal.ofNat_ne_top (Φ x)
  exact ⟨Φ, holomorphic_of_tendsto hh holomorphic (.of_forall norm_le) lim, tends,
    fun x ↦ le_of_tendsto' (lim x).norm (norm_le · x)⟩

end RiemannDomain

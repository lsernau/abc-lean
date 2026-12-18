import Lib.Complex.Uniformization.HalfPlane

/-!
# Discs in a Riemann surface

This file transfers local facts from `ℂ` and the upper half plane `ℍ` to a Riemann surface `S`. A
disc in `S` means here a holomorphic open embedding of `ℍ`, and its centre is the image of `i`.

Each neighbourhood of a point contains a closed round disc of the chart at that point
(`nhds_basis_chartAt_closedBall`), and so a disc centred at that point (`exists_disc`). In charts
one obtains a form of Montel's theorem, with pointwise convergence along an ultrafilter
(`Ultrafilter.montel`). On a simply connected surface a function of modulus above one has a
logarithm with values in a half plane, and Schwarz's lemma for it is Harnack's inequality
(`IsExtremalAt.harnack_inequality`). These results serve the construction of Green's function and
the uniformisation theorem (`Lib.Complex.Uniformization.Perron` and
`Lib.Complex.Uniformization.Theorem`).
-/

open Complex Filter Function Metric Set Topology
open UpperHalfPlane hiding I im re
open scoped ContDiff Manifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {s : S} {N : Set S}

omit [IsManifold 𝓘(ℂ) ω S] in
/-- The closed discs of the chart at `s` are a basis of neighbourhoods of `s`. -/
theorem nhds_basis_chartAt_closedBall (s : S) :
    (𝓝 s).HasBasis (fun r ↦ 0 < r ∧ closedBall (chartAt ℂ s s) r ⊆ (chartAt ℂ s).target)
      ((chartAt ℂ s).symm '' closedBall (chartAt ℂ s s) ·) := by
  simpa only [(chartAt ℂ s).symm_map_nhds_eq (mem_chart_source ℂ s)] using
    (nhds_basis_closedBall.restrict_subset (chart_target_mem_nhds ℂ s)).map (chartAt ℂ s).symm

/-- Each neighbourhood `N` of a point `s` of a Riemann surface contains a disc centred at `s`: the
image of a holomorphic open embedding of the half plane that takes `i` to `s`. -/
theorem exists_disc (hN : N ∈ 𝓝 s) : ∃ d : ℍ →
    S, CMDiff ω d ∧ IsOpenEmbedding d ∧ d .I = s ∧ ∀ v, d v ∈ N := by
  -- Map the half plane by `a` to a small round disc in the chart `e` at `s`.
  obtain ⟨r, ⟨pos, target⟩, small⟩ := (nhds_basis_chartAt_closedBall s).mem_iff.1 hN
  set e := chartAt ℂ s
  let a (v : ℍ) := e s + r * cayley .I v
  have ha : CMDiff ω a := contMDiff_const.add (contMDiff_const.mul (contMDiff_cayley _))
  have inside (v) : a v ∈ closedBall (e s) r := by
    simp [a, abs_of_pos pos, pos, (norm_cayley_lt_one ..).le]
  have hd : CMDiff ω (e.symm ∘ a) := fun v ↦
    (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (target (inside v)))).comp v (ha v)
  have injective : Injective (e.symm ∘ a) := fun v w eq ↦ cayley_injective .I
    (by simpa [a, pos.ne'] using e.symm.injOn (target (inside v)) (target (inside w)) eq)
  exact ⟨_, hd, hd.isOpenEmbedding injective, by simp [a, e], fun v ↦ small ⟨_, inside v, rfl⟩⟩

/-- **Montel's theorem**, in pointwise form. Along an ultrafilter, functions that are holomorphic
and bounded by `M` on an open set `N` converge pointwise on `N` to a holomorphic function. -/
theorem Ultrafilter.montel {ι : Type} (𝒰 : Ultrafilter ι) {F : ι → S → ℂ} {M : ℝ} (hN : IsOpen N)
    (hF : ∀ᶠ i in 𝒰, ∀ x ∈ N, CMDiffAt ω (F i) x ∧ ‖F i x‖ ≤ M) :
    ∃ f : S → ℂ, ∀ s ∈ N, Tendsto (F · s) 𝒰 (𝓝 (f s)) ∧ CMDiffAt ω f s := by
  -- In the chart `e` at `s` this is Vitali's theorem on an open part of `ℂ`.
  let f (x) := limUnder 𝒰 (F · x)
  have lim (x) (hx : x ∈ N) : Tendsto (F · x) 𝒰 (𝓝 (f x)) :=
    𝒰.tendsto_limUnder_of_norm_le (hF.mono fun _ hi ↦ (hi x hx).2)
  refine ⟨f, fun s hs ↦ ⟨lim s hs, ?_⟩⟩
  let e := chartAt ℂ s
  have near : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (e s) :=
    (e.isOpen_inter_preimage_symm hN).mem_nhds (by simp [e, hs])
  have bounded : SeveralVariables.IsLocallyBoundedFamily (F · ∘ e.symm) 𝒰 (e s) := by
    refine ⟨_, near, M, hF.mono fun i hi ↦ ⟨fun u hu ↦ ?_, fun u hu ↦ (hi _ hu.2).2⟩⟩
    have inChart : CMDiffAt ω (F i ∘ e.symm) u :=
      (hi _ hu.2).1.comp u (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hu.1))
    exact inChart.contDiffAt.analyticAt.differentiableWithinAt
  have analytic : AnalyticAt ℂ (f ∘ e.symm) (e s) :=
    (bounded.analyticAt_of_tendsto (eventually_of_mem near fun u hu ↦ lim _ hu.2)).1
  exact contMDiffAt_iff_source.2 analytic.contDiffAt.contMDiffAt.contMDiffWithinAt

omit [IsManifold 𝓘(ℂ) ω S]

/-- **Logarithms.** On a simply connected surface a holomorphic function without zeros is `exp ℓ`
for a holomorphic function `ℓ`. -/
theorem ContMDiff.exists_exp_eq [SimplyConnectedSpace S] {f : S → ℂ} (hf : CMDiff ω f)
    (ne : ∀ x, f x ≠ 0) : ∃ ℓ : S → ℂ, CMDiff ω ℓ ∧ ∀ x, exp (ℓ x) = f x :=
  isHolomorphicCovering_exp.exists_forall_apply_eq hf ne

/-- **Harnack's inequality.** On a simply connected surface let Schwarz's lemma hold at `p` for a
map `F` to the half plane (`IsExtremalAt`); an example is the identity of the half plane. If `f` is
holomorphic with `|f| > 1`, then from `p` to `x` the harmonic function `log |f| > 0` grows at most
by the factor `exp (dist (F x) (F p))`. -/
theorem IsExtremalAt.harnack_inequality [SimplyConnectedSpace S] {p : S} {F : S → ℍ} {f : S → ℂ}
    (hF : IsExtremalAt p F) (hf : CMDiff ω f) (one_lt : ∀ x, 1 < ‖f x‖) (x : S) :
    ‖f x‖ ≤ ‖f p‖ ^ Real.exp (dist (F x) (F p)) := by
  -- Write `f = exp ℓ`. Then `L = i ℓ` is a map to the half plane with `im L = log |f|`.
  obtain ⟨ℓ, hℓ, eq⟩ := hf.exists_exp_eq fun x ↦ norm_pos_iff.1 (one_pos.trans (one_lt x))
  obtain ⟨L, hL, L_eq⟩ := ((contMDiff_const (c := I)).mul hℓ).exists_coe_eq
    fun y ↦ by simpa [← eq, norm_exp] using one_lt y
  have norm_eq (y) : ‖f y‖ = Real.exp (L y).im := by simp [← eq, norm_exp, ← coe_im, L_eq]
  -- Apply Schwarz's lemma to `L`.
  grw [norm_eq, norm_eq, ← Real.exp_mul, im_le_im_mul_exp_dist _ (L p), hF.dist_le hL]

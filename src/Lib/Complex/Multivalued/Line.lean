import Lib.Complex.Multivalued.Growth
import Lib.Complex.Plurisubharmonic.Average
import Lib.Complex.RiemannDomain.Area
import Lib.Complex.RiemannDomain.Bounded
import Lib.Complex.Uniformization.Theorem

/-!
# Riemann's existence theorem in one variable

This file constructs functions of polynomial growth on the finite covers of a punctured line. Let
`p : Y → ℂ ∖ {Δ = 0}` be the universal covering, and let its deck group permute a finite set `S`,
the fibre of a finite cover. There are holomorphic functions `T s` on `Y` of polynomial growth in
`|p|` that are permuted in the same way and have given values `a s` at a given point `x`
(`UniversalCover.riemann_existence_one_variable`).

Up to a factor, `T s` is the Poincaré series `∑ a (γ s) G (γ y)` over the deck group of
`G = k³ F'²`, where `F` embeds `Y` in the plane (by uniformisation), `F' = dF/dp` and
`k = (p - p x) / (F - F x)`. Up to a power of `2 + |p|`, `|G|` is at most `|F'|² / (1 + |F|)³`,
whose integral over `Y` is a finite weighted area in the plane. By the mean value inequality the
series converges, and a power of `Δ` clears its poles. `Lib.Complex.Multivalued.RiemannExistence`
deduces the theorem in several variables.

Reference: Grothendieck, Raynaud, Revêtements étales et groupe fondamental (SGA 1), 1971, XII Thm
5.1; Farkas, Kra, Riemann Surfaces, II.5.
-/

open Filter Function MeasureTheory Metric MulAction Set Topology
open scoped ContDiff ENNReal Manifold Real

variable {Y : Type} [TopologicalSpace Y]

namespace RiemannDomain

variable [T2Space Y] [SimplyConnectedSpace Y] (q : RiemannDomain Y ℂ)

/-- A simply connected Hausdorff Riemann domain `q : Y → ℂ` has a holomorphic open embedding `F` in
the plane, and `q = t ∘ F` for a function `t` that is holomorphic on the image of `F`. -/
theorem exists_isOpenEmbedding : ∃ (F : Y → ℂ) (t : ℂ → ℂ), q.Holomorphic F ∧
    IsOpenEmbedding F ∧ DifferentiableOn ℂ t (range F) ∧ t ∘ F = q := by
  -- Uniformise the surface with the charts `q`.
  obtain ⟨_, _, hq⟩ := q.isLocalHomeomorph.exists_isManifold
  obtain ⟨x⟩ : Nonempty Y := inferInstance
  obtain ⟨_, ne, y, rfl⟩ :=
    (dense_compl_singleton (q x)).inter_nhds_nonempty (q.isOpenMap.range_mem_nhds x)
  obtain ⟨F, hF, injective⟩ : ∃ F : Y → ℂ, CMDiff ω F ∧ Injective F := by
    obtain ⟨F, hF, injective, -⟩ | ⟨F, hF, injective, -⟩ :=
      hq.uniformization (not_isConst_of_apply_ne ne)
    · exact ⟨_, UpperHalfPlane.contMDiff_coe.comp hF, by simpa [Injective]⟩
    · exact ⟨F, hF, injective⟩
  obtain ⟨t, ht⟩ := hF.exists_differentiableOn_comp_eq injective hq
  refine ⟨F, t, fun y ↦ ?_, hF.isOpenEmbedding injective, ht⟩
  -- The sheet through `y` is a local inverse of `q`, so it is holomorphic.
  have sheet := hq.of_comp_right (G := q.sheet y) q.isOpenMap
    (contMDiffAt_id.congr_of_eventuallyEq (q.eventually_sheet_apply y))
  exact ((hF _).comp _ sheet).contDiffAt.analyticAt

/-- Let `x` be a point of a simply connected Hausdorff Riemann domain over the plane. There is a
holomorphic function `G` that is nonzero at `x` and zero on the rest of the fibre of `x`, such that
the integral of `|G|` over the part above the disc `|z| < R` is at most `C R ^ N` for all
`R ≥ 2`. -/
theorem exists_lintegral_ball_le_pow (x : Y) : ∃ (G : Y → ℂ) (N : ℕ), q.Holomorphic G ∧
    G x ≠ 0 ∧ (∀ y ≠ x, q y = q x → G y = 0) ∧
      ∃ C ≠ ⊤, ∀ R ≥ 2, ∫⁻ z in ball 0 R, ∑' y : q ⁻¹' {z}, ‖G y‖ₑ ≤ .ofReal (R ^ N) * C := by
  -- Write `q = t ∘ F`. Take `G = k³ F'²`, where `k = (q - q x) / (F - F x)` is a slope of `t`.
  obtain ⟨F, t, hF, embedding, ht, t_eq⟩ := q.exists_isOpenEmbedding
  let F' (y) := q.fderiv ℂ F y 1
  let k (y) := dslope t (F x) (F y)
  let G (y) := k y ^ 3 * F' y ^ 2
  have near (y) : range F ∈ 𝓝 (F y) := embedding.isOpenMap.range_mem_nhds y
  have hk : q.Holomorphic k := hF.comp_left fun y ↦ (ht.analyticAt (near y)).dslope _
  have hG : q.Holomorphic G := (hk.comp_left (h := (· ^ 3)) (by fun_prop)).mul
    ((hF.fderiv_apply 1).comp_left (h := (· ^ 2)) (by fun_prop))
  -- On the fibre `k` is zero but for `x`, where `k F' = 1` by the chain rule.
  replace ht := ht.differentiableAt (near x)
  have mul_eq (y) : (F y - F x) * k y = q y - q x := t_eq ▸ sub_smul_dslope t (F x) (F y)
  have one : k x * F' x = 1 :=
    calc _ = q.fderiv ℂ (t ∘ F) x 1 := by
          simpa [k] using! (deriv_comp_of_eq (q x) ht (hF x).differentiableAt (by simp)).symm
      _ = 1 := by simp [t_eq, q.fderiv_proj]
  have ne : G x ≠ 0 := by
    simp [G, left_ne_zero_of_mul_eq_one one, right_ne_zero_of_mul_eq_one one]
  have zero (y) (hy : y ≠ x) (above : q y = q x) : G y = 0 := by
    have k_eq : k y = 0 := by
      simpa [above, sub_eq_zero, embedding.injective.ne hy] using mul_eq y
    simp [G, k_eq]
  -- Write `|G| = b(F) |F'|² W(F)`, where `b` is at most a power of `|t|`. By the area formula the
  -- integral of `|F'|² W(F)` is at most that of the weight `W`, which is finite.
  let b (u) := (‖dslope t (F x) u‖ * (1 + ‖u‖)) ^ 3
  obtain ⟨N, le : ∀ u R, 2 ≤ R → ‖t u‖ ≤ R → ‖b u‖ ≤ R ^ N⟩ :=
    ((isPolyBounded_dslope ht).pow 3).exists_le_pow
  let W (u : ℂ) := ‖(1 + ‖u‖) ^ (-3 : ℝ)‖ₑ
  have hW : Continuous W := .eNorm (.rpow_const (by fun_prop) fun _ ↦ .inl (by positivity))
  have finite : ∫⁻ u, W u < ⊤ := (integrable_one_add_norm (by norm_num)).2
  have G_eq (y) : ‖G y‖ₑ = ‖b (F y)‖ₑ * (‖F' y‖ₑ ^ 2 * W (F y)) := by
    rw [← eNorm_norm, ← eNorm_norm (F' y), ← eNorm_pow, ← eNorm_mul, ← eNorm_mul]
    exact congrArg _ (by simp [G, k, b, field])
  have := embedding.isEmbedding.secondCountableTopology
  have area : ∫⁻ z, ∑' y : q ⁻¹' {z}, ‖F' y‖ₑ ^ 2 * W (F y) ≤ ∫⁻ u, W u :=
    calc _ = ∫⁻ u, ∑' y : F ⁻¹' {u}, (W ∘ F) y :=
          hF.lintegral_jacobian_mul (hW.comp embedding.continuous)
      _ ≤ _ := by
          -- A fibre of `F` has at most one point.
          gcongr with u
          rw [← univ_inter (F ⁻¹' _)]
          exact (embedding.injective.injOn.tsum_fiber (by simp) u).trans_le (indicator_le_self ..)
  refine ⟨G, N, hG, ne, zero, ∫⁻ u, W u, finite.ne, fun R hR ↦ ?_⟩
  calc _ ≤ ∫⁻ z in ball 0 R, .ofReal (R ^ N) * ∑' y : q ⁻¹' {z}, ‖F' y‖ₑ ^ 2 * W (F y) :=
        setLIntegral_mono' measurableSet_ball fun z hz ↦ by
          rw [← ENNReal.tsum_mul_left]
          gcongr with y
          have above : t (F y) = z := (congrFun t_eq _).trans y.2
          grw [G_eq, ← ofReal_norm, le (F y) R hR (by simpa [above] using hz.out.le)]
    _ ≤ .ofReal (R ^ N) * ∫⁻ z, ∑' y : q ⁻¹' {z}, ‖F' y‖ₑ ^ 2 * W (F y) := by
        grw [setLIntegral_le_lintegral, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by gcongr

end RiemannDomain

namespace UniversalCover

variable (p : UniversalCover Unit)

local notation "q" => p.overLine

variable {p} in
/-- **The mean value inequality on all sheets.** Let `G` be holomorphic, and let the disc of radius
`r` about `p y` lie in the base. Each finite sum of the `|G (γ y)|`, times the area of the disc, is
at most the integral of `|G|` above the disc. -/
theorem sum_enorm_smul_mul_volume_le {G : p.Y → ℂ} (hG : (q).Holomorphic G) {y : p.Y} {r : ℝ}
    (pos : 0 < r) (subset : ∀ z ∈ ball (q y) r, (fun _ ↦ z) ∈ p.base) (S : Finset (deck p)) :
    (∑ γ ∈ S, ‖G (γ • y)‖ₑ) * volume (ball (q y) r) ≤
      ∫⁻ z in ball (q y) r, ∑' u : q ⁻¹' {z}, ‖G u‖ₑ := by
  -- Apply the inequality on the translates of the section `s` through `y`, which never meet.
  let B := ball (q y) r
  obtain ⟨s, hs, through⟩ := (q).exists_isSectionOn_of_isCoveringMapOn (B := B)
    (p.isCoveringMapOn.homeomorph_comp (.funUnique ..)) (convex_ball ..) subset (mem_ball_self pos)
  have above (γ : deck p) (z) (hz : z ∈ B) : q (γ • s z) = z :=
    congr($(p.apply_smul γ _) ()).trans (hs.apply_eq z hz)
  have analytic (γ : deck p) : AnalyticOnNhd ℂ (G ∘ (γ • s ·)) B :=
    hG.analyticOnNhd_comp_section ⟨hs.continuousOn.const_smul γ, above γ⟩ isOpen_ball
  have free (z) (hz : z ∈ B) : Injective fun γ : deck p ↦ (⟨γ • s z, above γ z hz⟩ : q ⁻¹' {z}) :=
    fun _ _ eq ↦ IsCancelSMul.right_cancel _ _ (s z) congr(($eq).1)
  calc _ ≤ ∑ γ ∈ S, ∫⁻ z in B, ‖G (γ • s z)‖ₑ := by
        rw [Finset.sum_mul]
        gcongr with γ
        simpa [B, through] using
          SeveralVariables.enorm_rpow_mul_measure_ball_le one_pos (analytic γ).differentiableOn
    _ = ∫⁻ z in B, ∑ γ ∈ S, ‖G (γ • s z)‖ₑ := (lintegral_finsetSum' _ fun γ _ ↦
        ((analytic γ).continuousOn.aemeasurable measurableSet_ball).eNorm).symm
    _ ≤ _ := setLIntegral_mono' measurableSet_ball fun z hz ↦
        (sum_le_tsum S).trans (tsum_comp_le_tsum_of_injective (free z hz) (‖G ·‖ₑ))

/-- For each point `x` there is a holomorphic function `G` that is nonzero at `x` and zero on the
rest of the fibre, such that the finite sums of the `|G (γ y)|` grow at most polynomially in
`|p y|`. -/
theorem exists_sum_norm_smul_le (x : p.Y) : ∃ G : p.Y → ℂ, p.Holomorphic G ∧
    G x ≠ 0 ∧ (∀ γ ≠ (1 : deck p), G (γ • x) = 0) ∧ ∃ (A : ℝ) (n : ℕ),
      ∀ y (S : Finset (deck p)), ∑ γ ∈ S, ‖G (γ • y)‖ ≤ A * (1 + ‖p y‖) ^ n := by
  -- Take a function `G` with small integrals. Its sums will have a bound `M` in terms of the
  -- exhaustion `2 + |p y| + 1 / |Δ(p y)|`, whose poles a power of `Δ` clears.
  obtain ⟨G, N, hG, ne : G x ≠ 0, zero : ∀ y ≠ x, q y = q x → G y = 0, C, finite, integral_le⟩ :=
    (q).exists_lintegral_ball_le_pow x
  obtain ⟨n, near⟩ := p.discr.exists_exhaustion_le_two_mul
  let M (y) := C.toReal / π * p.discr.exhaustion (p y) ^ (N + n * 2)
  have hM : IsPolyBounded ⊤ M (p.discr.exhaustion <| p ·) := (isPolyBounded_self.pow _).const_mul _
  obtain ⟨m, growth⟩ := p.discr.exists_isPolyBounded_mul_pow hM
  obtain ⟨A, l, cleared : ∀ y, ‖‖M y‖ * ‖p.discr.eval (p y)‖ ^ m‖ ≤ A * (1 + ‖p y‖) ^ l⟩ :=
    isPolyBounded_top.1 growth
  have holomorphic : p.Holomorphic fun y ↦ G y * p.discr.eval (p y) ^ m :=
    (RiemannDomain.holomorphic_overLine_iff.1 hG).mul (pow_mem (p.eval_mem_moderateGrowth _) m).1
  refine ⟨_, holomorphic, by simp [ne, p.eval_discr_ne_zero], fun γ hγ ↦ ?_, A, l, fun y S ↦ ?_⟩
  · simp [zero _ (mt IsCancelSMul.eq_one_of_smul hγ) congr($(p.apply_smul γ x) ())]
  -- Let `ρ` be the exhaustion at `p y`. The disc `B` of radius `ρ⁻ⁿ` lies in the base.
  set ρ := p.discr.exhaustion (p y)
  let B := ball (q y) (ρ ^ n)⁻¹
  have two_le : 2 ≤ ρ := p.discr.two_le_exhaustion _
  have subset : B ⊆ ball 0 ρ := ball_subset_ball' <|
    calc (ρ ^ n)⁻¹ + dist (q y) 0 ≤ 1 + ‖p y‖ := by
          grw [inv_le_one_of_one_le₀ (by bound), dist_zero_right, ← norm_le_pi_norm (p y) ()]
          rfl
      _ ≤ ρ := p.discr.one_add_norm_le_exhaustion _
  have in_base (z) (hz : z ∈ B) : (fun _ ↦ z) ∈ p.base :=
    (near (p.eval_discr_ne_zero y) le_rfl _ ((dist_pi_const z _).trans_lt hz)).1
  have mean_value : (∑ γ ∈ S, ‖G (γ • y)‖ₑ) * volume B ≤ .ofReal (ρ ^ N) * C :=
    calc _ ≤ ∫⁻ z in B, ∑' u : q ⁻¹' {z}, ‖G u‖ₑ :=
          sum_enorm_smul_mul_volume_le hG (by positivity) in_base S
      _ ≤ ∫⁻ z in ball 0 ρ, ∑' u : q ⁻¹' {z}, ‖G u‖ₑ := lintegral_mono_set subset
      _ ≤ _ := integral_le ρ two_le
  have real : (∑ γ ∈ S, ‖G (γ • y)‖) * (((ρ ^ n)⁻¹) ^ 2 * π) ≤ ρ ^ N * C.toReal := by
    simpa [B, ENNReal.toReal_sum, two_le.trans' zero_le_two] using
      ENNReal.toReal_mono (by finiteness) mean_value
  have sum_le : ∑ γ ∈ S, ‖G (γ • y)‖ ≤ M y :=
    ((le_div_iff₀ (by positivity)).2 real).trans_eq (by simp only [M, pow_add, pow_mul]; field)
  -- The deck group fixes `p`, so the factor `Δ(p y) ^ m` is common to all terms.
  calc _ = (∑ γ ∈ S, ‖G (γ • y)‖) * ‖p.discr.eval (p y)‖ ^ m := by simp [Finset.sum_mul]
    _ ≤ ‖‖M y‖ * ‖p.discr.eval (p y)‖ ^ m‖ := by
      grw [sum_le, ← Real.le_norm_self, ← Real.le_norm_self]
    _ ≤ _ := cleared y

/-- **Riemann's existence theorem** in one variable. Let the deck group permute a finite set `S`,
the fibre of a finite cover of the punctured line. There are holomorphic functions `T s` of
polynomial growth that it permutes in the same way, with given values `a s` at a given point `x`.
They are the branches of one function on the cover, which has the values `a` on the fibre. -/
theorem riemann_existence_one_variable {S : Type} [Fintype S] [MulAction (deck p) S] (x : p.Y)
    (a : S → ℂ) : ∃ T : S → p.toRiemannDomain.moderateGrowth p,
      (∀ (γ : deck p) s y, (T (γ • s)).1 (γ • y) = (T s).1 y) ∧ ∀ s, (T s).1 x = a s := by
  -- Let `T s` be the Poincaré series of `G` with the coefficients `b (γ s)`, where `b = a / G x`.
  obtain ⟨G, hG, ne, zero, A, n, le⟩ := p.exists_sum_norm_smul_le x
  let b (s) := a s / G x
  let term (s) (γ : deck p) (y) := b (γ • s) * G (γ • y)
  let T (s y) := ∑' γ, term s γ y
  -- The partial sums `u s F` converge and have a continuous bound `M`. Apply Vitali's theorem.
  let u (s) (F : Finset (deck p)) (y) := ∑ γ ∈ F, term s γ y
  let M (y) := ‖b‖ * A * (1 + ‖p y‖) ^ n
  have hM : Continuous M := by
    have := p.continuous
    fun_prop
  have sum_le (s y F) : ∑ γ ∈ F, ‖term s γ y‖ ≤ M y := by
    grw [norm_mul_le, norm_le_pi_norm b, ← Finset.mul_sum, le, ← mul_assoc]
  have u_le (s F y) : ‖u s F y‖ ≤ M y := (norm_sum_le ..).trans (sum_le s y F)
  have lim (s y) : Tendsto (u s · y) atTop (𝓝 (T s y)) :=
    (summable_of_sum_le (fun _ ↦ norm_nonneg _) (sum_le s y)).of_norm.hasSum
  have hu (s F) : p.Holomorphic (u s F) := .sum fun γ _ ↦
    (RiemannDomain.holomorphic_const _).mul (p.holomorphic_comp_smul hG γ)
  have holomorphic (s) : p.Holomorphic (T s) := p.holomorphic_of_tendsto
    (hM.tendsto · |>.isBoundedUnder_le) (hu s) (.of_forall (u_le s)) (lim s)
  have growth (s) : IsPolyBounded ⊤ (T s) p :=
    isPolyBounded_top.2 ⟨_, n, fun y ↦ le_of_tendsto' (lim s y).norm (u_le s · y)⟩
  refine ⟨fun s ↦ ⟨T s, holomorphic s, growth s⟩, fun γ s y ↦ ?_, fun s ↦ ?_⟩
  · simpa [T, term, smul_smul] using (Equiv.mulRight γ).tsum_eq (term s · y)
  -- At `x` only one term is not zero.
  · exact (tsum_eq_single 1 (by simp +contextual [term, zero])).trans (by simp [term, b, ne])

end UniversalCover

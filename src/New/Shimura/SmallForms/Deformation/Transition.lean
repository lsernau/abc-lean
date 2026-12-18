import Lib.Hermitian.ArithmeticGroup.NearAction
import New.Shimura.SmallForms.Deformation.Family

/-!
# The deformed action of the Hecke maps

This file shows that when automorphic forms are deformed with their Hecke correspondences, the
action of the Hecke maps near the base point deforms holomorphically with them. Let `θ_i` be forms
of weight `k` on a hermitian symmetric domain of dimension `N`, with a chart that has the base point
at `0`, and let `H` be the *Hecke maps* (rational automorphisms of bounded denominator). A *word*
`w`, an element of the free group on `H`, acts by `z ↦ w ∗ z` in the chart, as Möbius maps act on
the disc. Its *family* `V w (s, z)` is a holomorphic deformation, with parameter `s`, of the
translates by `w` of a vector of forms that includes the `θ_i` (`IsFamily`). Fix `N + 1` of the
`θ_i`, the `θ_(J l)`, whose ratios are local coordinates at `0` and whose entries in `V 1` do not
depend on `s`; `L` lists their positions. The ratios of these entries of `V w (0, z)` are the
coordinates of the point `w ∗ z`, so read those of `V w (s, z)` as the coordinates of a point
`ζ w (s, z)`. On a curve, with `t = θ_(J 1) / θ_(J 0)`, it is the point near `0` at which `t` equals
the deformed value of `t(w ∗ z)`.

Main results: if `w ∗ 0`, `s` and `z` are near `0`, then the entries `L` of `V w (s, z)` are
`α θ_J(ζ)`, for a holomorphic *transition map* `ζ = ζ w (s, z)` and factor `α`
(`IsFamily.exists_isTransition`). For small `s` the `ζ w (s, ·)` compose as the words do and are
uniformly near the given action (`IsTransition.eventually_isNearAction`), and a Hecke map that fixes
`0` still does (`IsTransition.transition_zero_of_fixes`). Idea: deformations are determined by their
start and their entries `L` (`IsJoinedByGraphs.eqOn`), which gives `IsTransition.family_mul`, and
the families have one bound, so Schwarz's lemma in `s` applies. `Rigidity` deduces that the forms
have not changed.
-/

open Matrix Set Topology Filter Metric SeveralVariables

namespace HermitianDatum.HeckeCoordinates

variable {n k u : ℕ} {σ : GrowthScale} {D : HermitianDatum n} {κ : Type} [Fintype κ]
  {θ : (Fin n → ℝ) → κ → ℂ} {Λ} {𝓒 : D.HeckeCoordinates Λ k θ σ u} {γ} {ρ η : ℝ}
  {V : FreeGroup (D.autDenLE (σ (u + 300))) → ℂ × (Fin D.dim → ℂ) → 𝓒.ι → ℂ}
  {α : FreeGroup (D.autDenLE (σ (u + 300))) → ℂ × (Fin D.dim → ℂ) → ℂ}
  {ζ : FreeGroup (D.autDenLE (σ (u + 300))) → ℂ × (Fin D.dim → ℂ) → Fin D.dim → ℂ}
  {w : FreeGroup (D.autDenLE (σ (u + 300)))} {t : ℂ × (Fin D.dim → ℂ)} {s : ℂ} {z : Fin D.dim → ℂ}

/-- The Hecke maps: the rational automorphisms of denominator at most `σ (u + 300)`. -/
local notation "H" => autDenLE D (σ (u + 300))
/-- The chart of the domain, chosen once and for all. -/
local notation "𝐜" => fixedChart D
/-- The positions of the forms `θ_(J l)` in the vector of coordinates. -/
local notation "L" => 𝓒.form ∘ 𝓒.f ∘ 𝓒.J
/-- The factor of automorphy of the word `w`, in the chart. -/
local notation "j(" w ", " z ")" =>
  D.automorphyFactor (Matrix.map (wordProd H w) Complex.ofReal) (D.fixedChart.point z)
/-- The action of the word `w`, in the chart. -/
local notation:70 w " ∗ " z:70 => D.fixedChart.act (wordProd H w) z
/-- The vector of the forms `θ_(J l)`, as a function on the chart. -/
local notation "ϑ" => (𝓒.Θ · ∘ L) ∘ D.fixedChart.point

variable (𝓒 γ ρ η V α ζ) in
/-- The maps `ζ w (s, ·)` deform the local action of the words `w` on the chart: the deformed law of
automorphy `V w (s, z) ∘ L = α w (s, z) • ϑ (ζ w (s, z))` holds whenever `w ∗ 0` and
`t = (s, z)` have norm less than `η` (`comp_eq`; the other fields support this one). Here `V w` is
the family of `w` (`IsFamily`, with the arc `γ` and the radius `ρ`), and `L` picks
its entries for the `N + 1` forms `θ_(J l)`, whose vector is `ϑ`. At `s = 0` the law is
`(θ ∣ w)(z) = j(w, z) ^ (-k) θ(w ∗ z)`. We call `ζ w (s, ·)` the *transition map* of `w` and `α w`
its *multiplier*. The ratios of the `θ_(J l)` can be inverted only near their values at `0`, so the
law needs the smaller radius `η < ρ`. -/
structure IsTransition : Prop extends 𝓒.IsFamily γ ρ V where
  /-- The radius is positive. -/
  η_pos : 0 < η
  /-- It is less than the radius of the domain of the `V w`. -/
  lt : η < ρ
  /-- The point `ζ w t` depends only on the line through `V w t ∘ L`. This is asked for all words:
  `ζ w t` will be the value at this line of one function, a local inverse of the map
  `[θ_(J 0) : ⋯ : θ_(J N)]`. -/
  congr : ∀ {w w' t t'}, Proportional (V w t ∘ L) (V w' t' ∘ L) → ζ w t = ζ w' t'
  /-- At `s = 0` the transition maps are the given action. -/
  transition_zero : ∀ {w}, ‖w ∗ 0‖ < η → ∀ z ∈ ball 0 η, ζ w (0, z) = w ∗ z
  /-- The entries `L` of `V w` have no common zero. -/
  comp_ne_zero : ∀ {w}, ‖w ∗ 0‖ < η → ∀ t ∈ ball 0 η, V w t ∘ L ≠ 0
  /-- The deformed law of automorphy. -/
  comp_eq : ∀ {w}, ‖w ∗ 0‖ < η → ∀ t ∈ ball 0 η, V w t ∘ L = α w t • ϑ (ζ w t)
  /-- The point `(s, ζ w (s, z))` lies in the domain of the families `V v`. -/
  mapsTo : ∀ {w}, ‖w ∗ 0‖ < η → ∀ t ∈ ball 0 η, (t.1, ζ w t) ∈ ball 0 ρ
  /-- The transition map is holomorphic in `t`. -/
  analyticOnNhd_transition : ∀ {w}, ‖w ∗ 0‖ < η → AnalyticOnNhd ℂ (ζ w) (ball 0 η)
  /-- The multiplier is holomorphic in `t`. -/
  analyticOnNhd_multiplier : ∀ {w}, ‖w ∗ 0‖ < η → AnalyticOnNhd ℂ (α w) (ball 0 η)

variable (𝓒) in
/-- The ratios of the forms `θ_(J l)` are local coordinates at the base point, where `G_J = 1`. -/
theorem isProjectiveImmersionAt_base : IsProjectiveImmersionAt ϑ 0 :=
  𝐜.coord_base ▸ isProjectiveImmersionAt base_mem_domain (ne_zero_of_eq_one 𝓒.one)

namespace IsFamily

variable (h : 𝓒.IsFamily γ ρ V)
include h

/-- The `k`-th power of the factor of automorphy of a word has no zero on the ball of radius `ρ`. -/
theorem automorphyFactor_pow_ne_zero (hz : z ∈ ball 0 ρ) : j(w, z) ^ k ≠ 0 :=
  pow_ne_zero k ((isRealAut_wordProd w).automorphyFactor_ne_zero (𝐜.point_mem (h.subset hz)))

/-- At `s = 0`, where `V v` is the translate `Θ ∣ v`, the law of automorphy reads
`(Θ_i ∣ v)(w ∗ z) = j(w, z) ^ (k * deg i) * V (v w) (0, z) i` for `‖z‖ < ρ`. Here `j` is the factor
of automorphy and `k * deg i` the weight of `Θ_i`. The degrees of the constants, the `x_l` and the
`G_I` are `0`, `1` and `(N + 1) k + 1`, and `weightedSMul deg c` multiplies the coordinate `i` by
`c ^ deg i`. -/
theorem translate_act (v) (hz : z ∈ ball 0 ρ) : 𝓒.translate (wordProd H v) (𝐜.point (w ∗ z)) =
    weightedSMul 𝓒.deg (j(w, z) ^ k) (V (v * w) (0, z)) := by
  have aut := isRealAut_wordProd w
  have hy := 𝐜.point_mem (h.subset hz)
  simp [h.apply_zero _ hz, translate_eq, mul_pow,
    weightedSMul_weightedSMul, 𝐜.point_act aut (h.subset hz), aut.automorphyFactor_mul hy,
    aut.automorphyFactor_ne_zero hy]

/-- The case of the forms `θ_(J l)`, of degree one: `θ(w ∗ z) = j(w, z) ^ k (θ ∣ w)(z)`. -/
theorem translate_act_comp (hz : z ∈ ball 0 ρ) : ϑ (w ∗ z) = j(w, z) ^ k • V w (0, z) ∘ L := by
  have hy := 𝐜.point_mem (𝐜.act_mem (isRealAut_wordProd w) (h.subset hz))
  simpa [funext_iff, translate_one hy] using congr($(h.translate_act (w := w) 1 hz) ∘ L)

/-- The entries of `V w` for the forms `θ_(J l)` are holomorphic in `(s, z)`. -/
theorem analyticOnNhd_comp (w) : AnalyticOnNhd ℂ (V w · ∘ L) (ball 0 ρ) :=
  .pi fun _ ↦ analyticOnNhd_pi_iff.1 (h.analyticOnNhd w) _

/-- The filter of the words `w` with `w ∗ 0` near `0`. -/
local notation "𝓦" => comap (· ∗ 0) (𝓝 0)

/-- **Uniform convergence over words.** Let the image `w ∗ 0` of the base point `y₀` under the word
`w` tend to `y₀`, and let `t = (s, z)` tend to `0`. Then the deformations `V w t ∘ L` of the
translates `θ_(J l) ∣ w`, times the factor of automorphy `j(w, 0) ^ k`, tend to the values
`θ_(J l)(y₀)`. So one chart of projective space serves all such words. -/
theorem tendsto_base_values :
    Tendsto (fun p ↦ j(p.1, 0) ^ k • V p.1 p.2 ∘ L) (𝓦 ×ˢ 𝓝 0) (𝓝 (ϑ 0)) := by
  -- The holomorphic maps `y w` are uniformly bounded near `0`.
  let y (w t) := j(w, 0) ^ k • V w t ∘ L
  have hV := h.analyticOnNhd_comp
  have bounded : IsLocallyBoundedFamily y 𝓦 0 := by
    obtain ⟨C, near⟩ := h.exists_uniform_bound
    refine ⟨_, inter_mem (ball_mem_nhds 0 h.pos) near, 2 ^ k * C, ?_⟩
    filter_upwards [𝐜.eventually_norm_automorphyFactor_le.comap _] with w j_le
    refine ⟨.fun_const_smul ((hV w).differentiableOn.mono inter_subset_left) _, ?_⟩
    intro t ⟨_, bound⟩
    grw [norm_smul, norm_pow, 𝐜.point_zero, j_le (isRealAut_wordProd w) rfl, ← bound w,
      ← pi_norm_comp_le _ 𝓒.J, Function.comp_assoc, Function.comp_assoc]
  -- Their values `θ_(J l)(w y₀)` at `t = 0` converge. So `y w t` converges as `t` tends to `0` too.
  have centre (w) : ϑ (w ∗ 0) = y w 0 := h.translate_act_comp h.zero_mem
  exact bounded.tendsto_prod <| .congr centre <|
    𝓒.isProjectiveImmersionAt_base.analyticAt.continuousAt.tendsto.comp tendsto_comap

omit h in
/-- The point `w ∗ z` tends to `0` with `w ∗ 0` and `z`, as the domain is bounded. -/
theorem tendsto_act : Tendsto (fun p ↦ p.1 ∗ p.2) (𝓦 ×ˢ 𝓝 0) (𝓝 0) := by
  obtain ⟨C, le⟩ := 𝐜.isBounded_target.exists_norm_le
  have bounded : IsLocallyBoundedFamily (· ∗ ·) 𝓦 0 :=
    ⟨_, 𝐜.target_mem_nhds, C, .of_forall fun w ↦ have aut := isRealAut_wordProd w
      ⟨(𝐜.analyticOnNhd_act aut).differentiableOn, fun _ hz ↦ le _ (𝐜.act_mem aut hz)⟩⟩
  exact bounded.tendsto_prod tendsto_comap

omit h in
/-- A property that holds as `w ∗ 0` and `x` tend to `0` holds if both have norm less than `η`, for
all small `η`. -/
theorem eventually_forall_norm_lt {E} [NormedAddCommGroup E] {P : _ × E → Prop}
    (near : ∀ᶠ p in 𝓦 ×ˢ 𝓝 0, P p) : ∀ᶠ η in 𝓝 0, ∀ w, ‖w ∗ 0‖ < η → ∀ x ∈ ball 0 η, P (w, x) := by
  obtain ⟨_, ⟨A, hA, words⟩, A', hA', near⟩ := mem_prod_iff.1 near
  filter_upwards [eventually_ball_subset hA, eventually_ball_subset hA'] with η hA hA' w hw x hx
  exact near (mk_mem_prod (words (hA (mem_ball_zero_iff.2 hw))) (hA' hx))

/-- **Transition maps exist.** For some `η > 0` the equation `V w (s, z) ∘ L = α • ϑ ζ` can be
solved holomorphically for a point `ζ` of the chart and a number `α`, on the ball `‖(s, z)‖ < η` and
for all words `w` with `‖w ∗ 0‖ < η` (`IsTransition`). -/
theorem exists_isTransition : ∃ η α ζ, 𝓒.IsTransition γ ρ η V α ζ := by
  -- Each vector `x` near `ϑ 0` is `χ x • ϑ (π x)`, with `π x` in the ball of radius `ρ`.
  have immersion := 𝓒.isProjectiveImmersionAt_base
  obtain ⟨π, χ, congr, inverse : π ∘ ϑ =ᶠ[𝓝 0] id, hπ, hχ, cone⟩ :=
    immersion.exists_analyticAt_eq_smul (by simp)
  have inner : ∀ᶠ x in 𝓝 (ϑ 0), π x ∈ ball 0 ρ :=
    hπ.continuousAt (isOpen_ball.mem_nhds (mem_of_eq_of_mem inverse.self_of_nhds h.zero_mem))
  let Near (x) := x ≠ 0 ∧ x = χ x • ϑ (π x) ∧ π x ∈ ball 0 ρ ∧ AnalyticAt ℂ π x ∧ AnalyticAt ℂ χ x
  have chart : ∀ᶠ x in 𝓝 (ϑ 0), Near x :=
    (eventually_ne_nhds immersion.ne_zero).and <| cone.and <| inner.and <|
      hπ.eventually_analyticAt.and hχ.eventually_analyticAt
  -- If `w ∗ 0`, `z` and `t` are less than some `η`, then `π` inverts `ϑ` at `w ∗ z`, and the vector
  -- `y w t` is near `ϑ 0`.
  let y (w t) := j(w, 0) ^ k • V w t ∘ L
  obtain ⟨η, η_pos, lt, returns, near⟩ : ∃ η > 0, η < ρ ∧
      (∀ w, ‖w ∗ 0‖ < η → ∀ z ∈ ball 0 η, π (ϑ (w ∗ z)) = w ∗ z) ∧
      ∀ w, ‖w ∗ 0‖ < η → ∀ t ∈ ball 0 η, Near (y w t) :=
    have points := tendsto_act.eventually inverse
    have vectors := h.tendsto_base_values.eventually chart
    ((eventually_lt_nhds h.pos).and <|
      (eventually_forall_norm_lt points).and (eventually_forall_norm_lt vectors)).exists_gt
  choose ne_zero eq_smul stays analytic_π analytic_χ using near
  have inside : ball (0 : ℂ × (Fin D.dim → ℂ)) η ⊆ ball 0 ρ := ball_subset_ball lt.le
  have j_ne (w) : j(w, 0) ^ k ≠ 0 := h.automorphyFactor_pow_ne_zero h.zero_mem
  have line (w t) : Proportional (V w t ∘ L) (y w t) := .smul .rfl (j_ne w)
  have hy (w t ht) : AnalyticAt ℂ (y w) t := (h.analyticOnNhd_comp w t (inside ht)).fun_const_smul
  -- Put `ζ w t = π (y w t)`. The multiplier undoes the factor of automorphy in `y w t`.
  exact ⟨η, fun w t ↦ (j(w, 0) ^ k)⁻¹ * χ (y w t), fun w t ↦ π (y w t), { h with
    η_pos, lt
    mapsTo hw t ht :=
      mk_mem_ball_iff.2 ⟨(mk_mem_ball_iff.1 (inside ht)).1, stays _ hw t ht⟩
    congr same := congr _ _ (((line ..).symm.trans same).trans (line ..))
    transition_zero {w} hw z hz := by
      -- The vector of `w` at `(0, z)` is a multiple of `ϑ (w ∗ z)`.
      have mem := ball_subset_ball lt.le hz
      have law : Proportional (V w (0, z) ∘ L) (ϑ (w ∗ z)) :=
        ⟨_, h.automorphyFactor_pow_ne_zero mem, h.translate_act_comp mem⟩
      exact (congr _ _ ((line ..).symm.trans law)).trans (returns w hw z hz)
    comp_ne_zero hw t ht := right_ne_zero_of_smul (ne_zero _ hw t ht)
    comp_eq hw t ht := by
      rw [mul_smul, eq_inv_smul_iff₀ (j_ne _)]
      exact eq_smul _ hw t ht
    analyticOnNhd_transition hw t ht := (analytic_π _ hw t ht).comp (hy _ t ht)
    analyticOnNhd_multiplier hw t ht :=
      analyticAt_const.mul ((analytic_χ _ hw t ht).comp (hy _ t ht)) }⟩

end IsFamily

namespace IsTransition

variable (h : 𝓒.IsTransition γ ρ η V α ζ)
include h

/-- The ball of radius `η` lies in the domain of the families. -/
theorem ball_subset {E : Type} [NormedAddCommGroup E] : ball (0 : E) η ⊆ ball 0 ρ :=
  ball_subset_ball h.lt.le

/-- The closed ball of radius `η` lies in the image of the domain in the chart. -/
theorem mem_target (le : ‖z‖ ≤ η) : z ∈ 𝐜.target :=
  h.subset (mem_ball_zero_iff.2 (le.trans_lt h.lt))

/-- Each family is holomorphic on the ball of radius `η`. -/
theorem analyticOnNhd_family (w) : AnalyticOnNhd ℂ (V w) (ball 0 η) :=
  (h.analyticOnNhd w).mono h.ball_subset

open MvPolynomial Size in
/-- **Fixed points persist.** If the Hecke map `δ` fixes the base point, then its transition map
fixes `0` for all small `s`. Indeed the values at the base point of the `θ_(J l)` and of
their translates by `δ` form parallel vectors. They are entries of `γ 0`, and the `2 × 2` minors
that vanish there vanish at `γ s`. `Rigidity` applies this to a rotation `δ` about the base point.
-/
theorem transition_zero_of_fixes {δ : H} (fixes : δ.1.1.map (↑) *ᵥ D.base = D.base) :
    ∀ᶠ s in 𝓝 0, ζ (.of δ) (s, 0) = 0 := by
  filter_upwards [ball_mem_nhds 0 h.η_pos, h.eventually_sameSmallRelations] with s hs alike
  have centre : (s, (0 : Fin D.dim → ℂ)) ∈ ball 0 η := by simpa using hs
  -- The values at the base point are parallel for `s = 0`. This is a quadratic relation.
  let x := 𝓒.value 1 ∘ L
  let x' := 𝓒.value δ ∘ L
  have start (l l') : 𝓒.a (x l) * 𝓒.a (x' l') = 𝓒.a (x l') * 𝓒.a (x' l) := by
    simp [x, x', slash, fixes, field, automorphyFactor_one base_mem_domain]
  have parallel (l l') : γ s (x l) * γ s (x' l') = γ s (x l') * γ s (x' l) := by
    have minor := (sameSmallRelations_pairs_iff_aeval_eq_zero.1 alike
      (X (x l) * X (x' l') - X (x l') * X (x' l)) (by small)).1 (by simp [start l l'])
    simpa [sub_eq_zero] using minor
  -- So the nonzero vectors of the words `1` and `δ` are proportional.
  have ne {v} (fixes : wordProd H v *ᵥ D.base = D.base) : V v (s, 0) ∘ L ≠ 0 :=
    h.comp_ne_zero (by simp [Chart.act, fixes, h.η_pos]) _ centre
  have line : Proportional (V 1 (s, 0) ∘ L) (V (.of δ) (s, 0) ∘ L) :=
    (proportional_iff_forall_mul_eq (ne (by simp))).2
      ⟨ne (by simpa), by simpa [h.apply_base δ (h.ball_subset hs)] using! parallel⟩
  -- The first does not depend on `s`.
  have rests : V 1 (s, 0) ∘ L = V 1 (0, 0) ∘ L :=
    (h.rests _ (h.ball_subset centre)).trans (h.rests 0 h.zero_mem).symm
  rw [← h.congr (rests ▸ line), h.transition_zero] <;> simp [Chart.act, h.η_pos]

variable (hw : ‖D.fixedChart.act (wordProd _ w) 0‖ < η)
include hw

/-- If `‖w ∗ 0‖ < η`, the multiplier of `w` has no zero on the ball of radius `η`. -/
theorem multiplier_ne_zero (ht : t ∈ ball 0 η) : α w t ≠ 0 :=
  left_ne_zero_of_smul (h.comp_eq hw t ht ▸ h.comp_ne_zero hw t ht)

/-- The family of `v`, pulled back by the transition map of `w` and scaled by its multiplier. -/
local notation "𝒫(" v ")" => fun t ↦ weightedSMul 𝓒.deg (α w t) (V v (Prod.fst t, ζ w t))

/-- Let `‖w ∗ 0‖ < η`. For a word `v` let `𝒫(v)` be the family `V v` pulled back by the transition
map `ζ w` and scaled by the multiplier `α w` (`IsTransition`): its coordinate `i` at `t = (s, z)` is
`α w t ^ deg i * V v (s, ζ w t) i`. Then the `𝒫(v)` are holomorphic on the ball of radius `η`, and
each pair `(𝒫(v) t, 𝒫(b v) t)` lies on the moved graph of the Hecke map `b` over `γ s`
(`IsJoinedByGraphs`). So uniqueness along words applies to them (`family_mul`). -/
theorem isJoinedByGraphs_pullback : 𝓒.IsJoinedByGraphs η (γ ·.1) fun v ↦ 𝒫(v) where
  analyticOnNhd v :=
    have family := (h.analyticOnNhd v).comp
      (analyticOnNhd_fst.prod (h.analyticOnNhd_transition hw)) (h.mapsTo hw)
    .pi fun i ↦ ((h.analyticOnNhd_multiplier hw).pow _).mul (analyticOnNhd_pi_iff.1 family i)
  isOnMovedGraph b v t ht := by
    simpa only [weightedSMul_sumElim] using
      (h.isOnMovedGraph b v _ (h.mapsTo hw t ht)).weightedSMul (h.multiplier_ne_zero hw ht)

/-- The identity `(f ∣ v) ∣ w = f ∣ v w` at the base point, for `‖w ∗ 0‖ < η`. Pull the family `V v`
back by the transition map `ζ` of `w` and scale it by the multiplier `α` of `w`; this is `𝒫(v)`. At
`(s, z) = 0` it equals the family `V (v w)`. It is the starting value for `family_mul`. -/
theorem pullback_family_zero (v) : 𝒫(v) 0 = V (v * w) 0 := by
  -- There `ζ = w ∗ 0`. Both laws of automorphy hold on `L`, so `α = j(w, 0) ^ (-k)`.
  have centre := mem_ball_self (x := (0 : ℂ × (Fin D.dim → ℂ))) h.η_pos
  have point : ζ w 0 = w ∗ 0 := h.transition_zero hw 0 (mem_ball_self h.η_pos)
  have mem : w ∗ 0 ∈ ball 0 ρ := mem_ball_zero_iff.2 (hw.trans h.lt)
  have laws : (α w 0 * j(w, 0) ^ k) • V w (0, 0) ∘ L = (1 : ℂ) • V w 0 ∘ L := by
    rw [mul_smul, ← h.translate_act_comp h.zero_mem, one_smul, h.comp_eq hw 0 centre, point]
  have factor : α w 0 * j(w, 0) ^ k = 1 := smul_left_injective ℂ (h.comp_ne_zero hw 0 centre) laws
  simp only [point, Prod.fst_zero, h.apply_zero v mem, h.translate_act v h.zero_mem,
    weightedSMul_weightedSMul, factor, weightedSMul_one, Prod.mk_zero_zero]

/-- **The family of `v w` is that of `v`, pulled back by the transition map of `w`.** If
`‖w ∗ 0‖ < η` and `‖(s, z)‖ < η`, the coordinate `i` of `V (v w) (s, z)` is `α ^ deg i` times that
of `V v (s, ζ)`, where `ζ` and `α` are the values of the transition map and the multiplier of `w` at
`(s, z)`. This deforms `f ∣ v w = (f ∣ v) ∣ w`. A letter on the left of a word changes the forms, by
a step along a moved graph, and a word on the right changes the point. The two commute, as
`b (v w) = (b v) w`, so the claim follows by induction on `v`. -/
theorem family_mul (v) : EqOn (V (v * w)) 𝒫(v) (ball 0 η) := by
  -- By uniqueness along words: as `v` varies, both sides lie on the moved graphs of the letters.
  have centre := mem_ball_self (x := (0 : ℂ × (Fin D.dim → ℂ))) h.η_pos
  have given : 𝓒.IsJoinedByGraphs η (γ ·.1) fun v ↦ V (v * w) :=
    { analyticOnNhd v := h.analyticOnNhd_family (v * w)
      isOnMovedGraph b v t ht := mul_assoc _ v w ▸ h.isOnMovedGraph b (v * w) t (h.ball_subset ht) }
  -- For `v = 1` they agree on `L`, where `V 1` is `ϑ`.
  have first (t) (ht : t ∈ ball 0 η) : 𝒫(1) t ∘ L = V (1 * w) t ∘ L := calc
    _ = α w t • V 1 (t.1, ζ w t) ∘ L := by simp [funext_iff]
    _ = α w t • ϑ (ζ w t) := congrArg _ (h.rests _ (h.mapsTo hw t ht))
    _ = _ := by rw [one_mul, h.comp_eq hw t ht]
  -- The coordinate `G_J` of `𝒫(1) 0` is a nonzero multiple of that of `V 1`.
  have ne : 𝒫(1) 0 (𝓒.wronskianPower (𝓒.f ∘ 𝓒.J)) ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (h.multiplier_ne_zero hw centre)) (h.ne_zero _ (h.mapsTo hw 0 centre))
  exact .symm <|
    (h.isJoinedByGraphs_pullback hw).eqOn given h.η_pos (h.pullback_family_zero hw) ne first v

omit hw in
/-- **The deformed action is near the given one.** Let `ε > 0`. For all small `s` the following is
true whenever `w ∗ 0` and `z` have norm less than `η` (`IsNearAction`): the transition map
`ζ w (s, ·)` is holomorphic at `z`, its value is within `ε` of `w ∗ z`, and
`ζ (v w) (s, z) = ζ v (s, ζ w (s, z))` for every word `v`. -/
theorem eventually_isNearAction {ε} (pos : 0 < ε) :
    ∀ᶠ s in 𝓝 0, (𝐜).IsNearAction (wordProd H) (ζ · ⟨s, ·⟩) η ε := by
  -- At `s = 0` the actions agree. The maps `s ↦ ζ w (s, z)` are bounded, so equicontinuous.
  have disc : ball (0 : ℂ) η ∈ 𝓝 0 := ball_mem_nhds 0 h.η_pos
  have mem {s : ℂ} {z : Fin D.dim → ℂ} (hs : s ∈ ball 0 η) (hz : ‖z‖ < η) : (s, z) ∈ ball 0 η :=
    mk_mem_ball_iff.2 ⟨hs, mem_ball_zero_iff.2 hz⟩
  filter_upwards [disc, eventually_norm_sub_lt (Fin D.dim → ℂ) disc ρ pos] with s hs close
  refine ⟨fun hw hz ↦ ?holomorphic, fun {w z} hw hz ↦ ?near, fun v w z hw hz ↦ ?mul⟩
  case holomorphic =>
    exact (h.analyticOnNhd_transition hw _ (mem hs hz)).curry_right.differentiableAt
  case near =>
    have analytic : AnalyticOnNhd ℂ (ζ w ⟨·, z⟩) (ball 0 η) :=
      fun _ hs ↦ (h.analyticOnNhd_transition hw _ (mem hs hz)).curry_left
    have bounded (s') (hs' : s' ∈ ball 0 η) : ‖ζ w (s', z)‖ ≤ ρ :=
      (mem_ball_zero_iff.1 (mk_mem_ball_iff.1 (h.mapsTo hw _ (mem hs' hz))).2).le
    have near : ‖ζ w (s, z) - ζ w (0, z)‖ < ε :=
      close (ζ w ⟨·, z⟩) analytic.differentiableOn bounded
    simpa [h.transition_zero hw _ (mem_ball_zero_iff.2 hz)] using near.le
  case mul =>
    -- The two points are read off from proportional vectors.
    have law : V (v * w) (s, z) ∘ L = α w (s, z) • V v (s, ζ w (s, z)) ∘ L := by
      simp [funext_iff, h.family_mul hw v (mem hs hz)]
    exact (h.congr ⟨_, h.multiplier_ne_zero hw (mem hs hz), law⟩).symm

end IsTransition

end HermitianDatum.HeckeCoordinates

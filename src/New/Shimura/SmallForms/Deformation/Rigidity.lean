import Lib.Automorphic.Holomorphic.Gluing
import Lib.Hermitian.ArithmeticGroup.DenseOrbit
import New.Shimura.SmallForms.Deformation.Existence
import New.Shimura.SmallForms.Deformation.Transition
import New.Shimura.SmallForms.SmallBase
import New.Shimura.SmallForms.SmallTestValues

/-!
# Rigidity: deforming the Hecke correspondences does not change the values of the forms

This file completes the proof that a Shimura variety is rigid together with its Hecke
correspondences. Let the `θ_i` span the cusp forms (bounded Petersson norm) of a large weight `k`
for an arithmetic group `Λ` on a hermitian symmetric domain with a special base point `y₀`. Let
their values at some *test points*, enough to determine a form, be algebraic of bounded degree and
height (`HasSmallTestValues`). Put `G_I = ω W_I ^ k`, with `W_I` their Wronskians and `ω ∈ ℂ` chosen
so that one value `G_J(y₀)` is `1`. The graphs of the *Hecke maps* `b`, rational automorphisms of
bounded denominator, have equations with coefficients in `ℤ[a]` for a vector `a` that includes the
`(θ_i ∣ b)(y₀)` and `(G_I ∣ b)(y₀)` (`HeckeCoordinates`). An *arc* `γ` through `a` is holomorphic
and keeps the integer relations of `a` of bounded size (`IsArc`).

Main result (`eventually_eq_of_isArc`): these values are constant on each arc near its start;
`SmallForms.Main` concludes that they are algebraic of bounded height. Idea: the test values and
`G_J(y₀) = 1` have small equations, so they do not move. Along the arc the graphs (`Existence`), the
translates of the forms by all words in the `b` (`Family`) and the local action of the words
(`Transition`) deform. As orbits are dense, a holomorphic map `ψ` conjugates the two actions. Pulled
back by `ψ` and rescaled, the deformed forms glue to cusp forms `F_i` for `Λ` with the values of the
`θ_i` at the test points, so `F = θ`. The moved values of the `G_I` are those of the `W_I(F) ^ k` up
to one factor, which `G_J(y₀) = 1` fixes.
-/

open Matrix Set Topology Filter Metric Size

namespace HermitianDatum

variable {n k u : ℕ} {D : HermitianDatum n} {κ : Type} [Fintype κ] {Λ : Subgroup D.aut}
  {θ : (Fin n → ℝ) → κ → ℂ} {σ : GrowthScale}

/-- The chart of the domain, chosen once and for all. -/
local notation "𝐜" => fixedChart D

namespace HeckeCoordinates

variable {𝓒 : D.HeckeCoordinates Λ k θ σ u}

/-- The Hecke maps: the rational automorphisms of denominator at most `σ (u + 300)`. -/
local notation "H" => autDenLE D (σ (u + 300))
/-- The Wronskian of the coordinates `x_(I l)` of a map `v` from the chart to the space of
coordinates. -/
local notation "𝒲(" v ", " I ", " z ")" => wronskianAt (fun l x ↦ v x (𝓒.form (I l))) z

/-- **Wronskians of pull-backs.** Let `v'` be, near `z`, the pull-back of `v` by a holomorphic map
`φ`, with each coordinate `i` multiplied by `β ^ deg i` for a holomorphic function `β`. If
`W_I ^ k = m G_I` for `v` at `φ z`, then `β W_I ^ k = (det φ') ^ k m G_I` for `v'` at `z`, as the
degree of `G_I` exceeds that of `W_I ^ k` by one. -/
theorem mul_wronskianAt_pow {v v' : _ → 𝓒.ι → ℂ} {φ β m z I} (hv : AnalyticAt ℂ v (φ z))
    (hφ : AnalyticAt ℂ φ z) (hβ : AnalyticAt ℂ β z)
    (eq : v' =ᶠ[𝓝 z] fun x ↦ weightedSMul 𝓒.deg (β x) (v (φ x)))
    (power : 𝒲(v, I, φ z) ^ k = m * v (φ z) (𝓒.wronskianPower I)) :
    β z * 𝒲(v', I, z) ^ k = (fderiv ℂ φ z).det ^ k * m * v' z (𝓒.wronskianPower I) := by
  have chain : 𝒲(v', I, z) = β z ^ (D.dim + 1) * (fderiv ℂ φ z).det * 𝒲(v, I, φ z) := by
    rw [← wronskianAt_mul_comp hβ (fun _ ↦ analyticAt_pi_iff.1 hv _) hφ]
    exact wronskianAt_congr fun _ ↦ eq.mono fun _ eq ↦ (congrFun eq _).trans (weightedSMul_form ..)
  simp only [chain, eq.self_of_nhds, mul_pow, power, weightedSMul, Sum.elim_inr]
  ring

/-- Each integral automorphism is a word of one letter. -/
theorem exists_wordProd_of_eq (g : D.aut) : ∃ b : H, wordProd H (.of b) = D.realMatrix g :=
  ⟨⟨_, toRat_mem_autDenLE g (σ.one_le _)⟩, by ext; simp⟩

variable (𝓒) in
include 𝓒 in
/-- The words in the Hecke maps have dense orbits, as they include the integral automorphisms and
approach the rotations about `y₀`. -/
theorem hasDenseOrbits_wordProd : D.HasDenseOrbits (wordProd H) := by
  obtain ⟨δ, hδ⟩ := 𝓒.exists_generatesRotations
  have turns (t) : D.rotation t D.base ∈ closure (range (wordProd H)) := closure_mono
    (range_subset_iff.2 fun i : ℕ ↦ mem_range.2 ⟨.of δ ^ i, by simp⟩) (hδ.mem_closure t)
  exact hasDenseOrbits (Λ := ⊤) isRealAut_wordProd
    (fun g _ ↦ (exists_wordProd_of_eq g).elim fun b eq ↦ ⟨.of b, eq⟩) turns

/-! ### Gluing the deformed forms

Here `γ` is the arc and `V w` the family of the word `w`, defined within the radius `ρ`. The forms
`θ_(J l)` serve as coordinates, and `ζ w`, `α w` are the transition map and the multiplier of `w`,
defined within the radius `η`. The map `ψ`, holomorphic on the ball of radius `R`, conjugates the
given action to the deformed one at the parameter `s`: `ψ 0 = 0`, `det ψ'(0) ≠ 0` and
`ψ (w ∗ z) = ζ w (s, ψ z)` if `z` and `w ∗ z` lie in this ball (`IsLocalConjugacy`; it comes from
`Chart.exists_isLocalConjugacy`).

The maps `𝒜(w) : z ↦ V w (s, ψ z)` then transform under the given action, but with the unknown
multiplier `α` in place of `j ^ (-k)`. Let `m` be the ratio `W_I ^ k / G_I` on them. Scaling a
vector by `β` divides this ratio by `β`, and the change of variable `z ↦ w ∗ z` multiplies it by the
`k`-th power of the Jacobian `j⁻¹`. So in `m x_l` the multiplier cancels and the factor `j ^ (-k)`
appears. The glued form `F_i` is given by `(F_i ∣ w)(z) = m z / m 0` times the entry of
`V w (s, ψ z)` for `θ_i`, for `‖z‖ < R`.
-/

variable {γ ρ} {V : FreeGroup (D.autDenLE (σ (u + 300))) → ℂ × (Fin D.dim → ℂ) → 𝓒.ι → ℂ}

/-- The coordinates of the family of `w` that deform the `θ_i ∣ w`. -/
local notation "𝓊(" w ", " t ")" => V w t ∘ 𝓒.form ∘ 𝓒.f

/-- **The deformed forms keep their level.** Let `V w` deform the translates `Θ ∣ w` by the words
`w` in the Hecke maps (`IsFamily`). Each member of `Λ` is a word `v` such that `V (v w)` and `V w`
have the same entries for the forms `θ_i`; this deforms `θ_i ∣ v w = θ_i ∣ w`. -/
theorem IsFamily.exists_wordProd_eq_of_mem (h : 𝓒.IsFamily γ ρ V) {g} (hg : g ∈ Λ) :
    ∃ v, wordProd H v = D.realMatrix g ∧ ∀ w, ∀ t ∈ ball 0 ρ, 𝓊(v * w, t) = 𝓊(w, t) := by
  -- Read `g` as a letter `b`. The equation `θ_i ∣ b = θ_i` holds on the moved graph.
  obtain ⟨b, letter⟩ := exists_wordProd_of_eq (σ := σ) (u := u) g
  have invariant (i y) (hy : y ∈ D.domain) :
      𝓒.translate (b.1.1.map (↑)) y (𝓒.form (𝓒.f i)) = 𝓒.Θ y (𝓒.form (𝓒.f i)) := by
    simpa [translate, 𝓒.Θ_f, ← letter] using (𝓒.tested.mem_automorphicForms i).2 g hg hy
  exact ⟨.of b, letter, fun w t ht ↦ funext fun i ↦
    (h.isOnMovedGraph b w t ht).apply_eq (invariant i)⟩

namespace IsTransition

variable {η α ζ s R ψ}
  (h : 𝓒.IsTransition γ ρ η V α ζ) (hs : s ∈ ball (0 : ℂ) η)
  (hψ : D.fixedChart.IsLocalConjugacy (wordProd _) (ζ · ⟨s, ·⟩) η R ψ)
include h hs

/-- The factor of automorphy of the word `w`, in the chart. -/
local notation "j(" w ", " z ")" =>
  D.automorphyFactor (Matrix.map (wordProd H w) Complex.ofReal) (D.fixedChart.point z)

/-- The action of the word `w`, in the chart. -/
local notation:70 w " ∗ " z:70 => D.fixedChart.act (wordProd H w) z
/-- The family of `w` at the parameter `s`, composed with `ψ`. -/
local notation "𝒜(" w ")" => fun z ↦ V w (s, ψ z)

variable {w : FreeGroup (D.autDenLE (σ (u + 300)))}
include hψ

omit h in
/-- For `‖z‖ < R` the point `(s, ψ z)` lies in the ball of radius `η`, the domain of the transition
maps. -/
theorem mem_ball : MapsTo (fun z ↦ (s, ψ z)) (ball 0 R) (ball 0 η) :=
  fun _ hz ↦ mk_mem_ball_iff.2 ⟨hs, hψ.mapsTo hz⟩

omit h in
/-- If `f` is holomorphic on the ball of radius `η`, then `z ↦ f (s, ψ z)` is holomorphic for
`‖z‖ < R`. -/
theorem analyticOnNhd_comp_conjugacy {F} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : _ → F}
    (hf : AnalyticOnNhd ℂ f (ball 0 η)) : AnalyticOnNhd ℂ (fun z ↦ f (s, ψ z)) (ball 0 R) :=
  hf.comp (analyticOnNhd_const.prod hψ.analyticOnNhd) (mem_ball hs hψ)

/-- **The ratio `W_I ^ k / G_I` is one function.** Let `𝒜(w) z = V w (s, ψ z)` be the deformed
translate of the word `w`, composed with the map `ψ` that conjugates the two actions of the words.
There is a holomorphic function `m` on the ball of radius `R`, with `m 0 ≠ 0`, such that
`W_I ^ k = m G_I` on `𝒜(w)` for all `w` and `I`. Scaled by `m`, the `𝒜(w)` will be the translates of
one form. -/
theorem exists_wronskianAt_pow_eq : ∃ m, AnalyticOnNhd ℂ m (ball 0 R) ∧ m 0 ≠ 0 ∧
    ∀ z ∈ ball 0 R, ∀ w I, 𝒲(𝒜(w), I, z) ^ k = m z * V w (s, ψ z) (𝓒.wronskianPower I) := by
  -- On the families `G_I = μ W_I ^ k`. So by the chain rule `m = (det ψ') ^ k / μ`.
  obtain ⟨μ, hμ, power⟩ := h.exists_wronskianPower_eq_mul_pow
  have mem {z} (hz : z ∈ ball 0 R) := h.ball_subset (mem_ball hs hψ hz)
  have μ_ne {z} (hz : z ∈ ball 0 R) : μ (s, ψ z) ≠ 0 :=
    left_ne_zero_of_mul ((power _ (mem hz) 1 _).symm.trans_ne (h.ne_zero _ (mem hz)))
  let m (z) := (fderiv ℂ ψ z).det ^ k / μ (s, ψ z)
  refine ⟨m, fun z hz ↦ ?analytic, ?ne_zero, fun z hz w I ↦ ?ratio⟩
  case analytic =>
    exact ((hψ.analyticOnNhd z hz).det_fderiv.pow k).div
      (analyticOnNhd_comp_conjugacy hs hψ (hμ.mono h.ball_subset) z hz) (μ_ne hz)
  case ne_zero => simp [m, hψ.det_fderiv_ne_zero, μ_ne hψ.zero_mem]
  case ratio =>
    have family (l) : AnalyticAt ℂ (V w ⟨s, ·⟩ (𝓒.form (I l))) (ψ z) :=
      analyticAt_pi_iff.1 (h.analyticOnNhd w _ (mem hz)).curry_right _
    have chain : 𝒲(𝒜(w), I, z) = (fderiv ℂ ψ z).det * 𝒲((V w ⟨s, ·⟩), I, ψ z) := by
      simpa using wronskianAt_mul_comp (a := 1) analyticAt_const family (hψ.analyticOnNhd z hz)
    rw [chain, power _ (mem hz) w I]
    field [μ_ne hz]

/-- **The rescaled families obey the law of automorphy**, the condition for gluing them to one
function on the domain. Let the holomorphic map `ψ`, on the ball of radius `R`, conjugate the action
`z ↦ w ∗ z` of the words in the Hecke maps to the deformed action at `s` (`IsLocalConjugacy`). The
vector `𝒜(v) z = V v (s, ψ z)` deforms `Θ ∣ v`, with `Θ = (a, x, G)`. Let `W_I ^ k = m G_I` on the
ball for all `v` and `I` (`ratio`); `W_I` is the Wronskian of the entries `x_(I 0), …, x_(I N)`
of `𝒜(v)` and `G_I` is its entry of that name. Fix `l` and let `u_v` be `m` times the entry `x_l` of
`𝒜(v)`. If `‖w ∗ 0‖ < R`, then `u_v(w ∗ 0) = j(w, 0) ^ k u_(v w)(0)`, with `j` the factor of
automorphy. That is, `u_(v w) = u_v ∣ w` at `0`. -/
theorem scaled_family_act {m : _ → ℂ}
    (ratio : ∀ z ∈ ball 0 R, ∀ w I, 𝒲(𝒜(w), I, z) ^ k = m z * V w (s, ψ z) (𝓒.wronskianPower I))
    (hw : w ∗ 0 ∈ ball 0 R) (v l) :
    m (w ∗ 0) * V v (s, ψ (w ∗ 0)) (𝓒.form l) =
      j(w, 0) ^ k * (m 0 * V (v * w) (s, ψ 0) (𝓒.form l)) := by
  -- Near `0` the map `𝒜(v w)` is the pull-back of `𝒜(v)` by `w`, scaled by `β`.
  have aut := isRealAut_wordProd w
  have origin : 0 ∈ 𝐜.target := h.subset h.zero_mem
  have act : AnalyticAt ℂ (w ∗ ·) 0 := 𝐜.analyticOnNhd_act aut 0 origin
  have returns : ‖w ∗ 0‖ < η := (mem_ball_zero_iff.1 hw).trans_le hψ.le
  let β (z) := α w (s, ψ z)
  have pullback : 𝒜(v * w) =ᶠ[𝓝 0] fun z ↦ weightedSMul 𝓒.deg (β z) (V v (s, ψ (w ∗ z))) := by
    filter_upwards [isOpen_ball.mem_nhds hψ.zero_mem, act.continuousAt (isOpen_ball.mem_nhds hw)]
      with z hz hw using hψ.lift_apply z hz hw ▸ h.family_mul returns v (mem_ball hs hψ hz)
  -- Take `I` with `G_I ≠ 0` on `𝒜(v w)` at `0`. Compare `W_I ^ k` with `G_I` there in two ways:
  -- directly, and by the chain rule from `𝒜(v)` at `w ∗ 0`.
  have centre := mem_ball hs hψ hψ.zero_mem
  obtain ⟨I, ne⟩ : ∃ I, V (v * w) (s, ψ 0) (𝓒.wronskianPower I) ≠ 0 :=
    (h.mem _ _ (h.ball_subset centre)).exists_ne_zero
  let W := 𝒲(𝒜(v * w), I, 0)
  let G := V (v * w) (s, ψ 0) (𝓒.wronskianPower I)
  have direct : W ^ k = m 0 * G := ratio 0 hψ.zero_mem (v * w) I
  have chain : β 0 * W ^ k = (fderiv ℂ (w ∗ ·) 0).det ^ k * m (w ∗ 0) * G := by
    have first : AnalyticAt ℂ 𝒜(v) (w ∗ 0) :=
      analyticOnNhd_comp_conjugacy hs hψ (h.analyticOnNhd_family v) _ hw
    have multiplier : AnalyticAt ℂ β 0 :=
      analyticOnNhd_comp_conjugacy hs hψ (h.analyticOnNhd_multiplier returns) 0 hψ.zero_mem
    exact mul_wronskianAt_pow first act multiplier pullback (ratio _ hw v I)
  have jacobian : (fderiv ℂ (w ∗ ·) 0).det = j(w, 0)⁻¹ := 𝐜.det_fderiv_act aut origin
  -- Cancel `G`.
  have scale : j(w, 0) ^ k * (β 0 * m 0) = m (w ∗ 0) := mul_right_cancel₀ ne <| calc
    _ = j(w, 0) ^ k * (β 0 * W ^ k) := by simp only [direct, G, mul_assoc]
    _ = m (w ∗ 0) * G := by
      rw [chain, jacobian, inv_pow, mul_assoc,
        mul_inv_cancel_left₀ (h.automorphyFactor_pow_ne_zero h.zero_mem)]
  have family : V (v * w) (s, ψ 0) (𝓒.form l) = β 0 * V v (s, ψ (w ∗ 0)) (𝓒.form l) :=
    (congrFun pullback.self_of_nhds _).trans (weightedSMul_form ..)
  rw [← scale, family]
  ring

/-- **The entries of `γ s` for the `θ_i ∣ b` are values of cusp forms.** The vector `γ 0` lists,
among others, the values at `y₀` of the `θ_i ∣ b` and the `G_I ∣ b` for all Hecke maps `b`. Let a
holomorphic map `ψ` conjugate the action of the words to that by the transition maps at `s`, and let
the deformed values `𝓊(w, (s, 0))` be bounded. Then there are cusp forms `F_i` of weight `k` for `Λ`
and a number `c` such that `(F_i ∣ b)(y₀)` is the entry of `γ s` for `θ_i ∣ b`, and the `k`-th power
of the Wronskian of the `F_(I l) ∣ b` at `y₀` is `c` times the entry for `G_I ∣ b`. -/
theorem exists_mem_boundedForms_slash_eq {C} (bound : ∀ w, ‖𝓊(w, (s, 0))‖ ≤ C) :
    ∃ (F : κ → _) (c : ℂ), (∀ i, F i ∈ D.boundedForms Λ k) ∧ ∀ b : H,
      (∀ i, D.slash k (b.1.1.map (↑)) (F i) D.base = γ s (𝓒.value b (𝓒.form (𝓒.f i)))) ∧
      ∀ I : _ → κ, 𝐜.wronskian (fun l ↦ D.slash k (b.1.1.map (↑)) (F (I l))) D.base ^ k =
        c * γ s (𝓒.value b (𝓒.wronskianPower (𝓒.f ∘ I))) := by
  -- Let `m = r / r 0` for the ratio `r = W_I ^ k / G_I`, and glue the functions `m 𝒜(w)`.
  have subset : ball 0 R ⊆ 𝐜.target := (ball_subset_ball (hψ.le.trans h.lt.le)).trans h.subset
  have centre := hψ.zero_mem
  obtain ⟨r, hr, ne, ratio⟩ := h.exists_wronskianAt_pow_eq hs hψ
  let m (z) := r z / r 0
  have one : m 0 = 1 := div_self ne
  have factor : AnalyticOnNhd ℂ m (ball 0 R) := hr.div_const
  have family (w i) : AnalyticOnNhd ℂ (fun z ↦ 𝓊(w, (s, ψ z)) i) (ball 0 R) :=
    analyticOnNhd_pi_iff.1 (analyticOnNhd_comp_conjugacy hs hψ (h.analyticOnNhd_family w)) _
  let f (i w z) := m z * 𝓊(w, (s, ψ z)) i
  -- They obey the law of automorphy, so they are the translates of functions `F_i`.
  have law (i v w) (hw : w ∗ 0 ∈ ball 0 R) : f i v (w ∗ 0) = j(w, 0) ^ k * f i (v * w) 0 := by
    simp only [f, m, Function.comp]
    linear_combination h.scaled_family_act hs hψ ratio hw v (𝓒.f i) / r 0
  have glue (i) : ∃ F, D.IsHolomorphic F ∧ ∀ w, ∀ z ∈ ball 0 R,
      D.slash k (wordProd H w) F (𝐜.point z) = f i w z :=
    𝐜.exists_isHolomorphic_slash_eq 𝓒.hasDenseOrbits_wordProd isOpen_ball centre subset
      (fun w ↦ factor.mul (family w i)) (law i)
  choose F hF eq using glue
  have translate (w i) : D.slash k (wordProd H w) (F i) ∘ 𝐜.point =ᶠ[𝓝 0] f i w :=
    eventually_of_mem (isOpen_ball.mem_nhds centre) (eq i w)
  -- Read the values and the Wronskians at `0`.
  have value (i w) : D.slash k (wordProd H w) (F i) D.base = 𝓊(w, (s, 0)) i := by
    simpa [f, one, hψ.map_zero] using eq i w 0 centre
  have volume (w) (I : _ → κ) : 𝐜.wronskian (D.slash k (wordProd H w) <| F <| I ·) D.base ^ k =
      r 0 * V w (s, ψ 0) (𝓒.wronskianPower (𝓒.f ∘ I)) := by
    rw [𝐜.wronskian_eq_wronskianAt base_mem_domain, 𝐜.coord_base,
      wronskianAt_congr (translate w <| I ·), wronskianAt_mul (factor 0 centre)
        fun l ↦ family w _ 0 centre, one, one_pow, one_mul]
    exact ratio 0 centre w (𝓒.f ∘ I)
  -- The values are bounded and invariant under `Λ`, so the `F_i` are cusp forms.
  have cusp (i) : F i ∈ D.boundedForms Λ k := by
    have le (w) : ‖D.slash k (wordProd H w) (F i) D.base‖ ≤ C := by
      grw [value, norm_le_pi_norm, bound w]
    refine 𝓒.hasDenseOrbits_wordProd.mem_boundedForms (hF i) le fun g hg ↦ ?_
    obtain ⟨v, word, same⟩ := h.exists_wordProd_eq_of_mem hg
    exact ⟨v, word, fun w ↦ by rw [value, value, same w _ (by simpa using h.ball_subset hs)]⟩
  refine ⟨F, r 0, cusp, fun b ↦ ?_⟩
  -- The moved values for `b` are the coordinates of `V b (s, 0)`.
  have moved : V (.of b) (s, 0) = γ s ∘ 𝓒.value b := (h.apply_base b (h.ball_subset hs)).2
  exact ⟨fun i ↦ by simpa [moved] using value i (.of b),
    fun I ↦ by simpa [moved, hψ.map_zero] using volume (.of b) I⟩

end IsTransition

/-- **Rigidity.** Let the cusp forms `θ_i` have algebraic values of bounded degree and height at
points that determine a form (`HasSmallTestValues`), and let `G_I = ω W_I ^ k` be the powers of
their Wronskians, with `G_J(y₀) = 1`. The vector `a` of constants of `𝓒` (`HeckeCoordinates`)
includes the values `(θ_i ∣ b)(y₀) = value b (form (f i))` and
`(G_I ∣ b)(y₀) = value b (wronskianPower (f ∘ I))` for the Hecke maps `b`, each indexed by itself,
and the graphs of the `b` have equations with coefficients in `ℤ[a]`. Let `γ` be a holomorphic arc
through `a` with the integer relations of `a` of degree and logarithmic height at most
`2 ^ σ (u + 1420)` (`IsArc`). Then for `s` near `0` the entries of `γ s` at these indices equal
those of `a`. -/
theorem eventually_eq_of_isArc {γ} (arc : IsArc (σ.exp 2 (u + 1420)) ∅ 𝓒.a γ) :
    ∀ᶠ s in 𝓝 0, ∀ b : H,
      (∀ i, γ s (𝓒.value b (𝓒.form (𝓒.f i))) = 𝓒.value b (𝓒.form (𝓒.f i))) ∧ ∀ I,
        γ s (𝓒.value b (𝓒.wronskianPower (𝓒.f ∘ I))) =
          𝓒.value b (𝓒.wronskianPower (𝓒.f ∘ I)) := by
  -- The values of the `θ_i ∣ b` at `y₀` are among the constants.
  have hθ := 𝓒.tested
  have form (b : H) (i) :
      𝓒.value b (𝓒.form (𝓒.f i)) = D.slash k (b.1.1.map (↑)) (θ · i) D.base := by
    simp [𝓒.Θ_f]
  -- The translates by words deform, and the words act near their given action.
  obtain ⟨ρ, V, family⟩ := 𝓒.exists_isFamily arc
  obtain ⟨C, bound⟩ := family.exists_uniform_bound
  obtain ⟨η, α, ζ, h⟩ := family.exists_isTransition
  obtain ⟨δ, hδ⟩ := 𝓒.exists_generatesRotations
  obtain ⟨ε, pos, conjugate⟩ := 𝐜.exists_isLocalConjugacy 𝓒.hasDenseOrbits_wordProd (δ := .of δ)
    (by simpa) h.η_pos h.mem_target
  filter_upwards [h.eventually_isNearAction pos, h.transition_zero_of_fixes hδ.mulVec_base,
    ball_mem_nhds 0 h.η_pos, arc.eventually_eq, bound.curry_nhds] with s near centre hs fixed bound
  -- For small `s` the two actions are conjugate, as `δ` still fixes the centre.
  obtain ⟨R, ψ, hψ : (𝐜).IsLocalConjugacy _ (ζ · ⟨s, ·⟩) η R ψ⟩ := conjugate _ near centre
  -- So the moved values come from forms `F_i`. Small numbers are constant on the arc (`fixed`), so
  -- the `F_i` have the test values of the `θ_i`, and are the `θ_i`.
  obtain ⟨F, c, cusp, value⟩ := h.exists_mem_boundedForms_slash_eq hs hψ bound.self_of_nhds
  have zero (i) : D.restrict (F i - (θ · i)) = 0 := by
    refine hθ.detects _ (sub_mem (cusp i) (hθ.mem_boundedForms i)) fun b ⟨mem, small⟩ ↦ ?_
    lift b to H using autDenLE_mono (by small) mem
    have test : γ s (𝓒.value b (𝓒.form (𝓒.f i))) = 𝓒.value b (𝓒.form (𝓒.f i)) :=
      fixed _ (mem_of_eq_of_mem (form b i) (mem_smallPolyRoots_of_le (small i) le_self_add))
    rw [heckeValue, slash_sub, (value b).1, test, form b, sub_self]
  have same (b : H) (i) :
      EqOn (D.slash k (b.1.1.map (↑)) (F i)) (D.slash k (b.1.1.map (↑)) (θ · i)) D.domain :=
    b.2.1.eqOn_slash fun y hy ↦ sub_eq_zero.1 (congrFun (zero i) ⟨y, hy⟩)
  have power (b : H) (I) : 𝓒.value b (𝓒.wronskianPower (𝓒.f ∘ I)) =
      𝓒.ω * c * γ s (𝓒.value b (𝓒.wronskianPower (𝓒.f ∘ I))) := by
    rw [mul_assoc, ← (value b).2, 𝐜.wronskian_congr (same b <| I ·) base_mem_domain]
    simpa [translate, 𝓒.Θ_f] using
      𝓒.translate_wronskianPower b.2.1 base_mem_domain (𝓒.f ∘ I)
  -- The value `G_J(y₀) = 1` is constant too, so the factor is `1`.
  have factor : 1 = 𝓒.ω * c := by
    have unit : 𝓒.a (𝓒.value 1 (𝓒.wronskianPower (𝓒.f ∘ 𝓒.J))) = 1 := by
      simpa [slash_one base_mem_domain] using! 𝓒.one
    simpa only [fixed _ (unit ▸ one_mem_smallPolyRoots), unit, mul_one] using power 1 𝓒.J
  exact fun b ↦ ⟨fun i ↦ by rw [← (value b).1, same b i base_mem_domain, form b],
    fun I ↦ by rw [power b, ← factor, one_mul]⟩

end HeckeCoordinates

end HermitianDatum

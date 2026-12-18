import Lib.Complex.HermitianNorm
import Lib.Complex.Plurisubharmonic.SubMean
import Lib.Complex.RiemannDomain.Plurisubharmonic

/-!
# Kiselman's minimum principle

This file proves a case of Kiselman's minimum principle on a Hausdorff Riemann domain `p : X → ℂⁿ`.
A sheet radius `ρ` (`IsSheetRadius`) gives a meaning to `x + v` for `‖v‖ < ρ x`. Let `w` be
plurisubharmonic on `X`. Consider the triples `(x, t, σ)` for which `θ ↦ w (x + e^σ θ)` is defined
on the ball `‖θ‖ ≤ R` and lies there below the paraboloid `t + σ + K |θ|²` (`scalesBelow`). They
form an open set (`IsSheetRadius.isOpen_scalesBelow`) that obeys a maximum principle
(`IsSheetRadius.mem_scalesBelow_of_frontier`), so the `σ` that serve a pair `(x, t)` form an
interval.

The infimum of the `t` that some `σ ≤ 0` serves (`kiselmanTransform`) is plurisubharmonic in `x` if
it is nowhere `+∞` (`IsSheetRadius.plurisubharmonic_kiselmanTransform`): on a disc one chooses `σ`
harmonic. If a large scale beats the scale `1`, small scales gain nothing and the infimum is taken
at `σ = 0` (`IsSheetRadius.kiselmanTransform_eq`). This is used in
`Lib.Complex.RiemannDomain.Regularization`.

Reference: Kiselman, *The partial Legendre transformation for plurisubharmonic functions*, 1978;
Demailly, *Regularization of closed positive currents and intersection theory*, 1992.
-/

open Filter Topology Set Metric Real SeveralVariables InnerProductSpace

namespace RiemannDomain

theorem _root_.Metric.add_smul_mem_ball {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {c : 𝕜} {ξ θ : E} {R r : ℝ} (lt : ‖c‖ * R < r) (hθ : θ ∈ closedBall 0 R) :
    ξ + c • θ ∈ ball ξ r := by
  rw [add_mem_ball_iff_norm]
  grw [norm_smul, mem_closedBall_zero_iff.1 hθ, lt]

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {p : RiemannDomain X (Fin n → ℂ)} {w : X → EReal}
  {ρ : X → ℝ} {s : X → (Fin n → ℂ) → X} {R K : ℝ} {x : X} {σ t : ℝ} {ξ : Fin n → ℂ}

variable (p ρ s) in
/-- The function `ρ` is a sheet radius, with the sheets `s`: it is continuous with values in
`(0, 1]`, the function `-log ρ` is plurisubharmonic, and `s x` is a section of the projection
through `x` over the ball of radius `ρ x`. It imitates the distance to the boundary of a
pseudoconvex domain. -/
structure IsSheetRadius : Prop where
  continuous : Continuous ρ
  pos : ∀ x, 0 < ρ x
  le_one : ∀ x, ρ x ≤ 1
  /-- The function `-log ρ` is plurisubharmonic. -/
  plurisubharmonic : p.Plurisubharmonic (fun x ↦ (-log (ρ x) : ℝ))
  /-- The map `s x` is a continuous section of `p` over the ball of radius `ρ x` about `p x`. -/
  isSectionOn : ∀ x, p.IsSectionOn (s x) (ball (p x) (ρ x))
  /-- The section `s x` passes through `x`. -/
  apply_self : ∀ x, s x (p x) = x

variable (p w ρ s R K x t) in
/-- The logarithms `σ` of the scales at which `w` lies below a paraboloid of height `t + σ` about
`x`. Let `s x` be a local inverse of `p` on the ball of radius `ρ x` about `p x`. The ball of radius
`e^σ R` must fit into this ball, and `w (s x (p x + e^σ θ)) < t + σ + K |θ|²` must hold for
`‖θ‖ ≤ R`. -/
def scalesBelow : Set ℝ := {σ | exp σ * R < ρ x ∧
  ∀ θ ∈ closedBall 0 R, w (s x (p x + exp σ • θ)) < (t + σ + K * normSq θ : ℝ)}

variable (p w ρ s R K x) in
/-- The Kiselman transform of a function `w` on the Riemann domain `p : X → ℂⁿ`: the infimum of the
`t` such that `w` lies below a paraboloid of height `t + σ` about `x` at some scale `e^σ ≤ 1`
(`scalesBelow`). So it is the infimum of the sup-convolutions of `w` at `x` over the scales `r ≤ 1`
with `r R < ρ x`, where the scale `r` costs `log (1 / r)`. -/
noncomputable def kiselmanTransform : EReal :=
  ⨅ (t : ℝ) (_ : ∃ σ ≤ 0, σ ∈ p.scalesBelow w ρ s R K x t), (t : EReal)

theorem kiselmanTransform_le (nonpos : σ ≤ 0) (mem : σ ∈ p.scalesBelow w ρ s R K x t) :
    p.kiselmanTransform w ρ s R K x ≤ t :=
  iInf₂_le t ⟨σ, nonpos, mem⟩

theorem exists_mem_scalesBelow (lt : p.kiselmanTransform w ρ s R K x < t) :
    ∃ σ ≤ 0, σ ∈ p.scalesBelow w ρ s R K x t := by
  simp only [kiselmanTransform, iInf_lt_iff, EReal.coe_lt_coe_iff] at lt
  obtain ⟨t', ⟨σ, nonpos, fits, below⟩, lt⟩ := lt
  exact ⟨σ, nonpos, fits, fun θ hθ ↦ (below θ hθ).trans (EReal.coe_lt_coe (by simpa))⟩

/-- Let `K ≥ 0`. If `w ≤ b < t + σ` on the sheet through `x`, over a ball of a radius `r` with
`e^σ R < r ≤ ρ x`, then `w` lies below the paraboloid of height `t + σ` at the scale `e^σ`. -/
theorem mem_scalesBelow_of_forall_le {r b : ℝ} (hK : 0 ≤ K) (fits : exp σ * R < r) (le : r ≤ ρ x)
    (w_le : ∀ ξ ∈ ball (p x) r, w (s x ξ) ≤ b) (lt : b < t + σ) :
    σ ∈ p.scalesBelow w ρ s R K x t := by
  refine ⟨fits.trans_le le, fun θ hθ ↦ ?_⟩
  grw [w_le _ (add_smul_mem_ball (by simpa) hθ), ← normSq_nonneg, mul_zero, add_zero]
  exact EReal.coe_lt_coe lt

/-- The ball and the paraboloid are invariant under rotations, so a scale `|c|` can be tested with
the complex number `c`. -/
theorem log_norm_mem_scalesBelow_iff {c : ℂ} (ne : c ≠ 0) :
    log ‖c‖ ∈ p.scalesBelow w ρ s R K x t ↔ ‖c‖ * R < ρ x ∧
      ∀ θ ∈ closedBall 0 R, w (s x (p x + c • θ)) < (t + log ‖c‖ + K * normSq θ : ℝ) := by
  -- Write `c = a |c|`, and replace `θ` by `a θ`, which has the same norms.
  obtain ⟨a, unit, eq : a * ‖c‖ = c⟩ := c.exists_norm_mul_eq_self
  have rotate : Function.Surjective fun θ : Fin n → ℂ ↦ a • θ :=
    MulAction.surjective₀ (norm_pos_iff.1 (by simp [unit]))
  rw [scalesBelow, mem_ofPred_eq, rotate.forall]
  simp [exp_log, ne, norm_smul, normSq_smul, unit, ← Complex.coe_smul, smul_smul, mul_comm _ a, eq]

namespace IsSheetRadius

variable (h : p.IsSheetRadius ρ s)
include h

/-- Let `K ≥ 0` and `R < 1`. If the real number `b` bounds `w` on the sheet through `x`, then the
Kiselman transform at `x` is at most `b - log (ρ x)`. -/
theorem kiselmanTransform_le_sub {b : ℝ} (hK : 0 ≤ K) (hR : R < 1)
    (w_le : ∀ ξ ∈ ball (p x) (ρ x), w (s x ξ) ≤ b) :
    p.kiselmanTransform w ρ s R K x ≤ (b - log (ρ x) : ℝ) := by
  -- Take the scale `ρ x`.
  have fits : exp (log (ρ x)) * R < ρ x := by simpa [exp_log, h.pos]
  refine EReal.le_of_forall_lt_iff_le.1 fun t lt ↦ kiselmanTransform_le
    (log_nonpos (h.pos x).le (h.le_one x)) (mem_scalesBelow_of_forall_le hK fits le_rfl w_le ?_)
  exact sub_lt_iff_lt_add.1 (mod_cast lt)

/-- The sheet `s x` maps the neighbourhood filter of `p x` to that of `x`. -/
theorem map_nhds (x) : map (s x) (𝓝 (p x)) = 𝓝 x := by
  rw [map_congr ((h.isSectionOn x).eventuallyEq_sheet (ball_mem_nhds _ (h.pos x))), h.apply_self,
    map_sheet_nhds]

/-- The pairs `(x, ξ)` for which the point `s x ξ` is defined form an open set. -/
theorem isOpen_mem_ball : IsOpen {q : X × _ | q.2 ∈ ball (p q.1) (ρ q.1)} :=
  isOpen_lt (continuous_snd.dist p.continuous.fst') h.continuous.fst'

variable [T2Space X]

/-- For `y` near `x` the sheets through `y` and `x` agree where both are defined:
`(x + v) + v' = x + (v + v')`. -/
theorem eventually_eqOn_sheet (x) :
    ∀ᶠ y in 𝓝 x, EqOn (s y) (s x) (ball (p y) (ρ y) ∩ ball (p x) (ρ x)) := by
  -- The points near `x` have the form `y = s x ξ`.
  rw [← h.map_nhds, eventually_map]
  filter_upwards [ball_mem_nhds _ (h.pos x)] with ξ hξ
  -- Two sections through `y` agree on the intersection of two balls, which is connected.
  have proj : p (s x ξ) = ξ := (h.isSectionOn x).apply_eq ξ hξ
  exact ((h.isSectionOn _).mono inter_subset_left).eqOn ((h.isSectionOn x).mono inter_subset_right)
    ((convex_ball ..).inter (convex_ball ..)).isPreconnected
      ⟨mem_ball_self (h.pos _), by rwa [proj]⟩
    (by rw [h.apply_self, proj])

/-- Where it is defined, the point `s x ξ` depends continuously on the pair `(x, ξ)`. -/
theorem continuousAt_uncurry (mem : ξ ∈ ball (p x) (ρ x)) : ContinuousAt s.uncurry (x, ξ) := by
  -- For the pairs `(x', ξ')` nearby, `ξ'` lies in both balls, so `s x' ξ' = s x ξ'`.
  have inside := isOpen_ball.mem_nhds mem
  have agree : (fun q ↦ s x q.2) =ᶠ[𝓝 (x, ξ)] s.uncurry := by
    filter_upwards [continuousAt_fst (h.eventually_eqOn_sheet x), h.isOpen_mem_ball.mem_nhds mem,
      continuousAt_snd inside] with q agree near mem using (agree ⟨near, mem⟩).symm
  exact ((h.isSectionOn x).1.continuousAt inside).snd'.congr agree

variable (hw : p.Plurisubharmonic w)
include hw

/-- **Lying below a paraboloid is an open condition.** Let `w` be plurisubharmonic and `R`, `K` real
numbers. Write `x + v` for the point above `p x + v` on the sheet `s x`, which is defined for
`‖v‖ < ρ x`. The triples of a point `x`, a height `t` and a number `σ` with `e^σ R < ρ x` and
`w (x + e^σ θ) < t + σ + K |θ|²` for all `‖θ‖ ≤ R` (`scalesBelow`) form an open set. -/
theorem isOpen_scalesBelow :
    IsOpen {(x, t, σ) : X × ℝ × ℝ | σ ∈ p.scalesBelow w ρ s R K x t} := by
  -- The first condition is an inequality of continuous functions. For the second, each `θ` can be
  -- treated alone, as the ball is compact.
  refine isOpen_iff_eventually.2 fun (x, t, σ) ⟨fits, below⟩ ↦ ?_
  have ⟨_, _⟩ : Continuous p ∧ Continuous ρ := ⟨p.continuous, h.continuous⟩
  refine .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) fits)
    ((isCompact_closedBall ..).eventually_forall_of_forall_eventually fun θ hθ ↦ ?_)
  let pair : (X × ℝ × ℝ) × _ → X × _ := fun ((x, _, σ), θ) ↦ (x, p x + exp σ • θ)
  let height : (X × ℝ × ℝ) × (Fin n → ℂ) → ℝ := fun ((_, t, σ), θ) ↦ t + σ + K * normSq θ
  let q₀ := ((x, t, σ), θ)
  show ∀ᶠ q in 𝓝 q₀, w (s.uncurry (pair q)) < height q
  -- The point `s x ξ` is continuous in `(x, ξ)`, and `w` is upper semicontinuous.
  have sheet : ContinuousAt s.uncurry (pair q₀) :=
    h.continuousAt_uncurry (add_smul_mem_ball (c := exp σ) (by simpa) hθ)
  have usc : UpperSemicontinuousAt (w ∘ s.uncurry ∘ pair) q₀ :=
    (hw.upperSemicontinuous _).comp (sheet.comp (by fun_prop))
  exact usc.eventually_lt_coe (by fun_prop) (below θ hθ)

/-- Let `η` be holomorphic. On the section `s (y z)` through a point `y z` that moves continuously,
the value of the plurisubharmonic `w` over `η z` is a subharmonic function of `z`. -/
theorem plurisubharmonicAt_sheet {y : ℂ → X} {η z} (hy : ContinuousAt y z) (hη : AnalyticAt ℂ η z)
    (mem : η z ∈ ball (p (y z)) (ρ (y z))) : PlurisubharmonicAt (fun z ↦ w (s (y z) (η z))) z :=
  -- The point `s (y z) (η z)` is holomorphic, as it moves continuously above `η z`.
  have pair := hy.prodMk hη.continuousAt
  have above : η =ᶠ[𝓝 z] fun z ↦ p (s (y z) (η z)) := eventually_of_mem
    (pair (h.isOpen_mem_ball.mem_nhds mem)) fun _ mem ↦ ((h.isSectionOn _).apply_eq _ mem).symm
  hw.plurisubharmonicAt_comp ⟨(h.continuousAt_uncurry mem).tendsto.comp pair, hη.congr above⟩

variable (hR : 0 < R)
include hR

/-- **Maximum principle for the scales.** Write `x + v` for the point above `p x + v` on the sheet
`s x`, where `‖v‖ < ρ x`. Let `w` be plurisubharmonic. On a compact set `S ⊆ ℂ` let `y` be a
holomorphic map to `X`, `c` a holomorphic function without zeros, and `ψ` a superharmonic `C²`
function. Suppose that for `z` on the boundary of
`S` the function `θ ↦ w (y z + |c z| θ)` is defined on the ball `‖θ‖ ≤ R` and less than
`ψ z + log |c z| + K |θ|²` there; this says that `log |c z|` lies in `scalesBelow`. Then the same
holds for all `z ∈ S`. -/
theorem mem_scalesBelow_of_frontier {S : Set ℂ} {y : ℂ → X} {c : ℂ → ℂ} {ψ : ℂ → ℝ} {z}
    (hS : IsCompact S) (hy : ∀ z ∈ S, p.IsHolomorphicAt y z)
    (hc : AnalyticOnNhd ℂ c S) (ne : ∀ z ∈ S, c z ≠ 0) (hψ : ∀ z ∈ S, SuperharmonicAt ψ z)
    (boundary : ∀ z ∈ frontier S, log ‖c z‖ ∈ p.scalesBelow w ρ s R K (y z) (ψ z)) (hz : z ∈ S) :
    log ‖c z‖ ∈ p.scalesBelow w ρ s R K (y z) (ψ z) := by
  have subset := hS.isClosed.frontier_subset
  replace boundary (z) (hz : z ∈ frontier S) :=
    (log_norm_mem_scalesBelow_iff (ne z (subset hz))).1 (boundary z hz)
  have harmonic (z) (hz : z ∈ S) : HarmonicAt (log ‖c ·‖) z :=
    (hc z hz).harmonicAt_log_norm (ne z hz)
  -- The balls fit on all of `S`: compare the subharmonic `-log ρ` with the harmonic `-log (|c| R)`.
  have fits_iff (z) (hz : z ∈ S) :
      (-log (ρ (y z)) : ℝ) < ((-(log ‖c z‖ + log R) : ℝ) : EReal) ↔ ‖c z‖ * R < ρ (y z) := by
    simp [← log_mul, log_lt_log_iff, ne z hz, hR, hR.ne', h.pos]
  have radius : PlurisubharmonicOn (fun z ↦ (-log (ρ (y z)) : ℝ)) S := fun z hz ↦
    h.plurisubharmonic.plurisubharmonicAt_comp (hy z hz)
  have fits (z) (hz : z ∈ S) : ‖c z‖ * R < ρ (y z) :=
    (fits_iff z hz).1 <| radius.lt_of_lt_on_frontier hS
      (fun z hz ↦ ((harmonic z hz).add (harmonicAt_const _)).neg.superharmonicAt)
      (fun z hz ↦ (fits_iff z (subset hz)).2 (boundary z hz).1) hz
  -- So for each `θ` the point `y z + c z θ` is defined and holomorphic. Compare the value of `w`
  -- there with the paraboloid.
  refine (log_norm_mem_scalesBelow_iff (ne z hz)).2 ⟨fits z hz, fun θ hθ ↦ ?_⟩
  have moved : PlurisubharmonicOn (fun z ↦ w (s (y z) (p (y z) + c z • θ))) S := fun z hz ↦
    h.plurisubharmonicAt_sheet hw (hy z hz).continuousAt
      ((hy z hz).analyticAt.add ((hc z hz).smul analyticAt_const))
      (add_smul_mem_ball (fits z hz) hθ)
  have paraboloid (z) (hz : z ∈ S) : SuperharmonicAt (fun z ↦ ψ z + log ‖c z‖ + K * normSq θ) z :=
    ((hψ z hz).add (harmonic z hz).superharmonicAt).add (harmonicAt_const _).superharmonicAt
  exact moved.lt_of_lt_on_frontier hS paraboloid (fun z hz ↦ (boundary z hz).2 θ hθ) hz

/-- **The scales form an interval**, a statement of three circles type. If the plurisubharmonic `w`
lies below the paraboloid of height `t + σ` about `x` at two scales `e^σ` (`scalesBelow`), then also
at the scales between them. -/
theorem ordConnected_scalesBelow : (p.scalesBelow w ρ s R K x t).OrdConnected := by
  -- Apply the maximum principle to the annulus of complex scales between `e^σ₁` and `e^σ₂`.
  refine ⟨fun σ₁ h₁ σ₂ h₂ σ hσ ↦ ?_⟩
  let S : Set ℂ := norm ⁻¹' Icc (exp σ₁) (exp σ₂)
  have compact : IsCompact S := (isCompact_closedBall 0 (exp σ₂)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun c hc ↦ mem_closedBall_zero_iff.2 hc.2
  have boundary (c) (hc : c ∈ frontier S) : log ‖c‖ ∈ p.scalesBelow w ρ s R K x t := by
    obtain eq | eq : ‖c‖ = exp σ₁ ∨ ‖c‖ = exp σ₂ := by
      simpa [frontier_Icc (exp_le_exp.2 (hσ.1.trans hσ.2))] using
        continuous_norm.frontier_preimage_subset _ hc
    all_goals rwa [eq, log_exp]
  simpa using h.mem_scalesBelow_of_frontier hw hR (z := exp σ) compact
    (fun _ _ ↦ ⟨continuousAt_const, analyticAt_const⟩) analyticOnNhd_id
    (fun c hc ↦ norm_pos_iff.1 ((exp_pos σ₁).trans_le hc.1))
    (fun _ _ ↦ (harmonicAt_const t).superharmonicAt) boundary (by simpa [S] using hσ)

/-- Small scales gain nothing once a large scale beats the scale `1`. Let `w` lie below the
paraboloid of height `t` about `x` at the scale `1` exactly for `t > V`, and below that of height
`V + σ` at some scale `e^σ ≥ 1` (`scalesBelow`). Then the Kiselman transform at `x` is `V`. -/
theorem kiselmanTransform_eq {V : ℝ} (one : ∀ t, 0 ∈ p.scalesBelow w ρ s R K x t ↔ V < t)
    (hσ : 0 ≤ σ) (large : σ ∈ p.scalesBelow w ρ s R K x V) :
    p.kiselmanTransform w ρ s R K x = V := by
  refine eq_of_le_of_not_lt (EReal.le_of_forall_lt_iff_le.1 fun t lt ↦
    kiselmanTransform_le le_rfl ((one t).2 (mod_cast lt))) fun lt ↦ ?_
  -- If a scale up to `1` served `V` too, so would the scale `1`.
  obtain ⟨σ', nonpos, small⟩ := exists_mem_scalesBelow lt
  have between : 0 ∈ p.scalesBelow w ρ s R K x V :=
    (h.ordConnected_scalesBelow hw hR).out small large ⟨nonpos, hσ⟩
  exact lt_irrefl V ((one V).1 between)

/-- **A case of Kiselman's minimum principle.** The Kiselman transform of a plurisubharmonic
function (`kiselmanTransform`) is plurisubharmonic if it is nowhere `+∞`. -/
theorem plurisubharmonic_kiselmanTransform (finite : ∀ x, p.kiselmanTransform w ρ s R K x ≠ ⊤) :
    p.Plurisubharmonic (p.kiselmanTransform w ρ s R K) := by
  -- A scale that serves a point serves the points near it.
  have usc : UpperSemicontinuous (p.kiselmanTransform w ρ s R K) := fun x b lt_b ↦ by
    obtain ⟨t, lt_t, t_lt⟩ := EReal.lt_iff_exists_real_btwn.1 lt_b
    obtain ⟨σ, nonpos, mem⟩ := exists_mem_scalesBelow lt_t
    have near : ∀ᶠ y in 𝓝 x, σ ∈ p.scalesBelow w ρ s R K y t :=
      ((h.isOpen_scalesBelow hw).preimage (f := (·, t, σ)) (by fun_prop)).mem_nhds mem
    exact near.mono fun y mem ↦ (kiselmanTransform_le nonpos mem).trans_lt t_lt
  -- Let the superharmonic `ψ` exceed the transform on the boundary of a small disc `y` about `x`.
  refine fun x ↦ ⟨.comp (usc _) (p.continuousAt_sheet x), finite _,
    fun γ hγ centre ↦ laplacianGE_of_disc_comparison ?_⟩
  have source : (p.sheet x).source ∈ 𝓝 (γ 0) := by simp [centre, p.sheet_source_mem_nhds]
  let y := p.sheet x ∘ γ
  have disc : ∀ᶠ z in 𝓝 0, p.IsHolomorphicAt y z := by
    filter_upwards [hγ.eventually_analyticAt, hγ.continuousAt source] with z hz mem using
      (p.isHolomorphicAt_sheet x _ mem).comp hz
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_closedBall_subset disc)]
    with r (hr : 0 < r) hy ψ hψ lt
  -- There the `σ` that serve form open intervals `S z`, which contain some `σ ≤ 0`. Such numbers
  -- can be chosen as `Re H = log |c|`, where `c = e^H` is entire.
  let S (z) := p.scalesBelow w ρ s R K (y z) (ψ z)
  have isOpen : IsOpen {q : sphere (0 : ℂ) r × ℝ | q.2 ∈ S q.1} :=
    (h.isOpen_scalesBelow hw).preimage (f := fun q : sphere (0 : ℂ) r × ℝ ↦ (y q.1, ψ q.1, q.2)) <|
      continuous_iff_continuousAt.2 fun (⟨z, hz⟩, σ) ↦ by
        have ⟨_, _⟩ : ContinuousAt y z ∧ ContinuousAt ψ z :=
          ⟨(hy hz.le).continuousAt, (hψ z hz.le).1.continuousAt⟩
        fun_prop
  obtain ⟨H, hH, mem : ∀ z : sphere (0 : ℂ) r, (H z).re ∈ Iic 0 ∩ S z⟩ :=
    exists_entire_re_mem_interval_on_sphere hr isOpen
      (fun z ↦ h.ordConnected_scalesBelow hw hR) fun z ↦ exists_mem_scalesBelow (lt z z.2)
  let c (z) := (H z).exp
  have boundary (z) (hz : z ∈ frontier (closedBall 0 r)) : ‖c z‖ ≤ 1 ∧ log ‖c z‖ ∈ S z := by
    simpa [c, Complex.norm_exp] using mem ⟨z, frontier_closedBall_subset_sphere hz⟩
  -- By the maximum principle the scale `|c 0|` is at most `1` and serves the centre.
  have small : ‖c 0‖ ≤ 1 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    hH.cexp.diffContOnCl (boundary · · |>.1) (by simp [hr.le])
  have serves : log ‖c 0‖ ∈ S 0 := h.mem_scalesBelow_of_frontier hw hR (isCompact_closedBall ..) hy
    (fun z _ ↦ (hH.analyticAt z).cexp') (by simp [c]) hψ (boundary · · |>.2) (by simp [hr.le])
  exact kiselmanTransform_le (log_nonpos (norm_nonneg _) small) serves

end IsSheetRadius

end RiemannDomain

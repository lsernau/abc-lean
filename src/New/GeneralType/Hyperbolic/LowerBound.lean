import New.GeneralType.Hyperbolic.Disc.FrameChange
import New.GeneralType.Hyperbolic.Disc.Variation

/-!
# The envelope of the supersolutions is not `-∞` where discs are equicontinuous

This file is the step where hyperbolicity is used in the proof that hyperbolic varieties are of
logarithmic general type. Let `C` be a `LogVectorFieldModel` of dimension `n`. The `envelope` is
Perron's infimum of the *potentials* `w = -log density` of the metrics in all Kähler–Einstein
supersolutions. Main result (`LogVectorFieldModel.envelope_ne_bot`): it is not `-∞` at `x` if discs
are *equicontinuous* at `x`, that is, those centred at `x` stay in a bounded part of the chart `0`
for a fixed time (`HasEquicontinuousDiscsAt`). Then, by Cauchy's estimate, a number `D` bounds their
squared speeds `|X'(0)|²`.

The toy case is a smooth `w` on a curve, `∂∂̄ w ≤ e^w`. Let the disc `ξ(z)` through `x` maximise
`G = |ξ'(0)|² - mean w(ξ)`, with the mean over `|z| = 1`; the constant disc gives `-w(x) ≤ G`. Take
a holomorphic `a` without zeros that has `|a|² = e^{-w(ξ)}` on the circle. Moving `ξ(z)` by
`t z a(z)` does not raise `G`, so `|a(0)|² ≤ mean |a|² ∂∂̄ w ≤ 1`. As `log |a|` is harmonic, this
says `mean w ≥ 0`. Hence `-w(x) ≤ G ≤ D`. For `n > 1` the function `a` would be a matrix with `aᴴ a`
prescribed on the circle; many fields replace it, and the lift of the disc to the cone makes their
size almost constant.

So a disc `X` carries `d n` holomorphic fields `f`, with the determinant `J` of their Taylor
coefficients of order below `d`. Their *cost* for a supersolution `W` is the least `φ + ℓ - 1` over
the metrics of `W`, with the weight `φ` and the mean squared length `e^φ ℓ` of the fields. The disc
functional (`Disc.Functional`) is `G = |X'(0)|² + log |J|² / (n d) - mean cost`, on *admissible*
discs, those with `J ≠ 0`. Near its supremum over discs, `G` is bounded by `D` and the mean
curvature of the cheapest metrics (`Disc.Variation`). Where this curvature exceeds `1` another
metric is denser, and other fields raise `G` (`Disc.FrameChange`); so the mean is at most `2` near
the supremum over discs and fields. Hence `G` has a bound that is free of `W`. At the constant disc
`G` is at least `-w / n`. `Hyperbolic.Theorem` uses the result.
-/

open SeveralVariables Filter Topology Metric MeasureTheory Matrix

/-- Above each member `s` of a set of reals that is bounded above there is a member that is largest
up to `ε`. -/
theorem BddAbove.exists_forall_le_add {S : Set ℝ} (hS : BddAbove S) {s ε : ℝ}
    (hs : s ∈ S) (hε : 0 < ε) :
    ∃ t ∈ S, s ≤ t ∧ ∀ u ∈ S, u ≤ t + ε := by
  have sup := isLUB_csSup ⟨s, hs⟩ hS
  obtain ⟨t, ht, near, -⟩ := sup.exists_between_sub_self hε
  exact ⟨max s t,
    max_rec' (· ∈ S) hs ht, le_max_left .., fun u hu ↦ by linarith [sup.1 hu, le_max_right s t]⟩

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} {C : LogVectorFieldModel M} {x : M.Point}
      (slow : C.HasEquicontinuousDiscsAt x)
include slow

/-! ### Cauchy estimates for equicontinuous discs -/

/-- Let discs be equicontinuous at `x`, and let `F (z, y)` be holomorphic for `|z| ≤ 1`. Then each
derivative at `0` of `F (z, X z / X₀(z))` has one bound for all discs `X` through `x`. -/
theorem HasEquicontinuousDiscsAt.exists_norm_iteratedDeriv_le {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ × C.AmbientSpace → E}
    (hF : ∀ q, q.1 ∈ closedBall 0 1 → AnalyticAt ℂ F q) (m : ℕ) : ∃ B, ∀ X, C.IsDiscThrough x X →
      ‖iteratedDeriv m (fun z ↦ F (z, affine (X z))) 0‖ ≤ B := by
  -- Up to the time `ρ` the values are at most `A`. Apply Cauchy's estimate.
  obtain ⟨R, stays⟩ := slow
  obtain ⟨ρ, hρ, early⟩ :=
    nhds_basis_closedBall.eventually_iff.1 (stays.and (closedBall_mem_nhds 0 one_pos))
  obtain ⟨A, le_A⟩ : ∃ A, ∀ q ∈ closedBall 0 1 ×ˢ closedBall 0 R, ‖F q‖ ≤ A :=
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..)).exists_bound_of_continuousOn
      fun q hq ↦ (hF q hq.1).continuousAt.continuousWithinAt
  refine ⟨m.factorial * A / ρ ^ m, fun X hX ↦ ?_⟩
  have near {z} (hz : z ∈ closedBall 0 ρ) : X z 0 ≠ 0 ∧ affine (X z) ∈ closedBall 0 R := by
    have small : ‖X z‖ < R * ‖X z 0‖ := (early hz).1 X hX
    have chart : X z 0 ≠ 0 := fun off ↦ by simp [off, (norm_nonneg _).not_gt] at small
    exact ⟨chart, by simpa [norm_smul, inv_mul_le_iff₀', chart] using small.le⟩
  have analytic : AnalyticOnNhd ℂ (fun z ↦ F (z, affine (X z))) (closedBall 0 ρ) := fun z hz ↦
    (hF (z, _) (early hz).2).comp₂ analyticAt_id
      ((analyticAt_affine (near hz).1).comp (hX.analyticOnNhd z (early hz).2))
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ
    (analytic.differentiableOn.diffContOnCl_ball le_rfl)
    fun z hz ↦ le_A _ ⟨(early hz.le).2, (near hz.le).2⟩

/-- **Equicontinuous discs have a bounded speed.** If discs are equicontinuous at `x`, then
`|X'(0)|²` has one bound for all discs through `x`. This is a lower bound `F(x, v) ≥ c |v|` at `x`
for the Kobayashi–Royden metric of the variety less its boundary. -/
theorem HasEquicontinuousDiscsAt.exists_normSq_velocity_le :
    ∃ D, ∀ X, C.IsDiscThrough x X → normSq (C.velocity X) ≤ D := by
  obtain ⟨B, le_B⟩ := slow.exists_norm_iteratedDeriv_le (fun _ _ ↦ analyticAt_snd) 1
  refine ⟨n * B ^ 2, fun X hX ↦ ?_⟩
  have speed : ‖deriv (affine ∘ X) 0‖ ≤ B := iteratedDeriv_one (f := affine ∘ X) ▸ le_B X hX
  grw [velocity, normSq_le_card_mul, Fintype.card_fin, pi_norm_comp_le, speed]

/-- Let discs be equicontinuous at `x` (the hypothesis `slow`): they stay in a bounded part of the
chart `0` for a fixed time. Let `J` be the determinant of the Taylor coefficients at `0`, of order
below `d`, of the components of given fields `f`. Then the term `log |J|² / (n d)` of the disc
functional has one upper bound for all discs through `x`. -/
theorem FieldsOnDisc.exists_logJetDet_le (f : C.FieldsOnDisc (Fin n × Fin d)) :
    ∃ V, ∀ X, C.IsDiscThrough x X → f.logJetDet X ≤ V := by
  -- The derivatives of the components `F a j` of the fields have one bound `A`. It also bounds the
  -- entries of the `N × N` matrix of jets, so the determinant is at most `N! A ^ N`.
  let F (a j) (u : ℂ × C.AmbientSpace) := (f u.1 * C.values u.2) a j
  have hF (a j u) (disc : u.1 ∈ closedBall 0 1) : AnalyticAt ℂ (F a j) u :=
    have row : AnalyticAt ℂ (f ·.1 a) u := (f.analyticOnNhd a _ disc).comp analyticAt_fst
    analyticAt_pi_iff.1 (analyticAt_snd.vecMul_values row) j
  let D (X : ℂ → _) (a j m) := iteratedDeriv m (fun z ↦ F a j (z, affine (X z))) 0
  choose B (le_B : ∀ a j m X, C.IsDiscThrough x X → ‖D X a j m‖ ≤ B a j m) using
    fun a j m ↦ slow.exists_norm_iteratedDeriv_le (hF a j) m
  obtain ⟨A, le_A⟩ := Finite.exists_le fun (a, j, (m : Fin d)) ↦ B a j m
  let N := Fintype.card (Fin n × Fin d)
  refine ⟨2 * (N.factorial • A ^ N) / (n * d), fun X hX ↦ ?_⟩
  suffices ‖(f.jets X).det‖ ≤ N.factorial • A ^ N by
    grw [logJetDet, Real.log_le_self (norm_nonneg _), this]
  refine det_le (abv := NormedField.toAbsoluteValue ℂ) fun a (j, m) ↦ ?_
  -- An entry is a derivative divided by `m!`.
  calc ‖f.jets X a (j, m)‖ ≤ ‖D X a j m‖ :=
        (norm_div ..).trans_le (div_le_self (norm_nonneg _) (mod_cast m.val.factorial_pos))
    _ ≤ A := (le_B a j m X hX).trans (le_A (a, j, m))

/-! ### The bound for the disc functional -/

section Supersolution

variable (W : C.Supersolution) [NeZero n] {f : C.FieldsOnDisc (Fin n × Fin d)} {X}
  (hX : f.IsAdmissible x X) {D : ℝ}
  (speed : ∀ X, C.IsDiscThrough x X → normSq (C.velocity X) ≤ D)
include hX speed

/-- Let `G` be the disc functional with fixed fields `f`, let discs be equicontinuous at `x`, and
let `D` bound their squared speeds `|X'(0)|²`. For each admissible disc `X` there is an admissible
disc `Y` with `G X ≤ G Y ≤ D + 2 + mean τ`. Here the continuous function `τ` on the boundary of `Y`
is at most the curvature of a metric at which the cost, a minimum, is attained
(`IsCurvatureMinorant`). -/
theorem FieldsOnDisc.IsAdmissible.exists_le_discFunctional_le_integral :
    ∃ Y, f.IsAdmissible x Y ∧ f.discFunctional W X ≤ f.discFunctional W Y ∧
      ∃ τ, f.IsCurvatureMinorant W Y τ ∧ f.discFunctional W Y ≤ D + 2 + ∫ z, τ z := by
  -- The functional is at most a constant `E` minus the mean cost `m`, which is at least `A`.
  obtain ⟨V, le_V⟩ := f.exists_logJetDet_le slow
  obtain ⟨A, A_le⟩ := f.exists_le_integral_cost W x
  let E := D + V
  let m (Y : ℂ → _) := ∫ z : Circle, W.cost (Y z) (f z)
  have value_le {Y} (hY : f.IsAdmissible x Y) : f.discFunctional W Y ≤ E - m Y := by
    grw [discFunctional, speed Y hY.toIsDiscThrough, le_V Y hY.toIsDiscThrough]
  have bounded : E - A ∈ upperBounds (f.discFunctional W '' {Y | f.IsAdmissible x Y}) :=
    Set.forall_mem_image.2 fun Y hY ↦ by grw [value_le hY, A_le hY.toIsDiscThrough]
  -- Take an almost largest value, at a disc `Y` whose cost is within `1` of its mean.
  let r := max (E - f.discFunctional W X) (-A)
  obtain ⟨ε, hε, variation⟩ := f.exists_logJetDet_le_integral W r
  obtain ⟨_, ⟨Z, hZ, rfl⟩, le, best⟩ := BddAbove.exists_forall_le_add ⟨_, bounded⟩ ⟨X, hX, rfl⟩ hε
  obtain ⟨Y, hY, same, level : ∀ z : Circle, |W.cost (Y z) (f z) - m Y| ≤ 1⟩ :=
    hZ.exists_abs_cost_sub_integral_le W
  simp only [← same] at le best
  -- This mean lies between `A` and `E - G X`, so the second variation applies.
  have above : A ≤ m Y := A_le hY.toIsDiscThrough
  have below : m Y ≤ E - f.discFunctional W X := by linarith [value_le hY]
  have range : |m Y| ≤ r := max_le_max below (neg_le_neg above)
  obtain ⟨τ, hτ, bound : f.logJetDet Y ≤ m Y + 2 + ∫ z, τ z⟩ :=
    variation hY (fun Z hZ ↦ best _ ⟨Z, hZ, rfl⟩) range level
  refine ⟨Y, hY, le, τ, hτ, ?_⟩
  grw [discFunctional, bound, speed Y hY.toIsDiscThrough]
  linarith

/-- **Bound for the disc functional.** Let the discs through `x` stay in a bounded part of the chart
`0` for a fixed time (`slow`), and let `D` bound their squared speeds `|X'(0)|²`. Then the disc
functional is at most `D + 4`, for every supersolution `W`, all fields, and all admissible
discs. -/
theorem FieldsOnDisc.IsAdmissible.discFunctional_le : f.discFunctional W X ≤ D + 4 := by
  -- As curvatures are less than a number `ρ`, the set `V` of all values is bounded above.
  obtain ⟨ρ, lt_ρ⟩ := (W.members.eventually_all.2 fun b _ ↦ b.eventually_curvature_lt_const).exists
  let V := {s | ∃ d, ∃ g : C.FieldsOnDisc (Fin n × Fin d), ∃ Y,
    g.IsAdmissible x Y ∧ g.discFunctional W Y = s}
  have bounded : D + 2 + ρ ∈ upperBounds V := by
    rintro _ ⟨d, g, Y, hY, rfl⟩
    obtain ⟨Z, hZ, le, τ, hτ, bound⟩ := hY.exists_le_discFunctional_le_integral slow W speed
    obtain ⟨z, mean : ∫ z, τ z ≤ τ z⟩ := exists_integral_le hτ.continuous.integrable_circle
    obtain ⟨b, hb, -, τ_le⟩ := hτ.exists_le_curvature z
    grw [le, bound, mean, τ_le, lt_ρ b hb _ (hZ.mem_cone z)]
  -- Other fields raise a value by `α (mean τ - 1)`. Take a value that is largest up to `α`.
  obtain ⟨α, hα, raise⟩ := FieldsOnDisc.exists_discFunctional_add_le W
  have mem : f.discFunctional W X ∈ V := ⟨d, f, X, hX, rfl⟩
  obtain ⟨_, ⟨d, g, Y, hY, rfl⟩, above, best⟩ := BddAbove.exists_forall_le_add ⟨_, bounded⟩ mem hα
  obtain ⟨Z, hZ, le, τ, hτ, bound⟩ := hY.exists_le_discFunctional_le_integral slow W speed
  -- It can be raised by at most `α`, so the mean of `τ` is at most `2`.
  have raised : g.discFunctional W Z + α * ((∫ z, τ z) - 1) ≤ g.discFunctional W Y + α :=
    raise hZ (fun d' g' h ↦ best _ ⟨d', g', Z, h, rfl⟩) hτ
  have mean : (∫ z, τ z) - 1 ≤ 1 := le_of_mul_le_mul_left (by linarith) hα
  calc f.discFunctional W X ≤ g.discFunctional W Z := above.trans le
    _ ≤ D + 2 + ∫ z, τ z := bound
    _ ≤ D + 4 := by linarith

end Supersolution

/-- **Equicontinuous discs bound the envelope.** Let discs be equicontinuous at the point `x` of
the chart `0` (the hypothesis `slow`): the discs off the boundary with the centre `x`
stay in a bounded part of the chart for a fixed time. Then the envelope of the supersolutions is not
`-∞` at `x`. -/
theorem envelope_ne_bot [NeZero n] : C.envelope x ≠ ⊥ := by
  set y := x ∘ C.coord
  have one : y 0 = 1 := by simp [y]
  obtain ⟨D, speed⟩ := slow.exists_normSq_velocity_le
  -- Otherwise a member of a supersolution `W` is very dense. Let the frame `p` attain its density.
  intro bot
  let E := n * (D + 4)
  obtain ⟨W, b, hb, dense⟩ : ∃ W : C.Supersolution, ∃ b ∈ W.members, Real.exp E < b.density y :=
    neg_neg E ▸ envelope_lt_iff.1 (bot.trans_lt (EReal.bot_lt_coe (-E)))
  obtain ⟨p, densest : ‖(p * C.values y).det‖ ^ 2 / Real.exp (n * b.price y p) = b.density y⟩ :=
    (b.isGreatest_density (W.isUnit b hb)).1
  have ne : (p * C.values y).det ≠ 0 := fun zero ↦ by
    simp [← densest, zero, (Real.exp_pos _).not_gt] at dense
  -- For this frame on the constant disc the functional is at least `log density / n`.
  let f : C.FieldsOnDisc (Fin n × Fin 1) := ⟨fun _ ↦ of (p ·.1), fun _ ↦ analyticOnNhd_const⟩
  have jets : (f.jets fun _ ↦ y).det = (p * C.values y).det := by
    rw [det_jetMatrix_eq_prod (σ := fun _ _ ↦ p * C.values y) (fun _ _ _ ↦ analyticAt_const)
      (by simp [f, funext_iff, components, affine, one, Matrix.mul_apply]), Fin.prod_univ_one]
  have const : C.IsDiscThrough x fun _ ↦ y :=
    ⟨analyticOnNhd_const, fun _ _ ↦ C.comp_coord_mem_interior x, rfl⟩
  have cost (z : Circle) : W.cost y (f z) ≤ b.price y p := (W.cost_le hb).trans_eq <| by
    simp [normSq, f, Matrix.mul_apply, Fintype.sum_prod_type]
  -- The term `|X'(0)|²` vanishes, and the cost is at most the price of `p`.
  have height : 2 * Real.log ‖(p * C.values y).det‖ / n - b.price y p ≤
      f.discFunctional W fun _ ↦ y := by
    grw [FieldsOnDisc.discFunctional,
      integral_mono (f.continuous_cost W const).integrable_circle (integrable_const _) cost]
    simp [FieldsOnDisc.logJetDet, jets, velocity, Function.comp_def, normSq]
  have admissible : f.IsAdmissible x fun _ ↦ y := ⟨const, one_pos, jets.trans_ne ne⟩
  refine lt_irrefl E ?_
  calc E < (b.density y).log := (Real.lt_log_iff_exp_lt (dense.trans' (Real.exp_pos _))).2 dense
    _ = n * (2 * Real.log ‖(p * C.values y).det‖ / n - b.price y p) := by
        simp [← densest, Real.log_div, ne, mul_sub, mul_div_cancel₀, NeZero.ne]
    _ ≤ E := by grw [height, admissible.discFunctional_le slow W speed]

end Hyperbolic.LogVectorFieldModel

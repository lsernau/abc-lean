import New.GeneralType.Hyperbolic.LogVectorField.Flow
import New.GeneralType.Hyperbolic.Disc.Division

/-!
# The second variation at an almost extremal disc

This file proves one of the two estimates by which `LowerBound` bounds the disc functional `G` of a
hyperbolic variety: near its supremum `G` is bounded by curvature, as in Myers' theorem. Let `X` be
a disc in a `LogVectorFieldModel` of dimension `n`, and `f` a family of `d n` holomorphic fields
along it, with the determinant `J` of their Taylor coefficients of order below `d`. A supersolution
`W` has finitely many metrics on the fields, each with a weight `φ`, its Levi form `Q` and a
curvature `ρ`. The *cost* is the least `φ + ℓ - 1`, where `e^φ ℓ` is the mean squared length of the
fields. Then `G = |X'(0)|² + log |J|² / (n d) - mean cost` (`Disc.Functional`), the mean being over
the unit circle. The disc is *admissible* if `J ≠ 0`.

Main result (`exists_logJetDet_le_integral`): let `G` be within a small `ε` of its supremum over
discs, and let the cost be within `1` of a number `s` from a bounded range. Then
`log |J|² / (n d) ≤ s + 2 + mean τ` for a continuous function `τ ≤ ρ`, with `ρ` the curvature of a
metric that gives the cost. Split `f` into frames (`Disc.Division`) and multiply them by
`e^{-(s + 1)/2}`. This gives `d n` bounded fields `cₐ`, with the vectors `vₐ` at the centre. Move
`X z` along `cₐ z` for the time `r t z`, with `r` small, `ε = |r|²` and `|t| = 1`. In the mean over
`t`, `log |J|` does not fall, the speed term grows by `|r|² |vₐ|²`, and the cost by `|r|² (qₐ + 1)`
for some `qₐ ≤ Q(cₐ)`. Let `τ` be the mean of the `qₐ`. Then
* `|vₐ|² - 1 ≤ 1 + mean qₐ`, as `G` grows by at most `ε`,
* `τ ≤ ρ`, as the `cₐ` have a mean squared length of at most one, after adding fields with the
  vector zero,
* `log |J|² - d n (s + 1) ≤ ∑ (|vₐ|² - 1)`, by a weak form of Hadamard's inequality.

Sum the first line over `a`, put it into the third and divide by `d n`.
-/

open MvPolynomial SeveralVariables Filter Topology Metric MeasureTheory Matrix
open scoped ComplexOrder

/-- The mean of `|a + t v|²` over `|t| = 1` is `|a|² + |v|²`. -/
theorem SeveralVariables.integral_normSq_add_smul {ι : Type*} [Fintype ι] (a v : ι → ℂ) :
    ∫ t : Circle, normSq (a + (t : ℂ) • v) = normSq a + normSq v := by
  -- The mixed term is odd in `t`, so its mean is zero.
  have odd : ∫ t : Circle, 2 * (star a ⬝ᵥ (t : ℂ) • v).re = 0 :=
    integral_eq_zero_of_mul_left_eq_neg (g := -1) fun t ↦ by simp [-Complex.mul_re]
  simp_rw [normSq_add, normSq_smul]
  rw [integral_add, integral_add, odd]
  · simp
  all_goals exact Continuous.integrable_circle (by fun_prop)

/-- **A weak form of Hadamard's inequality**, with the product of the lengths of the rows turned
into a sum by `log t ≤ t - 1`. The proof applies this bound to the eigenvalues of `A Aᴴ`. -/
theorem Matrix.two_mul_log_norm_det_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (ne : A.det ≠ 0) :
    2 * Real.log ‖A.det‖ ≤ ∑ i, (normSq (A i) - 1) := by
  have hadamard : ‖A.det‖ ^ 2 ≤ Real.exp (∑ i, normSq (A i) - n) := by
    simpa [trace, Complex.mul_conj', Matrix.mul_apply, normSq, ← Complex.ofReal_pow, ← sq]
      using (posSemidef_self_mul_conjTranspose A).norm_det_le_exp_trace_sub_card
  simpa using (Real.log_le_iff_le_exp (by positivity)).2 hadamard

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} {C : LogVectorFieldModel M}
  {X : ℂ → C.AmbientSpace} {v : Fin n → ℂ} {Y : ℂ → ℂ → C.AmbientSpace} {x : M.Point}

/-! ### Moving a disc by a flow -/

variable (C x X v Y) in
/-- A variation of the disc `X`: a holomorphic family of discs `Y t` through `x`, `|t| ≤ 1`, with
`Y 0 = X`, whose derivatives at `0` in the affine coordinates (`velocity`) are
`X'(0) + t v`. -/
structure IsDiscVariation : Prop where
  /-- the family is holomorphic on the closed bidisc -/
  analyticOnNhd : AnalyticOnNhd ℂ Y.uncurry (closedBall 0 1 ×ˢ closedBall 0 1)
  /-- each member lies in the interior and has the centre `x` -/
  isDiscThrough {t} : t ∈ closedBall 0 1 → C.IsDiscThrough x (Y t)
  map_zero : Y 0 = X
  /-- the derivative at the centre is affine in `t` -/
  deriv_eq (t) : C.velocity (Y t) = C.velocity X + t • v

/-- Move each point `X z` along the field `c z` for the time `s z`. Then the derivative at the
centre, in the affine coordinates of the chart `0`, gains `s` times the components of `c 0`, if
`X₀(0) = 1`. -/
theorem velocity_flow {c} (hX : AnalyticAt ℂ X 0) (hc : AnalyticAt ℂ c 0) (one : X 0 0 = 1)
    (s : ℂ) : C.velocity (fun z ↦ C.flow (s * z) (X z, c z)) =
      C.velocity X + s • c 0 ᵥ* C.components (X 0) := by
  -- Let `L` be the derivative of the affine point of the flow, in the time and in `(y, c)`.
  let q (z) := (X z, c z)
  obtain ⟨joint, solves, -⟩ := (C.eventually_flow isCompact_singleton).self_of_nhds (X 0, c 0) rfl
  have analytic := analyticAt_affine (one.trans_ne one_ne_zero)
  obtain ⟨L, hL⟩ := (analytic.comp_of_eq joint (by simp)).differentiableAt
  have chain (s) : deriv (affine ∘ fun z ↦ C.flow (s * z) (q z)) 0 = L (s, deriv q 0) :=
    have curve := (hasDerivAt_const_mul s).prodMk (hX.prod hc).differentiableAt.hasDerivAt
    (hL.comp_hasDerivAt_of_eq 0 curve (by simp) :).deriv
  -- At the time `0` the flow is the identity, and its derivative in the time is the field.
  have space : deriv (affine ∘ X) 0 = L (0, deriv q 0) := by simpa using chain 0
  have time : L (1, 0) = fderiv ℂ affine (X 0) (C.fieldAt (X 0) (c 0)) := by
    have line := (hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const _ (X 0, c 0))
    simpa using (hL.comp_hasDerivAt_of_eq 0 line rfl :).unique
      (analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 solves (by simp) :)
  have linear : L (s, deriv q 0) = L (0, deriv q 0) + s • L (1, 0) := by
    simp [← map_smul, ← map_add]
  have field : L (1, 0) ∘ C.coordIndex = c 0 ᵥ* C.components (X 0) := by
    simp [time, fderiv_affine_fieldAt one, components, affine, one]
  rw [velocity, velocity, chain, space, linear, ← field]
  rfl

/-- **Flows give variations.** Move each point `X z` of a disc along a holomorphic field `c z` for
the complex time `r * t * z`. For all small `r`, uniformly in the `X` and `c` that are bounded by
`B` on the circle, this gives a holomorphic family of discs with the parameter `t` and a fixed
centre (`IsDiscVariation`). The derivative at the centre gains `t r v`, where `v` is the vector of
the field `c 0` at `X 0`, read in the affine coordinates (`components`). -/
theorem eventually_isDiscVariation_flow (B : ℝ) : ∀ᶠ r in 𝓝 (0 : ℂ), ∀ {x X} {c : ℂ → _},
    C.IsDiscThrough x X → AnalyticOnNhd ℂ c (closedBall 0 1) → (∀ z : Circle, ‖(X z, c z)‖ ≤ B) →
      C.IsDiscVariation X (r • c 0 ᵥ* C.components (X 0))
        (fun t z ↦ C.flow (r * t * z) (X z, c z)) x := by
  -- By the maximum principle all pairs `(X z, c z)` lie in one compact set.
  obtain ⟨ρ, hρ, short⟩ := eventually_nhds_iff_ball.1 (C.eventually_flow (isCompact_closedBall 0 B))
  filter_upwards [ball_mem_nhds 0 hρ] with r hr x X c hX hc le_B
  -- The point reached is holomorphic in `(t, z)` and lies in the interior.
  have flows {t z} (ht : t ∈ closedBall 0 1) (hz : z ∈ closedBall 0 1) :
      AnalyticAt ℂ (fun q : ℂ × ℂ ↦ C.flow (r * q.1 * q.2) (X q.2, c q.2)) (t, z) ∧
        C.flow (r * t * z) (X z, c z) ∈ C.interior := by
    have bounded : (X z, c z) ∈ closedBall 0 B := mem_closedBall_zero_iff.2 <|
      norm_le_of_forall_mem_sphere (hX.analyticOnNhd.prod hc) (fun z hz ↦ le_B ⟨z, hz⟩) z hz
    obtain ⟨joint, -, stays⟩ := short (r * t * z) (mul_mem_ball (mul_mem_ball hr ht) hz) _ bounded
    have time : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ r * q.1 * q.2) (t, z) :=
      (analyticAt_const.mul analyticAt_fst).mul analyticAt_snd
    have start : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (X q.2, c q.2)) (t, z) :=
      ((hX.analyticOnNhd z hz).prod (hc z hz)).comp (x := (t, z)) analyticAt_snd
    exact ⟨(joint.comp_of_eq (time.prod start) rfl :), stays (hX.mem z hz)⟩
  exact
    { analyticOnNhd _ hq := (flows hq.1 hq.2).1
      isDiscThrough ht :=
        { analyticOnNhd _ hz := (flows ht hz).1.curry_right
          mem z hz := (flows ht hz).2
          center := by simpa using hX.center }
      map_zero := by simp
      deriv_eq t := by
        rw [velocity_flow (hX.analyticOnNhd 0 (by simp)) (hc 0 (by simp)) (by simp [hX.center]),
          mul_comm, mul_smul] }

/-- Let `U` be a weight with the Levi form `Q`, and let `γ` be the flow line of a field `c` from a
point `y`; here `q = (y, c)`. For a short time `γ` is holomorphic, avoids the vertex and has
`∂∂̄ (U ∘ γ) ≤ Q(c) + 1`, uniformly on a compact set `S` of pairs `q` with `y ≠ 0`. -/
theorem IsMetricWeight.eventually_leviFormDiag_flow_le {U} (hU : C.IsMetricWeight U)
    {S : Set (C.AmbientSpace × C.FieldCoeffs)} (compact : IsCompact S) (ne : ∀ q ∈ S, q.1 ≠ 0) :
    ∀ᶠ t in 𝓝 0, ∀ q ∈ S, AnalyticAt ℂ (C.flow · q) t ∧ C.flow t q ≠ 0 ∧
      leviFormDiag (fun t ↦ U (C.flow t q)) t 1 ≤ C.leviForm U q.1 q.2 + 1 := by
  have exist := C.eventually_flow compact
  -- Two open conditions hold at the time `0`, hence for a short time.
  have close : ∀ᶠ t in 𝓝 0, ∀ q ∈ S,
      C.flow t q ≠ 0 ∧ C.leviForm U (C.flow t q) q.2 < C.leviForm U q.1 q.2 + 1 := by
    refine compact.eventually_forall_of_forall_eventually fun q hq ↦ ?_
    specialize ne q hq
    obtain ⟨analytic, -⟩ := exist.self_of_nhds q hq
    have flows : ContinuousAt C.flow.uncurry (0, q) := analytic.continuousAt
    have start : ContinuousAt (fun p : ℂ × _ × _ ↦ C.leviForm U p.2.1 p.2.2) (0, q) :=
      continuousAt_leviForm hU ne (by fun_prop) (by fun_prop)
    exact (flows.eventually_ne (by simpa)).and <| (continuousAt_leviForm hU (by simpa) flows
      continuousAt_snd.snd).eventually_lt (start.add_const 1) (by simp)
  -- The velocity of the flow line is the field.
  filter_upwards [close, exist] with t close flows q hq
  obtain ⟨off, lt⟩ := close q hq
  obtain ⟨analytic, solves, -⟩ := flows q hq
  use analytic.curry_left, off
  calc _ = leviFormDiag U (C.flow t q) (deriv (C.flow · q) t) :=
        leviFormDiag_comp_right (z := t) (g := (C.flow · q)) (hU.contDiffAt off)
          analytic.curry_left 1
    _ = C.leviForm U (C.flow t q) q.2 := congrArg _ solves.deriv
    _ ≤ _ := lt.le

/-- **Taylor's estimate for the cost along a flow.** Let `b` be a metric in `W`, and `Q` the Levi
form of its weight. Follow a field `c` from a point `y` for the complex times `r t`, `|t| = 1`; here
`q = (y, c)`. Then the mean cost of any fields `p` is at most their price for `b` at `y` plus
`(Q(c) + 1) |r|²`. This holds for all small `r`, uniformly on a compact set `S` of pairs `q` with
`y ≠ 0`. -/
theorem Supersolution.eventually_integral_cost_flow_le (W : C.Supersolution) (ι : Type) [Fintype ι]
    {S : Set (C.AmbientSpace × C.FieldCoeffs)} (compact : IsCompact S) (ne : ∀ q ∈ S, q.1 ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℂ), ∀ b ∈ W.members, ∀ q ∈ S, ∀ p : Matrix ι C.Φ ℂ,
      ∫ t : Circle, W.cost (C.flow (r * t) q) p ≤
        b.price q.1 p + (C.leviForm b.weight q.1 q.2 + 1) * ‖r‖ ^ 2 := by
  -- Up to a time `ρ` the flow line `γ` is holomorphic and avoids the vertex.
  refine W.members.eventually_all.2 fun b hb ↦ ?_
  obtain ⟨ρ, hρ, short⟩ := eventually_nhds_iff_ball.1 <|
    b.isMetricWeight.eventually_leviFormDiag_flow_le compact ne
  filter_upwards [ball_mem_nhds 0 hρ] with r hr q hq p
  let γ := (C.flow · q)
  choose (analytic : AnalyticOnNhd ℂ γ (ball 0 ρ)) off bound using fun t ht ↦ short t ht q hq
  -- The price `u` along `γ` is the weight plus a constant, so it has the same Laplacian.
  let u (t) := b.price (γ t) p
  have smooth (t) (ht : t ∈ ball 0 ρ) : ContDiffAt ℝ 2 u t :=
    ((b.isMetricWeight.contDiffAt (off t ht)).comp t
      ((analytic t ht).contDiffAt.restrict_scalars ℝ)).add contDiffAt_const
  have levi (t) (ht : t ∈ ball 0 ρ) : leviFormDiag u t 1 ≤ C.leviForm b.weight q.1 q.2 + 1 := by
    simpa [u] using bound t ht
  -- The cost is not `C²`, but it is continuous and at most `u`.
  have mem (t : Circle) : r * t ∈ ball 0 ρ := mul_mem_ball hr (by simp)
  have continuous : Continuous fun t : Circle ↦ W.cost (γ (r * t)) p :=
    W.continuous_cost (fun t ↦ off _ (mem t))
      (analytic.continuousOn.comp_continuous (by fun_prop) mem) continuous_const
  simpa [u, γ] using integral_circle_le_add_of_leviForm_le hr
    (fun t ht ↦ ⟨smooth t ht, levi t ht⟩) continuous fun _ ↦ W.cost_le hb

/-! ### Almost maximisers of the disc functional -/

namespace FieldsOnDisc

variable (W : C.Supersolution) (f : C.FieldsOnDisc (Fin n × Fin d))

variable {f} in
/-- The term `log |J|² / (n d)` of the disc functional is subharmonic along a variation `Y` of an
admissible disc `X`: at `X` it is at most the mean of any continuous function that bounds it at the
admissible discs `Y t`, `|t| = 1`. -/
theorem IsAdmissible.logJetDet_le_integral [NeZero n] (hX : f.IsAdmissible x X)
    (hY : C.IsDiscVariation X v Y x) {g : Circle → ℝ} (hg : Continuous g)
    (le : ∀ t : Circle, f.IsAdmissible x (Y t) → f.logJetDet (Y t) ≤ g t) :
    f.logJetDet X ≤ ∫ t, g t := by
  -- The determinant `J` is holomorphic in `t`. Apply Jensen's inequality.
  have analytic : AnalyticOnNhd ℂ (fun t ↦ (f.jets (Y t)).det) (closedBall 0 1) := fun t ht ↦
    have fields (a) : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ f q.2 a) (t, 0) :=
      (f.analyticOnNhd a 0 (by simp)).comp (x := (t, 0)) analyticAt_snd
    have entries (a) := analyticAt_vecMul_components
      (hY.analyticOnNhd (t, 0) ⟨ht, by simp⟩) (hY.isDiscThrough ht).chart (fields a)
    Matrix.analyticAt_det fun a q ↦ analyticAt_taylorCoeff (entries a q.1) q.2
  obtain rfl := hY.map_zero
  -- The term `logJetDet` is `log |J|` times the factor `2 / (n d)`.
  have pos : (0 : ℝ) < 2 / (n * d) := by positivity [hX.d_pos, NeZero.pos n]
  simp only [logJetDet, mul_div_right_comm (2 : ℝ)] at le ⊢
  exact analytic.mul_log_norm_le_integral hX.det_jets_ne_zero pos hg
    fun t ne ↦ le t ⟨hY.isDiscThrough (by simp), hX.d_pos, ne⟩

/-- The cost at the boundary point `z` of the varied disc `Y t`, `|t| = 1`, is jointly continuous in
`t` and `z`. -/
theorem continuous_cost_variation (hY : C.IsDiscVariation X v Y x) :
    Continuous (fun t z : Circle ↦ W.cost (Y t z) (f z)).uncurry :=
  have torus : Continuous fun q : Circle × Circle ↦ Y.uncurry (q.1, q.2) :=
    hY.analyticOnNhd.continuousOn.comp_continuous (by fun_prop) (by simp)
  W.continuous_cost (fun _ ↦ ((hY.isDiscThrough (by simp)).mem_cone _).1) torus f.continuous.snd'

variable {f} in
/-- **Second variation.** Let `X` maximise the disc functional
`|X'(0)|² + log |J|² / (n d) - mean cost` up to `ε` among the admissible discs for
`f`, those with `J ≠ 0`. Let the variation `Y t` add `t v` to `X'(0)`. Then from `X z` to `Y t z`
the cost grows by at least `|v|² - ε`, in the mean over `|t| = |z| = 1`. -/
theorem IsAdmissible.normSq_sub_le_integral_cost_sub [NeZero n] (hX : f.IsAdmissible x X)
    (hY : C.IsDiscVariation X v Y x) {ε : ℝ}
    (best : ∀ Z, f.IsAdmissible x Z → f.discFunctional W Z ≤ f.discFunctional W X + ε) :
    normSq v - ε ≤
      (∫ z : Circle, ∫ t : Circle, W.cost (Y t z) (f z)) - ∫ z : Circle, W.cost (X z) (f z) := by
  -- No disc `Y t` raises the functional by more than `ε`. This bounds its determinant of jets.
  let A := f.logJetDet X + normSq (C.velocity X) + ε - ∫ z : Circle, W.cost (X z) (f z)
  let s (t : Circle) := normSq (C.velocity X + (t : ℂ) • v)
  let m (t : Circle) := ∫ z : Circle, W.cost (Y t z) (f z)
  have extremal (t : Circle) (ht : f.IsAdmissible x (Y t)) : f.logJetDet (Y t) ≤ A - s t + m t := by
    have le := best _ ht
    rw [discFunctional, discFunctional, hY.deriv_eq] at le
    linarith
  -- Take the mean over `t`.
  have joint := f.continuous_cost_variation W hY
  have hm : Continuous m := joint.integral_circle
  have hs : Continuous s := by fun_prop
  have mean := calc
    f.logJetDet X ≤ ∫ t, A - s t + m t := hX.logJetDet_le_integral hY (by fun_prop) extremal
    _ = A - (∫ t, s t) + ∫ t, m t := by simp (disch := fun_prop) [integral_add, integral_sub]
  have speed : ∫ t, s t = normSq (C.velocity X) + normSq v := integral_normSq_add_smul ..
  rw [← integral_integral_swap (joint.integrable_of_hasCompactSupport (.of_compactSpace _))]
  linarith

/-- **Second variation along a field.** Fix the supersolution `W`, the fields `f` and a compact set
`S` of pairs of a point `y ≠ 0` and a field. For some `ε > 0`, which depends on nothing else, the
following holds. Let the admissible disc `X` with the centre `x` maximise the disc functional up to
`ε` among the admissible discs `Y` through `x` (`best`), and let `c` be a holomorphic field along
`X` with `(X z, c z) ∈ S` on the circle (`mem`). Let `v = c 0 ᵥ* C.components (X 0)` be the vector
of `c` at the centre, read in the affine coordinates. Then `|v|² ≤ 2 + mean q` for a continuous
function `q` on the circle that is at most the Levi form `Q(c)` of each metric `b` in `W` at which
the cost, a minimum, is attained (`cheapest`). -/
theorem exists_normSq_le_integral_le_leviForm [NeZero n] {S : Set (C.AmbientSpace × C.FieldCoeffs)}
    (compact : IsCompact S) (ne : ∀ p ∈ S, p.1 ≠ 0) :
    ∃ ε > 0, ∀ {x : M.Point} {X : ℂ → C.AmbientSpace},
      (hX : f.IsAdmissible x X) →
      (best : ∀ Y, f.IsAdmissible x Y → f.discFunctional W Y ≤ f.discFunctional W X + ε) →
      ∀ {c : ℂ → C.FieldCoeffs},
      (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) →
      (mem : ∀ z : Circle, (X z, c z) ∈ S) →
      ∃ q : Circle → ℝ, Continuous q ∧
        normSq (c 0 ᵥ* C.components (X 0)) ≤ 2 + ∫ z, q z ∧
        ∀ z : Circle, ∀ b ∈ W.members, (cheapest : W.cost (X z) (f z) = b.price (X z) (f z)) →
          q z ≤ C.leviForm b.weight (X z) (c z) := by
  -- Take a time `r ≠ 0` below a radius `ρ` up to which flows give variations and the cost obeys
  -- Taylor's estimate.
  obtain ⟨B, le_B⟩ := compact.isBounded.exists_norm_le
  obtain ⟨ρ, hρ, short⟩ := eventually_nhds_iff_ball.1 <|
    (eventually_isDiscVariation_flow (C := C) B).and
      (W.eventually_integral_cost_flow_le (Fin n × Fin d) compact ne)
  choose vary taylor using short
  obtain ⟨r, r_pos, hr⟩ := NormedField.exists_norm_lt ℂ hρ
  rw [← mem_ball_zero_iff] at hr
  have ε_pos : 0 < ‖r‖ ^ 2 := by positivity
  refine ⟨‖r‖ ^ 2, ε_pos, fun {x X} hX best c hc mem ↦ ?_⟩
  -- Move `X` along `c`. At the boundary point `z` let `m z` be the mean of the new costs `g t z`.
  set v := c 0 ᵥ* C.components (X 0)
  let Y (t z) := C.flow (r * t * z) (X z, c z)
  have hY : C.IsDiscVariation X (r • v) Y x :=
    vary r hr hX.toIsDiscThrough hc fun z ↦ le_B _ (mem z)
  let g (t z : Circle) := W.cost (Y t z) (f z)
  have hg : Continuous g.uncurry := f.continuous_cost_variation W hY
  let m (z) := ∫ t, g t z
  have hm : Continuous m := (hg.comp continuous_swap).integral_circle (f := fun z t ↦ g t z)
  let old (z : Circle) := W.cost (X z) (f z)
  have hold : Continuous old := f.continuous_cost W hX.toIsDiscThrough
  -- Define `q` so that the mean cost grows by `(q + 1) |r|²`. Both claims bound this growth.
  let q (z) := (m z - old z) / ‖r‖ ^ 2 - 1
  have hq : Continuous q := by fun_prop
  refine ⟨q, hq, ?_, fun z b hb cheapest ↦ ?_⟩
  · -- The second variation bounds it from below, in the mean.
    have second : normSq (r • v) - ‖r‖ ^ 2 ≤ (∫ z, m z) - ∫ z, old z :=
      hX.normSq_sub_le_integral_cost_sub W hY best
    have mean := calc normSq v - 1
      _ = (normSq (r • v) - ‖r‖ ^ 2) / ‖r‖ ^ 2 := by
          rw [normSq_smul r]
          field
      _ ≤ ((∫ z, m z) - ∫ z, old z) / ‖r‖ ^ 2 := by gcongr
      _ = (∫ z, q z) + 1 := by simp (disch := fun_prop) [q, integral_sub, integral_div]
    linarith
  · -- Taylor's estimate for the time `r z` bounds it from above: it starts from the price for `b`,
    -- which is the old cost.
    set Q := C.leviForm b.weight (X z) (c z)
    have estimate : m z ≤ old z + (Q + 1) * ‖r‖ ^ 2 := by
      simpa [m, g, old, Y, cheapest, mul_right_comm r z] using
        taylor (r * z) (mul_mem_ball hr (by simp)) b hb (X z, c z) (mem z) (f z)
    have growth : (m z - old z) / ‖r‖ ^ 2 ≤ Q + 1 := (div_le_iff₀ ε_pos).2 (by linarith)
    exact sub_le_iff_le_add.2 growth

variable {f} in
/-- Let the fields `f` split into the frames `c l` along an admissible disc `X`. Then the vectors
`v` of the `d n` fields `e^{-s/2} c l i` at the centre have `log |J|² - d n s ≤ ∑ (|v|² - 1)`, where
`J` is the determinant of the Taylor coefficients of `f` (`jets`). -/
theorem SplitsInto.mul_logJetDet_sub_le [NeZero n] {c} (hc : f.SplitsInto X c)
    (hX : f.IsAdmissible x X) (s : ℝ) : d * n * (f.logJetDet X - s) ≤
      ∑ l, ∑ i, (normSq (((-s / 2 : ℂ).exp • c l 0 * C.components (X 0)) i) - 1) := by
  -- The factor `t` lowers `log |det|²` by `n s` for each frame.
  set t := (-s / 2 : ℂ).exp
  set V := C.components (X 0)
  have ne := hc.det_ne_zero hX
  have scaled (l) :
      2 * Real.log ‖(t • c l 0 * V).det‖ = 2 * Real.log ‖(c l 0 * V).det‖ - n * s := by
    simp [t, V, Real.log_mul, Complex.norm_exp, ne]
    ring
  -- The determinants of the frames have the product `|J|`. Apply the weak Hadamard bound.
  calc _ = ∑ l, 2 * Real.log ‖(t • c l 0 * V).det‖ := by
        rw [funext scaled, Finset.sum_sub_distrib, hc.sum_log_eq hX, logJetDet, Fin.sum_const,
          nsmul_eq_mul]
        field [hX.d_pos.ne', NeZero.ne]
    _ ≤ _ := Finset.sum_le_sum fun l _ ↦ two_mul_log_norm_det_le (by simp [t, V, ne])

/-- **Curvature bounds the jets at an almost maximiser.** Fix the supersolution `W`, the fields `f`
and a number `r`. Then there is an `ε > 0` with the following property.
Let the admissible disc `X` maximise the disc
functional up to `ε`, and let its cost on the circle be within `1` of a number `s`, `|s| ≤ r`. Then
`log |J|² / (n d) ≤ s + 2 + mean τ`, where `J` is the determinant of the Taylor coefficients of the
`n d` fields (`jets`). Here `τ` is a continuous function on the circle that is at most the curvature
of a metric whose price is the least one, the cost (`IsCurvatureMinorant`). -/
theorem exists_logJetDet_le_integral [NeZero n] (r : ℝ) : ∃ ε > 0, ∀ {x X}, f.IsAdmissible x X →
    (∀ Y, f.IsAdmissible x Y → f.discFunctional W Y ≤ f.discFunctional W X + ε) →
    ∀ {s}, |s| ≤ r → (∀ z : Circle, |W.cost (X z) (f z) - s| ≤ 1) →
      ∃ τ, f.IsCurvatureMinorant W X τ ∧ f.logJetDet X ≤ s + 2 + ∫ z, τ z := by
  -- The boundary points lie in a compact set `Q`, and `B` bounds the frames. They fix `ε`.
  obtain ⟨Q, hQ, vertex, boundary⟩ := f.exists_isCompact_of_abs_cost_le W (r + 1)
  obtain ⟨B, le_B⟩ := f.exists_norm_le_of_splitsInto hQ
  obtain ⟨ε, hε, vary⟩ := f.exists_normSq_le_integral_le_leviForm W
    (hQ.prod (isCompact_closedBall 0 ((r / 2).exp * B)))
    fun _ hq ↦ ne_of_mem_of_not_mem hq.1 vertex
  refine ⟨ε, hε, fun {x X} hX best s le_r cost ↦ ?_⟩
  -- Split `f` into frames `c l`, whose fields have, up to relations, a mean squared length of at
  -- most `e^{s + 1}`. Multiply them by `t = e^{-(s + 1)/2}`.
  obtain ⟨c, hc⟩ := f.exists_splitsInto hX.toIsDiscThrough
  let t := (-(s + 1 : ℝ) / 2 : ℂ).exp
  have norm_t : ‖t‖ ≤ (r / 2).exp := by
    simp [t, Complex.norm_exp]
    linarith [neg_le_of_abs_le le_r]
  have mem (z : Circle) : X z ∈ Q := boundary _ (hX.mem_cone z).1 z (by grind [cost z])
  have bounded (l i) (z : Circle) : t • c l z i ∈ closedBall 0 ((r / 2).exp * B) := by
    grw [mem_closedBall_zero_iff, norm_smul, norm_t, le_B hc z (mem z)]
  -- Vary `X` along each of these fields; let `v l i` be its vector at the centre.
  let v (l i) := (t • c l 0 * C.components (X 0)) i
  choose q hq (second : ∀ l i, normSq (v l i) ≤ 2 + ∫ z, q l i z) q_le using fun l i ↦
    vary hX best ((c l).analyticOnNhd i).fun_const_smul fun z ↦ ⟨mem z, bounded l i z⟩
  let τ (z) := (∑ l, ∑ i, q l i z) / (d * n)
  have pos : (0 : ℝ) < d * n := by positivity [hX.d_pos, NeZero.pos n]
  refine ⟨τ, ⟨by fun_prop, fun z ↦ ?_⟩, ?_⟩
  · -- Each `q l i` is at most the Levi form of a cheapest metric `b` on its field.
    obtain ⟨b, hb, cheapest⟩ : ∃ b ∈ W.members,
        W.cost (X z) (f z) = b.price (X z) (f z) := Finset.exists_mem_eq_inf' ..
    have price_le : b.price (X z) (f z) ≤ s + 1 := by linarith [le_of_abs_le (cost z)]
    refine ⟨b, hb, cheapest, (div_le_iff₀' pos).2 ?_⟩
    calc _ ≤ ∑ l, ∑ i, C.leviForm b.weight (X z) (t • c l z i) := by grw [q_le _ _ z b hb cheapest]
      _ ≤ _ := hc.sum_leviForm_le hX (W.isUnit b hb) price_le
  -- The lengths of the vectors bound the determinant of the jets.
  have jet_le := calc d * n * (f.logJetDet X - (s + 1))
    _ ≤ ∑ l, ∑ i, (normSq (v l i) - 1) := hc.mul_logJetDet_sub_le hX _
    _ ≤ ∑ l, ∑ i, (1 + ∫ z, q l i z) := by
        gcongr with l _ i
        linarith [second l i]
    _ = d * n * (1 + ∫ z, τ z) := by
        simp (disch := intros; fun_prop) [τ, integral_div, integral_finsetSum,
          Finset.sum_add_distrib, mul_add, mul_div_cancel₀ _ pos.ne']
  linarith [le_of_mul_le_mul_left jet_le pos]

end FieldsOnDisc

end Hyperbolic.LogVectorFieldModel

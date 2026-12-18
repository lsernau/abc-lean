import Lib.Complex.Holomorphic.Rigidity
import Lib.Hermitian.BoundedDomain.Rotation

/-!
# An action near that of a dense group of automorphisms is conjugate to it

This file proves a local rigidity theorem for group actions on a hermitian symmetric domain. A
Harish-Chandra chart `c` identifies the domain with a bounded convex open subset of `ℂ^N`, the base
point with `0`. A group `W`, whose members are called *words*, acts by automorphisms `π w` with
dense orbits; `w ∗ z` is the action in the chart. The powers of `π δ`, for one word `δ`, approach
all rotations `z ↦ e^(it) z`. Let holomorphic maps `lift w` form a second action, defined on a ball
about `0` and within `ε` of the first (`IsNearAction`), with `lift δ 0 = 0`. If `ε` is small enough,
a local biholomorphism `Ψ` at `0` satisfies `lift w (Ψ z) = Ψ (w ∗ z)` whenever `z` and `w ∗ z` lie
in a smaller ball (`Chart.exists_isLocalConjugacy`).

By Cartan's inequality `lift w` is about as near the identity as the matrix `π w`. The point
`lift w 0` is fixed by the lifts of the `w δ^i w⁻¹`, which approach the quarter turn about `w ∗ 0`.
Comparing two such rotations shows that `w ∗ 0 ↦ lift w 0` is Lipschitz; it extends to `Ψ`, which is
holomorphic by the theorems of Rademacher and Montel. Used for the rigidity of automorphic forms in
`New.Shimura.SmallForms.Deformation.Rigidity`.

Reference: H. Cartan, Les fonctions de deux variables complexes et le problème de la représentation
analytique, 1931, Thm VII; cf. Bochner, Montgomery 1946; Faltings, Arithmetic varieties and
rigidity, 1984; Peters, Rigidity of spreadings and fields of definition, 2017, Prop. 2.1.
-/

open Matrix Filter Set Metric Topology Complex SeveralVariables

/-- In a normed ring, `‖g ^ j - 1‖ ≤ 2 j ‖g - 1‖` as long as the right side is at most `1`. -/
theorem norm_pow_sub_one_le_mul {A} [NormedRing A] (g : A) {j : ℕ} (few : 2 * j * ‖g - 1‖ ≤ 1) :
    ‖g ^ j - 1‖ ≤ 2 * j * ‖g - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ] at few ⊢
    have previous : 2 * j * ‖g - 1‖ ≤ 1 := by linarith [norm_nonneg (g - 1)]
    rw [show g ^ (j + 1) - 1 = (g ^ j - 1) + (g ^ j - 1) * (g - 1) + (g - 1) by noncomm_ring]
    grw [norm_add₃_le, norm_mul_le, ih previous]
    nlinarith [norm_nonneg (g - 1)]

namespace HermitianDatum.Chart

variable {n : ℕ} {D : HermitianDatum n} (c : D.Chart) {W : Type} [Group W]
  (π : W →* Matrix (Fin n) (Fin n) ℝ) (r ρ : ℝ)
  (lift : W → (Fin D.dim → ℂ) → Fin D.dim → ℂ) (δ : W)

local notation:max w " ∗ " z:max => c.act (π w) z

/-- A local action close to the given one. The maps `lift w` form a second, local action by
holomorphic maps on the ball of radius `R` about `0`, within `ε` of the action `w ∗ z` in the chart;
the conditions concern the words `w` with `w ∗ 0` in the ball. An example is the conjugate of the
action by a holomorphic map near the identity. -/
structure IsNearAction (R ε : ℝ) : Prop where
  /-- Each map `lift w` is holomorphic on the ball. -/
  differentiableAt : ∀ {w z}, ‖w ∗ 0‖ < R → ‖z‖ < R → DifferentiableAt ℂ (lift w) z
  /-- On the ball `lift w z` is within `ε` of `w ∗ z`. -/
  norm_sub_le : ∀ {w z}, ‖w ∗ 0‖ < R → ‖z‖ < R → ‖lift w z - w ∗ z‖ ≤ ε
  /-- The maps compose as the words do; nothing is asked of the outer word `v`. -/
  mul : ∀ v {w z}, ‖w ∗ 0‖ < R → ‖z‖ < R → lift (v * w) z = lift v (lift w z)

/-- A local conjugacy between two actions: `Ψ` is holomorphic on the ball of radius `ρ` about `0`,
fixes `0` with a nonzero Jacobian determinant, and on this ball intertwines the action `w ∗ z` in
the chart with the maps `lift w` of a local action on the larger ball of radius `R`. -/
structure IsLocalConjugacy (R ρ : ℝ) (Ψ : (Fin D.dim → ℂ) → Fin D.dim → ℂ) : Prop where
  /-- The radius `ρ` is positive. -/
  zero_mem : (0 : Fin D.dim → ℂ) ∈ ball 0 ρ
  map_zero : Ψ 0 = 0
  det_fderiv_ne_zero : (fderiv ℂ Ψ 0).det ≠ 0
  analyticOnNhd : AnalyticOnNhd ℂ Ψ (ball 0 ρ)
  le : ρ ≤ R
  mapsTo : MapsTo Ψ (ball 0 ρ) (ball 0 R)
  /-- If `z` and `w ∗ z` lie in the small ball, then `lift w` takes `Ψ z` to `Ψ (w ∗ z)`. -/
  lift_apply : ∀ {w}, ∀ z ∈ ball 0 ρ, w ∗ z ∈ ball 0 ρ → lift w (Ψ z) = Ψ (w ∗ z)

/-- The matrices whose action in the chart is within `r / 2` of the multiplication by `a` on the
closed ball of radius `5 r`. Cauchy's estimate then applies on the ball of radius `3 r`, which holds
the points of norm less than `r` and their images. -/
def nearScalar (a : ℂ) := {g | ∀ z, ‖z‖ ≤ 5 * r → ‖c.act g z - a • z‖ ≤ r / 2}

/-- The hypotheses of the rigidity theorem, with the radii chosen. The members of the group `W`, the
*words*, act through `π` with dense orbits; `w ∗ z` denotes `c.act (π w) z`. The word `δ` stands in
for the rotations about `0`. The maps `lift w` form a
second, local action within `ρ / 4` of the first on the *large ball*, of radius `5 r` about `0`. The
two actions are shown to be conjugate on the *small ball*, of radius `ρ`; the factor `1 / 4` makes
the conjugacy invertible. An example is the conjugate of the action by a holomorphic map that fixes
`0` and is near the identity. -/
structure IsSmallPerturbation : Prop extends D.HasDenseOrbits π,
    c.IsNearAction π lift (5 * r) (ρ / 4) where
  /-- The word `δ` fixes `0`, and its powers approach all rotations about `0`. -/
  generates : D.GeneratesRotations (π δ)
  /-- The lift of `δ` fixes `0` too. -/
  fixes : lift δ 0 = 0
  /-- The closed large ball lies in the chart. -/
  mem_target : ∀ {z}, ‖z‖ ≤ 5 * r → z ∈ c.target
  /-- The small ball has positive radius. -/
  pos : 0 < ρ
  /-- The small ball has at most a tenth of the radius of the large one. -/
  le : ρ ≤ r / 2
  /-- The matrices near the rotation by `π / 2` about a point of the small ball act on the large
  ball within `r / 2` of the multiplication by `i`. -/
  quarter : ∀ {x}, ‖x‖ < ρ → c.nearScalar r I ∈ 𝓝 (D.rotation (Real.pi / 2) (c.point x))
  /-- A word that takes some point of the small ball into the small ball takes `0` into the large
  ball, so the conditions of `IsNearAction` apply to it. -/
  returns : ∀ {w x}, ‖x‖ < ρ → ‖w ∗ x‖ < ρ → ‖w ∗ 0‖ < 5 * r

variable {π r ρ lift δ} {a w : W} {x x' z : Fin D.dim → ℂ}

/-- If the automorphism `g` acts in the chart as the multiplication by `u`, the matrices near `g`
act on the ball of radius `5 r` within `r / 2` of this multiplication. -/
theorem nearScalar_mem_nhds (pos : 0 < r) (mem : ∀ {z}, ‖z‖ ≤ 5 * r → z ∈ c.target) {g u}
    (hg : D.IsRealAut g) (scalar : ∀ z ∈ c.target, c.act g z = u • z) : c.nearScalar r u ∈ 𝓝 g := by
  -- The ball is compact, and the action is continuous in the matrix and the point together.
  simp only [nearScalar, ← mem_closedBall_zero_iff (r := 5 * r)] at mem ⊢
  refine (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun z hz ↦ ?_
  have limit : Tendsto c.act.uncurry (𝓝 (g, z)) (𝓝 (u • z)) := by
    simpa only [scalar z (mem hz)] using c.tendsto_act hg (mem hz)
  exact (limit.sub (continuousAt_snd.tendsto.const_smul _)).norm.eventually_le_const (by simpa)

open scoped Matrix.Norms.Operator

theorem analyticOnNhd_rotation (t) :
    AnalyticOnNhd ℝ (D.rotation t <| c.point ·) c.target := fun x hx ↦
  (D.analyticAt_innerAut _).comp (c.isHolomorphicMap_point.analyticOnNhd x hx).fun_const_smul

/-- For points `x`, `x'` of a closed ball about `0` in the chart, the product of the rotations by
`t` about `x` and by `-t` about `x'` is within `K * dist x x'` of `1`, for a constant `K`. -/
theorem exists_norm_rotation_mul_sub_one_le (mem : ∀ {z}, ‖z‖ ≤ r → z ∈ c.target) (t) :
    ∃ K : NNReal, ∀ {x x'}, ‖x‖ ≤ r → ‖x'‖ ≤ r →
      ‖D.rotation t (c.point x) * D.rotation (-t) (c.point x') - 1‖ ≤ K * dist x x' := by
  -- The product `F` is analytic in the pair, so Lipschitz, and it is `1` on the diagonal.
  let F (q : _ × _) := D.rotation t (c.point q.1) * D.rotation (-t) (c.point q.2)
  have analytic : AnalyticOnNhd ℝ F (closedBall 0 r) := fun q hq ↦
    have ⟨fst, snd⟩ := norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 hq)
    ((c.analyticOnNhd_rotation _ _ (mem fst)).comp analyticAt_fst).mul
      ((c.analyticOnNhd_rotation _ _ (mem snd)).comp analyticAt_snd)
  obtain ⟨K, hK⟩ := analytic.contDiffOn_of_completeSpace.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall ..) (isCompact_closedBall ..)
  have diagonal (x) : F (x, x) = 1 := by simp [F, rotation, D.innerAut_neg_mul]
  exact ⟨K, fun {x x'} hx hx' ↦ by
    simpa [diagonal, dist_eq_norm, hx, hx'] using (hK.dist_le_mul (x, x') · (x', x'))⟩

namespace IsSmallPerturbation

variable {c} (S : c.IsSmallPerturbation π r ρ lift δ)
include S

theorem r_pos : 0 < r := by linarith [S.le, S.pos]

theorem lt (hx : ‖x‖ < ρ) : ‖x‖ < 5 * r := by linarith [S.le, S.pos]

theorem centre : ‖(0 : Fin D.dim → ℂ)‖ < ρ := by simp [S.pos]

/-- The given action is a small perturbation of itself. So each result on lifts applies to the
action too. -/
theorem self : c.IsSmallPerturbation π r ρ (c.act <| π ·) δ :=
  { S with
    differentiableAt _ hz :=
      (c.analyticOnNhd_act (S.isRealAut _) _ (S.mem_target hz.le)).differentiableAt
    norm_sub_le := by simp [S.pos.le, div_nonneg]
    mul _ w _ _ hz := by simp [c.act_mul (S.isRealAut w) (S.mem_target hz.le)]
    fixes := by simp [Chart.act, S.generates.mulVec_base] }

/-- A word that acts within `r / 2` of a scalar takes `0` into the large ball. -/
theorem returns_of_mem {u} (near : π a ∈ c.nearScalar r u) : ‖a ∗ 0‖ < 5 * r := by
  linarith [show ‖a ∗ 0‖ ≤ r / 2 by simpa using near 0 (S.lt S.centre).le, S.le, S.pos]

/-- Let the word `a` act within `r / 2` of the multiplication by `u` on the large ball. Then
`lift a` is within `r` of it there, since `ρ / 4 ≤ r / 2`. -/
theorem norm_lift_sub_le {u} (near : π a ∈ c.nearScalar r u) (hz : ‖z‖ < 5 * r) :
    ‖lift a z - u • z‖ ≤ r := by
  grw [norm_sub_le_norm_sub_add_norm_sub _ (a ∗ z), near z hz.le,
    S.norm_sub_le (S.returns_of_mem near) hz]
  linarith [S.le, S.pos]

/-- For such a word, `lift a` multiplies increments on the ball of radius `3 r` by `u`, up to half
their size. -/
theorem approximatesLinearOn {u} (near : π a ∈ c.nearScalar r u) :
    ApproximatesLinearOn (lift a) (u • 1 : _ →L[ℂ] _) (ball 0 (3 * r)) 2⁻¹ :=
  have holomorphic : DifferentiableOn ℂ (lift a) (ball 0 (5 * r)) := fun _ hz ↦
    (S.differentiableAt (S.returns_of_mem near) (mem_ball_zero_iff.1 hz)).differentiableWithinAt
  approximatesLinearOn_ball holomorphic (by simpa using fun _ ↦ S.norm_lift_sub_le near)
    (by linarith [S.r_pos]) (by linarith : r ≤ 2⁻¹ * (5 * r - 3 * r))

/-- If the matrix `π a` of `a ∈ W` is near `1`, then the perturbed map `lift a` is about as near the
identity: for a constant `C` it moves each point of the ball of radius `r` by at most `C ‖π a - 1‖`,
unless this bound is at least `r`. -/
theorem exists_min_norm_lift_sub_le :
    ∃ C ≥ 0, ∀ a z, ‖z‖ < r → min ‖lift a z - z‖ r ≤ C * ‖π a - 1‖ := by
  -- The matrices within `κ < 1` of `1` act almost trivially.
  have pos := S.r_pos
  have one : c.nearScalar r 1 ∈ 𝓝 1 :=
    c.nearScalar_mem_nhds pos S.mem_target isRealAut_one fun z hz ↦ by simp [c.act_one hz]
  obtain ⟨κ, κ_pos, κ_lt, subset⟩ : ∃ κ > 0, κ < 1 ∧ closedBall 1 κ ⊆ c.nearScalar r 1 :=
    ((eventually_lt_nhds one_pos).and (eventually_closedBall_subset one)).exists_gt
  -- Suppose that the length `d` of the step, cut off at `r`, exceeds the bound. Take the `n` with
  -- `n d ≤ 5 r < (n + 1) d`. Then the first `n` powers of `π a` are within `κ` of `1`.
  refine ⟨10 * r / κ, by positivity, fun a z hz ↦ le_of_not_gt fun long ↦ ?_⟩
  set d := min ‖lift a z - z‖ r
  have d_pos : 0 < d := long.trans_le' (by positivity)
  have d_le : d ≤ r := min_le_right ..
  let n := ⌊5 * r / d⌋₊
  have many : 5 * r < (n + 1) * d := (div_lt_iff₀ d_pos).1 (Nat.lt_floor_add_one _)
  have near (j) (hj : j ≤ n) : π (a ^ j) ∈ c.nearScalar r 1 := subset <| by
    have le : 2 * j * ‖π a - 1‖ ≤ κ := calc
      _ ≤ 2 * (5 * r / d) * (d / (10 * r / κ)) := by
        grw [hj, Nat.floor_le (by positivity), (le_div_iff₀' (by positivity)).2 long.le]
      _ = κ := by field
    grw [mem_closedBall_iff_norm, map_pow, norm_pow_sub_one_le_mul _ (le.trans κ_lt.le), le]
  have first : π a ∈ c.nearScalar r 1 := by
    simpa using near 1 (Nat.floor_pos.2 ((one_le_div d_pos).2 (by linarith)))
  -- Their lifts are near the identity, and at `z` they are the iterates of `lift a`. So Cartan's
  -- inequality on the ball of radius `3 r` gives `n d ≤ 4 r`.
  have moves {b} (near : π b ∈ c.nearScalar r 1) : ‖lift b z - z‖ ≤ r := by
    simpa using S.norm_lift_sub_le near (by linarith)
  have stays : lift a z ∈ ball 0 (3 * r) :=
    mem_ball_zero_iff.2 (by linarith [norm_le_insert' (lift a z) z, moves first])
  have iterate (j : ℕ) : lift (a ^ (j + 1)) z = lift (a ^ j) (lift a z) := by
    rw [pow_succ, S.mul _ (S.returns_of_mem first) (by linarith)]
  have few : n * d ≤ 2 * (r + r) := calc
    _ ≤ n * ‖lift a z - z‖ := by grw [show d ≤ _ from min_le_left ..]
    _ ≤ 2 * ‖lift (a ^ n) z - lift (a ^ 0) z‖ :=
      mul_norm_sub_le_of_approximatesLinearOn (f := (lift <| a ^ ·))
        (mem_ball_zero_iff.2 (by linarith)) stays iterate
        fun j hj ↦ by simpa using S.approximatesLinearOn (near j hj.le)
    _ ≤ _ := by simpa using norm_sub_le_of_le (moves (near n le_rfl)) (moves (near 0 n.zero_le))
  linarith

/-- The lifts compose at `0` as the words do, if `w ∗ 0` lies in the small ball. -/
theorem lift_mul_zero (v) (hw : ‖w ∗ 0‖ < ρ) : lift (v * w) 0 = lift v (lift w 0) :=
  S.mul v (S.lt hw) (S.lt S.centre)

/-- The lifts of the powers of `δ` fix `0`. -/
theorem lift_pow_zero (i : ℕ) : lift (δ ^ i) 0 = 0 := by
  have mul (v) : lift (v * δ) 0 = lift v 0 := by
    rw [S.lift_mul_zero v (by simp [S.self.fixes, S.pos]), S.fixes]
  induction i with
  | zero => rw [pow_zero, ← mul, one_mul, S.fixes]
  | succ i ih => rw [pow_succ, mul, ih]

/-- If `w ∗ 0` lies in the small ball, the lift of `w * δ ^ i * w⁻¹` fixes `lift w 0`. -/
theorem lift_conj (hw : ‖w ∗ 0‖ < ρ) (i : ℕ) : lift (w * δ ^ i * w⁻¹) (lift w 0) = lift w 0 := by
  rw [← S.lift_mul_zero _ hw, inv_mul_cancel_right,
    S.lift_mul_zero w (by simp [S.self.lift_pow_zero i, S.pos, -map_pow]), S.lift_pow_zero]

/-- Each rotation about `w ∗ 0` is a limit of the matrices of the words `w * δ ^ i * w⁻¹`. -/
theorem rotation_mem_closure (w t) :
    D.rotation t (c.point (w ∗ 0)) ∈ closure (range fun i : ℕ ↦ π (w * δ ^ i * w⁻¹)) := by
  -- The rotation is conjugate by `w` to that about `0`, a limit of powers of `π δ`.
  have conj : D.rotation t (π w *ᵥ D.base) = π w * D.rotation t D.base * π w⁻¹ := by
    rw [rotation, rotation, (S.isRealAut w).isHom.mul_innerAut]
    simp [mulVec_smul, mul_assoc, ← map_mul, -neg_smul]
  rw [c.point_act (S.isRealAut w) (mem_of_mem_nhds c.target_mem_nhds), point_zero, conj]
  exact map_mem_closure (f := (π w * · * π w⁻¹)) (by fun_prop) (S.generates.mem_closure t)
    (by simp)

/-- On the points of the orbit of `0` in the small ball, `lift w 0` is a Lipschitz function of
`w ∗ 0`. -/
theorem exists_dist_lift_zero_le : ∃ K, ∀ w w', ‖w ∗ 0‖ < ρ → ‖w' ∗ 0‖ < ρ →
    dist (lift w 0) (lift w' 0) ≤ K * dist (w ∗ 0) (w' ∗ 0) := by
  -- Let `R` and `R'` be opposite quarter turns about `w ∗ 0` and `w' ∗ 0`. Cartan's inequality
  -- bounds the distance of the lifted points by `‖R R' - 1‖`, which is Lipschitz in the two
  -- centres.
  obtain ⟨C, C_nonneg, cartan⟩ := S.exists_min_norm_lift_sub_le
  obtain ⟨K, hK⟩ := c.exists_norm_rotation_mul_sub_one_le S.mem_target (Real.pi / 2)
  have lt {w} (hw : ‖w ∗ 0‖ < ρ) : ‖lift w 0‖ < r := by
    linarith [norm_le_insert' (lift w 0) (w ∗ 0), S.norm_sub_le (S.lt hw) (S.lt S.centre), S.le,
      S.pos]
  refine ⟨2 * (C * K), fun w w' hw hw' ↦ ?_⟩
  set p := lift w 0
  set p' := lift w' 0
  let R := D.rotation (Real.pi / 2) (c.point (w ∗ 0))
  let R' := D.rotation (-(Real.pi / 2)) (c.point (w' ∗ 0))
  -- Let `a` act nearly as a quarter turn, and let the lifts of `a` and `b` fix `p` and `p'`. The
  -- lift of `a b` moves `p'` as that of `a` does, by at least half its distance from `p`.
  have words {a b} (near : π a ∈ c.nearScalar r I) (fixes : b ∗ (w' ∗ 0) = w' ∗ 0)
      (fixed : lift a p = p) (fixed' : lift b p' = p') :
      2⁻¹ * ‖p' - p‖ ≤ C * ‖π a * π b - 1‖ := by
    have pos := S.r_pos
    have close : ‖p' - p‖ ≤ r + r := norm_sub_le_of_le (lt hw').le (lt hw).le
    have moves : 2⁻¹ * ‖p' - p‖ ≤ ‖lift a p' - p'‖ :=
      (S.approximatesLinearOn near).le_norm_sub (mem_ball_zero_iff.2 (by linarith [lt hw]))
        (mem_ball_zero_iff.2 (by linarith [lt hw'])) fixed
    have same : lift (a * b) p' = lift a p' := by
      rw [S.mul a (S.returns hw' (by rwa [fixes])) (by linarith [lt hw']), fixed']
    calc 2⁻¹ * ‖p' - p‖ ≤ min ‖lift (a * b) p' - p'‖ r := le_min (by rwa [same]) (by linarith)
      _ ≤ C * ‖π (a * b) - 1‖ := cartan (a * b) p' (lt hw')
      _ = C * ‖π a * π b - 1‖ := by rw [map_mul]
  -- The conjugates of the powers of `δ` by `w` and `w'` are such words. Their matrices come
  -- arbitrarily near `R` and `R'`, so the bound holds for these too.
  have limit : 2⁻¹ * ‖p' - p‖ ≤ C * ‖R * R' - 1‖ := by
    have left : R ∈ closure (_ ∩ c.nearScalar r I) := Frequently.mem_closure <|
      (mem_closure_iff_frequently.1 (S.rotation_mem_closure w _)).and_eventually (S.quarter hw)
    refine (closure_Ici _).le (map_mem_closure₂ (f := (C * ‖· * · - 1‖)) (by fun_prop) left
      (S.rotation_mem_closure w' _) ?_)
    rintro _ ⟨⟨i, rfl⟩, near⟩ _ ⟨j, rfl⟩
    exact words near (S.self.lift_conj hw' j) (S.lift_conj hw i) (S.lift_conj hw' j)
  have centres : ‖R * R' - 1‖ ≤ K * dist (w ∗ 0) (w' ∗ 0) := hK (S.lt hw).le (S.lt hw').le
  calc dist p p' ≤ 2 * (C * ‖R * R' - 1‖) := by linarith [dist_eq_norm' p p']
    _ ≤ 2 * (C * K) * dist (w ∗ 0) (w' ∗ 0) := by grw [centres, mul_assoc 2, mul_assoc C]

/-- There is a Lipschitz map `Ψ` of `ℂ^N` with `Ψ (w ∗ 0) = lift w 0` whenever `w ∗ 0` lies in the
small ball. It is the conjugacy between the two actions. -/
theorem exists_lipschitzWith :
    ∃ Ψ K, LipschitzWith K Ψ ∧ ∀ {w}, ‖w ∗ 0‖ < ρ → Ψ (w ∗ 0) = lift w 0 := by
  -- Choose a word `ω x` for each point `x` of the orbit, and extend `x ↦ lift (ω x) 0`.
  obtain ⟨K, apart⟩ := S.exists_dist_lift_zero_le
  choose! ω hω using fun x (hx : ∃ w, w ∗ 0 = x) ↦ hx
  have lipschitz : LipschitzOnWith K.toNNReal (fun x ↦ lift (ω x) 0)
      {x | (∃ w, w ∗ 0 = x) ∧ ‖x‖ < ρ} := .of_dist_le' fun x hx x' hx' ↦ by
    simpa [hω, hx.out, hx'.out] using apart (ω x) (ω x')
  obtain ⟨Ψ, hΨ, eq⟩ := lipschitz.extend_finite_dimension
  refine ⟨Ψ, _, hΨ, fun {w} hw ↦ ?_⟩
  -- By the Lipschitz bound, words with the same `w ∗ 0` have the same `lift w 0`.
  have same : lift (ω (w ∗ 0)) 0 = lift w 0 := by simpa [hω, hw] using apart (ω (w ∗ 0)) w
  rw [← same, ← eq ⟨⟨w, rfl⟩, hw⟩]

/-- **Montel's theorem** for lifts. Let the words `a w` take `0` into the ball of radius `5 r`.
Along an ultrafilter their lifts tend to a holomorphic map `φ` on this ball, in the strong sense
that `lift (a w) (p w)` tends to `φ z` if `p w` tends to `z`. -/
theorem exists_tendsto_lift {𝒰 : Ultrafilter W} (a : W → W)
    (returns : ∀ᶠ w in 𝒰, ‖(a w) ∗ 0‖ < 5 * r) : ∃ φ, ∀ {z}, ‖z‖ < 5 * r → DifferentiableAt ℂ φ z ∧
      ∀ {p}, Tendsto p 𝒰 (𝓝 z) → Tendsto (fun w ↦ lift (a w) (p w)) 𝒰 (𝓝 (φ z)) := by
  -- The lifts stay within `ρ / 4` of the bounded domain, so they are uniformly bounded on the ball
  -- `U`.
  obtain ⟨M, le⟩ := c.isBounded_target.exists_norm_le
  have norm_le {w z} (hw : ‖w ∗ 0‖ < 5 * r) (hz : ‖z‖ < 5 * r) : ‖lift w z‖ ≤ M + ρ / 4 := by
    grw [norm_le_insert' _ (w ∗ z), S.norm_sub_le hw hz,
      le _ (c.act_mem (S.isRealAut w) (S.mem_target hz.le))]
  let U := {z : Fin D.dim → ℂ | ‖z‖ < 5 * r}
  have isOpen : IsOpen U := isOpen_lt continuous_norm continuous_const
  have bounded (z) (hz : z ∈ U) : IsLocallyBoundedFamily (lift ∘ a) 𝒰 z := by
    refine ⟨U, isOpen.mem_nhds hz, M + ρ / 4, returns.mono fun w hw ↦ ?_⟩
    exact ⟨fun z hz ↦ (S.differentiableAt hw hz).differentiableWithinAt, fun z ↦ norm_le hw⟩
  obtain ⟨φ, hφ, limit⟩ := exists_analyticOnNhd_tendstoLocallyUniformlyOn bounded
  -- The convergence is locally uniform and `φ` is continuous.
  exact ⟨φ, fun {z} hz ↦ ⟨(hφ z hz).differentiableAt, fun hp ↦ limit.tendsto_comp
    (hφ z hz).continuousAt.continuousWithinAt hz (by rwa [isOpen.nhdsWithin_eq hz])⟩⟩

/-- As orbits are dense, for `x` and `x'` in the small ball `w ∗ x` tends to `x'` along some
ultrafilter of words. -/
theorem exists_tendsto_act (hx : ‖x‖ < ρ) (hx' : ‖x'‖ < ρ) :
    ∃ 𝒰 : Ultrafilter W, Tendsto (fun w ↦ w ∗ x) 𝒰 (𝓝 x') :=
  have cluster : MapClusterPt x' ⊤ fun w ↦ w ∗ x := by
    rw [MapClusterPt, Filter.map_top, ← mem_closure_iff_clusterPt]
    exact c.target_subset_closure S.1 (S.mem_target (S.lt hx).le) (S.mem_target (S.lt hx').le)
  (mapClusterPt_iff_ultrafilter.1 cluster).imp fun _ ↦ And.right

variable {Ψ : (Fin D.dim → ℂ) → Fin D.dim → ℂ} (hΨ : Continuous Ψ)
  (orbit : ∀ {w}, ‖c.act (π w) 0‖ < ρ → Ψ (c.act (π w) 0) = lift w 0)
  (hx : ‖x‖ < ρ)
include orbit

/-- An extension `Ψ` of `w ∗ 0 ↦ lift w 0` fixes `0`, as `δ` does so in both actions. -/
theorem apply_zero : Ψ 0 = 0 := by simpa [S.self.fixes, S.fixes, S.pos] using orbit (w := δ)

include hΨ hx

/-- A continuous extension `Ψ` of `w ∗ 0 ↦ lift w 0` is within `ρ / 4` of the identity on the
small ball. -/
theorem norm_apply_sub_le : ‖Ψ x - x‖ ≤ ρ / 4 := by
  obtain ⟨𝒰, limit⟩ := S.exists_tendsto_act S.centre hx
  exact le_of_tendsto (((hΨ.tendsto x).comp limit).sub limit).norm <|
    (limit.norm.eventually_lt_const hx).mono fun w hw ↦ by
      simpa [orbit hw] using S.norm_sub_le (S.lt hw) (S.lt S.centre)

theorem norm_apply_lt : ‖Ψ x‖ < 5 * r := by
  linarith [norm_sub_norm_le (Ψ x) x, S.norm_apply_sub_le hΨ orbit hx, S.le, S.pos]

/-- A continuous extension `Ψ` of `v ∗ 0 ↦ lift v 0` intertwines the two actions at all points `x`
with `x` and `w ∗ x` in the small ball, since it does so on the dense orbit of `0`. -/
theorem lift_apply_eq_apply_act (hwx : ‖w ∗ x‖ < ρ) : lift w (Ψ x) = Ψ (w ∗ x) := by
  have left : ContinuousAt (lift w) (Ψ x) :=
    (S.differentiableAt (S.returns hx hwx) (S.norm_apply_lt hΨ orbit hx)).continuousAt
  have right : ContinuousAt (w ∗ ·) x :=
    (S.self.differentiableAt (S.returns hx hwx) (S.lt hx)).continuousAt
  refine c.eq_of_eventually_orbit S.1 (S.mem_target (S.lt hx).le) (left.comp hΨ.continuousAt)
    (hΨ.continuousAt.comp right) ?_
  filter_upwards [tendsto_norm.eventually_lt_const hx, right.norm.eventually_lt_const hwx]
    with _ hv hwv v rfl
  -- At the point `v ∗ 0` both sides are `lift (w * v) 0`.
  simp only [Function.comp, ← S.self.lift_mul_zero w hv] at hwv ⊢
  rw [orbit hv, orbit hwv, S.lift_mul_zero w hv]

/-- If a continuous extension `Ψ` of `w ∗ 0 ↦ lift w 0` is differentiable, in the real or the
complex sense, at one point `x'` of the small ball, then it is so at every point `x` of the small
ball. -/
theorem differentiableAt_of_differentiableAt {𝕜} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (hx' : ‖x'‖ < ρ) (start : DifferentiableAt 𝕜 Ψ x') : DifferentiableAt 𝕜 Ψ x := by
  -- Let `w ∗ x` tend to `x'`. By Montel's theorem the words `w` and the lifts of their inverses
  -- have holomorphic limits `g` and `φ`, and `Ψ = φ ∘ Ψ ∘ g` near `x`.
  obtain ⟨𝒰, limit⟩ := S.exists_tendsto_act hx hx'
  have returns := limit.norm.eventually_lt_const hx'
  have back (w) {z} (hz : ‖z‖ < ρ) : w⁻¹ ∗ (w ∗ z) = z := by
    simp [← c.act_mul (S.isRealAut w), ← map_mul, c.act_one, S.mem_target (S.lt hz).le]
  choose g hg g_lim using S.self.exists_tendsto_lift id
    (returns.mono fun w ↦ S.returns hx)
  choose φ hφ φ_lim using S.exists_tendsto_lift (·⁻¹)
    (returns.mono fun w hw ↦ S.returns hw (by rwa [back w hx]))
  replace g_lim {z} (hz : ‖z‖ < ρ) : Tendsto (fun w ↦ w ∗ z) 𝒰 (𝓝 (g z)) :=
    g_lim (S.lt hz) tendsto_const_nhds
  obtain rfl : g x = x' := tendsto_nhds_unique (g_lim hx) limit
  have factor {z} (hz : ‖z‖ < ρ) (hgz : ‖g z‖ < ρ) : Ψ z = φ (Ψ (g z)) := by
    have eq : ∀ᶠ w in 𝒰, Ψ z = lift w⁻¹ (Ψ (w ∗ z)) := by
      filter_upwards [(g_lim hz).norm.eventually_lt_const hgz] with w hw
      rw [S.lift_apply_eq_apply_act hΨ orbit hw (by rwa [back w hz]), back w hz]
    exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (φ_lim (S.norm_apply_lt hΨ orbit hgz) ((hΨ.tendsto _).comp (g_lim hz))) eq
  specialize hg (S.lt hx)
  refine (((hφ (S.norm_apply_lt hΨ orbit hx')).restrictScalars 𝕜).comp x
    (start.comp x (hg.restrictScalars 𝕜))).congr_of_eventuallyEq ?_
  filter_upwards [tendsto_norm.eventually_lt_const hx, hg.continuousAt.norm.eventually_lt_const hx']
    with z using factor

omit hΨ hx in
/-- A Lipschitz extension `Ψ` of `w ∗ 0 ↦ lift w 0` is holomorphic on the small ball. -/
theorem differentiableOn_of_lipschitzWith {K} (lipschitz : LipschitzWith K Ψ) :
    DifferentiableOn ℂ Ψ (ball 0 ρ) := by
  -- By Rademacher's theorem `Ψ` is real differentiable somewhere, hence at `0`.
  have hΨ := lipschitz.continuous
  have small := tendsto_norm.eventually_lt_const S.centre
  obtain ⟨y, real : DifferentiableAt ℝ Ψ y, hy⟩ := (MeasureTheory.Measure.dense_of_ae
    (lipschitz.ae_differentiableAt (μ := MeasureTheory.volume))).inter_nhds_nonempty small
  replace real := S.differentiableAt_of_differentiableAt hΨ orbit S.centre hy real
  -- Take a power `a` of `δ` that is near the quarter turn about `0`.
  obtain ⟨i, near⟩ : ∃ i : ℕ, π (δ ^ i) ∈ c.nearScalar r I := by
    simpa using mem_closure_iff_nhds'.1 (S.generates.mem_closure _) _
      (by simpa using S.quarter S.centre)
  set a := δ ^ i
  have fixes : a ∗ 0 = 0 := S.self.lift_pow_zero i
  -- In both actions its derivative at `0` is within `1 / 2` of the multiplication by `i`.
  have turn {lift} (S : c.IsSmallPerturbation π r ρ lift δ) :
      ∃ A, HasFDerivAt (lift a) A 0 ∧ ‖A - I • 1‖ ≤ 2⁻¹ :=
    have holomorphic := S.differentiableAt (S.returns_of_mem near) (S.lt S.centre)
    ⟨_, holomorphic.hasFDerivAt, (S.approximatesLinearOn near).norm_fderiv_sub_le_of_mem_nhds
      (ball_mem_nhds 0 (by linarith [S.r_pos])) holomorphic⟩
  obtain ⟨A, hA, A_le⟩ := turn S.self
  obtain ⟨B, hB, B_le⟩ := turn S
  -- The map `Ψ` carries `a` into its lift, so is complex differentiable at `0`, hence everywhere.
  have stays : ∀ᶠ z in 𝓝 0, ‖a ∗ z‖ < ρ := hA.continuousAt (by rwa [fixes])
  have commutes : Ψ ∘ c.act (π a) =ᶠ[𝓝 0] lift a ∘ Ψ := by
    filter_upwards [small, stays] with z hz hz'
      using (S.lift_apply_eq_apply_act hΨ orbit hz hz').symm
  have complex : DifferentiableAt ℂ Ψ 0 :=
    real.complex_of_comp_eq hA (by rwa [S.apply_zero orbit]) A_le B_le fixes commutes
  exact fun x hx ↦ (S.differentiableAt_of_differentiableAt hΨ orbit (mem_ball_zero_iff.1 hx)
    S.centre complex).differentiableWithinAt

end IsSmallPerturbation

/-- **Near actions are conjugate.** Let `W` act with dense orbits, let the powers of `π δ` approach
the rotations about the base point, and let the closed ball of radius `R` lie in the chart. There is
`ε > 0` such that every local holomorphic action `lift` on the ball within `ε` of the given one,
with `lift δ 0 = 0`, is conjugate to it on some ball about `0`, by a holomorphic map that fixes `0`
and has an invertible derivative there. -/
theorem exists_isLocalConjugacy (dense : D.HasDenseOrbits π) (hδ : D.GeneratesRotations (π δ))
    {R} (R_pos : 0 < R) (mem_target : ∀ {z}, ‖z‖ ≤ R → z ∈ c.target) : ∃ ε > 0, ∀ lift,
      c.IsNearAction π lift R ε → lift δ 0 = 0 →
        ∃ ρ Ψ, c.IsLocalConjugacy π lift R ρ Ψ := by
  -- Write `R = 5 r`, and choose the radius `ρ = 4 ε` of the small ball so that the lifts form a
  -- small perturbation. Two of its conditions hold at all points near `0`, so on a small ball.
  obtain ⟨r, rfl⟩ : ∃ r, R = 5 * r := ⟨R / 5, by ring⟩
  have r_pos : 0 < r := by linarith
  have quarter : ∀ᶠ x in 𝓝 0, c.nearScalar r I ∈ 𝓝 (D.rotation (Real.pi / 2) (c.point x)) := by
    have at_zero : c.nearScalar r I ∈ 𝓝 (D.rotation (Real.pi / 2) (c.point 0)) := by
      refine c.nearScalar_mem_nhds r_pos mem_target (isRealAut_rotation ..) fun z hz ↦ ?_
      simpa using c.act_rotation (Real.pi / 2) hz
    have continuous : ContinuousAt (D.rotation (Real.pi / 2) <| c.point ·) 0 :=
      (c.analyticOnNhd_rotation _ 0 (mem_of_mem_nhds c.target_mem_nhds)).continuousAt
    exact continuous.eventually (eventually_mem_nhds_iff.2 at_zero)
  obtain ⟨ρ, pos, lt, small⟩ := ((eventually_lt_nhds (half_pos r_pos)).and
    (eventually_ball_subset (quarter.and (c.eventually_norm_act_sub_lt r_pos)))).exists_gt
  refine ⟨ρ / 4, by positivity, fun lift near lift_δ ↦ ?_⟩
  have S : c.IsSmallPerturbation π r ρ lift δ :=
    { dense, near with
      mem_target, pos
      generates := hδ
      fixes := lift_δ
      le := lt.le
      quarter hx := (small (mem_ball_zero_iff.2 hx)).1
      returns {w x} hx hw := by
        have close : ‖w ∗ x - w ∗ 0‖ < r := (small (mem_ball_zero_iff.2 hx)).2 (dense.isRealAut w)
        linarith [norm_le_insert (w ∗ x) (w ∗ 0)] }
  -- Take the Lipschitz extension `Ψ` of `w ∗ 0 ↦ lift w 0`.
  obtain ⟨Ψ, K, lipschitz, orbit⟩ := S.exists_lipschitzWith
  have hΨ := lipschitz.continuous
  have holomorphic : DifferentiableOn ℂ Ψ (ball 0 ρ) :=
    S.differentiableOn_of_lipschitzWith orbit lipschitz
  -- It is within `ρ / 4` of the identity, so its derivative at `0` is invertible.
  have near : ApproximatesLinearOn Ψ (1 : _ →L[ℂ] _) (ball 0 (ρ / 2)) 2⁻¹ :=
    approximatesLinearOn_ball holomorphic (fun x ↦ by simpa using S.norm_apply_sub_le hΨ orbit)
      (half_lt_self pos) (by norm_num [field])
  have unit : IsUnit (fderiv ℂ Ψ 0) := near.isUnit_fderiv (ball_mem_nhds 0 (half_pos pos))
    (holomorphic.differentiableAt (ball_mem_nhds 0 pos)) two_inv_lt_one
  exact ⟨ρ, Ψ, {
    map_zero := S.apply_zero orbit
    zero_mem := mem_ball_self pos
    det_fderiv_ne_zero :=
      ((unit.map ContinuousLinearMap.toLinearMapRingHom).map LinearMap.det).ne_zero
    analyticOnNhd := holomorphic.analyticOnNhd_of_finiteDimensional isOpen_ball
    le := by linarith
    mapsTo z := by simpa using S.norm_apply_lt hΨ orbit
    lift_apply z := by simpa using S.lift_apply_eq_apply_act hΨ orbit }⟩

end HermitianDatum.Chart

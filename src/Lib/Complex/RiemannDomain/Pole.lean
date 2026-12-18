import Lib.Complex.RiemannDomain.Plurisubharmonic

/-!
# Logarithmic poles

This file makes a logarithmic pole on a plurisubharmonic function `w` on a Hausdorff Riemann domain
of finite dimension, by a local change that keeps it plurisubharmonic. Let `w` be within `1` of a
function `Q` whose Levi form is at least `‖L v‖²`. On the ellipsoid `t ≤ 3`, where
`t = ‖L (ξ - y)‖`, trade `t²` for `log t` and join the result to `w` by a maximum
(`Plurisubharmonic.exists_isLogPole`). So at a point where `w` has an expansion of the second order
with a positive definite Levi form, `j² w` has for large `j` room for a pole (`HasRoomForPole`) over
the ellipsoid of its Levi form, shrunk by `j` (`Plurisubharmonic.eventually_hasRoomForPole`).
`Lib.BDivisor.Mass` turns poles into a lower bound for a volume.

Reference: Demailly, Singular hermitian metrics on positive line bundles, 1992, §6.
-/

open Asymptotics Filter Metric NNReal Real Set Topology SeveralVariables

namespace RiemannDomain

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : RiemannDomain X E} {w w' : X → EReal} {β : X → ℝ} {x : X} {t : ℕ} {U N : Set X}

variable (p β x) in
/-- The function `log |β|` is a logarithmic pole at `x`. Only upper bounds are asked: `β` is
bounded, and `O(‖p z - p x‖)` near `x`. The model is
`β z = min (C ‖p z - p x‖) 1` on a ball about `x`, and `1` elsewhere. The support of the pole is
`mulTSupport β`, the closure of the set where `β ≠ 1`. -/
structure IsLogPole : Prop where
  bounded : β =O[⊤] fun _ ↦ (1 : ℝ)
  /-- The function `β` has a zero of order at least one at `x`. -/
  isBigO : β =O[𝓝 x] (p · - p x)

variable (p w t U) in
/-- The function `w` has room for a pole of order `t` in `U`: at each point `x` near some point of
`U` it is not `-∞`, and it is plurisubharmonic once `t` times a suitable logarithmic pole at `x`
with support in `U` is added. For example, `|z|²` has room for a pole of order `1` in the ball of
radius `4`. -/
def HasRoomForPole : Prop := ∃ x₀ ∈ U, ∀ᶠ x in 𝓝 x₀, w x ≠ ⊥ ∧ ∃ β, p.IsLogPole β x ∧
  mulTSupport β ⊆ U ∧ p.Plurisubharmonic fun z ↦ w z + t * ENNReal.log ‖β z‖ₑ

/-- Adding a multiple of `log |β|` changes nothing near a point off the support of the pole. -/
theorem eventuallyEq_add_log (off : x ∉ mulTSupport β) :
    w =ᶠ[𝓝 x] fun z ↦ w z + t * ENNReal.log ‖β z‖ₑ :=
  (notMem_mulTSupport_iff_eventuallyEq.1 off).mono (by simp +contextual)

/-- Multiplying the function by `m` multiplies the order of the pole by `m`. -/
theorem HasRoomForPole.nsmul (h : p.HasRoomForPole w t U) (m : ℕ) :
    p.HasRoomForPole (m * w ·) (m * t) U := by
  obtain ⟨x₀, mem, room⟩ := h
  refine ⟨x₀, mem, room.mono fun x ⟨finite, β, pole, support, psh⟩ ↦
    ⟨by simp [EReal.mul_eq_bot, finite], β, pole, support, ?_⟩⟩
  simpa [EReal.left_distrib_of_nonneg_of_ne_top, mul_assoc] using psh.const_mul m.cast_nonneg

/-- If `w` has room for a pole in `U`, so has each plurisubharmonic `w'` that agrees with `w` near
the points of `U`. -/
theorem HasRoomForPole.congr (h : p.HasRoomForPole w t U) (hw' : p.Plurisubharmonic w')
    (same : ∀ z ∈ U, w =ᶠ[𝓝 z] w') : p.HasRoomForPole w' t U := by
  obtain ⟨x₀, mem, room⟩ := h
  refine ⟨x₀, mem, ?_⟩
  filter_upwards [room, same x₀ mem] with x ⟨finite, β, pole, support, psh⟩ eq
  refine ⟨eq.symm.trans_ne finite, β, pole, support, fun z ↦ ?_⟩
  -- Near each point the function is unchanged or the pole is zero.
  by_cases hz : z ∈ U
  · exact (psh z).congr (p.comp_sheet_congr ((same z hz).add .rfl))
  · exact (hw' z).congr (p.comp_sheet_congr (eventuallyEq_add_log (notMem_subset support hz)))

variable [ProperSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (hw : p.Plurisubharmonic w) {L : E →L[ℂ] F} {Q V : E → ℝ} (hQ : ContDiff ℝ 2 Q)
  (levi : ∀ ξ v, ‖L v‖ ^ 2 ≤ leviFormDiag Q ξ v)
include hw hQ levi

/-- **Creating a logarithmic pole.** Let `w` be plurisubharmonic on the Riemann domain `p`. On a
closed set `N` let `w = V ∘ p` for a real function `V` within `1` of a `C²` function `Q` whose Levi
form is at least `‖L v‖²`, with `L` linear. Let `x ∈ N`, and let the points of `N` over the
ellipsoid `‖L (ξ - p x)‖ ≤ 3` be interior. Then `w + log |β|` is plurisubharmonic for some
logarithmic pole at `x` (`IsLogPole`) with support in `N`. -/
theorem Plurisubharmonic.exists_isLogPole (hN : IsClosed N) (hx : x ∈ N)
    (interior : ∀ z ∈ N, ‖L (p z - p x)‖ ≤ 3 → N ∈ 𝓝 z)
    (eq : ∀ z ∈ N, w z = V (p z)) (close : ∀ z ∈ N, |V (p z) - Q (p z)| ≤ 1) :
    ∃ β, p.IsLogPole β x ∧ mulTSupport β ⊆ N ∧
      p.Plurisubharmonic fun z ↦ w z + ENNReal.log ‖β z‖ₑ := by
  -- Let `t = ‖L (ξ - p x)‖`, `u = Q + 5 - t²` and `h = t exp a`, where `a = u - V`.
  let t (z) := ‖L (p z - p x)‖
  have ht : Continuous t := (L.continuous.comp (p.continuous.sub continuous_const)).norm
  let u (ξ) := Q ξ + 5 - ‖L (ξ - p x)‖ ^ 2
  let a (z) := u (p z) - V (p z)
  have ha (z) (hz : z ∈ N) : 4 - t z ^ 2 ≤ a z ∧ a z ≤ 6 - t z ^ 2 := by
    unfold a u
    constructor <;> linarith [abs_le.1 (close z hz)]
  let h (z) := exp (a z) * t z
  -- On `N` take `β = max h (min t 1)`. It is `1` off the part `S` where `t ≤ 3`, and at most
  -- `e⁶ t`.
  let β := N.mulIndicator fun z ↦ max (h z) (min (t z) 1)
  let S := N ∩ {z | t z ≤ 3}
  have closed : IsClosed S := hN.inter (isClosed_le ht continuous_const)
  have far (z) (off : z ∉ S) : β z = 1 := mulIndicator_apply_eq_one.2 fun hz ↦ by
    have large : 3 < t z := not_le.1 fun le ↦ off ⟨hz, le⟩
    have small := calc h z
      _ ≤ exp (a z + t z) := by grw [exp_add, ← add_one_le_exp (t z), ← lt_add_one (t z)]
      _ ≤ 1 := exp_le_one_iff.2 (by nlinarith [ha z hz])
    rw [min_eq_right (by linarith), max_eq_right small]
  have β_le (z) (hz : z ∈ N) : |β z| ≤ exp 6 * t z := by
    have a_le : a z ≤ 6 := by linarith [ha z hz, sq_nonneg (t z)]
    grw [show β z = _ from mulIndicator_of_mem hz _, abs_of_nonneg (by positivity), min_le_left]
    exact max_le (by grw [← a_le]) (by grw [← one_le_exp (by norm_num), one_mul])
  have bounded (z) : |β z| ≤ exp 6 * 3 := by
    by_cases hz : z ∈ S
    · grw [β_le z hz.1, show t z ≤ 3 from hz.2]
    · linarith [(congrArg abs (far z hz)).trans abs_one, add_one_le_exp 6]
  have small : β =O[𝓝 x] t := .of_bound (exp 6) <|
    eventually_of_mem (interior x hx (by simp)) fun z hz ↦ by simpa [t] using β_le z hz
  have pole : p.IsLogPole β x :=
    ⟨.of_bound _ (by simpa), small.trans (L.isBigO_comp ..).norm_left⟩
  have support : mulTSupport β ⊆ N := closure_minimal mulSupport_mulIndicator_subset hN
  -- Near each point `z` the function `w + log β` is `w`, `g = w + log h` or the larger of the two.
  refine ⟨β, pole, support, fun z ↦ ?_⟩
  suffices ∃ f, PlurisubharmonicAt (f ∘ p.sheet z) (p z) ∧
      ∀ᶠ y in 𝓝 z, f y = w y + ENNReal.log ‖β y‖ₑ from
    this.elim fun f ⟨psh, same⟩ ↦ psh.congr (p.comp_sheet_congr same)
  obtain off | mem := em' (z ∈ S)
  · exact ⟨w, hw z, eventually_of_mem (closed.compl_mem_nhds off) fun y hy ↦ by simp [far y hy]⟩
  -- On `N` we have `g = u + log t`, where `u` is plurisubharmonic.
  have analytic : AnalyticAt ℂ (L <| · - p x) (p z) := (L.analyticAt _).comp (by fun_prop)
  have square : ContDiffAt ℝ 2 (‖L <| · - p x‖ ^ 2) (p z) :=
    (analytic.contDiffAt.restrict_scalars ℝ).norm_sq ℂ
  have hu : PlurisubharmonicAt (u ·) (p z) := plurisubharmonicAt_coe (by fun_prop) fun v ↦ by
    simpa (disch := fun_prop) only [u, leviFormDiag_sub, leviFormDiag_add_const, sub_nonneg,
      leviFormDiag_norm_sq analytic, fderiv_comp_sub, L.fderiv] using levi (p z) v
  let g (y) := u (p y) + ENNReal.log ‖L (p y - p x)‖ₑ
  have hg : PlurisubharmonicAt (g ∘ p.sheet z) (p z) :=
    (hu.add_log_enorm analytic).congr (p.comp_comp_sheet _ z).symm
  have g_eq : ∀ᶠ y in 𝓝 z, y ∈ N ∧ g y = w y + ENNReal.log ‖h y‖ₑ :=
    eventually_of_mem (interior z mem.1 mem.2) fun y hy ↦ ⟨hy, by
      have sum : u (p y) = V (p y) + a y := by simp [a]
      simp [g, h, t, sum, eq y hy, add_assoc, ENNReal.log_mul_add, ENNReal.log_enorm_of_ne_zero]⟩
  obtain lt | le := lt_or_ge (t z) 2
  · -- For `t < 2` we have `h ≥ t`, so `β = h`.
    refine ⟨g, hg, ?_⟩
    filter_upwards [g_eq, (ht.tendsto z).eventually_lt_const lt] with y ⟨hy, g_eq⟩ lt
    have nonneg : 0 ≤ t y := norm_nonneg _
    have le : t y ≤ h y := le_mul_of_one_le_left nonneg (one_le_exp (by nlinarith [ha y hy]))
    simp [g_eq, β, hy, le]
  · -- For `t ≥ 1` we have `β = max h 1`.
    refine ⟨fun y ↦ max (g y) (w y), hg.max (hw z), ?_⟩
    filter_upwards [g_eq, (ht.tendsto z).eventually_const_le (one_lt_two.trans_le le)]
      with y ⟨hy, g_eq⟩ le
    have nonneg : 0 ≤ h y := by positivity
    simp [g_eq, β, hy, le, eNorm_eq_ofReal, nonneg, ENNReal.ofReal_max, add_max,
      ENNReal.log_monotone.map_max]

variable [T2Space X]

/-- Let the sheet through `x` be defined on a compact set `A` that contains the ellipsoid
`‖L (ξ - p x)‖ < 4`. Let `w` be plurisubharmonic, with `w = V ∘ p` on the image of `A`, where on
`A` the real function `V` is within `1` of a `C²` function `Q` whose Levi form is at least `‖L v‖²`.
Then `w` has room for a pole of order `1` over `A` (`HasRoomForPole`): at each point near some point
over `A`, a logarithmic pole with support over `A` can be added to `w`. -/
theorem Plurisubharmonic.hasRoomForPole {A} (hA : IsCompact A) (source : A ⊆ (p.sheet x).source)
    (ellipsoid : ∀ ξ, ‖L (ξ - p x)‖ < 4 → ξ ∈ A)
    (eq : ∀ y ∈ p.sheet x '' A, w y = V (p y)) (close : ∀ ξ ∈ A, |V ξ - Q ξ| ≤ 1) :
    p.HasRoomForPole w 1 (p ⁻¹' A) := by
  -- The image `N` of `A` is closed, and its points over the ellipsoid are interior.
  have hs := (p.isSectionOn_sheet x).mono source
  set N := p.sheet x '' A
  have closed : IsClosed N := (hA.image_of_continuousOn hs.1).isClosed
  have isOpen (r) : IsOpen {ξ | ‖L (ξ - p x)‖ < r} := isOpen_lt (by fun_prop) continuous_const
  have interior : ∀ y ∈ N, ‖L (p y - p x)‖ < 4 → N ∈ 𝓝 y := by
    rintro _ ⟨ξ, hξ, rfl⟩ lt
    rw [hs.2 ξ hξ] at lt
    exact (p.sheet x).image_mem_nhds (source hξ)
      (mem_of_superset ((isOpen 4).mem_nhds lt) ellipsoid)
  have above : N ⊆ p ⁻¹' A := image_subset_iff.2 fun ξ hξ ↦ by simpa [hs.2 ξ hξ]
  -- Create the pole at a point `z ∈ N` with `‖L (p z - p x)‖ < 1`.
  have mem : x ∈ N := ⟨p x, ellipsoid _ (by simp), by simp⟩
  have near : ∀ᶠ z in 𝓝 x, ‖L (p z - p x)‖ < 1 :=
    ((isOpen 1).preimage p.continuous).mem_nhds (by simp)
  refine ⟨x, above mem, ?_⟩
  filter_upwards [interior x mem (by simp), near] with z hz short
  have triangle (y) : ‖L (p y - p x)‖ ≤ ‖L (p y - p z)‖ + ‖L (p z - p x)‖ := by
    grw [← norm_add_le, ← map_add, sub_add_sub_cancel]
  obtain ⟨β, pole, support : mulTSupport β ⊆ N, psh⟩ := hw.exists_isLogPole hQ levi closed hz
    (fun y hy le ↦ interior y hy (by linarith [triangle y])) eq fun y hy ↦ close _ (above hy)
  exact ⟨by simp [eq z hz], β, pole, support.trans above, by simpa using psh⟩

open scoped Pointwise in
/-- **An expansion of the second order gives room for poles.** Let `w` be plurisubharmonic. Near a
point `x` with `p x = z` let `w = V ∘ p` be real, and let `V - Q = o(‖ξ - z‖²)` for a `C²` function
`Q`. Let the Levi form of `Q` be at least `‖L v‖²`,
and let the compact set `K` contain the ellipsoid `‖L v‖ < 4`. For large `j`, logarithmic poles with
support over `z + K / j` can be added to `j² w` (`HasRoomForPole`). -/
theorem Plurisubharmonic.eventually_hasRoomForPole {K : Set E} (hK : IsCompact K)
    (ellipsoid : ∀ v, ‖L v‖ < 4 → v ∈ K) (small : (V - Q) =o[𝓝 (p x)] (‖· - p x‖ ^ 2))
    (eq : ∀ᶠ y in 𝓝 x, w y = V (p y)) :
    ∀ᶠ j : ℕ in atTop,
      p.HasRoomForPole ((j ^ 2 : ℕ) * w ·) 1 (p ⁻¹' (p x +ᵥ (j : ℝ)⁻¹ • K)) := by
  -- The set `A = z + K / j` lies in the ball of radius `R / j`. On it the sheet `s` through `x` is
  -- defined, and `j² |V - Q| ≤ 1`.
  set z := p x
  let s := p.sheet x
  obtain ⟨R, hR, K_le⟩ := hK.isBounded.subset_ball_lt 0 0
  have near : ∀ᶠ ξ in 𝓝 z,
      ξ ∈ s.source ∧ w (s ξ) = V (p (s ξ)) ∧ |V ξ - Q ξ| ≤ (R ^ 2)⁻¹ * ‖ξ - z‖ ^ 2 :=
    .and (p.sheet_source_mem_nhds x) <| (p.eventually_nhds_iff_eventually_sheet.1 eq).and
      (by simpa using small.def (c := (R ^ 2)⁻¹) (by positivity))
  filter_upwards [eventually_gt_atTop 0,
    tendsto_const_div_atTop_nhds_zero_nat R (eventually_ball_subset near)] with j hj inside
  choose mem on_sheet le using @inside
  set A := z +ᵥ (j : ℝ)⁻¹ • K
  have subset : A ⊆ ball z (R / j) :=
    (vadd_set_mono (smul_set_mono K_le)).trans_eq (by simp [smul_ball, hj.ne', div_eq_inv_mul])
  -- Apply the last theorem to `j² w`, `j² Q`, `j² V` and `j L` on this set.
  set m := j ^ 2
  have multiple (ξ v) := calc ‖(j • L) v‖ ^ 2
    _ = m * ‖L v‖ ^ 2 := by simp [m, RCLike.norm_nsmul ℝ, mul_pow]
    _ ≤ leviFormDiag (m * Q ·) ξ v := by grw [leviFormDiag_const_mul, levi ξ]
  have close (ξ) (hξ : ξ ∈ A) := calc |m * V ξ - m * Q ξ|
    _ ≤ m * ((R ^ 2)⁻¹ * (R / j) ^ 2) := by
      grw [← mul_sub, abs_mul, m.abs_cast, le (subset hξ), mem_ball_iff_norm.1 (subset hξ)]
    _ = 1 := by simp [m, field]
  have compact : IsCompact A := (hK.smul _).vadd z
  have contains (ξ) (lt : ‖(j • L) (ξ - z)‖ < 4) : ξ ∈ A := by
    simpa [A, mem_vadd_set_iff_neg_vadd_mem, mem_inv_smul_set_iff₀, hj.ne', neg_add_eq_sub,
      Nat.cast_smul_eq_nsmul] using ellipsoid (j • (ξ - z)) (by rwa [map_nsmul])
  exact (hw.const_mul m.cast_nonneg).hasRoomForPole (by fun_prop) multiple compact
    (subset.trans mem) contains
    (forall_mem_image.2 fun ξ hξ ↦ congrArg _ (on_sheet (subset hξ))) close

end RiemannDomain

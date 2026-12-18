import Mathlib

/-!
# Maps on a half-plane that are functions of `q`

This file treats maps on the upper half-plane that are functions of `q = exp (2 π i z)` on the unit
disc, like a modular form with its `q`-expansion. In Mathlib `qParam 1 z` is `q`, and the filter
`atImInfty` expresses `z → i ∞`, that is `Im z → ∞`.

A map on the upper half-plane *extends over the puncture* if it is a continuous function of `q` on
the whole unit disc (`ExtendsOverPuncture`). Then it has the period `1` and a limit at `i ∞`. A
holomorphic function of `q` without zeros off the centre is a power of `q` times a continuous
function of `q` that is not zero at the centre (`exists_eq_pow_smul`). This is used for period
maps and theta functions near a cusp.
-/

open Complex Filter Metric Set Topology
open UpperHalfPlane hiding I
open scoped Real

namespace Complex

open Function.Periodic

theorem qParam_add (h : ℝ) (z w : ℂ) : qParam h (z + w) = qParam h z * qParam h w := by
  simp [qParam, mul_add, add_div, exp_add]

theorem qParam_add_one (z : ℂ) : qParam 1 (z + 1) = qParam 1 z := by
  simp [qParam, mul_add, exp_add]

theorem _root_.Real.twenty_le_exp_three : 20 ≤ Real.exp 3 :=
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := by grw [Real.exp_one_gt_d9]
    _ = Real.exp 3 := by simp

open Real in
/-- For `Im z ≥ 1 / 2` one has `|q| ≤ 1 / 20`, as `20 ≤ e ^ 3 ≤ e ^ π`. -/
theorem norm_qParam_le {z : ℂ} (hz : 1 / 2 ≤ z.im) : ‖qParam 1 z‖ ≤ 1 / 20 := by
  grw [norm_qParam_le_of_one_half_le_im hz, ← pi_gt_three, Real.exp_neg, ← twenty_le_exp_three,
    one_div]

/-- The punctured unit disc. -/
noncomputable abbrev puncturedDisc : Set ℂ := ball 0 1 \ {0}

/-- For `h > 0`, each point of the punctured unit disc is `exp (2 π i u / h)` for some `u` with
`Im u > 0`. -/
theorem exists_qParam_eq {h : ℝ} (pos : 0 < h) {q : ℂ} (mem : q ∈ ball 0 1) (ne : q ≠ 0) :
    ∃ u : ℍ, qParam h u = q :=
  ⟨⟨_, im_invQParam_pos_of_norm_lt_one pos (by simpa using mem) ne⟩, qParam_right_inv pos.ne' ne⟩

section

variable {X : Type*} [TopologicalSpace X] {f : ℂ → X} {y : ℍ → X}

variable (f y) in
/-- The map `y` on the upper half-plane is a function `f` of `q = exp (2 π i u)` that is continuous
on the whole unit disc, its centre included. -/
structure ExtendsOverPuncture : Prop where
  continuousOn : ContinuousOn f (ball 0 1)
  apply_qParam (u : ℍ) : f (qParam 1 u) = y u

/-- A map that extends over the puncture tends to the value at the centre as `Im u → ∞`. -/
theorem ExtendsOverPuncture.tendsto (h : ExtendsOverPuncture f y) : Tendsto y atImInfty (𝓝 (f 0)) :=
  ((h.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto.comp
    (qParam_tendsto_atImInfty one_pos)).congr h.apply_qParam

theorem ExtendsOverPuncture.comp (h : ExtendsOverPuncture f y) {X' : Type*} [TopologicalSpace X']
    {g : X → X'} (hg : Continuous g) : ExtendsOverPuncture (g ∘ f) (g ∘ y) :=
  ⟨hg.comp_continuousOn h.continuousOn, fun u ↦ congrArg g (h.apply_qParam u)⟩

/-- A map that extends over the puncture has the period `1`. -/
theorem ExtendsOverPuncture.vadd_one (h : ExtendsOverPuncture f y) (u : ℍ) :
    y ((1 : ℝ) +ᵥ u) = y u := by
  simp [← h.apply_qParam, add_comm, qParam_add_one]

end

/-- **Order at the centre.** A holomorphic map `F` on the unit disc, without zeros off the centre,
is `q ^ ν • G q` for a continuous map `G` that is not zero at the centre. -/
theorem exists_eq_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E} (hF : DifferentiableOn ℂ F (ball 0 1)) (ne : ∀ u : ℍ, F (qParam 1 u) ≠ 0) :
    ∃ (ν : ℕ) (G : ℂ → E), G 0 ≠ 0 ∧ ContinuousOn G (ball 0 1) ∧
      ∀ q, F q = q ^ ν • G q := by
  -- The Taylor series `p` of `F` is not zero. Divide by `q` as often as its order says.
  have disc : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  obtain ⟨p, series⟩ := hF.analyticAt disc
  have p_ne : p ≠ 0 := fun zero ↦
    have ⟨u, value⟩ : ∃ u : ℍ, F (qParam 1 u) = 0 :=
      ((qParam_tendsto_atImInfty one_pos).eventually (series.locally_zero_iff.2 zero)).exists
    ne u value
  have quotient (n) : DifferentiableOn ℂ ((Function.swap dslope 0)^[n] F) (ball 0 1) :=
    Function.Iterate.rec (DifferentiableOn ℂ · (ball 0 1)) hF
      (fun _ ↦ (differentiableOn_dslope disc).2) n
  exact ⟨p.order, _, series.iterate_dslope_fslope_ne_zero p_ne, (quotient _).continuousOn,
    by simpa using series.eq_pow_order_mul_iterate_dslope⟩

end Complex

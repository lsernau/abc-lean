import Lib.Complex.Plurisubharmonic.MaximumPrinciple

/-!
# Nearly superharmonic functions

This file treats functions on a disc that are superharmonic only up to a small factor. A function
`g` on the disc of radius `1 / 2` is nearly superharmonic (`IsNearlySuperharmonic η g`) if a `C²`
superharmonic function lies between `g u` and `(1 + |u| + η) g 0`. For `η ≥ 0`, sums, minima with
nonnegative constants and some suprema, raised by `3`, inherit this.

If `F` is nearly superharmonic along every holomorphic disc in `U ⊆ ℂ`, and `η F ≤ ε` everywhere,
then `F` obeys the minimum principle on these discs up to the error `ε`
(`IsNearlySuperharmonic.isSubharmonicUpTo_const_sub`). This is the hypothesis of the maximum
principle with an error on a plane domain (`Complex.le_add_of_disc_comparison`). With the barrier
`log |G|`, for a holomorphic `G`, it yields an inequality of Harnack type
(`IsNearlySuperharmonic.harnack`), which
`New.Shimura.GaloisOrbit.Families.NearlySuperharmonic` applies on lines.
-/

open Metric Real Set SeveralVariables InnerProductSpace

/-- The function `g` is superharmonic at the centre of the disc of radius `1 / 2` and grows slowly
from there, both up to the factor `1 + η`: a `C²` superharmonic function lies between `g u` and
`(1 + |u| + η) g 0`. No regularity of `g` is required. For `η ≥ 0` a nonnegative constant is an
example. -/
def IsNearlySuperharmonic (η : ℝ) (g : ℂ → ℝ) : Prop := ∃ φ : ℂ → ℝ, ∀ u ∈ closedBall 0 2⁻¹,
  SuperharmonicAt φ u ∧ φ u ∈ Icc (g u) ((1 + ‖u‖ + η) * g 0)

namespace IsNearlySuperharmonic

variable {η a : ℝ} {F g : ℂ → ℝ}

/-- A function that is nonnegative at the centre and at most `1 + η` times this value on the disc is
nearly superharmonic: a constant is the majorant. -/
theorem of_le_mul_centre (nonneg : 0 ≤ F 0) (le : ∀ u ∈ closedBall 0 2⁻¹, F u ≤ (1 + η) * F 0) :
    IsNearlySuperharmonic η F :=
  ⟨fun _ ↦ (1 + η) * F 0, fun u hu ↦
    ⟨(harmonicAt_const _).superharmonicAt, le u hu, by grw [← norm_nonneg u, add_zero]⟩⟩

/-- The sum of two nearly superharmonic functions is nearly superharmonic. -/
theorem add (hg : IsNearlySuperharmonic η g) (hF : IsNearlySuperharmonic η F) :
    IsNearlySuperharmonic η (g + F) := by
  choose φ φ_superharmonic le_φ φ_le using hg
  choose ψ ψ_superharmonic le_ψ ψ_le using hF
  refine ⟨φ + ψ, fun u hu ↦ ⟨(φ_superharmonic u hu).add (ψ_superharmonic u hu),
    add_le_add (le_φ u hu) (le_ψ u hu), ?_⟩⟩
  simpa [mul_add] using add_le_add (φ_le u hu) (ψ_le u hu)

/-- A finite sum of nearly superharmonic functions is nearly superharmonic. -/
theorem sum {I : Type*} {A : Finset I} {g : I → ℂ → ℝ}
    (h : ∀ i ∈ A, IsNearlySuperharmonic η (g i)) :
    IsNearlySuperharmonic η (∑ i ∈ A, g i ·) :=
  A.sum_fn g ▸ A.sum_induction g _ (fun _ _ ↦ add) (of_le_mul_centre le_rfl (by simp)) h

variable (h : IsNearlySuperharmonic η g)
include h

theorem le_mul_centre {u : ℂ} (hu : u ∈ closedBall 0 2⁻¹) : g u ≤ (1 + ‖u‖ + η) * g 0 :=
  h.elim fun φ between ↦ nonempty_Icc.1 ⟨φ u, (between u hu).2⟩

/-- Adding a constant `a ≥ 0` leaves room for an error: if `g` is nearly superharmonic and `η ≥ 0`,
then a function that is at most `g + (1 + η) a` on the disc and at least `g + a` at the centre is
nearly superharmonic. -/
theorem of_le_add (hη : 0 ≤ η) (ha : 0 ≤ a) (le : ∀ u ∈ closedBall 0 2⁻¹, F u ≤ g u + (1 + η) * a)
    (centre : g 0 + a ≤ F 0) : IsNearlySuperharmonic η F := by
  -- The rest `F - g` is at most `(1 + η) a` on the disc and at least `a` at the centre.
  have rest : IsNearlySuperharmonic η (F - g) :=
    of_le_mul_centre (sub_nonneg.2 (by linarith)) fun u hu ↦ by
      grw [Pi.sub_apply, Pi.sub_apply, le u hu, ← centre, add_sub_cancel_left, add_sub_cancel_left]
  simpa using h.add rest

/-- The minimum with a constant `a ≥ 0` is nearly superharmonic. -/
theorem min_const (hη : 0 ≤ η) (ha : 0 ≤ a) : IsNearlySuperharmonic η fun u ↦ min (g u) a := by
  -- Compare with the smaller one at the centre.
  obtain le | ge := le_total (g 0) a
  · exact h.of_le_add hη le_rfl (by simp) (by simpa)
  · refine of_le_mul_centre (by simpa [ge]) fun u _ ↦ ?_
    grw [min_le_right, min_eq_right ge, ← hη, add_zero, one_mul]

omit h

/-- Let `0 ≤ η ≤ 1`. In a family of nearly superharmonic functions `g i ≥ 0` let all members that
reach `η` at the centre be equal. Then the supremum of the family, raised by `3`, is nearly
superharmonic. The constant absorbs the other members, which stay below `3 η`. -/
theorem iSup_add_three {I : Type*} [Nonempty I] {g : I → ℂ → ℝ}
    (h : ∀ i, IsNearlySuperharmonic η (g i)) (hη : η ∈ Icc 0 1) (nonneg : ∀ i u, 0 ≤ g i u)
    (unique : ∀ i k, η ≤ g i 0 → η ≤ g k 0 → ∀ u, g i u = g k u) :
    IsNearlySuperharmonic η fun u ↦ (⨆ i, g i u) + 3 := by
  -- Let `g k` reach `η`, if any member does.
  choose! k reaches using fun some : ∃ i, η ≤ g i 0 ↦ some
  obtain ⟨η_nonneg, η_le⟩ := hη
  have le {u} (hu : u ∈ closedBall 0 2⁻¹) (i) : g i u ≤ g k u + 3 * η := by
    obtain small | large := le_total (g i 0) η
    · calc g i u ≤ (1 + ‖u‖ + η) * η := by grw [(h i).le_mul_centre hu, small]
        _ ≤ 3 * η := by
          gcongr
          linarith [mem_closedBall_zero_iff.1 hu]
        _ ≤ g k u + 3 * η := le_add_of_nonneg_left (nonneg k u)
    · exact le_add_of_le_of_nonneg (unique i k large (reaches ⟨i, large⟩) u).le (by positivity)
  have centre : g k 0 ≤ ⨆ i, g i 0 := le_ciSup ⟨_, forall_mem_range.2 (le (by simp))⟩ k
  exact (h k).of_le_add η_nonneg zero_le_three (fun u hu ↦ by linarith [ciSup_le (le hu)])
    (by simpa)

/-! ### Functions that are nearly superharmonic along all discs in a plane set -/

variable {U : Set ℂ} (along : ∀ g, AnalyticOnNhd ℂ g (ball 0 1) → MapsTo g (ball 0 1) U →
  IsNearlySuperharmonic η fun z ↦ F (g z))
include along

/-- Along each holomorphic disc in `U` let `F` have a superharmonic majorant that is at most `1 + η`
times `F` at the centre (`IsNearlySuperharmonic`), and let `η F ≤ ε`. Then for each number `a` the
function `a - F` obeys the maximum principle on the discs in `U` up to the error `ε`. -/
theorem isSubharmonicUpTo_const_sub {ε : ℝ} (error : ∀ z, η * F z ≤ ε) :
    IsSubharmonicUpTo ε (fun z ↦ (a - F z : ℝ)) U := by
  -- Compare the constant `a` with `φ + k`, for the superharmonic majorant `φ` of `F ∘ g`.
  intro g hg maps k hk lt
  simp only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff] at lt ⊢
  obtain ⟨φ, between⟩ := along g hg maps
  choose superharmonic above below using between
  have centre : (a : EReal) ≤ (φ 0 + k 0 + 0 : ℝ) := PlurisubharmonicOn.isSubharmonicUpTo
    (fun _ _ ↦ plurisubharmonicAt_const (EReal.coe_ne_top a)) g hg maps _
    (fun z hz ↦ (superharmonic z hz).add (hk z hz))
    fun z hz ↦ EReal.coe_lt_coe (by linarith [lt z hz, above z hz.le])
  grw [EReal.coe_le_coe_iff.1 centre, below 0 (by simp), norm_zero]
  linarith [error (g 0)]

/-- **An inequality of Harnack type.** Let `0 ≤ F ≤ n` be nearly superharmonic, with the
error `η > 0`, along the holomorphic discs in `U ⊆ ℂ`, where `n ≥ 2` and `U` contains the disc of
radius `3 n` about `0`. Let `G` be holomorphic on `U`, and large near infinity and the boundary:
outside the unit disc `|G v| ≥ |v|`, and there the points with `|G| ≤ R` are centres of discs of
radius `ρ` in `U`, where `0 < ρ ≤ 1 < R`. Let the errors add up to at most `1`: one error is `η n`,
and the maximum principle multiplies it by `64 (log (R / ρ) + 2)²`. Then `F 0 ≤ F w + 3` at each
point `w` of `U` outside the unit disc with `|G w| ^ n ≤ R`. -/
theorem harnack {G : ℂ → ℂ} {n : ℕ} {R ρ : ℝ} (two_le : 2 ≤ n) (pos : 0 < η)
    (mem : ∀ v, F v ∈ Icc 0 (n : ℝ)) (centre : ball 0 (3 * n) ⊆ U)
    (hG : AnalyticOnNhd ℂ G U) (one_lt : 1 < R) (hρ : ρ ∈ Ioc 0 1)
    (large : ∀ v ∈ U \ ball 0 1, ‖v‖ ≤ ‖G v‖ ∧ (‖G v‖ ≤ R → ball v ρ ⊆ U))
    (error : η * n * (64 * (log (R / ρ) + 2) ^ 2 + 1) ≤ 1)
    {w} (hw : w ∈ U \ ball 0 1) (small : ‖G w‖ ^ n ≤ R) : F 0 ≤ F w + 3 := by
  -- For `|v| < 2` take a disc with its centre at `v` that passes through `0` at `u = 1 / n`.
  -- So `F v` is at least `a`.
  let a := F 0 - (1 + η * n)
  rify at two_le
  choose nonneg le using mem
  have near {v : ℂ} (lt : ‖v‖ < 2) : a ≤ F v := by
    let g (u : ℂ) := v - n * u * v
    have maps : MapsTo g (ball 0 1) U := fun u hu ↦ centre <| mem_ball_zero_iff.2 <| by
      grw [norm_sub_le, norm_mul, norm_mul, Complex.norm_natCast, (mem_ball_zero_iff.1 hu).le]
      nlinarith [lt, two_le]
    have inner : (n : ℂ)⁻¹ ∈ closedBall 0 2⁻¹ := by simpa using inv_anti₀ two_pos two_le
    refine sub_le_iff_le_add.2 ?_
    calc F 0 ≤ F v + ((n : ℝ)⁻¹ + η) * F v := by
          simpa [g, Nat.ne_zero_of_lt (mod_cast two_le), add_mul, add_assoc] using
            (along g (fun _ _ ↦ by fun_prop) maps).le_mul_centre inner
      _ ≤ F v + ((n : ℝ)⁻¹ + η) * n := by
          gcongr
          exact le v
      _ = F v + (1 + η * n) := by field
  -- On the part `V` outside the unit disc take the harmonic barrier `β ≥ 0`, which is `n` for
  -- `|G| = R`.
  set V := U \ ball 0 1
  let β (v) := n * logb R ‖G v‖
  have one_le (v) (hv : v ∈ V) : 1 ≤ ‖G v‖ := (large v hv).1.trans' (by simpa using hv.2)
  have harmonic : HarmonicOnNhd β V := fun v hv ↦ by
    simpa [β, logb, div_eq_inv_mul] using! ((hG v hv.1).harmonicAt_log_norm
      (norm_pos_iff.1 (by linarith [one_le v hv]))).const_smul.const_smul
  have β_nonneg (v) (hv : v ∈ V) : 0 ≤ β v := by positivity [logb_nonneg one_lt (one_le v hv)]
  have β_le : β w ≤ 1 := by
    have := one_le w hw
    grw [← logb_self_eq_one one_lt, ← logb_le_logb_of_le one_lt (by positivity) small, logb_pow]
  -- The points where `a - F` exceeds `β` have `|v| ≥ 2` and `|G| ≤ R`, so they lie well inside `V`.
  have inside (v) (hv : v ∈ V) (lt : β v < a - F v) : infDist v Vᶜ ∈ Icc ρ R := by
    have far : 2 ≤ ‖v‖ := le_of_not_gt fun lt ↦ by linarith [near lt, β_nonneg v hv]
    have G_le : ‖G v‖ ≤ R := le_of_not_gt fun gt ↦ by
      have le_β : n * logb R R ≤ β v := by grw [gt]
      rw [logb_self_eq_one one_lt] at le_β
      linarith [near (v := 0) (by simp), le 0, nonneg v]
    have room : ball v ρ ⊆ V := subset_sdiff.2
      ⟨(large v hv).2 G_le, ball_disjoint_ball (by simpa using by linarith [hρ.2])⟩
    have origin : 0 ∈ Vᶜ := by simp [V]
    exact ⟨(le_infDist ⟨0, origin⟩).2 fun e he ↦ le_of_not_gt (he <| room <| mem_ball'.2 ·),
      by grw [infDist_le_dist_of_mem origin, dist_zero_right, (large v hv).1, G_le]⟩
  -- So the maximum principle applies.
  have discs : IsSubharmonicUpTo (η * n) (fun v ↦ (a - F v : ℝ)) V :=
    isSubharmonicUpTo_const_sub (fun g hg maps ↦ along g hg (maps.mono_right sdiff_subset))
      fun v ↦ by grw [le v]
  have upper (v) (hv : v ∈ V) : a - F v ≤ β v + a := by linarith [nonneg v, β_nonneg v hv]
  have maximum : a - F w ≤ β w + η * n * (64 * (log (R / ρ) + 2) ^ 2) :=
    EReal.coe_le_coe_iff.1 <| Complex.le_add_of_disc_comparison (by positivity) discs harmonic
      (bounded := mod_cast upper) hρ.1 (mod_cast inside) hw
  linarith

end IsNearlySuperharmonic

import Lib.Complex.ArcMonodromy
import Lib.Convex.Bounded

/-!
# The order at a puncture of a map with periodic norm

This file supplies the pole orders in the `L²` Milnor–Wood inequality (`MilnorWood.Curve`), the
analytic input of the sharp Mordell inequality. The former bounds the monodromy of a curve by
the poles of a section, which is multivalued near a puncture but has a single valued norm.

Put `s = exp ζ`, so that a punctured disc is the half plane `re ζ ≤ a` modulo `2 π i`. The filter
`comap re atBot` says `s → 0`, and `|s| ^ (-b) = exp (-b re ζ)`. Let `f ≠ 0` be holomorphic on the
half plane with values in a complex Banach space `E`, let `‖f‖` have period `2 π i`
(`HasPeriodicNorm`), and let `f = O(|s| ^ (-b))`. Then there is a real `β ≤ b`, the *pole order*,
with `f' + β f = o(f)`, as for `f = s ^ (-β)` (`HasPeriodicNorm.exists_isLittleO_deriv_add`).

Let `M x` be the largest norm on the line `re ζ = x` (`sSupNormIm`). For each `c` the function
`exp (c x) M x` is convex (Hadamard's three lines theorem), and for `c = b` it increases; this makes
pole bounds uniform, for `MilnorWood.Limit` (`norm_le_mul_rpow`). The order `β` is the least `c`
for which it increases. Then `exp (β ζ) f` grows by less than the factor `e` on large discs far to
the left, so it is almost constant near their centres (Cauchy's estimate).
-/

open Asymptotics Filter Metric Set Topology
open scoped Real

namespace Complex

open HadamardThreeLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a b M x : ℝ} {ζ w : ℂ}

theorem sSupNormIm_exp_smul (c : ℝ) :
    sSupNormIm (fun ζ ↦ exp (c * ζ) • f ζ) = fun x ↦ rexp (c * x) * sSupNormIm f x := by
  ext x
  simp only [sSupNormIm, sSup_image', Real.mul_iSup_of_nonneg (Real.exp_nonneg _)]
  exact iSup_congr fun ⟨ζ, (hζ : ζ.re = x)⟩ ↦ by simp [norm_smul, norm_exp, hζ]

variable (f a) in
/-- The map `f` is holomorphic on the closed half plane `re ζ ≤ a`, and its norm, not necessarily
its value, has period `2 π i`. The model is `f ζ = F (exp ζ)` for a multivalued `F` on a punctured
disc with unitary monodromy, such as `f ζ = exp (-β ζ)` with `β` real. -/
structure HasPeriodicNorm : Prop where
  /-- The map is holomorphic on the closed half plane. -/
  analyticAt ⦃ζ : ℂ⦄ : ζ.re ≤ a → AnalyticAt ℂ f ζ
  /-- Its norm has the period `2 π i`. -/
  periodic : Function.Periodic (‖f ·‖) (2 * π * I)

namespace HasPeriodicNorm

variable (hf : HasPeriodicNorm f a)
include hf

/-- The map is holomorphic on the closed half plane, in the form that Hadamard's and Cauchy's
estimates ask for. -/
theorem diffContOnCl : DiffContOnCl ℂ f (re ⁻¹' Iic a) :=
  (isClosed_Iic.preimage continuous_re).diffContOnCl_iff.2
    fun _ hζ ↦ (hf.analyticAt hζ).differentiableWithinAt

/-- A bound for `‖f‖` on one period, the segment from `ζ` to `ζ + 2 π i`, holds on the whole
vertical line through `ζ`. -/
theorem norm_le_of_period (le : ∀ t ∈ Icc 0 (2 * π), ‖f (ζ + t * I)‖ ≤ M) (w : ℂ)
    (eq : w.re = ζ.re) : ‖f w‖ ≤ M := by
  have period : Function.Periodic (fun t : ℝ ↦ ‖f (ζ + t * I)‖) (2 * π) := fun t ↦ by
    simpa [add_mul, add_assoc] using hf.periodic (ζ + t * I)
  obtain ⟨t, ht, same⟩ := period.exists_mem_Ico₀ Real.two_pi_pos (w.im - ζ.im)
  simpa only [show ζ + (w.im - ζ.im : ℝ) * I = w by simp [Complex.ext_iff, eq]] using
    same.trans_le (le t (Ico_subset_Icc_self ht))

/-- The norm of `f` is bounded on each strip `l ≤ re ζ ≤ x` with `x ≤ a`, since it is so on one
period, a compact rectangle. -/
theorem bddAbove (l : ℝ) (hx : x ≤ a) : BddAbove ((norm ∘ f) '' verticalClosedStrip l x) := by
  let Q := Icc l x ×ℂ Icc 0 (2 * π)
  have continuous : ContinuousOn (norm ∘ f) Q :=
    hf.diffContOnCl.continuousOn.norm.mono fun _ hζ ↦ subset_closure (hζ.1.2.trans hx)
  obtain ⟨C, le⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image continuous
  refine ⟨C, forall_mem_image.2 fun ζ hζ ↦ hf.norm_le_of_period (ζ := ζ.re) (fun t ht ↦ ?_) ζ rfl⟩
  exact le ⟨_, ⟨by simpa using! hζ, by simpa⟩, rfl⟩

/-- The number `sSupNormIm f x` is the supremum of `‖f‖` on the line `re ζ = x`. For `x ≤ a` it is
at most `M` iff all values of `‖f‖` on this line are. -/
theorem sSupNormIm_le_iff (hx : x ≤ a) : sSupNormIm f x ≤ M ↔ ∀ ζ, ζ.re = x → ‖f ζ‖ ≤ M :=
  have bounded : BddAbove ((norm ∘ f) '' (re ⁻¹' {x})) :=
    by simpa only [verticalClosedStrip, Icc_self] using hf.bddAbove x hx
  (csSup_le_iff bounded ⟨_, x, rfl, rfl⟩).trans forall_mem_image

theorem norm_le_sSupNormIm (hζ : ζ.re ≤ a) : ‖f ζ‖ ≤ sSupNormIm f ζ.re :=
  (hf.sSupNormIm_le_iff hζ).1 le_rfl ζ rfl

theorem exp_smul (c : ℝ) : HasPeriodicNorm (fun ζ ↦ exp (c * ζ) • f ζ) a where
  analyticAt ζ hζ := .smul (by fun_prop) (hf.analyticAt hζ)
  periodic ζ := by simp [norm_smul, norm_exp, hf.periodic ζ]

/-- The supremum of `‖f‖` on the line `re ζ = x` is a convex function of `x ≤ a`. -/
theorem convexOn_sSupNormIm : ConvexOn ℝ (Iic a) (sSupNormIm f) := by
  -- Hadamard's three lines theorem bounds it even by the geometric mean.
  refine LinearOrder.convexOn_of_lt (convex_Iic a) fun l hl u hu lt s t hs ht sum ↦ ?_
  obtain rfl : s = 1 - t := eq_sub_of_add_eq sum
  have mem : (1 - t) * l + t * u ∈ Icc l u := by constructor <;> nlinarith
  have holomorphic : DiffContOnCl ℂ f (verticalStrip l u) :=
    hf.diffContOnCl.mono fun _ hζ ↦ hζ.2.le.trans hu
  refine (hf.sSupNormIm_le_iff (mem.2.trans hu)).2 fun ζ hζ ↦ ?_
  have ratio : (ζ.re - l) / (u - l) = t := by rw [hζ, div_eq_iff (sub_pos.2 lt).ne']; ring
  calc ‖f ζ‖ ≤ sSupNormIm f l ^ (1 - t) * sSupNormIm f u ^ t := by
        rw [← ratio]
        exact norm_le_interp_of_mem_verticalClosedStrip' lt (hζ ▸ mem :) holomorphic
          (hf.bddAbove l hu) ((hf.sSupNormIm_le_iff hl).1 le_rfl)
          ((hf.sSupNormIm_le_iff hu).1 le_rfl)
    _ ≤ _ := Real.geom_mean_le_arith_mean2_weighted hs.le ht.le (sSupNormIm_nonneg ..)
        (sSupNormIm_nonneg ..) sum

theorem convexOn_exp_mul_sSupNormIm (c : ℝ) :
    ConvexOn ℝ (Iic a) fun x ↦ rexp (c * x) * sSupNormIm f x :=
  sSupNormIm_exp_smul (f := f) c ▸ (hf.exp_smul c).convexOn_sSupNormIm

/-- **A slowly growing map is almost constant.** Let `M x` be the supremum of `‖f‖` on the line
`re = x`. Let `M` increase, but so slowly that `M (x + R) < e M x` far to the left, for each
`R > 0`. Then `f` has no zeros far to the left, and `f' = o(f)` as `re ζ → -∞`. -/
theorem isLittleO_deriv (mono : MonotoneOn (sSupNormIm f) (Iic a))
    (slow : ∀ R > 0, ∀ᶠ x in atBot, sSupNormIm f (x + R) < rexp 1 * sSupNormIm f x) :
    (∀ᶠ ζ in comap re atBot, f ζ ≠ 0) ∧ deriv f =o[comap re atBot] f := by
  -- Both follow from a strict inequality.
  suffices lt : ∀ ε > 0, ∀ᶠ ζ in comap re atBot, ‖deriv f ζ‖ < ε * ‖f ζ‖ from
    ⟨(lt 1 one_pos).mono fun ζ lt ↦ by simpa using (norm_nonneg _).trans_lt lt,
      .of_bound fun ε hε ↦ (lt ε hε).mono fun _ ↦ le_of_lt⟩
  intro ε hε
  -- Cauchy's estimate on discs of a large radius `R` bounds `f'` by `C` on the whole line through
  -- `ζ`.
  let R := rexp 1 * (2 * π + ε⁻¹)
  have hR : 0 < R := by positivity
  filter_upwards [tendsto_comap.eventually (slow R hR), tendsto_comap.eventually_le_atBot (a - R)]
    with ζ slow far
  have inside : ζ.re + R ≤ a := by linarith
  let C := sSupNormIm f (ζ.re + R) / R
  have cauchy (w) (hw : w.re = ζ.re) : ‖deriv f w‖ ≤ C := by
    have near {u} (hu : u ∈ closedBall w R) : u.re ≤ ζ.re + R := by
      linarith [sub_re u w, re_le_norm (u - w), mem_closedBall_iff_norm.1 hu]
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hR
      (hf.diffContOnCl.mono fun u hu ↦ (near (ball_subset_closedBall hu)).trans inside)
      fun u hu ↦ ?_
    have le := near (sphere_subset_closedBall hu)
    exact (hf.norm_le_sSupNormIm (le.trans inside)).trans (mono (le.trans inside) inside le)
  -- On one period above `ζ`, so on the whole line, the norm exceeds `‖f ζ‖` by at most `2 π C`.
  have largest : sSupNormIm f ζ.re ≤ ‖f ζ‖ + C * (2 * π) := by
    refine (hf.sSupNormIm_le_iff (by linarith)).2 (hf.norm_le_of_period fun t ⟨nonneg, le⟩ ↦ ?_)
    have step : ‖f (ζ + t * I) - f ζ‖ ≤ C * ‖ζ + t * I - ζ‖ :=
      (convex_hyperplane reLm.isLinear ζ.re).norm_image_sub_le_of_norm_deriv_le
        (fun u (hu : u.re = _) ↦ (hf.analyticAt (by linarith)).differentiableAt) cauchy
        rfl (by simp)
    have : 0 ≤ C := (norm_nonneg _).trans (cauchy ζ rfl)
    grw [norm_le_insert' _ (f ζ), step, ← le]
    simp [abs_of_nonneg nonneg]
  -- As the growth is slow, `C` is small against this largest norm.
  have small : (2 * π + ε⁻¹) * C < sSupNormIm f ζ.re :=
    calc _ < (2 * π + ε⁻¹) * (rexp 1 * sSupNormIm f ζ.re / R) := by unfold C; gcongr
      _ = _ := by unfold R; field
  exact (cauchy ζ rfl).trans_lt ((inv_mul_lt_iff₀ hε).1 (by linarith))

variable (growth : f =O[comap re atBot] (‖exp ·‖ ^ (-b)))
include growth

/-- Let `f = O(exp (-b re ζ))` as `re ζ → -∞`, and let `M x` be the supremum of `‖f‖` on the line
`re = x`. Then `exp (b x) M x` increases for `x ≤ a`, as it is convex and bounded near `-∞`. -/
theorem monotoneOn_exp_mul_sSupNormIm :
    MonotoneOn (fun x ↦ rexp (b * x) * sSupNormIm f x) (Iic a) := by
  obtain ⟨C, bound⟩ := growth.bound
  refine (hf.convexOn_exp_mul_sSupNormIm b).monotoneOn_of_eventually_le (C := C) ?_
  filter_upwards [eventually_comap.1 bound, eventually_le_atBot a] with x le hx
  -- On the line `re = x` the bound `C |s| ^ (-b)` is the constant `C / exp (b x)`.
  rw [← le_div_iff₀' (Real.exp_pos _), hf.sSupNormIm_le_iff hx]
  simpa +contextual [norm_exp, ← Real.exp_mul, Real.exp_neg, div_eq_mul_inv, mul_comm b] using le

/-- Let `f = O(exp (-b re ζ))` as `re ζ → -∞`. If `‖f‖ ≤ M` on the line `re = a`, then
`‖f ζ‖ ≤ M exp (b a) exp (-b re ζ)` for `re ζ ≤ a`. -/
theorem norm_le_mul_rpow (line : ∀ ζ, ζ.re = a → ‖f ζ‖ ≤ M) (hζ : ζ.re ≤ a) :
    ‖f ζ‖ ≤ M * rexp (b * a) * ‖exp ζ‖ ^ (-b) := by
  have le : rexp (b * ζ.re) * ‖f ζ‖ ≤ rexp (b * a) * M := by
    grw [hf.norm_le_sSupNormIm hζ, ← (hf.sSupNormIm_le_iff le_rfl).2 line]
    exact hf.monotoneOn_exp_mul_sSupNormIm growth hζ self_mem_Iic hζ
  calc ‖f ζ‖ ≤ rexp (b * a) * M / rexp (b * ζ.re) := (le_div_iff₀' (Real.exp_pos _)).2 le
    _ = _ := by simp [norm_exp, ← Real.exp_mul, Real.exp_neg, div_eq_mul_inv, mul_comm]

variable (hw : w.re < a) (ne : f w ≠ 0)
include hw ne

/-- Let `f = O(exp (-b re ζ))` as `re ζ → -∞`, and `f w ≠ 0` for some `w` with `re w < a`. Let `M x`
be the supremum of `‖f‖` on the line `re = x`. Then there is a least `β` for which `exp (β x) M x`
increases for `x ≤ a`, the *order* of `f`. -/
theorem exists_isLeast_monotoneOn :
    ∃ β, IsLeast {c | MonotoneOn (fun x ↦ rexp (c * x) * sSupNormIm f x) (Iic a)} β := by
  -- These exponents form a closed set. It is bounded below, as `M (re w) > 0`.
  refine ⟨_, (isClosed_monotoneOn.preimage (by fun_prop)).isLeast_csInf
    ⟨b, hf.monotoneOn_exp_mul_sSupNormIm growth⟩
    ⟨Real.log (sSupNormIm f a / sSupNormIm f w.re) / (w.re - a), fun c mono ↦ ?_⟩⟩
  have pos : 0 < sSupNormIm f w.re := (norm_pos_iff.2 ne).trans_le (hf.norm_le_sSupNormIm hw.le)
  have le : rexp (c * (w.re - a)) ≤ sSupNormIm f a / sSupNormIm f w.re := by
    rw [mul_sub, Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) pos, mul_comm _ (rexp _)]
    exact mono hw.le self_mem_Iic hw.le
  rwa [div_le_iff_of_neg (sub_neg.2 hw), Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le le)]

/-- **The order at a puncture.** Let `f = O(exp (-b re ζ))` as `re ζ → -∞`, and `f w ≠ 0` for some
`w` with `re w < a`. Then `f` has no zeros far to the left, and `f' + β f = o(f)` there for some
`β ≤ b`. In terms of `s = exp ζ` this says `s df/ds ≈ -β f`: the map has a pole of order `β`, or a
zero if `β < 0`. -/
theorem exists_isLittleO_deriv_add : ∃ β ≤ b, (∀ᶠ ζ in comap re atBot, f ζ ≠ 0) ∧
    (deriv f + (β : ℂ) • f) =o[comap re atBot] f := by
  -- Let `β` be the least `c` for which `K c` increases.
  let K (c x : ℝ) := rexp (c * x) * sSupNormIm f x
  obtain ⟨β, mono : MonotoneOn (K β) _, least⟩ := hf.exists_isLeast_monotoneOn growth hw ne
  -- The convex function `K (β - 1 / R)` does not increase. So it falls near `-∞`, and there `K β`
  -- grows by a factor less than `e` over the length `R`.
  have slow (R) (hR : 0 < R) : ∀ᶠ x in atBot, K β (x + R) < rexp 1 * K β x := by
    have not_mono : ¬MonotoneOn (K (β - R⁻¹)) (Iic a) := fun mono ↦
      (least mono).not_gt (sub_lt_self β (by positivity))
    obtain ⟨y, hy, z, hz, lt, falls⟩ := by simpa [monotoneOn_iff_forall_lt] using not_mono
    have anti : StrictAntiOn (K (β - R⁻¹)) (Iic a ∩ Iic y) :=
      (hf.convexOn_exp_mul_sSupNormIm _).strictAntiOn hz lt falls
    have shift (x) : K β x = rexp (x / R) * K (β - R⁻¹) x := by
      simp [K, ← mul_assoc, ← Real.exp_add, sub_mul, inv_mul_eq_div]
    filter_upwards [eventually_le_atBot (y - R)] with x far
    calc K β (x + R) < rexp ((x + R) / R) * K (β - R⁻¹) x := by
          grw [shift, anti (by grind) (by grind) (show x < x + R by linarith)]
      _ = rexp 1 * K β x := by
          rw [shift, add_div, div_self hR.ne', Real.exp_add]
          ring
  -- So `g = exp (β ζ) f` is almost constant far to the left.
  let g (ζ : ℂ) := exp (β * ζ) • f ζ
  rw [show K β = sSupNormIm g from (sSupNormIm_exp_smul β).symm] at mono slow
  obtain ⟨nonzero, flat : deriv g =o[comap re atBot] g⟩ := (hf.exp_smul β).isLittleO_deriv mono slow
  refine ⟨β, least (hf.monotoneOn_exp_mul_sSupNormIm growth),
    nonzero.mono fun _ ↦ right_ne_zero_of_smul, .of_bound fun ε hε ↦ ?_⟩
  filter_upwards [flat.bound hε, tendsto_comap.eventually_le_atBot a] with ζ flat far
  have derivative : deriv g ζ = exp (β * ζ) • (deriv f ζ + (β : ℂ) • f ζ) := by
    simpa [mul_smul, -coe_smul] using! (((hasDerivAt_id ζ).const_mul (β : ℂ)).cexp.smul
      (hf.analyticAt far).differentiableAt.hasDerivAt).deriv
  rw [derivative, norm_smul, norm_smul, mul_left_comm] at flat
  exact le_of_mul_le_mul_left flat (norm_pos_iff.2 (exp_ne_zero _))

end HasPeriodicNorm

end Complex

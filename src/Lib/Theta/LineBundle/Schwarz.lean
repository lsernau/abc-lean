import Lib.Complex.HermitianNorm
import Lib.Complex.Plurisubharmonic.Basic
import Lib.Theta.LineBundle.Section
import Lib.LinearAlgebra.BaseChange.ClosedSubgroup
import Lib.LinearAlgebra.Rank.Basic

/-!
# Schwarz's lemma for sections of a line bundle

This file applies two theorems of one complex variable to holomorphic sections on a complex torus.
The universal cover is `ℝ^ι` with the complex structure `j`, the function `f` is a section of type
(Chern class) `E`, and `T_y f (p) = exp(πi E(y, p)) f(p + y)` is its twisted translate. On each
complex line through `0`, `f` is an entire function times the exponential of a quadratic form.

By Schwarz's lemma, if `|f| ≤ β` and `w` is short in the metric `E(j w, w)`, then
`T_y f (w)` is within `β / 2` of `f(y)` (`IsHolomorphicSection.norm_twistedTranslation_sub_le`). So
a combination of `f` and `T_w f` is large at a maximum `y` of `|f|` and small at each `x` with
`E(y - x, w) ∈ ℤ + 1 / 2` (`IsHolomorphicSection.exists_add_twistedTranslate_peak`). This is used
for a dual form of the period lemma of Masser and Wüstholz in `Lib.Abelian.Period.Lemma`. By a
comparison of Levi forms, a family of sections has a large derivative where its norm is least
(`mul_normSq_le_normSq_velocity`).
-/

open Complex hiding normSq
open Matrix SeveralVariables
open scoped Real

noncomputable section

namespace Heisenberg

variable {ι : Type} [Fintype ι] {E : Matrix ι ι ℤ} {j : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}

variable {y w : ι → ℝ} {β : ℝ}

/-- **Sections move fast where they are least.** Let `g` be a finite family of sections of type
(Chern class) `E` for the complex structure `j`, and let `|g|²` be least at the origin. Then the
derivative `v` of `g` along `w` at the origin has `π E(j w, w) |g(0)|² ≤ |v|²`. -/
theorem mul_normSq_le_normSq_velocity {α : Type} [Fintype α] {g : (ι → ℝ) → α → ℂ} {v : α → ℂ}
    (hg : ∀ a, IsHolomorphicSection j E (g · a)) (least : ∀ p, normSq (g 0) ≤ normSq (g p))
    (hv : ∀ a, HasDerivAt (fun t : ℝ => g (t • w) a) (v a) 0) :
    π * bilinForm E (j *ᵥ w) w * normSq (g 0) ≤ normSq v := by
  -- On the complex line through `w` the sections extend to entire functions `G a`.
  set Q := bilinForm E (j *ᵥ w) w
  let G (t a) := onLine j E w (g · a) t
  have analytic : AnalyticAt ℂ G 0 := .pi fun a => by
    simpa using ((hg a).entire 0 w).analyticAt 0
  have velocity : deriv G 0 = v := funext fun a =>
    ((hasDerivAt_pi.1 analytic.differentiableAt.hasDerivAt a).comp_ofReal (z := 0)).unique
      (by simpa [G, onLine_ofReal] using hv a)
  -- As `|G t|²` is a value of `|g|²` times a Gaussian in `Im t`, it lies above a parabola
  -- `χ (Im t)` and touches it at `0`. So the difference has a nonnegative Levi form there.
  let χ (y : ℝ) := normSq (g 0) * (2 * (π * y ^ 2 * Q) + 1)
  have above (t : ℂ) : χ t.im ≤ normSq (G t) := calc
    _ ≤ normSq (g (t.re • w + t.im • j *ᵥ w)) * Real.exp (2 * (π * t.im ^ 2 * Q)) := by
      grw [← least, ← Real.add_one_le_exp]
      exact normSq_nonneg _
    _ = _ := by simp [normSq, G, norm_onLine, mul_pow, Finset.sum_mul, Q, ← Real.exp_nat_mul]
  have min : IsLocalMin (fun t ↦ normSq (G t) - χ (imCLM t)) 0 :=
    .of_forall fun t ↦ by simpa [χ, normSq, G, norm_onLine] using above t
  have parabola : leviFormDiag (fun t => χ (imCLM t)) 0 1 = π * Q * normSq (g 0) := by
    rw [leviFormDiag_comp_left (by fun_prop) imCLM.contDiff.contDiffAt]
    simp [χ]
    ring
  have smooth := analytic.contDiffAt_normSq (n := 2)
  rw [← sub_nonneg]
  calc 0 ≤ leviFormDiag (fun t ↦ normSq (G t) - χ (imCLM t)) 0 1 :=
        leviFormDiag_nonneg_of_isLocalMin (smooth.sub (by fun_prop)) min 1
    _ = _ := by
        rw [leviFormDiag_sub smooth (by fun_prop), parabola, leviFormDiag_normSq analytic]
        simp [velocity]

variable (hf : IsHolomorphicSection j E f)
include hf

/-- A short translation changes a bounded section little, by Schwarz's lemma. Let `f` be a section
of type `E` with `|f| ≤ β`. If `w` has length at most `1 / 16`, that is
`E(j w, w) ≤ 1 / 256`, then `|T_y f (w) - f(y)| ≤ β / 2` for all `y`. The bound on the length makes
the factor `exp(π (Im z)² E(j w, w))` at most `3` for `|z| ≤ 8`. -/
theorem IsHolomorphicSection.norm_twistedTranslation_sub_le (le : ∀ x, ‖f x‖ ≤ β)
    (short : bilinForm E (j *ᵥ w) w ≤ 1 / 256)
    (y : ι → ℝ) : ‖Heisenberg.twistedTranslation E y f w - f y‖ ≤ β / 2 := by
  -- On the disc of radius `8` the Gaussian is at most `e ≤ 3`. So the entire function `F` of the
  -- line is at most `3 β` there, and changes by at most `4 β / 8` between `0` and `1`.
  let F := onLine j E w (Heisenberg.twistedTranslation E y f)
  have β_nonneg : 0 ≤ β := (norm_nonneg _).trans (le 0)
  have norm_F {z : ℂ} (hz : ‖z‖ ≤ 8) : ‖F z‖ ≤ β * 3 := by
    have im_le : z.im ^ 2 ≤ 8 ^ 2 := by grw [← sq_abs, abs_im_le_norm, hz]
    grw [norm_onLine, norm_twistedTranslation, le, short, im_le, Real.pi_le_four,
      ← Real.exp_one_lt_three]
    norm_num
  have F_zero : F 0 = f y := by simp [F, onLine, twistedTranslation_apply]
  have F_one : F 1 = Heisenberg.twistedTranslation E y f w := by simp [F, onLine]
  have schwarz : dist (F 1) (F 0) ≤ 4 * β / 8 * dist (1 : ℂ) 0 :=
    dist_le_div_mul_dist_of_mapsTo_ball (hf.entire y w).differentiableOn
      (fun z hz => mem_closedBall_iff_norm.2 <| by
        grw [norm_sub_le, F_zero, le, norm_F (mem_ball_zero_iff.1 hz).le]
        linarith) (by simp)
  rw [F_zero, F_one, dist_eq_norm, dist_zero_right, norm_one] at schwarz
  linarith

/-- Let `f` be a section of an alternating type `E`, let `|f|` be largest at `y`, and let
`E(j w, w) ≤ 1 / 256`. For some scalar `a`, the function `a T_w f + f` has absolute value at least
`3 |f(y)| / 2` at `y`, and at most `|f(y)| / 2` at every `x` with `E(y - x, w) ∈ ℤ + 1 / 2`. -/
theorem IsHolomorphicSection.exists_add_twistedTranslate_peak (skew : Eᵀ = -E)
    (largest : ∀ x, ‖f x‖ ≤ ‖f y‖) (short : bilinForm E (j *ᵥ w) w ≤ 1 / 256) :
    ∃ a : ℂ, 3 * (‖f y‖ / 2) ≤ ‖a * Heisenberg.twistedTranslation E w f y + f y‖ ∧
      ∀ x (n : ℤ), bilinForm E (y - x) w = n + 1 / 2 →
        ‖a * Heisenberg.twistedTranslation E w f x + f x‖ ≤ ‖f y‖ / 2 := by
  -- By Schwarz's lemma the translate `T` is close to `f`, up to a phase `c`.
  set T := Heisenberg.twistedTranslation E w f
  let c (x) := exp (bilinForm E x w * (2 * π * I))
  have close (x) : ‖c x * T x - f x‖ ≤ ‖f y‖ / 2 :=
    twistedTranslation_swap skew x w ▸ hf.norm_twistedTranslation_sub_le largest short x
  refine ⟨c y, ?_, fun x n half => ?_⟩
  · have triangle :=
      calc 2 * ‖f y‖ = ‖c y * T y + f y - (c y * T y - f y)‖ := by simp [← two_mul]
        _ ≤ ‖c y * T y + f y‖ + ‖f y‖ / 2 := by grw [norm_sub_le, close]
    linarith
  · have opposite : c y = -c x := by
      have form_eq : bilinForm E y w = bilinForm E x w + (n + 1 / 2) := by
        rw [← half]
        simp
      simp [c, form_eq, add_mul, exp_add, ← mul_assoc (2⁻¹ : ℂ)]
    simpa [opposite, neg_add_eq_sub, norm_sub_rev] using close x

end Heisenberg


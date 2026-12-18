import Lib.Analysis.TensorPowerTrick
import Lib.Complex.Holomorphic.Cauchy

/-!
# Cartwright's theorem on a strip and on a product of half planes

This file bounds a holomorphic function of slow growth by its values on a lattice. The functions
have values in a complex normed space, and `1 / R` is small and plays the part of the exponential
type. Unlike the classical theorem, these forms assume a bound and improve it. If `F` is at most
`δ exp (t / R)` on the strip `|Re ζ| ≤ t`, with `12 ≤ R ≤ t`, and at most `δ / 2` at the even
multiples of `i`, then `‖F ζ‖ ≤ δ exp (|Re ζ| / R)` on the strip (`cartwright_strip`).
For by Hadamard's three lines theorem `F` grows slowly off the imaginary axis, so by Schwarz's lemma
it varies little between these points.

Induction on the variables gives a version on a product of upper half planes
(`cartwright_pi_halfPlane`). Let a bounded function be `O(exp (-T / R))` at the points with even
integer real parts and fixed heights `t j ≤ T`. Then it is `O(exp (-s / R))` at the points obtained
by lowering to `s` all heights above `s`, for `12 ≤ R ≤ s ≤ T`. This bounds the decay of cusp forms
in `Lib.Automorphic.Cusp.DecayRate`.

Reference: Cartwright 1936, as Thm 1 of Blank, Ulanovskii, On Cartwright's theorem, 2016.
-/

open Filter Metric Set

namespace Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {B M R δ : ℝ}

section Strip

variable {F : ℂ → V} {t : ℝ} {ζ : ℂ} (hF : ∀ ζ : ℂ, |ζ.re| ≤ t → DifferentiableAt ℂ F ζ)
include hF

/-- Let `F` be holomorphic on the strip `|Re ζ| ≤ t`, at most `M` on the imaginary axis and at most
`M exp (t / R)` on the strip. Then `‖F ζ‖ ≤ M exp (|Re ζ| / R)` on the strip. -/
theorem norm_le_mul_exp_abs_re (pos : 0 < t) (axis : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M)
    (bound : ∀ ζ : ℂ, |ζ.re| ≤ t → ‖F ζ‖ ≤ M * Real.exp (t / R)) (hζ : |ζ.re| ≤ t) :
    ‖F ζ‖ ≤ M * Real.exp (|ζ.re| / R) := by
  -- Replacing `F z` by `F (-z)`, let `ζ` lie in the right half of the strip.
  wlog right : 0 ≤ ζ.re generalizing F ζ
  · have reflected : ‖F (- -ζ)‖ ≤ M * Real.exp (|(-ζ).re| / R) :=
      this (F := (F <| -·)) (fun z hz => (hF _ (by simpa)).comp z (by fun_prop))
        (fun z hz => axis _ (by simpa)) (fun z hz => bound _ (by simpa)) (by simpa)
        (neg_nonneg.2 (le_of_not_ge right))
    simpa using reflected
  rw [abs_of_nonneg right] at hζ ⊢
  have holomorphic : DifferentiableOn ℂ F (closure (re ⁻¹' Ioo 0 t)) := by
    rw [closure_preimage_re, closure_Ioo pos.ne]
    exact fun z hz => (hF z (by grind)).differentiableWithinAt
  have bounded : BddAbove (norm ∘ F '' (re ⁻¹' Icc 0 t)) :=
    ⟨_, forall_mem_image.2 fun z hz => bound z (by grind)⟩
  -- Apply Hadamard's three lines theorem to this half.
  have nonneg : 0 ≤ M := (norm_nonneg _).trans (axis 0 rfl)
  calc ‖F ζ‖ ≤ M ^ (1 - ζ.re / t) * (M * Real.exp (t / R)) ^ (ζ.re / t) := by
        simpa using HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' pos ⟨right, hζ⟩
          holomorphic.diffContOnCl bounded axis fun z hz => bound z (by grind)
    _ = M * Real.exp (t / R) ^ (ζ.re / t) := by
        simp [Real.mul_rpow nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.rpow_add' nonneg]
    _ = _ := by simp [← Real.exp_mul, div_mul_div_cancel₀', pos.ne']

/-- **Cartwright's theorem** on a strip. Let `12 ≤ R ≤ t`, and let `F` be holomorphic and at most
`δ exp (t / R)` on the strip `|Re ζ| ≤ t`, and at most `δ / 2` at the even multiples of `i`. Then
`‖F ζ‖ ≤ δ exp (|Re ζ| / R)` on the strip. The number `12` makes the variation of `F` over a
distance `1`, which the proof bounds by `6 / R` times a bound on the imaginary axis, at most half
that bound. -/
theorem cartwright_strip (hR : R ∈ Icc 12 t)
    (bound : ∀ ζ : ℂ, |ζ.re| ≤ t → ‖F ζ‖ ≤ δ * Real.exp (t / R))
    (values : ∀ l : ℤ, ‖F (2 * l * I)‖ ≤ δ / 2) (hζ : |ζ.re| ≤ t) :
    ‖F ζ‖ ≤ δ * Real.exp (|ζ.re| / R) := by
  -- It is enough that `‖F‖ ≤ δ` on the imaginary axis. For this, improve each bound `S ≥ δ` on
  -- the axis to `(δ + S) / 2` at each point `r`. The claim holds with `S` in place of `δ`.
  obtain ⟨large, wide⟩ := hR
  have pos : 0 < t := by linarith
  refine norm_le_mul_exp_abs_re hF pos ?_ bound hζ
  refine Real.le_of_forall_le_half (K := {r | r.re = 0}) ⟨_, fun r hr => bound r (by grind)⟩
    fun S le axis r (hr : r.re = 0) => ?_
  have nonneg : 0 ≤ S := (norm_nonneg _).trans (axis 0 rfl)
  have lines {z : ℂ} : |z.re| ≤ t → ‖F z‖ ≤ S * Real.exp (|z.re| / R) :=
    norm_le_mul_exp_abs_re hF pos axis fun z hz => by grw [bound z hz, le]
  -- So `‖F‖ ≤ e S ≤ 3 S` on the disc of radius `R` about `r`, and by Schwarz's lemma the value at
  -- `r` is near that at the nearest even multiple of `i`.
  have re_le {z : ℂ} (hz : z ∈ ball r R) : |z.re| ≤ R := by
    simpa [hr] using (abs_re_le_norm _).trans (mem_ball_iff_norm.1 hz).le
  have disc (z) (hz : z ∈ ball r R) : ‖F z‖ ≤ S * 3 := by
    grw [lines ((re_le hz).trans wide), re_le hz, div_self_le_one, Real.exp_one_lt_three]
  let l := round (r.im / 2)
  have near : ‖2 * l * I - r‖ ≤ 1 := by
    grw [norm_le_abs_re_add_abs_im]
    simpa [hr] using by grind [abs_sub_round (r.im / 2)]
  have schwarz : ‖F (2 * l * I) - F r‖ ≤ 2 * (S * 3) / R * ‖2 * l * I - r‖ :=
    SeveralVariables.norm_sub_le_of_forall_mem_ball_norm_le
      (fun z hz => (hF z ((re_le hz).trans wide)).differentiableWithinAt) disc
      (mem_ball_iff_norm.2 (by linarith))
  grw [near, ← large] at schwarz
  linarith [norm_le_insert (F (2 * l * I)) (F r), values l]

end Strip

/-- **Cartwright's theorem** on a product of half planes. Let `F` be holomorphic and at most `B` on
a product of closed upper half planes, and let `0 ≤ t j ≤ T` and `12 ≤ R ≤ s ≤ T`. If `F` is at most
`B exp (-T / R)` at the points `(2 m j + i t j)` for all integer vectors `m`, then it is at most
`2 ^ |ι| B exp (-s / R)` at the points `(2 m j + i min s (t j))`. -/
theorem cartwright_pi_halfPlane {ι : Type*} [Fintype ι] {F : (ι → ℂ) → V}
    (hF : ∀ z : ι → ℂ, (∀ j, 0 ≤ (z j).im) → DifferentiableAt ℂ F z)
    (bound : ∀ z : ι → ℂ, (∀ j, 0 ≤ (z j).im) → ‖F z‖ ≤ B) {t : ι → ℝ} {s T : ℝ}
    (ht : ∀ j, t j ∈ Icc 0 T) (hR : R ∈ Icc 12 s) (le : s ≤ T)
    (values : ∀ m : ι → ℤ, ‖F fun j => 2 * m j + I * t j‖ ≤ B * Real.exp (-T / R)) (m : ι → ℤ) :
    ‖F fun j => 2 * m j + I * min s (t j)‖ ≤ 2 ^ Fintype.card ι * B * Real.exp (-s / R) := by
  -- Induct on the set `S` of the variables whose height is lowered to `s`; the others keep theirs.
  classical
  have nonneg : 0 ≤ B := (norm_nonneg _).trans (bound 0 (by simp))
  obtain ⟨large, wide⟩ := hR
  let point (S : Finset ι) (s : ℝ) (m : ι → ℤ) (j) : ℂ :=
    2 * m j + I * (if j ∈ S then s else t j : ℝ)
  suffices ∀ S : Finset ι, (∀ j ∈ S, s ≤ t j) →
      ‖F (point S s m)‖ ≤ 2 ^ S.card * B * Real.exp (-s / R) by
    grw [← Finset.card_le_univ {j | s ≤ t j}]
    · simpa [point, min_def] using this {j | s ≤ t j} (by simp)
    · exact one_le_two
  intro S high
  induction S using Finset.induction_on_min_value t generalizing s m with
  | empty => simpa [point] using (values m).trans (by grw [le])
  | insert a S ha least ih =>
    -- Let `t a` be the least height. On the line `z` all these variables move together: at `ζ` they
    -- have the height `t a - Re ζ`.
    have s_le : s ≤ t a := high a (by simp)
    let e (j) : ℤ := if j ∈ insert a S then 1 else 0
    let z (ζ : ℂ) (j) : ℂ := point S (t a) m j - I * ζ * e j
    have upper {ζ : ℂ} (hζ : |ζ.re| ≤ t a) (j) : 0 ≤ (z ζ j).im := by
      simp [z, point, e, apply_ite im]
      grind
    have shifted (l : ℤ) : z (2 * l * I) = point S (t a) (m + l • e) := by
      ext j
      simp [z, point]
      grind [I_sq]
    have lowered : z (t a - s) = point (insert a S) s m := by
      ext j
      simp [z, point, e]
      grind
    -- By induction the values at the even points of the line are at most `δ / 2`.
    set δ := 2 ^ (S.card + 1) * B * Real.exp (-t a / R) with hδ
    have lattice (l : ℤ) : ‖F (z (2 * l * I))‖ ≤ δ / 2 := calc
      _ ≤ 2 ^ S.card * B * Real.exp (-t a / R) := by
        rw [shifted]
        exact ih (ht a).2 _ (wide.trans s_le) least
      _ = δ / 2 := by ring
    have bounded (ζ : ℂ) (hζ : |ζ.re| ≤ t a) : ‖F (z ζ)‖ ≤ δ * Real.exp (t a / R) := by
      grw [bound _ (upper hζ), hδ, ← one_le_pow₀ one_le_two]
      simp [mul_assoc, ← Real.exp_add, neg_div]
    -- Cartwright's theorem on a strip about the line bounds the value at the lowered point.
    have height : |(t a - s : ℂ).re| = t a - s := by simp [s_le]
    calc ‖F (point (insert a S) s m)‖ ≤ δ * Real.exp ((t a - s) / R) := by
          rw [← lowered, ← height]
          exact cartwright_strip (fun ζ hζ => (hF _ (upper hζ)).comp ζ (by fun_prop))
            ⟨large, wide.trans s_le⟩ bounded lattice (by linarith)
      _ = _ := by
          rw [Finset.card_insert_of_notMem ha, hδ, mul_assoc, ← Real.exp_add]
          ring_nf

end Complex

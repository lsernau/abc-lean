import Lib.Recurrence.Dominant
import Lib.Recurrence.Orbit

/-!
# Effective bounds for stable and oscillating power sums

This file finds explicit ranges in which the dominant part of a power sum `∑ Qᵢ(m) zᵢ ^ m` has a
known sign. The sum is *small* (`IsSmallPowerSum`): real, non-degenerate, and with algebraic data
whose degrees and heights are bounded at the level `t` of a scale of bounds `τ`. Its roots lie on
the unit circle, a case to which `IsSmallPowerSum.exists_circle` reduces, so its *dominant part* is
`Re ∑ Qᵢ(x) zᵢ ^ m` over all roots. The sum is *stable* if this is non-negative for all `m` and all
large real `x`, and *oscillating* if the coefficient of the top power of `x`, the *leading term*, is
negative at some `m`. For `exp (i θ) = (3 + 4 i) / 5`, the sum `2 + cos m θ` is stable and `cos m θ`
is oscillating.

If the sum is stable, "large" can be made explicit (`dominantPart_nonneg_of_isStableClass`). If it
is oscillating, the dominant part at `x = m` is negative for some `m` in an explicit interval
(`exists_dominantPart_neg_of_isOscillatingClass`). Both proofs use that the infimum of a real
sequence `∑ aᵢ zᵢ ^ m` is algebraic of bounded degree and height over the `aᵢ`
(`iInf_re_sum_mem_smallPolyRoots`). The results are used in `New.Corollaries.PowerSum.Recurrence`
to decide positivity.

Reference: Ouaknine–Worrell, Ultimate positivity is decidable for simple linear recurrence
sequences, ICALP 2014, Thm 3.1 (Masser), Thm 3.4 (Kronecker), Props. 3.5, 4.2.
-/

open Polynomial ComplexConjugate Size

namespace Recurrence

variable {s t v : ℕ} {z : Fin s → Circle} {Q : Fin s → ℂ[X]} {τ : GrowthScale}

namespace IsSmallPowerSum

variable (h : IsSmallPowerSum τ t (z ·) Q)
include h

/-- **The stable case.** Let `∑ Qᵢ(m) zᵢ ^ m` have roots on the unit circle, and degrees and heights
bounded by `τ t` (`IsSmallPowerSum`). If `Re ∑ Qᵢ(x) zᵢ ^ m` is non-negative for all `m` and all
large real `x` (`stable`), then it is so for all `m` and all `x ≥ 2 ^ 2 ^ τ (t + 80)`. -/
theorem dominantPart_nonneg_of_isStableClass (stable : IsStableClass (z ·) Q) {x : ℝ}
    (hx : 2 ^ 2 ^ τ (t + 80) ≤ x) (m : ℕ) : 0 ≤ dominantPart (z ·) Q x m := by
  -- All roots are dominant, so the dominant part is the real part of the whole sum.
  simp only [IsStableClass, dominantPart, dominantIndices_coe] at stable ⊢
  have real (x : ℝ) (m : ℕ) : (∑ i, (Q i).eval ↑x * z i ^ m).im = 0 := by
    simpa only [dominantIndices_coe] using h.im_sum (by simp [← eval_map_apply]) m
  -- Its infimum `φ x` is continuous in `x`, and a small root over `x`.
  let φ (x : ℝ) := ⨅ m : ℕ, (∑ i, (Q i).eval ↑x * z i ^ m).re
  have continuous : Continuous φ := Circle.continuous_iInf_re_sum.comp (by fun_prop)
  have small (x : ℝ) : ↑(φ x) ∈ smallPolyRoots (τ (t + 75)) {(x : ℂ)} :=
    iInf_re_sum_mem_smallPolyRoots (by small [h.card_le]) (by small [h.root_mem]) (real x)
      fun i => h.eval_mem_roots i rfl (by simp)
  -- It is not negative at all large `x'`, so not at `x`.
  have late : ∀ᶠ x' in .atTop, 0 ≤ φ x' :=
    (Filter.eventually_atTop.2 stable).mono fun _ => le_ciInf
  calc 0 ≤ φ x := nonneg_of_frequently_nonneg hx continuous small late.frequently
    _ ≤ (∑ i, (Q i).eval ↑x * z i ^ m).re := ciInf_le (Circle.bddBelow_re_sum z _) m

/-- **Where the dominant part is negative.** Let `∑ Qᵢ(m) zᵢ ^ m` be real and non-degenerate, with
roots on the unit circle, and with degrees and heights bounded by the term `τ t` of a fast-growing
sequence (`IsSmallPowerSum`). If the coefficient of the top power of `x` in `Re ∑ Qᵢ(x) zᵢ ^ m` is
negative for some `m` (`oscillating`), then the value at `x = m` is negative for some `m` with
`τ v ≤ m ≤ 2 ^ τ (v + 80)`. The lower bound, with `hv`, makes the lower powers of `x` negligible;
the upper one comes from Kronecker's theorem. -/
theorem exists_dominantPart_neg_of_isOscillatingClass (oscillating : IsOscillatingClass (z ·) Q)
    (hv : 2 ^ τ (t + 78) ≤ τ v) :
    ∃ m : ℕ, τ v ≤ m ∧ m ≤ 2 ^ τ (v + 80) ∧ dominantPart (z ·) Q m m < 0 := by
  -- The leading term is a power sum `f`. Its infimum is negative and a small root.
  set e := dominantDegree (z ·) Q
  set N := τ v
  let f (m : ℕ) := (∑ i, (Q i).coeff e * z i ^ m).re
  have lead_eq (m : ℕ) : dominantLead (z ·) Q m = f m := by rw [dominantLead, dominantIndices_coe]
  have neg : ⨅ m : ℕ, f m < 0 :=
    (ciInf_lt_iff (Circle.bddBelow_re_sum z _)).2
      (oscillating.imp fun (m : ℕ) => (lead_eq m).symm.trans_lt)
  have real (m : ℕ) : (∑ i, (Q i).coeff e * z i ^ m).im = 0 := by
    simpa only [dominantIndices_coe] using h.im_sum (L := (·.coeff e)) (by simp) m
  have small : ↑(⨅ m : ℕ, f m) ∈ smallPolyRoots (τ (t + 40)) (∅ : Set ℂ) :=
    iInf_re_sum_mem_smallPolyRoots (by small [h.card_le]) h.root_mem real (h.coeff_mem · e)
  -- So it is not near zero, by Liouville's inequality, and neither is some value `f k`.
  have inf_lt : ⨅ m : ℕ, f m < -(2 ^ τ (t + 43))⁻¹ := lt_neg.1 <| by
    simpa [abs_of_neg neg] using inv_lt_norm_of_mem_smallPolyRoots small (mod_cast neg.ne)
  obtain ⟨k, gap⟩ : ∃ k : ℕ, f k < -(2 ^ τ (t + 43))⁻¹ := exists_lt_of_ciInf_lt inf_lt
  -- By Kronecker's theorem `z ^ k` is near some `z ^ m` with `m` in the window.
  have high : t + 78 < v := τ.strictMono.lt_iff_lt.1 (Nat.lt_two_pow_self.trans_le hv)
  obtain ⟨m, le_m, m_le, near⟩ : ∃ m : ℕ, N ≤ m ∧ m ≤ 2 ^ τ (v + 80) ∧
      ∀ i, ‖(z i : ℂ) ^ k - z i ^ m‖ ≤ 1 / N :=
    exists_mem_Icc_norm_pow_sub_le (by small [h.card_le]) (by small [h.root_mem]) k
  have drift : |f k - f m| ≤ 2 ^ τ (t + 3) * (1 / N) := by
    simpa only [f, mul_sub, Finset.sum_sub_distrib, Complex.sub_re] using
      h.abs_re_sum_le e (by positivity) near
  refine ⟨m, le_m, m_le, ?_⟩
  -- The terms of lower degree add at most `2 ^ τ (t + 4) / m` to the leading term.
  have N_pos : 0 < N := τ.one_le v
  have lower : |dominantPart (z ·) Q m m - m ^ e * f m| ≤ m ^ e * (2 ^ τ (t + 4) / m) :=
    lead_eq m ▸ h.abs_dominantPart_sub_le (mod_cast N_pos.trans_le le_m) m
  -- The two errors together are at most the gap, as `N` is large.
  have errors : ((2 ^ τ (t + 3) + 2 ^ τ (t + 4)) / N : ℝ) ≤ (2 ^ τ (t + 43))⁻¹ := by
    have le : (2 ^ τ (t + 3) + 2 ^ τ (t + 4)) * 2 ^ τ (t + 43) ≤ N := hv.trans' (by small)
    simpa [field] using (mod_cast le)
  have lead_neg : f m + 2 ^ τ (t + 4) / m < 0 :=
    calc f m + 2 ^ τ (t + 4) / m ≤ f m + 2 ^ τ (t + 4) / N := by gcongr
      _ ≤ f k + (2 ^ τ (t + 3) + 2 ^ τ (t + 4)) / N := by
          linear_combination neg_le_of_abs_le drift
      _ < 0 := by linarith [errors, gap]
  calc dominantPart (z ·) Q m m ≤ m ^ e * (f m + 2 ^ τ (t + 4) / m) := by
        linarith [le_of_abs_le lower]
    _ < 0 := mul_neg_of_pos_of_neg (pow_pos (mod_cast N_pos.trans_le le_m) e) lead_neg

end IsSmallPowerSum

end Recurrence

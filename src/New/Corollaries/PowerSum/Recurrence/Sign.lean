import Lib.Growth.Exponential
import Lib.Recurrence.Dominant
import New.Corollaries.PowerSum.LargeIndex

/-!
# The sign of a power sum at a large index

This file is the first half of deciding the sign of a recurrence sequence: from an explicit index
on, a real power sum `S(m) = ∑ Qᵢ(m) βᵢ ^ m` (`expPolySum`) has the sign of `D(m, m)`. Here the
*dominant part* `D(x, m)` is the real part of `∑ Qᵢ(x) βᵢ ^ m` over the `βᵢ` of largest modulus
(`dominantPart`, defined like `expPolySum` in `Definitions.Recurrence`); this file needs
only `x = m`. The sum is assumed *small* of level `t` (`IsSmallPowerSum τ t β Q`): it is real and
of bounded order, the `βᵢ` and `Qᵢ` are nonzero, no `βᵢ / βⱼ` with `i ≠ j` is a root of unity, and
the `βᵢ` and the coefficients of the `Qᵢ` are roots of integer polynomials of degree and logarithmic
height at most `τ t`. The scale `τ` (see `LargeIndex`) at least squares at each step; an example is
`τ t = 2 ^ 2 ^ 2 ^ t`.

For a nonempty sum and `m ≥ 2 ^ 2 ^ τ (t + 80)` we show `|S - D| < |S|`, so that `S` and `D` are
nonzero and have the same sign (`IsSmallPowerSum.mul_dominantPart_pos`).
By Liouville's inequality the other roots are
smaller than a dominant root `βₖ` by a factor `exp (-ε)`, `ε = 2 ^ (-τ (t + 45))`. By `LargeIndex`
on the scale `2 ^ τ`, `|S| > exp (-ε m) (∑ |Qᵢ(m)|) |βₖ| ^ m`, and this is at least `|S - D|`.
`Recurrence.Dichotomy` applies this to recurrence sequences.
-/

open NumberField Polynomial Size

namespace Recurrence.IsSmallPowerSum

variable {s t m : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {τ : GrowthScale}

variable (h : IsSmallPowerSum τ t β Q)
include h

/-- A small power sum is also small for the scale `2 ^ τ`, over every set of constants. -/
theorem expSameDim (S : Set ℂ) : IsSmallPowerSum τ.expSameDim t β Q S where
  __ := h
  root_mem i := smallPolyRoots_mono Nat.lt_two_pow_self.le S.empty_subset (h.root_mem i)
  coeff_mem i l := smallPolyRoots_mono Nat.lt_two_pow_self.le S.empty_subset (h.coeff_mem i l)

/-- **Gap between the moduli.** Let the `βᵢ` be algebraic of degree and logarithmic height at most
`τ t`, a term of a fast growing sequence. If `|βᵢ| < |βₖ|`, then `|βᵢ| ≤ |βₖ| / exp ε` with
`ε = 2 ^ (-τ (t + 45))`, by Liouville's inequality for `1 - |βᵢ / βₖ|`. -/
theorem norm_le_div_exp {i k : Fin s} (lt : ‖β i‖ < ‖β k‖) :
    ‖β i‖ ≤ ‖β k‖ / Real.exp (2 ^ τ (t + 45))⁻¹ := by
  have pos : 0 < ‖β k‖ := lt.trans_le' (norm_nonneg _)
  have gap_pos : 0 < 1 - ‖β i / β k‖ := by rwa [sub_pos, norm_div, div_lt_one pos]
  have mem : (1 - ‖β i / β k‖ : ℂ) ∈ smallPolyRoots (τ (t + 42)) ∅ :=
    sub_mem_smallPolyRoots one_mem_smallPolyRoots
      (norm_mem_smallPolyRoots (by simp) (div_mem_smallPolyRoots (h.root_mem i) (h.root_mem k)))
  have lt_gap : (2 ^ τ (t + 45))⁻¹ < |1 - ‖β i / β k‖| :=
    mod_cast inv_lt_norm_of_mem_smallPolyRoots mem (mod_cast gap_pos.ne')
  rw [div_eq_mul_inv, ← Real.exp_neg, ← div_le_iff₀' pos, ← norm_div]
  linarith [Real.add_one_le_exp (-(2 ^ τ (t + 45))⁻¹), abs_of_pos gap_pos]

variable (hs : 0 < s) (large : 2 ^ 2 ^ τ (t + 80) ≤ m)
include hs large

/-- For a nonempty sum and `m ≥ 2 ^ 2 ^ τ (t + 80)`, the terms whose roots do not have the
largest modulus add up to less than the whole sum in absolute value. -/
theorem norm_sum_compl_lt :
    ‖∑ i ∈ (dominantIndices β)ᶜ, (Q i).eval (m : ℂ) * β i ^ m‖ < ‖expPolySum β Q m‖ := by
  -- Compare with the powers of a dominant root `β k`, whose coefficient is not zero.
  obtain ⟨k, hk⟩ := dominantIndices_nonempty hs β
  have coeff_ne : (Q k).eval (m : ℂ) ≠ 0 :=
    h.eval_ne_zero (le_trans (by small) (Nat.lt_two_pow_self.le.trans large)) k
  -- The gap `ε` between the moduli pays for the cancellation.
  let ε : ℝ := (2 ^ τ (t + 45))⁻¹
  have rate : 1 + ∑ i, absLogHeight₁ (β i) ≤ τ.expSameDim (t + 60) * ε := by
    have le : (1 + s * (2 * τ t)) * 2 ^ τ (t + 45) ≤ 2 ^ τ (t + 60) := by small [h.card_le]
    grw [absLogHeight₁_le_of_mem_smallPolyRoots_empty (h.root_mem _)]
    simpa [ε, field] using (Nat.cast_le (α := ℝ)).2 le
  have gap (i) (hi : i ∈ (dominantIndices β)ᶜ) : ‖β i‖ ≤ ‖β k‖ / Real.exp ε :=
    h.norm_le_div_exp <| by
      grind [norm_le_dominantModulus β i, mem_dominantIndices, Finset.mem_compl]
  calc _ ≤ ∑ i ∈ (dominantIndices β)ᶜ, ‖(Q i).eval (m : ℂ)‖ * (‖β k‖ / Real.exp ε) ^ m :=
        norm_sum_le_of_le _ fun i hi => by grw [norm_mul, norm_pow, gap i hi]
    _ ≤ (∑ i, ‖(Q i).eval (m : ℂ)‖) * ‖β k‖ ^ m / Real.exp (m * ε) := by
        grw [← Finset.sum_mul, Finset.subset_univ _ᶜ, div_pow, Real.exp_nat_mul, mul_div_assoc]
    _ < _ := (div_lt_iff₀' (Real.exp_pos _)).2
        ((h.expSameDim _).sum_norm_mul_lt_exp_mul_norm_sum large rate coeff_ne)

/-- **The dominant part decides the sign.** Let the sum be nonempty and `m ≥ 2 ^ 2 ^ τ (t + 80)`. As
part of `IsSmallPowerSum`, the sum is real and the `βᵢ` and `Qᵢ` are nonzero; let the real number
`v` be its value at `m`. Then `v` and the dominant part `D(m, m) = Re ∑ Qᵢ(m) βᵢ ^ m`, summed over
the `βᵢ` of largest modulus, are nonzero and have the same sign. -/
theorem mul_dominantPart_pos {v : ℝ} (hv : v = expPolySum β Q m) :
    0 < v * dominantPart β Q m m := by
  -- The difference `v - D` is the real part of the sum `r` of the other terms, and `|r| < |v|`.
  let r := ∑ i ∈ (dominantIndices β)ᶜ, (Q i).eval (m : ℂ) * β i ^ m
  have split : v = r.re + dominantPart β Q m m :=
    congrArg Complex.re (hv.trans (Finset.sum_compl_add_sum (dominantIndices β) _).symm)
  have abs_lt : |v - dominantPart β Q m m| < |v| := by
    grw [sub_eq_of_eq_add split, Complex.abs_re_le_norm, h.norm_sum_compl_lt hs large, ← hv,
      Complex.norm_real, Real.norm_eq_abs]
  nlinarith [sq_lt_sq.2 abs_lt]

end Recurrence.IsSmallPowerSum

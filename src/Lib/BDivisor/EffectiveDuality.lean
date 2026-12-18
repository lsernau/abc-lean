import Lib.BDivisor.Duality

/-!
# Duality between divisors with sections and curves, with bounds

This file makes the duality between pseudo-effective divisors and movable curves explicit. Let `w`
be finitely many generators of a function field `K / k` of dimension `n` in characteristic zero, and
`x` finitely many functions. Write `(w)`, `(x)` for their divisors of poles and `ℓ(D)` for the
number of independent sections of a b-divisor `D` (a divisor on all models at once). Let `(x)` have
at most the degree of `(w)` on the curves through the generic point. Then for each `R` a multiple of
`R ((w) - (x)) + 2 (w)` has a section, with a bound that depends only on `n`, `R` and the degree of
the variety, the volume of `(w)` (`effective_duality`).

By duality `R ((w) - (x)) + 2 (w)` has at least the volume of `(w)`. It remains to bound sections
from below by the volume. For `t (w)` the Hilbert function shows that `n! ℓ` falls short of the
volume by an explicit `O(tⁿ⁻¹)`, and the defect `vol (X + n (w) + (x)) - n! ℓ(X)` does not grow when
`(x)` is subtracted from `X` (`antitone_volume_sub_factorial_mul_ell`). The result is used to
compare heights, in `Lib.Height.Transfer.Generic`.

Reference: Boucksom, Demailly, Păun, Peternell, The pseudo-effective cone of a compact Kähler
manifold and varieties of negative Kodaira dimension, 2004/2013, Thms 0.2, 2.2; Lazarsfeld,
Positivity in Algebraic Geometry I, 2004, §2.2.
-/

open IntermediateField Set

namespace FunctionField.CartierBDivisor

variable {k K ι κ : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Fintype ι] [Fintype κ]
  {n : ℕ} [HasDimension k K n] {w : κ → K} {x : ι → K} (top : adjoin k (range w) = ⊤)
include top

/-- **Subtracting a divisor of poles does not raise the defect.** Let `w` generate `K / k`, of
dimension `n` and characteristic zero, and put `B = n (w) + (x)`, a sum of divisors of poles. The
*defect* of `X` is `vol (X + B) - n! ℓ(X)`, where `ℓ(X)` is the number of independent sections. For
`X = D - m (x)` it does not increase with `m`. -/
theorem antitone_volume_sub_factorial_mul_ell (D : CartierBDivisor k K) :
    letI V := poleDivisor k x
    Antitone fun m : ℕ ↦
      (D - m • V + (n • poleDivisor k w + V)).volume - n.factorial * (D - m • V).ell := by
  -- What `n! ℓ` loses in a step is at most what the volume loses.
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have step := factorial_mul_ell_add_volume_le (x := x) (u := x) (D := D - m • poleDivisor k x)
    top (by simpa using isNonnegOnMovableCurves_zero) le_rfl
  rw [add_assoc] at step
  rw [succ_nsmul, ← sub_sub, sub_add_add_cancel]
  linarith

/-- **Effective duality.** Let `w` generate `K / k`, of dimension `n`, and let the divisor of poles
`(x)` have at most the degree of `(w)` on each curve through the generic point. Let
`c ≥ vol (w) + n + 2`. For each `R` and each `s` above an explicit bound, `s (R + 2) (w) - s R (x)`
has a nonzero section. -/
theorem effective_duality (h : (poleDivisor k w - poleDivisor k x).IsNonnegOnMovableCurves)
    {c R s : ℕ} (degree : (poleDivisor k w).volume + (n + 2) ≤ c)
    (large : n * c * (R + 3) ^ (n - 1) + c < s) :
    ((s * (R + 2)) • poleDivisor k w - (s * R) • poleDivisor k x).sections ≠ ⊥ := by
  -- Let `d = vol L` and `t = s (R + 2) = j + d`. We show that `X = t L - s R V` has a section.
  obtain ⟨d, d_eq, hilbert⟩ := exists_volume_eq_and_mul_pow_le (n := n) top
  rw [d_eq] at degree
  norm_cast at degree
  set L := poleDivisor k w
  set V := poleDivisor k x
  set t := s * (R + 2) with t_eq
  set X := t • L - (s * R) • V
  obtain ⟨j, j_eq : t = j + d⟩ := Nat.exists_eq_add_of_le' (show d ≤ t by lia)
  have ⟨L_nonneg, V_nonneg⟩ : 0 ≤ L ∧ 0 ≤ V := ⟨poleDivisor_nonneg, poleDivisor_nonneg⟩
  have j_add : j + c ≤ s * (R + 3) := by lia
  -- By duality each `R (L - V) + L` is big, so adding it does not lower a volume.
  have pos : L.IsBig := isBig_poleDivisor (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top)
  have big (R : ℕ) : (R • (L - V) + L).IsBig := (h.nsmul R).add_isBig pos
  let B := n • L + V
  have lower : s • (L + (R • (L - V) + L)) = X := by
    unfold X t
    module
  have upper : t • L + B + (1 • (L - V) + L) ≤ (j + c) • L := by
    grw [← degree, j_eq]
    exact le_of_eq (by unfold B; module)
  -- If `X` has no section, its defect is at least `vol (s L)`. It is at most the defect of `t L`.
  intro bot
  have defect := calc s ^ n * L.volume
    _ ≤ (X + B).volume - n.factorial * X.ell := by
      grw [(big R).volume_le_volume_add L, ← volume_nsmul, lower, ell, bot,
        ← show 0 ≤ B by positivity]
      simp
    _ ≤ (t • L + B).volume - n.factorial * (t • L).ell := by
      simpa using antitone_volume_sub_factorial_mul_ell (x := x) top (t • L) (s * R).zero_le
    _ ≤ ((j + c) • L).volume - (d * j ^ n : ℕ) := by
      grw [(big 1).volume_le_volume_add, upper, hilbert, Nat.cast_mul, j_eq]
    _ = ((j + c) ^ n - j ^ n) * L.volume := by
      simp [volume_nsmul, d_eq, mul_sub, mul_comm]
  -- But `(j + c)ⁿ - jⁿ ≤ n c (j + c)ⁿ⁻¹ < sⁿ`. Here `n = r + 1`; multiply the bound on `s` by
  -- `s ^ r`.
  refine (le_of_mul_le_mul_right defect pos).not_gt ?_
  obtain _ | r := n
  · simp
  have s_pos : 0 < s := large.pos
  replace large : c * (r + 1) * (R + 3) ^ r < s := by lia
  rify at large j_add
  calc ((j + c) ^ (r + 1) - j ^ (r + 1) : ℝ) ≤ c * (r + 1) * (j + c) ^ r := by
        simpa [abs_of_nonneg, add_nonneg] using
          le_of_abs_le (abs_pow_sub_pow_le (j + c : ℝ) j (r + 1))
    _ < s ^ (r + 1) := by grw [j_add, mul_pow, mul_left_comm, large, pow_succ]

end FunctionField.CartierBDivisor

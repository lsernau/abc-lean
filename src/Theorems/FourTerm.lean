import Definitions.NumberField.Radical
import Theorems.Bridge.Northcott
import Lib.Growth.Ackermann
import New.Corollaries.FourTerm.Main

/-!
# The four-term Fermat equation

Let `K` be a number field, `N = 7` or `N ≥ 9`, and `c₀, …, c₃` nonzero elements of `K`. The diagonal
surface `∑ cᵢ xᵢ ^ N = 0` is a twist of the Fermat surface. Over an algebraic closure of `K` it
contains the `3 N ^ 2` lines on which the terms cancel in pairs. Off these lines it has finitely
many `K`-rational points (`fermat_surface_finite`), and their height is bounded explicitly
(`fermat_surface_effective`). Both follow from an inequality of `abc` type for four terms
(`four_term_height_le`). The absolute height of a projective point is Mathlib's relative height
`Height.logHeight` divided by the degree `d = [K : ℚ]`, and `log (rootDiscr K)` is
`log |discr K| / d`. The constant `ack 7 11000` is a value of the Ackermann function and depends
neither on `K` nor on `N`. The exponent `8` is left out because the proof needs the lines to be the
only curves of genus at most one on a Fermat surface, and its two arguments for this (one for
`N = 7`, one for `N ≥ 9`) do not cover `N = 8`.
-/

open NumberField IsDedekindDomain Height Module Real

namespace Theorems

/-- **Diagonal surfaces.** For `N = 7` or `N ≥ 9` and nonzero coefficients `c i`, the surface
`∑ c i * x i ^ N = 0` in projective three-space has finitely many rational points outside the lines
on which two terms cancel. This is the strong form of the Bombieri–Lang conjecture for these
surfaces. Nothing is claimed for `N = 5, 6, 8`, where the surface is also of general type. -/
theorem fermat_surface_finite {K : Type} [Field K] [NumberField K] {N : ℕ}
    (hN : N = 7 ∨ 9 ≤ N) {c : Fin 4 → K} (hc : ∀ i, c i ≠ 0) :
    {P : Projectivization K (Fin 4 → K) | ∑ i, c i * P.rep i ^ N = 0 ∧
      ∀ i j, i ≠ j → c i * P.rep i ^ N + c j * P.rep j ^ N ≠ 0}.Finite := by
  -- The height of a point off the lines is bounded, and Northcott's theorem applies.
  obtain ⟨B, height_le⟩ : ∃ B : ℝ, ∀ x : Fin 4 → K, ∑ i, c i * x i ^ N = 0 →
      (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → N * absLogHeight x ≤ B :=
    ⟨_, fun _ ↦ FourTerm.mul_absLogHeight_le (GrowthScale.absorbs_ackermann (by omega)) hN hc⟩
  refine (Bridge.finite_setOf_logHeight_rep_le K _ (finrank ℚ K * (B / N))).subset ?_
  rintro P ⟨on_surface, off_lines⟩
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  grw [Set.mem_ofPred_eq, ← finrank_mul_absLogHeight,
    (le_div_iff₀' N_pos).2 (height_le P.rep on_surface off_lines)]

/-- **The height of a point on a diagonal surface.** Let `N = 7` or `N ≥ 9`, let the `c i` be
nonzero, and let `∑ c i * x i ^ N = 0` with no two terms summing to zero. Then
`N h(x) ≤ h(c⁻¹) + C (R + (1 + log d) ^ C + log |discr K| / d)` with `C = ack 7 11000`. Here `h` is
the absolute height, `c⁻¹` is the point `(c₀⁻¹ : ⋯ : c₃⁻¹)`, and `R` is the sum of the logarithms of
the norms of the primes at which two coefficients differ in order, divided by `d = [K : ℚ]`. -/
theorem fermat_surface_effective {K : Type} [Field K] [NumberField K] {N : ℕ}
    (hN : N = 7 ∨ 9 ≤ N) {c x : Fin 4 → K} (hc : ∀ i, c i ≠ 0)
    (sum_eq : ∑ i, c i * x i ^ N = 0)
    (off_lines : ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) :
    N * (logHeight x / finrank ℚ K) ≤ logHeight c⁻¹ / finrank ℚ K + ack 7 11000 *
      (truncatedCount
          {v : HeightOneSpectrum (𝓞 K) | ∃ i j, v.valuation K (c i) ≠ v.valuation K (c j)} +
        (1 + log (finrank ℚ K)) ^ ack 7 11000 + log (rootDiscr K)) := by
  have size_eq (s : ℕ) : ack 7 s = GrowthScale.ackermann 6 (by omega) s := rfl
  rw [← absLogHeight_eq_logHeight_div_finrank, ← absLogHeight_eq_logHeight_div_finrank, add_assoc,
    size_eq]
  exact FourTerm.mul_absLogHeight_le (GrowthScale.absorbs_ackermann (by omega)) hN hc sum_eq
    off_lines

/-- **An inequality of `abc` type for four terms.** Let `u₀ + ⋯ + u₃ = 0` with no two terms summing
to zero, and let `N = 7` or `N ≥ 9`. Let `S` be a finite set of primes outside which `N` divides the
orders of all ratios `u i / u j` of nonzero terms. Then the absolute height of `u` is at most
`C (R + (1 + log d) ^ C + log |discr K| / d)` with `C = ack 7 11000`, where `R` is the sum over `S`
of the logarithms of the norms, divided by `d = [K : ℚ]`. The order of `y` at `v` is
`-WithZero.log (v.valuation K y)`, which is `0` for `y = 0`; so a ratio with a zero term imposes no
condition. -/
theorem four_term_height_le {K : Type} [Field K] [NumberField K] {N : ℕ}
    (hN : N = 7 ∨ 9 ≤ N) {u : Fin 4 → K} (sum_eq : ∑ i, u i = 0)
    (off_lines : ∀ i j, i ≠ j → u i + u j ≠ 0) {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (dvd_order : ∀ v ∉ S, ∀ i j, (N : ℤ) ∣ WithZero.log (v.valuation K (u i / u j))) :
    logHeight u / finrank ℚ K ≤ ack 7 11000 *
      (truncatedCount S + (1 + log (finrank ℚ K)) ^ ack 7 11000 + log (rootDiscr K)) := by
  have size_eq (s : ℕ) : ack 7 s = GrowthScale.ackermann 6 (by omega) s := rfl
  rw [← absLogHeight_eq_logHeight_div_finrank, add_assoc, size_eq]
  exact FourTerm.absLogHeight_le (GrowthScale.absorbs_ackermann (by omega)) hN sum_eq off_lines hS
    fun v hv i j ↦ (dvd_order v hv i j).neg_right

end Theorems

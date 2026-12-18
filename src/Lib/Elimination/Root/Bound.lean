import Lib.Elimination.Arithmetic.Height

/-!
# Absolute values of algebraic numbers of bounded size

This file bounds the absolute values of the roots of polynomials of bounded degree and height.
The *roots of size* `g` over a set `S` of *constants* (`smallPolyRoots g S`) are the
roots of the nonzero one-variable polynomials that arise, by substituting constants, from integer
polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. The letter `σ` denotes an
increasing sequence of such bounds `g` (`GrowthScale`).

In a domain there are finitely many roots of size `g` over a finite set (`finite_smallPolyRoots`). A
valuation ring contains them if it has the nonzero values of size `g` as units
(`smallPolyRoots_subset_valuationSubring`). By Cauchy's bound, a real or complex root of size `g`
over no constants has absolute value at most `2 ^ (g + 1)` (`norm_le_of_mem_smallPolyRoots`), so
below `2 ^ σ t` if `g = σ s` with `s < t` (`norm_lt_two_pow_of_mem_smallPolyRoots`). Applied to the
inverse, this bounds a nonzero root from below (`inv_lt_norm_of_mem_smallPolyRoots`). These
estimates turn algebraic bounds into analytic ones, for instance in `Lib.Elimination.Root.Sign` and
`Lib.Elimination.ComplexPoints.SmallBall`.
-/

open Polynomial Set

namespace Size

variable {σ : GrowthScale} {s g : ℕ}

/-- In a domain there are finitely many roots of size `g` over a finite set of constants. -/
theorem finite_smallPolyRoots {R : Type*} [CommRing R] [IsDomain R] {V : Set R} (hV : V.Finite) :
    (smallPolyRoots g V).Finite := (ncard_smallPolyRoots_le_mul hV).1

/-- If the nonzero elements of size `g` over `S` are units of a valuation ring, then it contains the
roots of size `g` over `S`, as their equations have integral coefficients and a unit in the lead. -/
theorem smallPolyRoots_subset_valuationSubring {K : Type*} [Field K] {O : ValuationSubring K}
    {S : Set K} (unit : ∀ b ∈ smallPolyValues g S, b ≠ 0 → O.valuation b = 1) :
    smallPolyRoots g S ⊆ O := by
  intro a ha
  obtain ⟨P, ne, root, -, small⟩ := exists_polynomial_of_mem_smallPolyRoots ha
  have coeff_mem (i) : P.coeff i ∈ O := by
    obtain zero | coeff_ne := eq_or_ne (P.coeff i) 0
    · simp [zero]
    · exact O.mem_of_valuation_le_one _ (unit _ (small i) coeff_ne).le
  exact O.mem_of_root_of_valuation_leadingCoeff_eq_one (φ := .id K) coeff_mem
    (unit _ (small _) (leadingCoeff_ne_zero.2 ne)) root

variable {𝕜 : Type*} [RCLike 𝕜] {a : 𝕜}

/-- **Cauchy's bound.** A real or complex root of size `g` over no constants has absolute value at
most `2 ^ (g + 1)`. -/
theorem norm_le_of_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g ∅) : ‖a‖ ≤ 2 ^ (g + 1) := by
  -- The coefficients of its equation are integers `n i` of absolute value at most `2 ^ g`.
  obtain ⟨P, ne, root, -, small⟩ := exists_polynomial_of_mem_smallPolyRoots ha
  choose n n_le eq using fun i ↦ mem_smallPolyValues_empty.1 (small i)
  have norm_eq (i) : ‖P.coeff i‖₊ = (n i).natAbs := by
    rw [← eq, ← nnNorm_natAbs, RCLike.nnNorm_natCast]
  have one_le : 1 ≤ ‖P.leadingCoeff‖₊ := by
    have pos : 0 < ‖P.leadingCoeff‖₊ := by simpa
    rw [leadingCoeff, norm_eq] at pos ⊢
    exact mod_cast pos
  have sup_le : (Finset.range P.natDegree).sup (‖P.coeff ·‖₊) ≤ 2 ^ g :=
    Finset.sup_le fun i _ ↦ norm_eq i ▸ mod_cast n_le i
  have le : ‖a‖₊ ≤ 2 ^ (g + 1) :=
    calc ‖a‖₊ ≤ P.cauchyBound := (root.norm_lt_cauchyBound ne).le
      _ ≤ 2 ^ g + 1 := by grw [cauchyBound, sup_le, ← one_le, div_one]
      _ ≤ 2 ^ (g + 1) := mod_cast Nat.pow_lt_pow_succ one_lt_two
  exact_mod_cast le

/-- A real or complex root of size `σ s` over no constants has absolute value below `2 ^ σ t` at
every later level `t`. -/
theorem norm_lt_two_pow_of_mem_smallPolyRoots {t : ℕ} (ha : a ∈ smallPolyRoots (σ s) ∅)
    (lt : s < t := by omega) : ‖a‖ < 2 ^ σ t :=
  (norm_le_of_mem_smallPolyRoots ha).trans_lt <| pow_lt_pow_right₀ one_lt_two <|
    (GrowthScale.add_le le_rfl (σ.two_le s)).trans (σ.mono lt)

/-- **Liouville's inequality.** A nonzero real or complex root of size `σ s` over no constants has
absolute value above `1 / 2 ^ σ t` if `s + 2 < t`: apply Cauchy's bound to its inverse. -/
theorem inv_lt_norm_of_mem_smallPolyRoots {t : ℕ} (ha : a ∈ smallPolyRoots (σ s) ∅) (ne : a ≠ 0)
    (lt : s + 2 < t := by omega) : (2 ^ σ t)⁻¹ < ‖a‖ := by
  rw [inv_lt_comm₀ (by positivity) (norm_pos_iff.2 ne), ← norm_inv]
  exact norm_lt_two_pow_of_mem_smallPolyRoots (inv_mem_smallPolyRoots ha) lt

end Size

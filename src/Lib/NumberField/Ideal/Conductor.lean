import Lib.Elimination.Polynomial.Support
import Lib.Growth.Exponential
import Lib.Elimination.Arithmetic.CommonHypersurface
import Lib.NumberField.Discriminant.Bounds
import Lib.NumberField.Place.LocalError
import Lib.NumberField.Place.Degree

/-!
# Bounds in terms of the conductor of a set of primes

This file provides the estimates behind the bounds in the effective Shafarevich conjecture. For a
finite set `S` of primes of a number field `K` of degree `d` and discriminant `D`, the *conductor*
is the real number `cond S = 1 + ∑_{v ∈ S} log N v + log |D|`. Every bound is `cond S` times a power
`κ s = (d + 2) ^ σ s`. The exponents come from a fixed, rapidly increasing sequence of integers `σ`
(a `GrowthScale`), and each step of an argument raises the index `s`, the *level*, by a constant.

The elements of `K` of height at most `κ s * cond S` form `lowNumbersOfLevel S σ s`. Adding to `S`
the poles of at most `σ s` of them multiplies the conductor by at most a power of `d + 2`
(`exists_cond_le_forall_valuation_le_one`). The logarithm of the number of polynomials of bounded
degree with coefficients of such height is at most `cond S` times a power of `2 d`
(`northcott_mvPolynomial`). These facts are used in `New.Faltings` to bound and count varieties.

Reference: Bombieri, Gubler, Heights in Diophantine Geometry, 2006, Thm 1.6.8 (Northcott's theorem,
here with explicit counts).
-/

open NumberField IsDedekindDomain Module

namespace NumberField

variable {K : Type} [Field K] [NumberField K] {S S' : Finset (HeightOneSpectrum (𝓞 K))}

variable (S) in
/-- The logarithmic *conductor* `1 + ∑_{v ∈ S} log N v + log |D_K|` of a finite set `S` of primes of
`K`, with the discriminant of `K` included. The summand `1` keeps it away from zero. -/
noncomputable def cond : ℝ :=
  1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|

/-- The conductor is `1 + [K : ℚ] · truncatedCount S + log |D_K|`, where `truncatedCount S` is
`(∑_{v ∈ S} log N v) / [K : ℚ]`. -/
theorem cond_eq : cond S = 1 + finrank ℚ K * truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) +
    Real.log |(discr K : ℝ)| := by
  rw [finrank_mul_truncatedCount, finsum_mem_coe_finset]
  rfl

/-- The conductor is at least `(∑ log N l + log |D_K|) / [K : ℚ]`. -/
theorem truncatedCount_add_log_rootDiscr_le_cond :
    truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) + Real.log (rootDiscr K) ≤ cond S := by
  grw [cond_eq, log_rootDiscr_le_log_abs_discr, ← zero_le_one, zero_add,
    ← le_mul_of_one_le_left truncatedCount_nonneg (mod_cast finrank_pos)]

theorem one_add_log_le_cond : 1 + Real.log |(discr K : ℝ)| ≤ cond S := by
  grw [cond_eq, ← truncatedCount_nonneg, mul_zero, add_zero]

theorem one_le_cond : 1 ≤ cond S :=
  le_of_add_le_of_nonneg_left one_add_log_le_cond (log_abs_discr_nonneg K)

theorem truncatedCount_le_cond : truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) ≤ cond S :=
  le_of_add_le_of_nonneg_left truncatedCount_add_log_rootDiscr_le_cond (log_rootDiscr_nonneg K)

variable {σ : GrowthScale} {s t u : ℕ}

local notation "κ" => GrowthScale.exp σ (finrank ℚ K + 2)

theorem mul_cond_le_mul_cond {a b : ℝ} (le : a ≤ b) : a * cond S ≤ b * cond S :=
  mul_le_mul_of_nonneg_right le (zero_le_one.trans one_le_cond)

/-- **Absorption.** A factor `a ≤ κ t` raises a bound `x ≤ κ s * cond S` only to the next level `u`
above `s` and `t`, where `κ s = (d + 2) ^ σ s`. With `x = cond S'`: enlarging `S` to `S'` only
raises the exponent in later bounds. -/
theorem mul_le_pow_mul_cond {a : ℕ} {x : ℝ} (a_le : a ≤ κ t) (x_le : x ≤ κ s * cond S)
    (lt : s < u ∧ t < u := by omega) : a * x ≤ κ u * cond S := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero lt.1.ne_bot
  grw [x_le, ← mul_assoc]
  exact mul_cond_le_mul_cond (by small)

variable (σ S s) in
/-- The *low* numbers of level `s`: the elements of `K` of absolute logarithmic height at most
`(d + 2) ^ σ s` times the conductor `1 + ∑_{v ∈ S} log N v + log |D|`, where `d` is the degree and
`D` the discriminant of `K`. The level `s` selects the exponent from the sequence `σ`. -/
noncomputable abbrev lowNumbersOfLevel : Set K := numbersOfHeightLE K (κ s * cond S)

theorem lowNumbersOfLevel_mono
    (le : s ≤ t := by omega) : lowNumbersOfLevel S σ s ⊆ lowNumbersOfLevel S σ t := fun _ low ↦
  low.trans (mul_cond_le_mul_cond (mod_cast (κ).mono le))

/-- If `cond S' ≤ κ s * cond S`, then numbers that are low for `S'` are low for `S`, at any level
`u` above `s` and their level `t`. -/
theorem lowNumbersOfLevel_subset_of_cond_le (cond_le : cond S' ≤ κ s * cond S)
    (lt : s < u ∧ t < u := by omega) : lowNumbersOfLevel S' σ t ⊆ lowNumbersOfLevel S σ u :=
  fun _ low ↦ low.trans (mul_le_pow_mul_cond le_rfl cond_le lt)

/-- Enlarging a set of primes `S` with control of `cond S = 1 + ∑_{v ∈ S} log N v + log |D_K|`.
Write `κ s = (d + 2) ^ σ s`, where `d = [K : ℚ]` and `σ` is a rapidly increasing sequence of
integers. Let `T` be a finite set of primes for which `(∑_{v ∈ T} log N v) / d` (`truncatedCount T`)
is at most `κ s * cond S`. Then some finite set `S'` that contains `S` and `T` has
`cond S' ≤ κ (s + 2) * cond S`. -/
theorem exists_cond_le_of_truncatedCount_le {T : Set (HeightOneSpectrum (𝓞 K))} (finite : T.Finite)
    (count : truncatedCount T ≤ κ s * cond S) : ∃ S' : Finset (HeightOneSpectrum (𝓞 K)),
      cond S' ≤ κ (s + 2) * cond S ∧ ∀ v ∉ S', v ∉ S ∧ v ∉ T := by
  obtain ⟨S', eq : S' = ↑S ∪ T⟩ := (S.finite_toSet.union finite).exists_finset_coe
  refine ⟨S', ?_, fun v hv ↦ not_or.1 fun mem ↦ hv (eq.ge mem)⟩
  calc cond S' ≤ cond S + finrank ℚ K * truncatedCount T := by
        grw [cond_eq, eq, truncatedCount_union_le (S.finite_toSet.union finite), cond_eq]
        exact le_of_eq (by ring)
    _ ≤ (1 + finrank ℚ K * κ s) * cond S := by grw [count, one_add_mul, mul_assoc]
    _ ≤ _ := mul_cond_le_mul_cond (by small [σ.le_pow 0 (finrank ℚ K)])

/-- Numbers of bounded height become `S`-integers after a controlled enlargement of `S`. Write
`cond S = 1 + ∑_{v ∈ S} log N v + log |D_K|` and `κ s = ([K : ℚ] + 2) ^ σ s`, where `σ s` is the
`s`-th term of a rapidly increasing sequence of integers. Take at most `σ s` numbers of absolute
logarithmic height at most `κ s * cond S`. Then all of them are integral outside a finite set of
primes `S' ⊇ S` with `cond S' ≤ κ (s + 3) * cond S`. -/
theorem exists_cond_le_forall_valuation_le_one {ι : Type} [Fintype ι]
    (card : Fintype.card ι ≤ σ s) {x : ι → K}
    (low : ∀ i, x i ∈ lowNumbersOfLevel S σ s) : ∃ S' : Finset (HeightOneSpectrum (𝓞 K)),
      cond S' ≤ κ (s + 3) * cond S ∧ ∀ v ∉ S', v ∉ S ∧ ∀ i, v.valuation K (x i) ≤ 1 := by
  -- Add their poles `T`.
  obtain ⟨T, finite, count : truncatedCount T ≤ affineAbsLogHeight x, integral⟩ :=
    exists_truncatedCount_le_valuation_le_one x
  have one_le : 1 ≤ cond S := one_le_cond
  replace count : truncatedCount T ≤ κ (s + 1) * cond S := by
    grw [count, affineAbsLogHeight_le_mul card low]
    exact mul_le_pow_mul_cond ((σ.le_dim_pow s _).trans ((κ).dim_le_size s)) le_rfl
  obtain ⟨S', cond_le, outside⟩ := exists_cond_le_of_truncatedCount_le finite count
  exact ⟨S', cond_le, fun v hv ↦ (outside v hv).imp_right (integral v)⟩

/-- **The height of a root of a polynomial.** Let `σ` be a rapidly increasing sequence of integers.
Put `H s = ([K : ℚ] + 2) ^ σ s * (1 + ∑_{v ∈ S} log N v + log |D_K|)`. In a polynomial over `ℤ` of
degree at most `σ u` and `ℓ¹`-norm at most `2 ^ σ u`, replace each variable by `X` or by an element
of `K` of absolute logarithmic height at most `H s`. If the result is nonzero, then each root in `K`
has absolute logarithmic height at most `H t`, for `t > max s (u + 3)`. -/
theorem mem_lowNumbersOfLevel_of_mem_smallPolyRoots {W : Set K} (low : W ⊆ lowNumbersOfLevel S σ s)
    {a : K} (root : a ∈ Size.smallPolyRoots (σ u) W)
    (lt : s < t ∧ u + 3 < t := by omega) : a ∈ lowNumbersOfLevel S σ t := by
  have two_pow_le : 2 ^ σ (u + 3) ≤ κ (u + 3) := Nat.pow_le_pow_left (by omega) _
  calc absLogHeight₁ a ≤ (2 ^ σ (u + 3) : ℕ) * (κ s * cond S) :=
        Size.absLogHeight₁_le_two_pow_mul_of_mem_smallPolyRoots root
          (one_le_mul_of_one_le_of_one_le ((κ).one_le_cast s) one_le_cond) low
    _ ≤ κ t * cond S := mul_le_pow_mul_cond two_pow_le le_rfl lt

/-! ### Relative heights and powers of `2 [K : ℚ]` -/

theorem two_mul_pow_mul_cond_mono (le : s ≤ t) :
    (2 * finrank ℚ K) ^ s * cond S ≤ (2 * finrank ℚ K) ^ t * cond S :=
  mul_cond_le_mul_cond (mod_cast Nat.pow_le_pow_right (Nat.mul_pos two_pos finrank_pos) le)

/-- One more level pays for the change of base from `[K : ℚ] + 2` to `2 [K : ℚ]`. -/
theorem pow_mul_cond_le_two_mul_pow : κ s * cond S ≤ (2 * finrank ℚ K) ^ σ (s + 1) * cond S :=
  mul_cond_le_mul_cond (mod_cast σ.pow_le_two_mul_pow s finrank_pos)

/-- The height relative to `K` is `[K : ℚ]` times the absolute one. So a number of absolute height
at most `κ s * cond S` has relative height at most `(2 [K : ℚ]) ^ σ (s + 6) * cond S`. The level
`s + 6` is that of `northcott_mvPolynomial`; `s + 2` would do. -/
theorem logHeight₁_le_of_mem_lowNumbersOfLevel {a : K} (low : a ∈ lowNumbersOfLevel S σ s) :
    Height.logHeight₁ a ≤ (2 * finrank ℚ K) ^ σ (s + 6) * cond S :=
  calc Height.logHeight₁ a = finrank ℚ K * absLogHeight₁ a := (finrank_mul_absLogHeight₁ a).symm
    _ ≤ κ (s + 5) * cond S := mul_le_pow_mul_cond (σ.le_pow 0 _) low
    _ ≤ _ := pow_mul_cond_le_two_mul_pow

variable (S) in
/-- **Northcott's theorem** for polynomials, with a count. Let `σ` be a rapidly increasing sequence
of integers, and write `κ s = ([K : ℚ] + 2) ^ σ s` and `cond S = 1 + ∑_{v ∈ S} log N v + log |D_K|`.
In at most `σ s` variables, there are at most `exp ((2 [K : ℚ]) ^ σ (s + 6) * cond S)` polynomials
of total degree at most `σ s` whose coefficients have absolute logarithmic height at most
`κ s * cond S`. -/
theorem northcott_mvPolynomial {n : ℕ} (card : n ≤ σ s) : ∃ T : Finset (MvPolynomial (Fin n) K),
      (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ σ (s + 6) * cond S) ∧
      ∀ χ, χ.totalDegree ≤ σ s → (∀ α, χ.coeff α ∈ lowNumbersOfLevel S σ s) → χ ∈ T := by
  -- Apply Northcott's theorem with `H = κ s * cond S`. As `cond S ≥ 1`, the exponent of its count
  -- is at most `cond S` times a factor below `κ (s + 5)`.
  have one_le : 1 ≤ cond S := one_le_cond
  obtain ⟨T, card_T, mem_T⟩ :=
    exists_finset_card_le_of_coeff_le K (Fin n) (σ s) (H := κ s * cond S) (by positivity)
  refine ⟨T, ?_, mem_T⟩
  have factor_le : (σ s + 1) ^ n * (4 * (finrank ℚ K + 1) ^ 2 * (κ s + 2)) ≤
      (κ (s + 5) : ℝ) := by
    -- In the scale `κ` the numbers `n ≤ σ s` may be exponents, and each operation costs a level.
    have dim_le : σ s ≤ (κ).dim s := σ.le_dim_pow s _
    small [σ.le_pow 0 (finrank ℚ K), card.trans dim_le]
  have height_le : κ s * cond S + 2 ≤ (κ s + 2) * cond S := by linarith
  refine card_T.trans (Real.exp_le_exp.2 ?_)
  calc _ ≤ (σ s + 1) ^ n * (4 * (finrank ℚ K + 1) ^ 2 * (κ s + 2)) * cond S := by
        grw [Fintype.card_fin, height_le]
        exact le_of_eq (by ring)
    _ ≤ κ (s + 5) * cond S := mul_cond_le_mul_cond factor_le
    _ ≤ _ := pow_mul_cond_le_two_mul_pow

end NumberField

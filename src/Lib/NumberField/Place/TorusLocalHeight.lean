import Lib.NumberField.Place.LocalError

/-!
# Local heights on the torus

This file defines one function on the places that bounds all coordinates of a point `x` of the torus
`𝔾ₘ^ι` over a number field `k`, and their inverses. It is a local error in the
estimates for log tangent vectors in `New.Vojta`. The
*local height* at a place `w` is `∑ l, |log |x l|_w|` (`torusLocalHeight`). As
`|log t| = log⁺ t + log⁺ (1 / t)`, it is the Weil function of the divisors `0` and `∞` of the
factors of `(ℙ¹)^ι`. Its weighted average over the places is at most (classically, equal to)
`2 ∑ h(x l)`, twice the sum of the heights (`isEffectiveOfDegreeLE_torusLocalHeight`). Zero
coordinates are allowed and contribute nothing, as `log 0 = 0` and `ord 0 = 0`.

The main result says that the zeros and poles of high order lie at primes of small total log norm
(`exists_truncatedCount_le_natAbs_ord_lt`). For where some coordinate has a zero or a pole of order
at least `n`, the local height is at least `n` times `-log |π|`, for a uniformiser `π`. It is
used for sums of powers in `New.Corollaries`.
-/

open IsDedekindDomain Real Function Module

namespace NumberField

variable {k ι : Type*} [Field k] [NumberField k] [Fintype ι]

/-- The order of vanishing of a number at a prime, extended by zero to the infinite places. The
number `0` has order `0` by convention. -/
protected noncomputable def Place.ord : Place k → k → ℤ
  | .infinite _, _ => 0
  | .finite v, x => v.ord x

@[simp] theorem Place.ord_zero (w : Place k) : w.ord 0 = 0 := by cases w <;> simp [Place.ord]

@[simp] theorem Place.ord_one (w : Place k) : w.ord 1 = 0 := by cases w <;> simp [Place.ord]

/-- If `|log |a||` is less than `n` steps of the value group, then `a` has no zero or pole of order
`n` or more. -/
theorem Place.natAbs_ord_lt_of_abs_log_lt {w : Place k} {a : k} {n : ℕ}
    (lt : |log (w.abs a)| < n * w.valueGroupStep) : (w.ord a).natAbs < n := by
  have le : (w.ord a).natAbs * w.valueGroupStep ≤ |log (w.abs a)| := by
    cases w <;> simp [Place.ord, log_abs_finite, abs_of_nonneg (valueGroupStep_nonneg _)]
  exact_mod_cast lt_of_mul_lt_mul_right (le.trans_lt lt) w.valueGroupStep_nonneg

/-- At almost all places all of finitely many numbers have order zero. -/
theorem Place.hasFiniteSupport_ord (x : ι → k) :
    HasFiniteSupport fun (w : Place k) l ↦ w.ord (x l) := by
  rw [Place.hasFiniteSupport_iff_comp_finite]
  simp only [Place.ord]
  fun_prop

/-- The factor `a b` cancels the zero or pole of `b / a`: if `|a|, |b| ≤ B`, then
`|a b| exp |log |b / a|| ≤ B ^ 2`. -/
theorem Place.abs_mul_mul_exp_abs_log_div_le (w : Place k) {a b : k} {B : ℝ} (ha : w.abs a ≤ B)
    (hb : w.abs b ≤ B) : w.abs (a * b) * exp |log (w.abs (b / a))| ≤ B ^ 2 := by
  obtain zero | ne := eq_or_ne (a * b) 0
  · simp [zero, sq_nonneg]
  obtain ⟨a_pos, b_pos⟩ : 0 < w.abs a ∧ 0 < w.abs b := by simpa using ne
  -- The left side is the larger of `|b| ^ 2` and `|a| ^ 2`.
  have eq : w.abs (a * b) * exp |log (w.abs (b / a))| = max (w.abs b ^ 2) (w.abs a ^ 2) := by
    rw [map_mul, map_div₀, exp_abs_log (by positivity), mul_max_of_nonneg _ _ (by positivity)]
    congr 1 <;> field
  grw [eq, ha, hb, max_self]

/-! ### The local height -/

/-- The local height `∑ l, |log |x l|_w|` of a point of the torus at the place `w`. It measures how
close `x` is to the boundary of the torus in `(ℙ¹)^ι`, and is zero where all coordinates have
absolute value `1`. A coordinate equal to `0` contributes `0`. -/
noncomputable def torusLocalHeight (x : ι → k) (w : Place k) : ℝ := ∑ l, |log (w.abs (x l))|

/-- The local height is effective of degree at most twice the sum of the heights. -/
theorem isEffectiveOfDegreeLE_torusLocalHeight (x : ι → k) :
    IsEffectiveOfDegreeLE (2 * ∑ l, absLogHeight₁ (x l)) (torusLocalHeight x) :=
  (IsEffectiveOfDegreeLE.sum fun l ↦ isEffectiveOfDegreeLE_abs_log_abs (x l)).mono
    (Finset.mul_sum ..).ge

theorem torusLocalHeight_nonneg (x : ι → k) (w : Place k) : 0 ≤ torusLocalHeight x w :=
  (isEffectiveOfDegreeLE_torusLocalHeight x).nonneg w

/-- Each `|log |x l|_w|` is at most the local height of `x` at `w`. -/
theorem abs_log_le_torusLocalHeight (x : ι → k) (w : Place k) (l : ι) :
    |log (w.abs (x l))| ≤ torusLocalHeight x w :=
  Finset.single_le_sum (f := fun l ↦ |log (w.abs (x l))|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ l)

@[fun_prop]
theorem hasFiniteSupport_torusLocalHeight (x : ι → k) : (torusLocalHeight x).HasFiniteSupport :=
  (isEffectiveOfDegreeLE_torusLocalHeight x).hasFiniteSupport

/-- Let `x` have at most `a` coordinates, each of height at most `a H`. Then the local height
divided by `d` is effective of degree at most `2 a ^ 2 H / d`. -/
theorem isEffectiveOfDegreeLE_torusLocalHeight_div {x : ι → k} {a d : ℕ} {H : ℝ}
    (card : Fintype.card ι ≤ a) (nonneg : 0 ≤ H) (height_le : ∀ l, absLogHeight₁ (x l) ≤ a * H) :
    IsEffectiveOfDegreeLE (2 * a ^ 2 * (H / d)) fun w ↦ torusLocalHeight x w / d := by
  simp only [div_eq_inv_mul (torusLocalHeight x _)]
  refine ((isEffectiveOfDegreeLE_torusLocalHeight x).const_mul (by positivity)).mono ?_
  grw [Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ height_le l, nsmul_eq_mul, Finset.card_univ, card]
  exact le_of_eq (by ring)

/-- **The primes of high order have a small truncated count.** Let `N > 0`. Outside a finite set `T`
of primes no coordinate of `x` has a zero or a pole of order `N` or more, and `N` times the
truncated count of `T` is at most twice the sum of the heights of the coordinates. The truncated
count is the sum of the logarithms of the norms of the primes in `T`, divided by `[k : ℚ]`. -/
theorem exists_truncatedCount_le_natAbs_ord_lt (x : ι → k) {N : ℕ} (pos : 0 < N) :
    ∃ T : Set (HeightOneSpectrum (𝓞 k)), T.Finite ∧
      N * truncatedCount T ≤ 2 * ∑ l, absLogHeight₁ (x l) ∧
      ∀ v ∉ T, ∀ l, (v.ord (x l)).natAbs < N := by
  -- Apply Markov's inequality to the local height divided by `N`.
  have N_pos : (0 : ℝ) < N := mod_cast pos
  obtain ⟨T, finite, count_le, small⟩ :=
    ((isEffectiveOfDegreeLE_torusLocalHeight x).const_mul
      (inv_pos.2 N_pos).le).exists_truncatedCount_le
  rw [le_inv_mul_iff₀ N_pos] at count_le
  refine ⟨T, finite, count_le, fun v hv l ↦ Place.natAbs_ord_lt_of_abs_log_lt (w := .finite v) ?_⟩
  exact (abs_log_le_torusLocalHeight x _ l).trans_lt ((inv_mul_lt_iff₀ N_pos).1 (small v hv))

end NumberField

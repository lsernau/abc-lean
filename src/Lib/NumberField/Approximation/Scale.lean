import Lib.NumberField.Place.LocalError
import Lib.NumberField.Prime.CoprimeIntegers

/-!
# Numbers with nearly prescribed absolute values

This file constructs a number of small height with nearly prescribed absolute values at finitely
many places of a number field `K`. The step at a prime (`valueGroupStep`) is the positive generator
`(log p) / e` of the value group, the group of the `log |x|`; at an infinite place it is `0` and the
value group is `ℝ`. Let `r` be finitely supported, with `r w` in the value group at `w`, and let
`0 ≤ y ≤ r`. There is `u ≠ 0` such that, wherever `y w ≠ 0`, the order `-log |u|` is `y w` rounded
up by at most a step (by at most `1` at infinity); its height is at most `6` times the average of
`r` plus `10 logDegreeRootDiscr K` (`exists_forall_neg_log_abs_sub_mem_Ioc`). Strong approximation
gives `u`, with a denominator `q` that is a natural number prime to the support of `r`; by
Chebyshev's bounds `q` can be small (`exists_natCast_log_mem_Ioc_coprime`). The abc inequality and
the theorem on short tangent vectors use `u` to write numbers as bounded powers of `u` times
factors of small order, by division with remainder in the value group
(`Place.exists_sub_mul_mem_Icc`).
-/

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}

/-! ### Prescribing absolute values -/

/-- **A small integer prime to a divisor.** Let `r` be an effective function on the places of degree
at most `exp Y`, where `Y` is at least the Minkowski-type constant `logDegreeRootDiscr K`. There is
a positive integer `q` with `2 Y < log q ≤ 4 Y` that is prime to the divisor obtained by rounding
`r` down: a prime at which `r` is at least the step `(log p) / e` does not divide `q`, that is,
`1 ≤ |q|` there. -/
theorem exists_natCast_log_mem_Ioc_coprime {Y : ℝ} (large : logDegreeRootDiscr K ≤ Y)
    (hr : IsEffectiveOfDegreeLE (exp Y) r) :
    ∃ q : ℕ+, log q ∈ Set.Ioc (2 * Y) (4 * Y) ∧ ∀ w, w.valueGroupStep ≤ r w → 1 ≤ w.abs q := by
  -- By Markov's inequality the primes where `r` is a step or more all divide a small number `N`.
  -- Take `q` prime to `N`, between `exp (2 Y)` and its square.
  obtain ⟨T, finite, count_le, small⟩ := hr.exists_truncatedCount_le
  obtain ⟨N, ne, dvd, log_le⟩ := exists_p_dvd_log_le finite
  have degree_le : 100 * finrank ℚ K ≤ exp Y := by grw [hundred_mul_finrank_le_exp, large]
  have sq_large : 100 ≤ exp Y ^ 2 := by
    grw [← degree_le, ← Nat.one_le_cast.2 finrank_pos]
    norm_num
  have log_small : 100 * log N ≤ exp Y ^ 2 := by
    grw [log_le, count_le, ← mul_assoc, degree_le, sq]
  obtain ⟨q, coprime, lower, upper⟩ := Nat.exists_coprime_mem_Ioc ne sq_large (by linarith)
  have pos : (0 : ℝ) < q := lower.trans' (by positivity)
  lift q to ℕ+ using Nat.cast_pos.1 pos
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · simpa using log_lt_log (by positivity) lower
  · simpa [← pow_mul] using log_le_log pos upper
  rintro (v | v) step_le
  · simp [q.pos.nat_succ_le]
  have mem : v ∈ T := by_contra fun off ↦ (small v off).not_ge step_le
  refine ge_of_eq ?_
  rw [Place.abs_finite_eq_one_iff, v.valuation_natCast_eq_one_iff,
    ← v.prime_p.coprime_iff_not_dvd]
  exact coprime.symm.coprime_dvd_left (dvd v mem)

/-- **Numbers of prescribed size.** Let `r` be a finitely supported function on the places that at
each prime is a multiple of the step `-log |π|`, for a uniformiser `π`, and let `0 ≤ y ≤ r`. There
is `u ≠ 0` such that, wherever `y w ≠ 0`, the difference `-log |u| - y w` is positive, at most a
step at the primes and at most `1` at infinity. Its height is at most `6` times the average of `r`,
with the weights of the product formula, plus `10` times `8 (1 + log d) + log |D_K| / d` for the
degree `d`. The `6` arises as `u` has a denominator `q` with `log q` above about three times this
average, and `log q` is found within a factor `2`. -/
theorem exists_forall_neg_log_abs_sub_mem_Ioc {y : Place K → ℝ} (hr : r.HasFiniteSupport)
    (mem : ∀ w, r w ∈ w.valueGroup) (hy : ∀ w, y w ∈ Set.Icc 0 (r w)) :
    ∃ u : Kˣ, absLogHeight₁ u.val ≤ 6 * placeAverage r + 10 * logDegreeRootDiscr K ∧
      ∀ w, y w ≠ 0 → -log (w.abs u) - y w ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) := by
  -- At each place take a ball whose points have the wanted size. Its centre `c w` is integral.
  set φ := logDegreeRootDiscr K
  have one_le : 1 ≤ φ := one_le_logDegreeRootDiscr K
  have nonneg (w) : 0 ≤ r w := (hy w).1.trans (hy w).2
  have average_nonneg := placeAverage_nonneg nonneg
  choose c ball using fun w : Place K ↦ w.exists_ball_neg_log_abs_sub_mem_Ioc (y w)
  have integral (w : Place K) : w.abs (c w) ≤ 1 := by
    have ⟨ne, order, _⟩ := ball w (c w) (by simp [exp_nonneg])
    exact (log_nonpos_iff (w.abs.nonneg _)).1 (by linarith [(hy w).1])
  -- Allow the poles of `1 / q`, for `q` prime to the support of `r`. They make up for the small
  -- radii, which are at least `exp (-3 r w - 2 w.arch)` where `r w` is a step or more.
  set Y := (6 * placeAverage r + 9 * φ) / 4 with Y_eq
  obtain ⟨q, ⟨lt_log, log_le⟩, coprime⟩ := exists_natCast_log_mem_Ioc_coprime (Y := Y)
    (by linarith) ⟨hr, nonneg, by linarith [add_one_le_exp Y]⟩
  let pole (w : Place K) := log⁺ (w.abs (q : K)⁻¹)
  have pole_average : placeAverage pole = log q := by
    rw [← absLogHeight₁_eq_placeAverage, absLogHeight₁_inv, absLogHeight₁_natCast]
  let ρ (w) := pole w - (3 * r w + w.arch * 2)
  have ρ_mem (w) : ρ w ∈ w.valueGroup := sub_mem (max_rec' _ (zero_mem _) (w.log_abs_mem _))
    (add_mem (w.natCast_mul_mem (mem w) 3) (w.arch_mul_mem 2))
  have volume : φ ≤ placeAverage ρ := by
    rw [placeAverage_sub, placeAverage_add, placeAverage_const_mul, placeAverage_arch_mul]
    linarith
  obtain ⟨u, near⟩ : ∃ u : K, ∀ w : Place K, w.abs (u - c w) ≤ exp (ρ w) :=
    exists_abs_sub_le_exp (by fun_prop) ρ_mem volume
      (.of_forall fun v ↦ (Place.abs_finite_le_one_iff v).1 (integral _))
  have size (w) (step_le : w.valueGroupStep ≤ r w) :
      u ≠ 0 ∧ -log (w.abs u) - y w ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) := by
    have no_pole : pole w = 0 := by
      simpa [pole, posLog_eq_zero_iff] using inv_le_one_of_one_le₀ (coprime w step_le)
    have ρ_le : ρ w ≤ -y w - 2 * (w.valueGroupStep + w.arch) := by linarith [(hy w).2]
    exact ball w u (by grw [near, ρ_le])
  -- This applies at infinity, where the step is zero, and on the support of `y`.
  lift u to Kˣ using (size (.infinite (Classical.arbitrary _)) (nonneg _)).1.isUnit
  refine ⟨u, ?_, fun w ne ↦ (size w (w.valueGroupStep_le (mem w) (by grind [hy w]))).2⟩
  -- All poles of `u` are poles of `1 / q`, so its height is at most `log q + 1`.
  have pole_nonneg (w) : 0 ≤ pole w := posLog_nonneg
  have abs_le (w : Place K) : w.abs u ≤ exp (w.arch * 1 + pole w) := by
    have ρ_le : ρ w ≤ pole w := sub_le_self _ (by positivity [nonneg w])
    grw [← sub_add_cancel u.val (c w), w.abs.add_le_two_pow_arch_mul_max, near, ρ_le, integral,
      max_eq_left (one_le_exp (pole_nonneg w)), exp_add, exp_nat_mul, exp_one_gt_two]
  grw [absLogHeight₁_le_placeAverage (fun w ↦ by positivity [pole_nonneg w]) abs_le,
    placeAverage_add, placeAverage_arch_mul, pole_average, log_le]
  linarith

/-! ### Division with remainder -/

/-- Division with remainder in the value group at `w`, whose positive generator is the step (`0` at
infinity). If `l` and `y > 0` lie in this group and `|l| ≤ r y`, there is an integer `k` with
`|k| ≤ r` such that `l - k y` lies between `0` and `y` minus the step. -/
theorem Place.exists_sub_mul_mem_Icc (w : Place K) {l y : ℝ} {r : ℕ} (hl : l ∈ w.valueGroup)
    (hy : y ∈ w.valueGroup) (y_pos : 0 < y) (le : |l| ≤ r * y) :
    ∃ k : Set.Icc (-r : ℤ) r, l - k * y ∈ Set.Icc 0 (y - w.valueGroupStep) := by
  -- Take the integer part of `l / y`.
  obtain ⟨lower, upper⟩ : -r ≤ l / y ∧ l / y ≤ r :=
    abs_le.1 (by rwa [abs_div, abs_of_pos y_pos, div_le_iff₀ y_pos])
  have mem : ⌊l / y⌋ ∈ Set.Icc (-r : ℤ) r :=
    ⟨Int.le_floor.2 (mod_cast lower), (Int.floor_mono upper).trans_eq (Int.floor_natCast r)⟩
  exact ⟨⟨_, mem⟩, Int.sub_floor_div_mul_nonneg l y_pos, w.le_sub_valueGroupStep
    (sub_mem hl (AddSubgroup.int_mul_mem _ hy)) hy (Int.sub_floor_div_mul_lt l y_pos)⟩

/-- At a place `w` there is `q ≠ 0` with the following property. Every `a ≠ 0` with `|log |a|| ≤ μ`
has, for some integer `k` with `|k| ≤ N`, a multiple `q ^ k a` of absolute value between `1` and
`exp (μ / N)`. At an infinite place the upper bound is larger by the factor `exp 1`. -/
theorem Place.exists_forall_abs_mem_Icc (w : Place K) (μ : ℝ) {N : ℕ} (pos : 0 < N) :
    ∃ q : Kˣ, ∀ a ≠ 0, |log (w.abs a)| ≤ μ →
      ∃ k : ℤ, k.natAbs ≤ N ∧ w.abs (q ^ k * a) ∈ Set.Icc 1 (exp (μ / N + w.arch)) := by
  -- Divide `log |a|` by the order of `q`, which is just above `μ / N`.
  obtain ⟨q, lt, q_le⟩ := w.exists_neg_log_abs_sub_mem_Ioc (μ / N)
  set y := -log (w.abs q)
  refine ⟨q, fun a ne le ↦ ?_⟩
  set l := log (w.abs a)
  have l_lt : |l| < N * y := by grw [le, ← div_lt_iff₀' (by positivity), ← sub_pos.1 lt]
  have y_pos : 0 < y := pos_of_mul_pos_right ((abs_nonneg l).trans_lt l_lt) N.cast_nonneg
  obtain ⟨⟨k, lower, upper⟩, nonneg : 0 ≤ l - k * y,
    rest_le : l - k * y ≤ y - w.valueGroupStep⟩ :=
    w.exists_sub_mul_mem_Icc (by simp [l]) (by simp [y]) y_pos l_lt.le
  -- The remainder is `log |q ^ k a|`.
  have abs_eq : w.abs (q ^ k * a) = exp (l - k * y) := by
    rw [← exp_log (w.abs.pos (by simp [ne, zpow_ne_zero])), exp_eq_exp]
    simp [l, y, log_mul, ne, zpow_ne_zero, add_comm]
  have share : l - k * y ≤ μ / N + w.arch := by linarith
  exact ⟨k, by omega, by grw [abs_eq, ← nonneg, exp_zero], by grw [abs_eq, share]⟩

end NumberField

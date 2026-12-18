import Lib.LFunction.Artin.Basic
import Lib.NumberField.Discriminant.Basic
import Lib.NumberField.Prime.CoprimeIntegers

/-!
# Small primes in Frobenius's density theorem

This file proves an effective form of Frobenius's density theorem under the Riemann hypothesis. Let
a finite cyclic group `G` act faithfully on a number field `L`, and let `y ≥ 100` bound `[L : ℚ]`
and the logarithm of the absolute discriminant. If the zeta functions of all subfields of `L`
satisfy the Riemann hypothesis, then for some prime `p` outside any `y` given ones, bounded by a
fixed power of `y`, some generator of `G` acts as `x ↦ x ^ p` modulo a prime above `p`
(`NumberField.exists_small_prime_actsAsPow`). This is weaker than the theorem of Lagarias and
Odlyzko, where the Frobenius class is prescribed and the least prime is far smaller.

The Taylor coefficients of `-ζ' / ζ` at `2` are, up to sign, smoothed counts of prime powers
(`smoothedCount`), and are close to those of the pole at `1`. So the smoothed counts for the
elements of `G` are near
`1` on average over each subgroup, and by Möbius inversion on average over the generators of `G`. By
Markov's inequality a sequence with such counts has many small primes
(`lt_card_primes_of_abs_smoothedCount_sub_one_le`). The result is used in
`New.Period.SplitPrimes.FrobeniusDensity`.

Reference: Lagarias, Odlyzko, Effective versions of the Chebotarev density theorem, 1977, Cor. 1.2
(also as Thm A of Ahn, Kwon, Ann. Inst. Fourier 69, 2019).
-/

open ArithmeticFunction Complex Finset IsDedekindDomain LSeries Module Subgroup
open scoped BigOperators Nat

open Classical in
open scoped Moebius in
/-- **Möbius inversion.** If the sum of `f` over every subgroup of a finite abelian group is at most
`ε` in absolute value, then its sum over the elements of order `n` is at most `n ε` in absolute
value. -/
theorem abs_sum_orderOf_eq_le {G : Type*} [CommGroup G] [Fintype G] {f : G → ℝ} {ε : ℝ}
    (small : ∀ U : Subgroup G, |∑ τ : U, f τ| ≤ ε) {n : ℕ} (hn : 0 < n) :
    |∑ τ with orderOf τ = n, f τ| ≤ n * ε := by
  -- The elements whose order divides `d` form a subgroup `U d`.
  obtain ⟨U, mem⟩ : ∃ U : ℕ → Subgroup G, ∀ d τ, τ ∈ U d ↔ orderOf τ ∣ d :=
    ⟨fun d => (powMonoidHom d : G →* G).ker, fun _ _ => orderOf_dvd_iff_pow_eq_one.symm⟩
  have by_order (d) (hd : 0 < d) :
      ∑ e ∈ d.divisors, ∑ τ with orderOf τ = e, f τ = ∑ τ : U d, f τ := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_subtype _ (by simp [mem, hd.ne']) f
  have nonneg : 0 ≤ ε := (abs_nonneg _).trans (small ⊥)
  calc _ = |∑ d ∈ n.divisors, μ d * ∑ τ : U (n / d), f τ| := by
        rw [← sum_eq_iff_sum_mul_moebius_eq.1 by_order n hn,
          Nat.sum_divisorsAntidiagonal fun d e => μ d * ∑ τ : U e, f τ]
    _ ≤ ∑ _d ∈ n.divisors, ε := (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun d _ => by
        grw [abs_mul, small, ← Int.cast_abs, abs_moebius_le_one, Int.cast_one, one_mul]
    _ ≤ n * ε := by grw [sum_const, nsmul_eq_mul, Nat.card_divisors_le_self]

open Chebyshev Classical in
/-- Let `a ≤ y Λ`, with `y ∈ ℕ`, be nonzero at `m` primes up to `N`. Then the sum of `a` up to `N`
is at most `y (m + 2 √N) log N`. The term `2 √N log N` bounds the contribution of the proper prime
powers. -/
theorem sum_le_card_primes_mul_log {a : ℕ → ℝ} {y : ℕ} (le : ∀ n, a n ≤ y * Λ n)
    {N : ℕ} (hN : 0 < N) :
    ∑ n ∈ Ioc 0 N, a n ≤ y * ((#{p ∈ N.primesLE | a p ≠ 0} + 2 * √N) * Real.log N) := by
  have each (p) (hp : p ∈ {p ∈ N.primesLE | a p ≠ 0}) : a p ≤ y * Real.log N := by
    obtain ⟨⟨p_le, prime⟩, -⟩ := by simpa [Nat.mem_primesLE] using hp
    grw [le, vonMangoldt_le_log, p_le]
    exact mod_cast prime.pos
  calc _ = ∑ p ∈ N.primesLE, a p + ∑ n ∈ Ioc 0 N with ¬ n.Prime, a n := by
        rw [Nat.primesLE_eq_filter_Ioc_zero, sum_filter_add_sum_filter_not]
    _ ≤ #{p ∈ N.primesLE | a p ≠ 0} * (y * Real.log N) + y * (ψ N - θ N) := by
        grw [← sum_filter_ne_zero, sum_le_card_nsmul _ _ _ each, nsmul_eq_mul, le, ← mul_sum,
          psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    _ ≤ _ := by
        grw [psi_sub_theta_le (mod_cast hN)]
        linarith

/-! ### Smoothed counts -/

namespace LSeries

/-- The weight `(log n) ^ k / (k! n ^ 2)`: a smooth cut-off to the `n` with `log n` near `k`, of
total mass about `1`. -/
noncomputable abbrev logPowWeight (k n : ℕ) : ℝ := Real.log n ^ k / k ! / n ^ 2

/-- The *smoothed count* of order `k` of a sequence `a`: its sum with the weight
`logPowWeight k`. -/
noncomputable def smoothedCount (a : ℕ → ℝ) (k : ℕ) : ℝ := ∑' n, a n * logPowWeight k n

variable {a : ℕ → ℝ} (ha : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ)
include ha

/-- Let `a` be bounded by a multiple of von Mangoldt's function. Then the series for the smoothed
count converges, and up to sign it is a Taylor coefficient at `2` of the Dirichlet series of `a`. -/
theorem hasSum_smoothedCount_and_iteratedDeriv_eq (k : ℕ) :
    HasSum (fun n => a n * logPowWeight k n) (smoothedCount a k) ∧
      iteratedDeriv k (LSeries (a ·)) 2 = (-1) ^ k * k ! * smoothedCount a k := by
  -- Each derivative multiplies the coefficients by `-log n`.
  have abscissa := abscissaOfAbsConv_lt_re ha (s := 2) (by simp)
  have ne : (k ! : ℂ) ≠ 0 := mod_cast k.factorial_ne_zero
  have term_eq : term (logMul^[k] (a ·)) 2 =
      fun n => k ! * ((a n * logPowWeight k n : ℝ) : ℂ) := funext fun n => by
    have iterate : logMul^[k] = ((fun n : ℕ => Complex.log n) ^ k * ·) := mul_left_iterate _ k
    simp [term_of_ne_zero', iterate, logPowWeight, field]
  have summable : Summable (term (logMul^[k] (a ·)) 2) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissaOfAbsConv_logPowMul.trans_lt abscissa)
  rw [term_eq, summable_mul_left_iff ne, summable_ofReal] at summable
  exact ⟨summable.hasSum, by
    rw [LSeries_iteratedDeriv k abscissa, LSeries, term_eq, tsum_mul_left, ← ofReal_tsum, mul_assoc,
      smoothedCount]⟩

/-- **Markov's inequality for smoothed counts.** Let `a ≥ 0` be at most a multiple of von Mangoldt's
function `Λ`, and let `N > 1`. In the smoothed count of order `k`, the terms up to `N` have weights
at most `1 / 2 ^ k`, and the others add up to at most `(k + 1) / log N` times the smoothed count of
order `k + 1`. -/
theorem smoothedCount_le_sum_Ioc_add (nonneg : ∀ n, 0 ≤ a n) (k : ℕ) {N : ℕ} (hN : 1 < N) :
    smoothedCount a k ≤ (∑ n ∈ Ioc 0 N, a n) / 2 ^ k +
      (k + 1) / Real.log N * smoothedCount a (k + 1) := by
  -- Compare the weights `w k n` term by term.
  let w := logPowWeight
  have early (n : ℕ) (pos : 0 < n) : w k n ≤ 1 / 2 ^ k :=
    calc w k n = (2 * Real.log n) ^ k / k ! / n ^ 2 / 2 ^ k := by
          simp [w, logPowWeight, mul_pow, field]
      _ ≤ Real.exp (2 * Real.log n) / n ^ 2 / 2 ^ k := by
          grw [Real.pow_div_factorial_le_exp _ (by positivity)]
      _ = 1 / 2 ^ k := by simp [two_mul, Real.exp_add, Real.exp_log, pos, field]
  have pos : 0 < Real.log N := Real.log_pos (mod_cast hN)
  have late (n : ℕ) (le : N ≤ n) : w k n ≤ (k + 1) / Real.log N * w (k + 1) n :=
    calc w k n = Real.log N / Real.log N * w k n := by field
      _ ≤ Real.log n / Real.log N * w k n := by gcongr
      _ = _ := by simp [w, logPowWeight, Nat.factorial_succ, pow_succ, field]
  have count (j) : HasSum (fun n => a n * w j n) (smoothedCount a j) :=
    (hasSum_smoothedCount_and_iteratedDeriv_eq ha j).1
  rw [sum_div]
  refine hasSum_le (fun n => ?_) (count k)
    ((hasSum_subtype_iff_indicator.1 ((Ioc 0 N).hasSum _)).add ((count (k + 1)).mul_left _))
  have := nonneg n
  by_cases hn : n ∈ Ioc 0 N
  · grw [Set.indicator_of_mem (mod_cast hn), early n (mem_Ioc.1 hn).1, mul_one_div]
    exact le_add_of_nonneg_right (by positivity)
  obtain rfl | le : n = 0 ∨ N ≤ n := by grind
  · simp [w, logPowWeight]
  · grw [Set.indicator_of_notMem (mod_cast hn), late n le, zero_add, mul_left_comm]

omit ha in
/-- The smoothed count of a mean of sequences that are `O(Λ)` is the mean of their smoothed
counts. -/
theorem smoothedCount_expect {ι : Type*} (I : Finset ι) {a : ι → ℕ → ℝ}
    (ha : ∀ i, (fun n => (a i n : ℂ)) =O[⊤] ⇑Λ) (k : ℕ) :
    smoothedCount (𝔼 i ∈ I, a i ·) k = 𝔼 i ∈ I, smoothedCount (a i) k :=
  HasSum.tsum_eq <| by
    simpa only [expect_eq_sum_div_card, sum_mul, div_mul_eq_mul_div] using (hasSum_sum fun i _ =>
      (hasSum_smoothedCount_and_iteratedDeriv_eq (ha i) k).1).div_const #I

open Classical in
omit ha in
/-- **Small primes from a smoothed prime number theorem.** Let `y ≥ 100` and `0 ≤ a ≤ y Λ`. Let the
smoothed count of `a` of each order `k` differ from `1` by at most `y ^ 6 / (5 / 4) ^ k`. Then `a`
is nonzero at more than `y` primes `p ≤ y ^ 100`. -/
theorem lt_card_primes_of_abs_smoothedCount_sub_one_le {y : ℕ} (large : 100 ≤ y)
    (nonneg : ∀ n, 0 ≤ a n) (le : ∀ n, a n ≤ y * Λ n)
    (close : ∀ k : ℕ, |smoothedCount a k - 1| ≤ y ^ 6 / (5 / 4) ^ k) :
    y < #{p ∈ Nat.primesLE (y ^ 100) | a p ≠ 0} := by
  -- Otherwise the sum of `a` up to `y ^ 100` is far below `2 ^ k`, for `k` near `80 log y`. The
  -- largest part of the bound comes from the proper prime powers, fewer than `y ^ 50` in number.
  by_contra! few
  let k := ⌈80 * Real.log y⌉₊
  have one_lt : 1 < y ^ 100 := Nat.one_lt_pow (by simp) (by omega)
  replace large : (100 : ℝ) ≤ y := mod_cast large
  have root : √(y ^ 100 : ℝ) = y ^ 50 := by rw [pow_mul (y : ℝ) 50 2, Real.sqrt_sq (by positivity)]
  have le_pow : (y : ℝ) ≤ y ^ 50 := le_self_pow₀ (by linarith) (by simp)
  have small {c : ℝ} {e j : ℕ} (hc : 1 ≤ c) (hj : k ≤ j) (he : e + 1 ≤ 80 * c.log) :
      y ^ e / c ^ j ≤ 1 / 100 := by
    -- Take logarithms to compare the powers.
    have growth : y ^ (e + 1) ≤ c ^ j := Real.le_pow_of_log_le (by positivity) <| by
      grw [Real.log_pow, Nat.cast_succ, he, ← Nat.ceil_le.1 hj, mul_right_comm]
      exact Real.log_nonneg hc
    grw [← growth, pow_succ, div_mul_cancel_left₀ (by positivity), ← large, one_div]
  have head := calc (∑ n ∈ Ioc 0 (y ^ 100), a n) / 2 ^ k
    _ ≤ y * ((y + 2 * y ^ 50) * (100 * y)) / 2 ^ k := by
        grw [sum_le_card_primes_mul_log le one_lt.pos, few, Nat.cast_pow, Real.log_pow, root,
          Real.log_le_self y.cast_nonneg, Nat.cast_ofNat]
    _ ≤ y * (y * y ^ 50 * (y * y)) / 2 ^ k := by
        gcongr
        nlinarith [le_pow]
    _ = y ^ 54 / 2 ^ k := by ring
    _ ≤ 1 / 100 := small one_le_two le_rfl <| by
        grw [← Real.log_two_gt_d9]
        norm_num
  -- The counts of orders `k` and `k + 1` are near `1`.
  have near {j : ℕ} (hj : k ≤ j) : |smoothedCount a j - 1| ≤ 1 / 100 :=
    (close j).trans <| small (by norm_num) hj <| by
      grw [← Real.one_sub_inv_le_log_of_pos (by norm_num)]
      norm_num
  -- But Markov's inequality bounds the first by the sum above over `2 ^ k` plus `5 / 6` of the
  -- second.
  have cutoff : (k + 1) / Real.log (y ^ 100 : ℕ) ≤ 5 / 6 := by
    grw [div_le_iff₀ (Real.log_pos (mod_cast one_lt)), Nat.ceil_lt_add_one (by positivity),
      Nat.cast_pow, Real.log_pow]
    push_cast
    linarith [Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ y), Real.log_two_gt_d9]
  have markov : smoothedCount a k ≤ 1 / 100 + 5 / 6 * (1 + 1 / 100) := by
    grw [smoothedCount_le_sum_Ioc_add (isBigO_vonMangoldt_of_le nonneg le) nonneg k one_lt, head,
      le_add_of_sub_left_le (le_of_abs_le (near k.le_succ)), cutoff]
  linarith [markov, abs_le.1 (near le_rfl)]

end LSeries

/-! ### Counting primes -/

namespace NumberField

/-- **A smoothed prime ideal theorem.** Assume the Riemann hypothesis for `F`, and let `y ≥ 100`
bound `[F : ℚ]` and `log |D_F|`. Then the smoothed count of order `k` of von Mangoldt's function of
`F` differs from `1` by at most `y ^ 4 / (5 / 4) ^ k`. -/
theorem RiemannHypothesis.abs_smoothedCount_sub_one_le {F : Type*} [Field F] [NumberField F]
    (hF : RiemannHypothesis F) {y : ℝ} (degree_le : finrank ℚ F ≤ y)
    (discr_le : Real.log |(discr F : ℝ)| ≤ y) (large : 100 ≤ y) (k : ℕ) :
    |smoothedCount (vonMangoldt F) k - 1| ≤ y ^ 4 / (5 / 4) ^ k := by
  -- Up to the factor `± k !` the difference is a derivative at `2` of `ζ' / ζ + 1 / (s - 1)`.
  have bounded := isBigO_vonMangoldt F
  have near : logDeriv (entireZeta F) =ᶠ[nhds 2]
      fun s => (s - 1)⁻¹ - LSeries (vonMangoldt F ·) s := by
    filter_upwards [(continuous_re.tendsto 2).eventually_const_lt (u := 1) (by simp)] with s hs
    simpa using logDeriv_eq_of_eq_pow_mul_ofLogDeriv bounded (entireZeta_eq_mul_exp F) hs
  have pole : iteratedDeriv k (fun s : ℂ => (s - 1)⁻¹) 2 = (-1) ^ k * k ! := by
    simpa [iteratedDeriv_eq_iterate, show (2 : ℂ) - 1 = 1 by norm_num] using
      congrFun (iter_deriv_inv_linear_sub k (1 : ℂ) 1) 2
  have derivative : iteratedDeriv k (logDeriv (entireZeta F)) 2 =
      (-1) ^ (k + 1) * k ! * (smoothedCount (vonMangoldt F) k - 1 : ℝ) := by
    rw [near.iteratedDeriv_eq, iteratedDeriv_fun_sub (by fun_prop (disch := norm_num))
      (LSeries_analyticOnNhd _ 2 (abscissaOfAbsConv_lt_re bounded (by simp))).contDiffAt, pole,
      (hasSum_smoothedCount_and_iteratedDeriv_eq bounded k).2]
    push_cast
    ring
  calc _ = ‖iteratedDeriv k (logDeriv (entireZeta F)) 2‖ / k ! := by
        simp [derivative, k.factorial_ne_zero, -ofReal_sub]
    _ ≤ 384 * (Real.log 6 + (Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log 200)) /
          (5 / 4) ^ k := by
        grw [hF.norm_iteratedDeriv_logDeriv_entireZeta_le k]
        simp [Real.log_mul, discr_ne_zero, field]
    _ ≤ 384 * (6 + (y + y * 200)) / (5 / 4) ^ k := by
        grw [discr_le, degree_le, Real.log_le_self (by simp), Real.log_le_self (x := 200) (by simp)]
    _ ≤ _ := by
        -- The numerator is at most `100 ^ 3 y`.
        gcongr
        nlinarith [pow_le_pow_left₀ (by simp) large 3]

variable {L : Type} [Field L] [NumberField L] {G : Type*} [Group G] [Fintype G]
  [MulSemiringAction G L] [FaithfulSMul G L] {y : ℕ}

variable (L G) in
/-- A finite group that acts faithfully on a number field `L` has at most `[L : ℚ]` elements. -/
theorem card_le_finrank : Nat.card G ≤ finrank ℚ L :=
  (IsGaloisGroup.card_eq_finrank G (FixedPoints.subfield G L) L).trans_le
    (finrank_top_le_finrank_of_isScalarTower ℚ _ L)

variable (degree_le : finrank ℚ L ≤ y) (discr_le : Real.log |(discr L : ℝ)| ≤ y)
  (riemann : ∀ F : Subfield L, RiemannHypothesis F) (large : 100 ≤ y)
include degree_le discr_le riemann large

variable (G) in
/-- **A smoothed density theorem.** Assume the Riemann hypothesis for the subfields of `L`, and let
`y ≥ 100` bound `[L : ℚ]` and `log |D_L|`. For each `τ` in `G` take the smoothed count of order `k`
(`smoothedCount`) of the von Mangoldt function of `τ` (`frobeniusVonMangoldt`). The sum over `τ` of
these counts, each less `1`, is at most `y ^ 5 / (5 / 4) ^ k` in absolute value. -/
theorem abs_sum_smoothedCount_sub_one_le (k : ℕ) :
    |∑ τ : G, (smoothedCount (frobeniusVonMangoldt L τ) k - 1)| ≤ y ^ 5 / (5 / 4) ^ k := by
  -- The mean of the counts is the count for the fixed field `F`, as the trivial character has the
  -- L-function `ζ_F`.
  let F := FixedPoints.subfield G L
  have mean : (𝔼 τ : G, frobeniusVonMangoldt L τ ·) = vonMangoldt F := funext fun n => by
    simpa [artinVonMangoldt, ← ofReal_inj] using congr($(artinVonMangoldt_one F L (G := G)) n)
  -- The degree and the discriminant of `F` are at most those of `L`.
  have degree : finrank ℚ F ≤ y := (finrank_bot_le_finrank_of_isScalarTower ℚ F L).trans degree_le
  have discriminant : Real.log |(discr F : ℝ)| ≤ y := discr_le.trans' <|
    Real.log_le_log (by simp [discr_ne_zero]) <|
      mod_cast Int.le_abs_of_dvd (discr_ne_zero L) (by simpa using discr_dvd_discr F L)
  calc _ = Nat.card G * |smoothedCount (vonMangoldt F) k - 1| := by
        simp [← mean, smoothedCount_expect _ (isBigO_frobeniusVonMangoldt L), ← mul_sub_one,
          ← Fintype.card_mul_expect]
    _ ≤ y ^ 5 / (5 / 4) ^ k := by
        grw [(riemann F).abs_smoothedCount_sub_one_le (mod_cast degree) discriminant
          (mod_cast large), card_le_finrank L, degree_le, mul_div_assoc', ← pow_succ']

variable (G) in
open Classical in
open scoped IsMulCommutative in
omit [Fintype G] in
/-- **Small primes in Frobenius's density theorem.** Assume the Riemann hypothesis for the subfields
of `L`, and let `y ≥ 100` bound `[L : ℚ]` and `log |D_L|`. Then outside any set `I` of at most `y`
primes there is a prime `p ≤ y ^ 100` such that some generator of the cyclic group `G` acts as
`x ↦ x ^ p` modulo some prime `Q` of `L` above `p`. -/
theorem exists_small_prime_actsAsPow [Finite G] [IsCyclic G] {I : Finset ℕ} (few : #I ≤ y) :
    ∃ Q : HeightOneSpectrum (𝓞 L), Q.p ≤ y ^ 100 ∧ Q.p ∉ I ∧
      ∃ τ : G, zpowers τ = ⊤ ∧ ActsAsPow τ Q.p Q := by
  -- Let `a` be the mean of the von Mangoldt functions of the generators. By Möbius inversion its
  -- smoothed counts are near `1`.
  have := Fintype.ofFinite G
  let T : Finset G := {τ | orderOf τ = Nat.card G}
  have nonempty : T.Nonempty := IsCyclic.exists_ofOrder_eq_natCard.imp (by simp [T])
  let a (n : ℕ) := 𝔼 τ ∈ T, frobeniusVonMangoldt L τ n
  have close (k : ℕ) := calc |smoothedCount a k - 1|
    _ ≤ #T * |smoothedCount a k - 1| :=
        le_mul_of_one_le_left (abs_nonneg _) (mod_cast nonempty.card_pos)
    _ = |∑ τ ∈ T, (smoothedCount (frobeniusVonMangoldt L τ) k - 1)| := by
        simp [a, smoothedCount_expect T (isBigO_frobeniusVonMangoldt L), ← card_mul_expect,
          expect_sub_distrib, nonempty]
    _ ≤ Nat.card G * (y ^ 5 / (5 / 4) ^ k : ℝ) := abs_sum_orderOf_eq_le
        (abs_sum_smoothedCount_sub_one_le · degree_le discr_le riemann large k) Nat.card_pos
    _ ≤ y ^ 6 / (5 / 4) ^ k := by grw [card_le_finrank L, degree_le, mul_div_assoc', ← pow_succ']
  -- So it is nonzero at more than `y` small primes, and one of them lies outside `I`.
  have many := lt_card_primes_of_abs_smoothedCount_sub_one_le large
    (fun n => expect_nonneg fun τ _ => frobeniusVonMangoldt_nonneg L τ n)
    (fun n => expect_le nonempty fun τ _ => by grw [frobeniusVonMangoldt_le, degree_le]) close
  obtain ⟨p, hp, off⟩ := exists_mem_notMem_of_card_lt_card (few.trans_lt many)
  obtain ⟨small, ne⟩ := mem_filter.1 hp
  obtain ⟨τ, mem, ne⟩ := exists_ne_zero_of_expect_ne_zero ne
  obtain ⟨Q, ⟨⟨_, _, power⟩, acts⟩, _⟩ := exists_ne_zero_of_finsum_mem_ne_zero ne
  obtain rfl : Q.p = p := ((Nat.prime_of_mem_primesLE small).pow_eq_iff.1 power).1
  exact ⟨Q, (Nat.mem_primesLE.1 small).1, off, τ,
    eq_top_of_card_eq _ ((Nat.card_zpowers τ).trans (mem_filter.1 mem).2), acts⟩

end NumberField


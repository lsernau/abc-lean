import Lib.Derivation.Taylor
import Lib.Valuation.Congruence

/-!
# Power series bounded on a nonarchimedean disc

Let `K` be a field with a valuation `v : K → Γ`, written `|·|`, and let `ρ ∈ Γ`. The power series
`g` with `|gₙ| ≤ ρ ^ n` for all `n` form a ring, `boundedSeries v ρ`; they are bounded by one on the
open disc of radius `ρ⁻¹`. For `ρ = 1` these are the *integral* series.

* Cauchy's estimate (`Valuation.coeff_one_le_of_mul_pow_mem`), for a valuation of rank at most one:
  if `h(0) ≠ 0` and all `h g ^ k` lie in this ring, then `|g'(0)| ≤ ρ`. Indeed the `n`-th
  coefficient of `h (g - g(0)) ^ n` gives `|h(0)| |g'(0)| ^ n ≤ ρ ^ n`; now let `n` grow. Applied to
  the Taylor series along a derivation, this gives a form of Seidenberg's lemma
  (`Derivation.valuation_apply_le_of_isAlmostIntegral`).
* Slow differential systems (`Valuation.exists_subset_boundedSeries_of_ode`), in characteristic
  zero, for a real valuation and a prime `p` with `|p| < 1`: if the coefficients of a linear system
  are integral series times a constant as small as `p ^ e`, then its solutions with integral initial
  values are bounded by one on a disc whose radius tends to one as `e` grows. Indeed the `m`-th
  coefficient has the denominator `⌊m / p ^ e⌋!` in place of `m!`.

These are used in `Lib.Birational.Adjunction`, `Lib.Abelian.Semistable.SmoothValuation` (flows of
vector fields on abelian varieties) and `Lib.Padic.Ramification.Ax` (binomial series).

Reference: Seidenberg, Derivations and integral closure, 1966.
-/

open PowerSeries

noncomputable section

/-- **The tensor power trick.** In an archimedean value group, if `c ≠ 0` and `c x ^ n ≤ y ^ n` for
all `n`, then `x ≤ y`. -/
theorem le_of_forall_mul_pow_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    {c x y : Γ} (ne : c ≠ 0) (le : ∀ n : ℕ, c * x ^ n ≤ y ^ n) : x ≤ y := by
  by_contra! lt
  have pos := zero_le.trans_lt lt
  obtain ⟨n, small : (y / x) ^ n < c⟩ := exists_pow_lt₀ ((div_lt_one₀ pos).2 lt) (.mk0 c ne)
  rw [div_pow, div_lt_iff₀ (pow_pos pos n)] at small
  exact small.not_ge (le n)

namespace Valuation

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {ρ : Γ}
  {g h : K⟦X⟧}

variable (v ρ) in
/-- The ring of the power series whose `n`-th coefficient has valuation at most `ρ ^ n`. Its members
are called bounded by one on the open disc of radius `ρ⁻¹`. This is a condition on the coefficients,
in general stronger than a bound at the points of the disc in `K`. -/
def boundedSeries : Subring K⟦X⟧ where
  carrier := {g | ∀ n : ℕ, v (coeff n g) ≤ ρ ^ n}
  add_mem' hf hg n := by simpa using v.map_add_le (hf n) (hg n)
  mul_mem' hf hg n := by
    rw [coeff_mul]
    refine v.map_sum_le fun x mem ↦ ?_
    grw [map_mul, hf x.1, hg x.2, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 mem]
  zero_mem' := by simp
  one_mem' n := by cases n <;> simp [coeff_one]
  neg_mem' := by simp

/-- A constant of valuation at most one is a bounded series, for every radius. -/
theorem C_mem_boundedSeries {a : K} (le : v a ≤ 1) : C a ∈ v.boundedSeries ρ :=
  fun m ↦ by cases m <;> simp [le]

/-- A series that is bounded by one on a disc is bounded by one on each smaller disc. -/
theorem boundedSeries_mono {ρ' : Γ} (le : ρ ≤ ρ') : v.boundedSeries ρ ≤ v.boundedSeries ρ' :=
  fun _ hg n ↦ (hg n).trans (pow_le_pow_left' le n)

/-- **Cauchy's estimate**, for a valuation with archimedean value group. If `h(0) ≠ 0` and all
`h g ^ k` are bounded by one on the open disc of radius `ρ⁻¹`, then `|g'(0)| ≤ ρ`. -/
theorem coeff_one_le_of_mul_pow_mem [MulArchimedean Γ] (ne : constantCoeff h ≠ 0)
    (powers : ∀ k : ℕ, h * g ^ k ∈ v.boundedSeries ρ) : v (coeff 1 g) ≤ ρ := by
  -- The constant terms give `|h(0)| |g(0)| ^ n ≤ 1` for all `n`.
  have le : v (constantCoeff g) ≤ 1 :=
    le_of_forall_mul_pow_le (v.ne_zero_iff.2 ne) fun n ↦ by simpa using powers n 0
  -- With `z = g - g(0)` the series `h z ^ n` is bounded, and it begins with `h(0) g'(0) ^ n X ^ n`.
  refine le_of_forall_mul_pow_le (v.ne_zero_iff.2 ne) fun n ↦ ?_
  let z := g - C (constantCoeff g)
  have bounded : h * z ^ n ∈ v.boundedSeries ρ := by
    simp only [z, sub_eq_add_neg, add_pow, Finset.mul_sum, ← mul_assoc]
    exact sum_mem fun k _ ↦ mul_mem (mul_mem (powers k)
      (pow_mem (neg_mem (C_mem_boundedSeries le)) _)) (natCast_mem _ _)
  calc v (constantCoeff h) * v (coeff 1 g) ^ n = v (coeff n (h * z ^ n)) := by
        rw [show z = X * _ from sub_const_eq_X_mul_shift _, mul_pow, mul_left_comm,
          coeff_X_pow_mul']
        simp
    _ ≤ ρ ^ n := bounded n

end Valuation

/-- **Seidenberg's lemma**, to the first order, in characteristic zero and for a valuation with
archimedean value group. Let the Taylor coefficients along `δ` of the members `x` of a subring `B`
satisfy `|δ ^ m x / m!| ≤ ρ ^ m` for all `m`. If the powers of `s` have a common denominator in `B`,
then `|δ s| ≤ ρ`. -/
theorem Derivation.valuation_apply_le_of_isAlmostIntegral {k B K Γ : Type*} [CommRing k]
    [CommRing B] [Field K] [CharZero K] [Algebra k K] [Algebra B K] [FaithfulSMul B K]
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ] {v : Valuation K Γ} {ρ : Γ}
    {δ : Derivation k K K}
    (bounded : ∀ x, δ.taylorSeries (.id k K) (algebraMap B K x) ∈ v.boundedSeries ρ) {s : K}
    (almost : IsAlmostIntegral B s) : v (δ s) ≤ ρ := by
  -- If `r` is the denominator, all `Φ r Φ s ^ n` are bounded.
  obtain ⟨r, ne, powers⟩ := almost
  let Φ := δ.taylorSeries (.id k K)
  have := (algebraMap B K).domain_nontrivial
  have power (n) : Φ (algebraMap B K r) * Φ s ^ n ∈ v.boundedSeries ρ :=
    (powers n).elim fun t eq ↦ by simpa [eq, Algebra.smul_def] using bounded t
  -- Apply Cauchy's estimate to `Φ s = s + (δ s) X + ⋯`.
  have r_ne : constantCoeff (Φ (algebraMap B K r)) ≠ 0 := by
    simpa [Φ] using nonZeroDivisors.ne_zero ne
  have cauchy : v (coeff 1 (Φ s)) ≤ ρ := v.coeff_one_le_of_mul_pow_mem r_ne power
  simpa [Φ, δ.coeff_taylorSeries] using cauchy

/-! ### Slow differential systems -/

namespace Valuation

open Finset.HasAntidiagonal
open scoped NNReal Nat

variable {Ω : Type} [Field Ω] {W : Valuation Ω ℝ≥0} {p : ℕ} (prime : p.Prime)
    (lt : W p < 1) {r ρ : ℝ≥0}
include prime lt

/-- For a prime `p` and a multiplicative valuation `W` with `W p < 1`, the value of `W` on
`⌊(m + 1) / p ^ e⌋! * p ^ e` is at most its value on `⌊m / p ^ e⌋! * (m + 1)`. This is the inductive
step of `exists_subset_boundedSeries_of_ode`. -/
theorem map_factorial_succ_div_mul_le (e m : ℕ) :
    W ((m + 1) / p ^ e)! * W p ^ e ≤ W (m / p ^ e)! * W (m + 1) := by
  by_cases dvd : p ^ e ∣ m + 1
  · -- The factorial gains the factor `(m + 1) / p ^ e`.
    have eq : ((m + 1) / p ^ e)! * p ^ e = (m / p ^ e)! * (m + 1) := by
      have := Nat.div_mul_cancel dvd
      grind [Nat.succ_div_of_dvd dvd, Nat.factorial_succ]
    simpa using congr(W ($eq : ℕ)).le
  -- Otherwise the factorial is unchanged, and `m + 1` has at most `e` factors `p`.
  have le : W p ^ e ≤ W (m + 1) :=
    mod_cast W.pow_le_map_natCast prime lt (mt (pow_dvd_pow p e.le_succ).trans dvd)
  grw [Nat.succ_div_of_not_dvd dvd, le]

variable [CharZero Ω]

/-- Let `W` be a real valuation, written multiplicatively, on a field of characteristic zero, and
`p` a prime with `W p < 1`. For every `r < 1` there is an `e` such that `r ^ m ≤ W (⌊m / p ^ e⌋!)`
for all `m`. Characteristic zero makes `W p` positive. -/
theorem exists_pow_le_map_factorial (hr : r < 1) :
    ∃ e : ℕ, ∀ m : ℕ, r ^ m ≤ W (m / p ^ e)! := by
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (W.pos_iff.2 (Nat.cast_ne_zero.2 prime.ne_zero)) hr
  refine ⟨e, fun m ↦ ?_⟩
  have le : e * (m / p ^ e) ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.lt_pow_self prime.one_lt).le).trans (Nat.mul_div_le ..)
  calc r ^ m ≤ (r ^ e) ^ (m / p ^ e) := by grw [← pow_mul, pow_le_pow_right_of_le_one' hr.le le]
    _ ≤ W p ^ (m / p ^ e) := by grw [he]
    _ ≤ W (m / p ^ e)! := W.pow_le_map_factorial lt.ne _

/-- **Slow systems have solutions on large discs.** Let `W` be a real valuation on a field of
characteristic zero, and `p` a prime with `W p < 1`. For every `ρ > 1` there is an `e` as follows.
Let `S` be a set of series with integral constant terms that solve a linear system with a constant
factor `a` as small as `p ^ e`: the derivative of each member is `a` times a combination of members
of `S` whose coefficients are integral series. Then all members of `S` are bounded by one on the
disc of radius `ρ⁻¹`. -/
theorem exists_subset_boundedSeries_of_ode (hρ : 1 < ρ) :
    ∃ e : ℕ, ∀ {a : Ω}, W a ≤ W (p ^ e) → ∀ S : Set Ω⟦X⟧,
    (∀ q ∈ S, W (constantCoeff q) ≤ 1) →
    (∀ q ∈ S, ∃ r ∈ Submodule.span (W.boundedSeries 1) S, q.derivative = a • r) →
    S ⊆ W.boundedSeries ρ := by
  -- By induction, the coefficient of degree `m` has the denominator `⌊m / p ^ e⌋!`.
  obtain ⟨e, radius⟩ := exists_pow_le_map_factorial prime lt (inv_lt_one_of_one_lt₀ hρ)
  refine ⟨e, fun {a} small S initial solves q hq m ↦ ?_⟩
  suffices denominator : W (m / p ^ e)! * W (coeff m q) ≤ 1 by
    grw [← inv_mul_le_one₀ (pow_pos hρ.pos m), ← inv_pow, radius, denominator]
  induction m using Nat.case_strong_induction_on generalizing q with
  | zero => simpa using initial q hq
  | succ m ih =>
  -- On the right side only coefficients of degree at most `m` occur.
  obtain ⟨r, mem, flow⟩ := solves q hq
  have sum_le : W ((m / p ^ e)! * coeff m r) ≤ 1 := by
    obtain ⟨n, θ, g, rfl⟩ := Submodule.mem_span_set'.1 mem
    simp only [map_sum, Subring.smul_def, smul_eq_mul, coeff_mul, Finset.mul_sum]
    refine W.map_sum_le fun l _ ↦ W.map_sum_le fun (a, b) hab ↦ ?_
    have le : b ≤ m := antidiagonal.snd_le hab
    grw [map_mul, map_mul, (θ l).2 a, one_pow, one_mul,
      W.map_natCast_le_of_dvd (Nat.factorial_dvd_factorial (Nat.div_le_div_right le)),
      ih b le _ (g l).2]
  -- The small factor `a` and the next factorial together make up for the division by `m + 1`.
  refine le_of_mul_le_mul_right ?_ (pow_pos (W.pos_iff.2 (Nat.cast_ne_zero.2 prime.ne_zero)) e)
  calc _ ≤ W (m / p ^ e)! * W (m + 1) * W (coeff (m + 1) q) := by
        grw [mul_right_comm, map_factorial_succ_div_mul_le prime lt]
    _ = W (m / p ^ e)! * W (coeff m q.derivative) := by
        rw [coeff_derivative, map_mul, mul_right_comm, mul_assoc]
    _ = W ((m / p ^ e)! * coeff m r) * W a := by simp [flow, mul_assoc, mul_comm (W a)]
    _ ≤ 1 * W p ^ e := by grw [sum_le, small, map_pow]

end Valuation

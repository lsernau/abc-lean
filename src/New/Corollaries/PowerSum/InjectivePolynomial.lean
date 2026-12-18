import New.WittVanishing.Interpolant.Subrings
import New.Corollaries.PowerSum.LowerBound

/-!
# The polynomial `x ^ n + 3 y ^ n` is injective on `ℚ × ℚ`

This file deduces an explicit polynomial injection `ℚ × ℚ → ℚ` from `PowerSum.LowerBound`: the map
`(x, y) ↦ x ^ n + 3 y ^ n` is injective for every odd `n ≥ 2 ^ 2 ^ 2 ^ 324`
(`injective_pow_add_three_mul_pow`). Friedman asked whether an injective polynomial exists, Zagier
suggested `x ^ 7 + 3 y ^ 7`, and Cornelissen deduced the case of large odd `n` from the abc
conjecture with four terms. `Theorems.injective_pow_add_three_mul_pow` states the result.

Let `a ^ n + 3 b ^ n = c ^ n + 3 e ^ n`. As `n` is odd, each of the four powers is `0` or `±q ^ n`
with `q > 0`, with the sign of its base. Large powers of distinct positive rationals satisfy no
linear relation with small coefficients (`dotProduct_pow_ne_zero`), so the coefficient of each
`q ^ n` is zero. Now `a` and `c` contribute `0` or `±1` to it, and `b` and `e` multiples of `3`. So
`a` and `c` contribute equally for each `q`, which gives `a = c` and then `b = e`.
-/

open NumberField Finset

namespace PowerSum

/-- Let `n ≥ 2 ^ 2 ^ 2 ^ 324`. The `n`-th powers of at most eight distinct positive rational numbers
satisfy no nontrivial linear relation with integer coefficients of absolute value at most `8`. The
hypothesis `HasSmallInterpolants ℚ` of the lower bound is an instance, so the result is
unconditional. The bound is written with a variable `m ≥ 324`, so that the tower is never
evaluated. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {m n : ℕ} (hm : 324 ≤ m) (large : 2 ^ 2 ^ 2 ^ m ≤ n)
    {Q : Finset ℚ} (card_le : #Q ≤ 8) (pos : ∀ q ∈ Q, 0 < q) {a : ℚ → ℤ}
    (abs_le : ∀ q, |a q| ≤ 8) (eq : ∑ q ∈ Q, a q * q ^ n = 0) {q : ℚ} (hq : q ∈ Q) :
    a q = 0 := by
  -- Apply `dotProduct_pow_ne_zero` on the slowest scale of bounds `τ` at the level `t = 2`, which
  -- allows eight terms. It asks for `A ≥ τ 7 ^ #Q (1 + h(a))` and `n ≥ 2 ^ τ 16 A`, as `7 = t + 5`
  -- and `16 = t + 14`. A power and a product raise the level by one each, so `A = τ 9` will do.
  -- Then `n ≥ 2 ^ τ 17` is enough, and this holds as `324 = (17 + 1) ^ 2`.
  obtain ⟨τ, τ_le⟩ : ∃ τ : GrowthScale, ∀ s, (s + 1) ^ 2 ≤ m → τ s ≤ 2 ^ 2 ^ m :=
    ⟨.slowest, fun s le ↦ by grw [GrowthScale.slowest_le_pow le_rfl, le]⟩
  have eight_le : 8 ≤ τ.dim 2 := τ.two_pow_le_dim 2
  have le_n := calc 2 ^ τ 16 * τ 9
    _ ≤ 2 ^ τ 17 := by small
    _ ≤ n := by grw [τ_le _ hm, large]
  replace card_le : Fintype.card Q ≤ τ.dim 2 := by grw [Fintype.card_coe, card_le, eight_le]
  let c (q : Q) : ℚ := a q
  let b (q : Q) : ℚ := q
  have height_le (q) : absLogHeight₁ (c q) ≤ τ.dim 2 := by
    grw [absLogHeight₁_intCast, ← Real.log_abs, Real.log_le_self (abs_nonneg _), ← eight_le]
    exact_mod_cast abs_le q
  have c_le := calc τ 7 ^ Fintype.card Q * (1 + absLogHeight c)
    _ ≤ τ 7 ^ Fintype.card Q * (1 + τ.dim 2 * τ.dim 2) := by
      grw [absLogHeight_le_affineAbsLogHeight, affineAbsLogHeight_le_mul card_le height_le]
    _ ≤ τ 9 := by small
  -- The bases are positive, and `1` is the only positive root of unity.
  have b_pos (q) : 0 < b q := pos q q.2
  have nondegenerate (q r) (finite : IsOfFinOrder (b q / b r)) : q = r :=
    Subtype.ext (eq_of_div_eq_one (finite.eq_one (div_pos (b_pos q) (b_pos r)).le))
  by_contra ne
  have c_ne : c ≠ 0 := Function.ne_iff.2 ⟨⟨q, hq⟩, Int.cast_ne_zero.2 ne⟩
  have sum_ne : c ⬝ᵥ b ^ n ≠ 0 :=
    dotProduct_pow_ne_zero (degree_le := by simpa using τ.one_le 2) (discr_le := by simp)
      (large := mod_cast le_n) card_le (fun q ↦ (b_pos q).ne') nondegenerate c_ne c_le
  exact sum_ne ((sum_coe_sort Q _).trans eq)

/-- **An injective polynomial.** The polynomial `x ^ n + 3 y ^ n` is injective on `ℚ × ℚ` for every
odd `n ≥ 2 ^ 2 ^ 2 ^ m`, where `m ≥ 324`. -/
theorem injective_pow_add_three_mul_pow {m n : ℕ} (hm : 324 ≤ m) (large : 2 ^ 2 ^ 2 ^ m ≤ n)
    (odd : Odd n) : Function.Injective fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n := by
  -- Write each power with the `q ^ n`, for the absolute values `q > 0` of the bases. The
  -- coefficient `ε x q` is the sign of `x` if `|x| = q`, and zero otherwise.
  rintro ⟨a, b⟩ ⟨c, e⟩ (eq : a ^ n + 3 * b ^ n = c ^ n + 3 * e ^ n)
  let Q := {q ∈ ({|a|, |b|, |c|, |e|} : Finset ℚ) | 0 < q}
  have card_le : #Q ≤ 8 := (card_filter_le ..).trans (card_le_four.trans (by omega))
  let ε (x q : ℚ) : ℤ := if |x| = q then if 0 < x then 1 else -1 else 0
  have pow_eq (x) (hx : 0 < |x| → |x| ∈ Q) : ∑ q ∈ Q, ε x q * q ^ n = x ^ n := by
    obtain lt | rfl | lt := lt_trichotomy x 0
    · simp_all [ε, abs_of_neg, odd.neg_pow, lt.not_gt]
    · simp [ε, odd.pos.ne']
    · simp_all [ε, abs_of_pos]
  let f (q : ℚ) := ε a q + 3 * ε b q - (ε c q + 3 * ε e q)
  have relation : ∑ q ∈ Q, f q * q ^ n = 0 := by
    simp [f, sub_mul, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, pow_eq, Q, eq]
  -- The coefficients are at most `8 = 1 + 3 + 1 + 3`, so they vanish. Then `ε a q` and `ε c q` are
  -- congruent modulo `3`, and they lie in `{-1, 0, 1}`.
  have same (q) (hq : q ∈ Q) : ε a q = ε c q := by
    have cancel : f q = 0 :=
      eq_zero_of_sum_mul_pow_eq_zero hm large card_le (pos := by simp [Q])
        (abs_le := by grind) relation hq
    grind
  have first : a ^ n = c ^ n := by
    rw [← pow_eq a (by simp [Q]), ← pow_eq c (by simp [Q])]
    exact sum_congr rfl fun q hq ↦ by rw [same q hq]
  rw [odd.pow_injective first, odd.pow_injective (show b ^ n = e ^ n by linarith)]

end PowerSum

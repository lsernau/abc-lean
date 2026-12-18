import Lib.Arithmetic.DivisorBound
import Lib.Height.Combination
import New.Corollaries.Serre.Frobenius
import New.Corollaries.Serre.Reduction
import New.Corollaries.Serre.RootDiscriminant

/-!
# Uniform `abc` implies Serre uniformity

This is the main file of the folder: it deduces Serre uniformity from the `abc` inequality, a
consequence of the Witt vanishing theorem. Let
`h(x) ≤ 3 (rad x + log |D_F| / [F : ℚ]) + A √[F : ℚ]` hold for all `x ≠ 0, 1` in all number fields
`F`, with `A` large (`AbcBound`).
Then for an elliptic curve over `F` without CM over `ℂ` and a prime
`p ≥ A ^ 448 [F : ℚ] ^ 4`, the Galois image on the `p`-torsion contains `SL₂(𝔽_p)`, and is
`GL₂(𝔽_p)` if `p ∤ D_F` (`hasLargeImage_of_abcBound`, read by `Explicit`).
The standing objects, the glossary and the reading order are in `Conjugates`, to be opened first.

If the image is smaller, there is a point of small image `P` (`SmallImagePoint`). Let `λ` be the
Legendre function and `K = ℚ(λ(P))`. Let `s` conjugates of `P` have a *small isogeny* to it, cyclic
of degree at most `p ^ 2`. Let `M` be `12 p` times these degrees times a multiple of the primes
where `j(P)` is not integral, and `H = h(j(P)) + (1 + log p) ^ 5 + log M`. By `Intersection`, the
primes outside `M` at which `P` is congruent to the image of a conjugate under an isogeny of degree
at most `√p` that acts on the `M`-torsion as a Galois element does (`IsCongruentIsogeny`) divide a
number of height bounded in terms of `H`, `[K : ℚ]`, `s` and the degree. Let `k ≈ p ^ (1 / 8)` and
`n = k ^ 2`. Each prime `l ≤ n ^ 2` with `l ∤ M` is such a prime, by the Frobenius isogeny of degree
`l`, so `n ^ 2 ≪ ([K : ℚ] + n s) H` (`Frobenius`). Hence `H ≥ 100 k`, and `log M` is a small share
of `H`. Inertia supplies the congruences behind the different, so the root discriminant of `K` is a
small share too (`RootDiscriminant`). Then the height of `λ(P)` exceeds
`3 (rad λ(P) + log |D_K| / [K : ℚ])` by more than `k` (`IsScale.lt_absLogHeight₁_lambda`), and this
violates `abc` once `k ≥ A √[K : ℚ]`.
-/

open Modular NumberField Real Module

namespace Serre

/-! ### The radical and the height of `λ(P)` -/

variable {p k : ℕ} [Fact p.Prime] {A : ℝ}

/-- The logarithmic radical of `λ(P)` is at most `log M`, because `λ(P)` and `λ(P) - 1` are units at
the primes of `K` that do not divide the bad modulus `M`. -/
theorem SmallImagePoint.logRadical_le (S : SmallImagePoint p) :
    logRadical S.lambda ≤ log S.badModulus := by
  -- Let `v` be a place that does not divide `M`; then it divides neither `λ(P)` nor `λ(P) - 1`.
  refine truncatedCount_le_log_of_p_dvd (NeZero.ne _) fun v hv ↦ by_contra fun good ↦
    not_and_or.2 hv ?_
  obtain ⟨O, hO⟩ := v.valuationRing.exists_liesOver (L := ℂ)
  have unit := hO.valuation_natCast_eq_one_iff.2 good
  simpa only [← hO.valuation_algebraMap_eq_one_iff, map_sub, map_one, S.map_lambda]
    using valuation_modularLambda (S.valuation_twelve unit) (S.jInvariant_mem unit)

/-- The `j`-invariant of `y² = x (x - 1) (x - l)` has height at most `13 h(l) + 300`, a crude
bound. -/
theorem absLogHeight₁_legendreJ_le {K : Type} [Field K] [NumberField K] (l : K) :
    absLogHeight₁ (legendreJ l) ≤ 13 * absLogHeight₁ l + 300 := by
  grw [legendreJ, absLogHeight₁_div_le, absLogHeight₁_mul_le, absLogHeight₁_pow, absLogHeight₁_pow,
    absLogHeight₁_add_le, absLogHeight₁_sub_le, absLogHeight₁_mul_le, absLogHeight₁_sub_le]
  simp only [absLogHeight₁_pow, absLogHeight₁_one, absLogHeight₁_ofNat, Nat.cast_ofNat]
  linarith [log_le_self (x := 256) (by norm_num), log_le_self (x := 2) (by norm_num)]

/-! ### Bounds in terms of `k ≈ p ^ (1 / 8)`

The bounds need an integer `k ≤ p ^ (1 / 8)` that is far larger than `√[K : ℚ]` and `s log⁵ p`,
where `s` is the number of conjugates of `P` with a small isogeny (`IsScale`). The lemmas show in
turn that `k`, `log M` and `δ = log |D_K| / [K : ℚ]` are small against `H`. The powers of ten only
say, crudely, that one quantity is small against another. To find `k`, write `p = x ^ 448`. Then
a bound `p ^ (1 / 4) = x ^ 112` for the number of conjugates gives `s ≤ x ^ 46`, so that
`(1 + s) (1 + log p) ^ 5` is far below `k = ⌊x ^ 56⌋`. -/

namespace SmallImagePoint

variable (S : SmallImagePoint p)

/-- **Few conjugates have a small isogeny.** Let `x = p ^ (1 / 448)` be at least `exp (2 ^ 135)`;
this is `exp (e * 2 ^ e)` for `e = 128`, so it exceeds the constant `e ^ 2 ^ e` of the divisor bound
`Nat.card_divisors_le_mul_of_le_pow` with the exponent `1 / e`.
Let `P` have at most `p ^ (1 / 4)` conjugates. Then the number `s` of those
isogenous to `P` in degree at most `p ^ 2` satisfies `(1 + s) (1 + log p) ^ 5 ≤ x ^ 56 / 10 ^ 51`.
It uses `s ^ 8 ≤ T ^ 32 x ^ 112` (`smallIsogenyCount_pow_le`), where `T = x ^ 8` bounds the number
of divisors of the degrees `d ≤ (x ^ 7) ^ 128`. The exponent `448` leaves exactly `x ^ 2` for each
of the five logarithms. -/
theorem smallIsogenyCount_mul_le {x : ℝ} (large : exp (2 ^ 135) ≤ x) (hp : x ^ 448 = p)
    (card_le : S.conjugates.card ≤ x ^ 112) :
    (1 + S.smallIsogenyCount) * (1 + log p) ^ 5 ≤ x ^ 56 / 10 ^ 51 := by
  -- By the divisor bound with the exponent `1 / 128`, a number `d ≤ p ^ 2` has at most
  -- `x ^ 8` divisors. So `s ≤ x ^ 46`, while `log p ≤ 448 x` is a small part of `x ^ 2`.
  have hx : 10 ^ 30 ≤ x := by linarith [add_one_le_exp (2 ^ 135)]
  have pos : 0 < x := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 128 := ⟨_, rfl⟩
  have constant_le : (e : ℝ) ^ 2 ^ e ≤ x := by
    have base_le : e ≤ exp e := by linarith [add_one_le_exp (e : ℝ)]
    grw [base_le, ← exp_nat_mul, ← large]
    norm_num [he]
  have few (d : ℕ) (le : d ≤ p ^ 2) : d.divisors.card ≤ x ^ 8 := by
    have d_le : d ≤ (x ^ 7) ^ e := by grw [le, Nat.cast_pow, ← hp, he, ← pow_mul, ← pow_mul]
    grw [Nat.card_divisors_le_mul_of_le_pow (by omega) (by positivity) d_le, constant_le,
      ← pow_succ']
  have count_le : S.smallIsogenyCount ≤ x ^ 46 := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
    grw [S.smallIsogenyCount_pow_le few, card_le, ← pow_mul, ← pow_mul, ← pow_add]
  have log_le : 1 + log p ≤ x ^ 2 / 10 ^ 11 := by
    grw [← hp, log_pow, log_le_self pos.le, Nat.cast_ofNat]
    linarith [show 10 ^ 30 * x ≤ x * x by gcongr]
  calc _ ≤ (x ^ 46 + x ^ 46) * (x ^ 2 / 10 ^ 11) ^ 5 := by
        gcongr
        exact one_le_pow₀ (by linarith)
    _ ≤ _ := by linarith [pow_pos pos 56]

/-- The integer `k` is a *scale* for `P`: it is at most `p ^ (1 / 8)`, and yet large against
`√[K : ℚ]`, for `K = ℚ(λ(P))`, and against the number `s` of conjugates with a small isogeny. For
large `p` the integer `⌊p ^ (1 / 8)⌋` is a scale (`exists_isScale`), and `λ(P)` violates `abc` by at
least the scale (`IsScale.lt_absLogHeight₁_lambda`). -/
structure IsScale (k : ℕ) : Prop where
  pow_le : k ^ 8 ≤ p
  /-- The degree of `K` is a tiny part of `k ^ 2`. -/
  finrank_le : (finrank ℚ S.lambdaField : ℝ) ≤ k ^ 2 / 10 ^ 50
  /-- The number `s`, even times `log⁵ p`, is a tiny part of `k`. -/
  count_le : (1 + S.smallIsogenyCount) * (1 + log p) ^ 5 ≤ k / 10 ^ 50

namespace IsScale

variable {S} (hk : S.IsScale k)
include hk

theorem one_add_count_le : (1 + S.smallIsogenyCount : ℝ) ≤ k / 10 ^ 50 := by
  grw [← hk.count_le, ← log_natCast_nonneg p]
  simp

theorem log_pow_le : (1 + log p) ^ 5 ≤ k / 10 ^ 50 := by
  grw [← hk.count_le, ← S.smallIsogenyCount.cast_nonneg]
  simp

theorem ten_pow_le : (10 ^ 50 : ℝ) ≤ k := by
  linarith [hk.one_add_count_le, S.smallIsogenyCount.cast_nonneg (α := ℝ)]

/-- If there is a scale (`IsScale`), then `(1 + log p) [K : ℚ] ≤ p / 10 ^ 50` for `K = ℚ(λ(P))`. The
factor `10 ^ 50` is the margin in the definition of a scale. -/
theorem mul_finrank_le : (1 + log p) * finrank ℚ S.lambdaField ≤ p / 10 ^ 50 := by
  have log_le : 1 + log p ≤ k := by
    linarith [hk.log_pow_le, hk.ten_pow_le,
      le_self_pow₀ (a := 1 + log p) (n := 5) (by simp [log_natCast_nonneg]) (by simp)]
  calc _ ≤ (k * (k ^ 2 / 10 ^ 50) : ℝ) := by grw [log_le, hk.finrank_le]
    _ = k ^ 3 / 10 ^ 50 := by ring
    _ ≤ _ := by
        grw [pow_le_pow_right₀ (by linarith [hk.ten_pow_le]) (by norm_num : 3 ≤ 8), ← hk.pow_le,
          Nat.cast_pow]

/-- **The reference height is large.** A scale `k` (`IsScale`) has `k ≤ H / 100`, for
`H = h(j(P)) + (1 + log p) ^ 5 + log M` and the bad modulus `M` (`badModulus`). For `n = k ^ 2` the
bound `sq_le_referenceHeight` reads `k ^ 4 ≤ 10 ^ 43 ([K : ℚ] + k ^ 2 s) H`, and both terms in the
bracket are at most `k ^ 3 / 10 ^ 50`. -/
theorem le_referenceHeight_div : k ≤ S.referenceHeight / 100 := by
  -- Use `sq_le_referenceHeight` for `n = k ^ 2`, and cancel `k ^ 3`.
  have large := hk.ten_pow_le
  have size_nonneg := S.referenceHeight_nonneg
  have n_ge : 100 ≤ k ^ 2 := (Nat.le_self_pow two_ne_zero k).trans' (by rify; linarith)
  refine le_of_mul_le_mul_right (a := (k : ℝ) ^ 3) ?_ (by positivity)
  calc (k * k ^ 3 : ℝ) = (k ^ 2) ^ 2 := by ring
    _ ≤ 10 ^ 43 * S.referenceHeight * (finrank ℚ S.lambdaField + k ^ 2 * S.smallIsogenyCount) := by
        simpa only [Nat.cast_pow] using
          S.sq_le_referenceHeight n_ge (by simpa [← pow_mul] using hk.pow_le)
    _ ≤ 10 ^ 43 * S.referenceHeight * (k ^ 2 * (k / 10 ^ 50)) := by
        grw [← hk.one_add_count_le, hk.finrank_le, div_le_self (by positivity) (by norm_num),
          mul_one_add]
    _ ≤ _ := by linarith [show 0 ≤ S.referenceHeight * k ^ 3 by positivity]

/-- **The bad primes are few.** If there is a scale (`IsScale`), then `(1 + log p) log M ≤ H / 1000`
for the bad modulus `M` and `H = h(j(P)) + (1 + log p) ^ 5 + log M`. Here `M` is the product of
`12 p`, the degrees of the `s` small isogenies and a multiple of the primes below the poles of
`j(P)`; a small image makes the logarithm of this multiple `O([K : ℚ] H / p)`
(`poleModulus_spec`). -/
theorem mul_log_badModulus_le : (1 + log p) * log S.badModulus ≤ S.referenceHeight / 1000 := by
  -- The poles give a tiny multiple of `H`, the other terms at most `k`.
  have size_nonneg := S.referenceHeight_nonneg
  calc _ ≤ 12 * ((1 + S.smallIsogenyCount) * (1 + log p) ^ 5) +
          (1 + log p) * finrank ℚ S.lambdaField / p * (79 * S.referenceHeight) := by
        grw [S.log_badModulus_le, ← show 2 ≤ 5 by norm_num]
        · exact le_of_eq (by ring)
        · simp [log_natCast_nonneg]
    _ ≤ 12 * (k / 10 ^ 50) + p / 10 ^ 50 / p * (79 * S.referenceHeight) := by
        grw [hk.count_le, hk.mul_finrank_le]
    _ = 12 * (k / 10 ^ 50) + 79 / 10 ^ 50 * S.referenceHeight := by field [NeZero.ne p]
    _ ≤ _ := by linarith [hk.le_referenceHeight_div]

/-- **The root discriminant is small.** Let `k ≤ p ^ (1 / 8)` be a scale: an integer far larger than
`√[K : ℚ]`, for `K = ℚ(λ(P))`, and than the number of small isogenies (`IsScale`). Then
`log |D_K| / [K : ℚ] ≤ H / 100`, for `H = h(j(P)) + (1 + log p) ^ 5 + log M` and the bad modulus
`M`. -/
theorem log_rootDiscr_le_referenceHeight :
    log (rootDiscr S.lambdaField) ≤ S.referenceHeight / 100 := by
  -- In the bound `log_rootDiscr_le` the first term is a tiny multiple of `H`. The second is at most
  -- `2 (1 + log p) log M`, as `[K : ℚ] ≤ p`.
  have size_nonneg := S.referenceHeight_nonneg
  have log_nonneg := log_natCast_nonneg p
  have pos : (0 : ℝ) < k := by linarith [hk.ten_pow_le]
  have degree_le : (finrank ℚ S.lambdaField : ℝ) ≤ p := by nlinarith [hk.mul_finrank_le]
  have wild_le : (1 + Nat.log 2 (finrank ℚ S.lambdaField) : ℝ) ≤ 2 * (1 + log p) := by
    grw [natLog_le_logb, logb, Nat.cast_ofNat, degree_le, ← log_two_gt_d9]
    · norm_num
      linarith
    · exact_mod_cast finrank_pos
  calc log (rootDiscr S.lambdaField)
      ≤ 12 * 10 ^ 40 * (k ^ 2 / 10 ^ 50 / k ^ 2 + 12 * (k / 10 ^ 50) / k) * S.referenceHeight +
          2 * (1 + log p) * log S.badModulus := by
        grw [S.log_rootDiscr_le (mod_cast pos) hk.pow_le, wild_le, hk.finrank_le]
        gcongr
        linarith [hk.one_add_count_le]
    _ = 156 / 10 ^ 10 * S.referenceHeight + 2 * ((1 + log p) * log S.badModulus) := by field
    _ ≤ _ := by linarith [hk.mul_log_badModulus_le]

/-- **The number `λ(P)` violates `abc`.** For every scale `k` (`IsScale`), the height of `λ(P)`
exceeds `3 (rad λ(P) + log |D_K| / [K : ℚ])` by more than `k`, where `K = ℚ(λ(P))`. -/
theorem lt_absLogHeight₁_lambda :
    3 * (logRadical S.lambda + log (rootDiscr S.lambdaField)) + k < absLogHeight₁ S.lambda := by
  -- The left side is at most `H / 20`, while `h(λ(P))` is at least about `H / 13`.
  have bad_le : log S.badModulus ≤ S.referenceHeight / 1000 :=
    (le_mul_of_one_le_left (by positivity) (by linarith [log_natCast_nonneg p])).trans
      hk.mul_log_badModulus_le
  have height_le : S.referenceHeight ≤
      13 * absLogHeight₁ S.lambda + 300 + k / 10 ^ 50 + log S.badModulus := by
    grw [referenceHeight, ← S.map_legendreJ_lambda, absLogHeight₁_map, absLogHeight₁_legendreJ_le,
      hk.log_pow_le]
  calc _ ≤ S.referenceHeight / 20 := by
        -- The shares of `rad λ(P) ≤ log M`, `δ` and `k` are `1 / 1000`, `1 / 100` and `1 / 100`.
        linarith [S.logRadical_le, hk.log_rootDiscr_le_referenceHeight, hk.le_referenceHeight_div,
          S.referenceHeight_nonneg]
    _ < _ := by linarith [hk.le_referenceHeight_div, hk.ten_pow_le]

end IsScale

/-- **A large scale exists.** Let `A ≥ exp (2 ^ 135)` and `p ≥ A ^ 448 d ^ 4`, where `d` is the
number of conjugates of `P`, and let `K = ℚ(λ(P))`. Then there is a scale `k`, an integer up to
`p ^ (1 / 8)` that is far larger than `√[K : ℚ]` and the number of small isogenies (`IsScale`), with
`k ≥ A √[K : ℚ]`, the error term in `AbcBound A`. The proof takes `k = ⌊p ^ (1 / 8)⌋`. -/
theorem exists_isScale (large : exp (2 ^ 135) ≤ A) (hp : A ^ 448 * S.conjugates.card ^ 4 ≤ p) :
    ∃ k, S.IsScale k ∧ A * √(finrank ℚ S.lambdaField) ≤ k := by
  -- For `x = p ^ (1 / 448)` we have `A ^ 112 d ≤ x ^ 112`. This bounds `A`, `d` and
  -- `D = [K : ℚ] ≤ 16 d`.
  have hA : 10 ^ 30 ≤ A := by linarith [add_one_le_exp (2 ^ 135)]
  have degree_le := S.finrank_le
  set d := S.conjugates.card
  have one_le : 1 ≤ d := by grind [finrank_pos (R := ℚ) (M := S.lambdaField)]
  set D := finrank ℚ S.lambdaField
  obtain ⟨x, hx, root⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ^ 448 = p :=
    ⟨_, by positivity, rpow_inv_natCast_pow p.cast_nonneg (by norm_num)⟩
  have root_le : A ^ 112 * d ≤ x ^ 112 :=
    le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (by linarith)
  have A_le : A ≤ x := le_of_pow_le_pow_left₀ (n := 112) (by norm_num) hx <|
    (le_mul_of_one_le_right (by positivity) (mod_cast one_le)).trans root_le
  have d_le : d ≤ x ^ 112 :=
    (le_mul_of_one_le_left d.cast_nonneg (one_le_pow₀ (by linarith))).trans root_le
  -- So twice the error term is at most `x ^ 56`, as its square is at most `64 A ^ 2 d`.
  have error_le : 2 * (A * √D) ≤ x ^ 56 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (2 * (A * √D)) ^ 2 ≤ 64 * A ^ 2 * d := by
          grw [mul_pow, mul_pow, sq_sqrt D.cast_nonneg, degree_le]
          exact le_of_eq (by push_cast; ring)
      _ ≤ A ^ 110 * A ^ 2 * d := by
          gcongr
          linarith [le_self_pow₀ (a := A) (n := 110) (by linarith) (by simp)]
      _ ≤ (x ^ 56) ^ 2 := by grw [← pow_add, root_le, ← pow_mul]
  -- Rounding `x ^ 56` down loses at most the factor two.
  let k := ⌊x ^ 56⌋₊
  have le_k : x ^ 56 / 2 < k := Nat.div_two_lt_floor (one_le_pow₀ (by linarith))
  have error_le_k : A * √D ≤ k := by linarith
  refine ⟨k, ⟨?pow, ?degree, ?count⟩, error_le_k⟩
  case pow =>
    rify
    calc (k ^ 8 : ℝ) ≤ (x ^ 56) ^ 8 := by
          gcongr
          exact Nat.floor_le (by positivity)
      _ = (p : ℝ) := by rw [← pow_mul, root]
  case degree =>
    have mul_le : (10 ^ 30) ^ 2 * D ≤ (k : ℝ) ^ 2 := by
      grw [← error_le_k, mul_pow, sq_sqrt D.cast_nonneg, hA]
    linarith [D.cast_nonneg (α := ℝ)]
  case count =>
    calc _ ≤ x ^ 56 / 10 ^ 51 := S.smallIsogenyCount_mul_le (large.trans A_le) root d_le
      _ ≤ k / 10 ^ 50 := by linarith [k.cast_nonneg (α := ℝ)]

end SmallImagePoint

/-! ### The contradiction with `abc` -/

/-- The `abc` inequality, uniformly in the field:
`h(x) ≤ 3 (rad x + log |D_F| / [F : ℚ]) + A √[F : ℚ]` for all number fields `F` and all `x ≠ 0, 1`
in `F`. Here `h` is the absolute logarithmic height and `rad x` the logarithmic radical
(`logRadical`) of the triple `x + (1 - x) = 1`. It is the hypothesis of `hasLargeImage_of_abcBound`,
and `abcBound` proves it for `A = 2 ^ 2 ^ a`, `a ≥ 109`, from the slope `2 + ε` of
`New.Vojta.Abc.SlopeTwo`, at `ε = 1`. A sharp slope is not needed, as both terms will be small
shares of the height. What matters is that the error depends only on `[F : ℚ]`; the square root
compares with `p ^ (1 / 8)` for `p ≥ [F : ℚ] ^ 4`. -/
def AbcBound (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    absLogHeight₁ x ≤ 3 * (logRadical x + log (rootDiscr F)) + A * √(finrank ℚ F)

/-- **`abc` implies Serre uniformity.** Let `abc` hold in all number fields with slope `3` and the
error term `A √[F : ℚ]` (`AbcBound`), where `A ≥ exp (2 ^ 135)`; this numeral comes from
the divisor bound. For an elliptic curve over `F` without complex multiplication over `ℂ` and a
prime `p ≥ A ^ 448 [F : ℚ] ^ 4`, the image of Galois on the `p`-torsion contains `SL₂(𝔽_p)`, and is
`GL₂(𝔽_p)` if `p` does not divide the discriminant of `F` (`HasLargeImage`). -/
theorem hasLargeImage_of_abcBound {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (hW : ¬W.HasComplexMultiplication) (abc : AbcBound A)
    (large : exp (2 ^ 135) ≤ A) (hp : A ^ 448 * finrank ℚ F ^ 4 ≤ p) : HasLargeImage W p := by
  -- Otherwise there is a point of small image, with at most `[F : ℚ]` conjugates. It has a
  -- scale above the error term of `abc`.
  by_contra small
  have hA : 10 ^ 30 ≤ A := by linarith [add_one_le_exp (2 ^ 135)]
  have one_le : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have mul_le : (10 ^ 30 * finrank ℚ F : ℝ) ≤ p := by
    grw [← hp, hA, ← le_self_pow₀ one_le four_ne_zero, ← le_self_pow₀ (by linarith) (by norm_num)]
  obtain ⟨S, card_le⟩ := exists_smallImagePoint (by rify; linarith) (by rify; linarith) hW small
  obtain ⟨k, scale, error_le⟩ := S.exists_isScale large (by grw [card_le, hp])
  refine scale.lt_absLogHeight₁_lambda.not_ge ?_
  grw [abc S.lambdaField S.lambda S.lambda_ne.1 S.lambda_ne.2, error_le]

end Serre

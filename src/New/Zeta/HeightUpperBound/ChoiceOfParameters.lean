import Lib.Analysis.TensorPowerTrick
import Lib.LFunction.Artin.PrimeSums
import New.Zeta.HeightUpperBound.Parameters

/-!
# The choice of the parameters of the upper bound

The upper bound for heights in the Castelnuovo–Severi inequality (CS) is proved for constants
`S : HeightBoundParameters L` (file `Parameters`); this file chooses them for the sizes that CS
needs. There `n` is the number of intervals in a discrete trapezoid, the random integers of the
number field `L` have house at most `exp (y n)`, and `y` is large with `exp y ≤ n`. The field `S.n`
is another number, a bound for the number of digits.

Main result (`eventually_exists_heightBoundParameters`, used in `Main`): if `-1` is a square in `L`,
there is `S` with `S.n = 16 n` and any given scale `ϖ` (profiles vanish for `μ > ϖ`), as follows.
* The auxiliary prime `Q`, unramified in `L`, has `y ≤ Q ≤ y²` (Bertrand's postulate). So the error
  `ϖ (S.n)² log Q` of the height is `O(ϖ n² log y)`, and `(w + 9) log Q ≤ Q`.
* `w = ⌊y / (16 log Q)⌋` and `R = w S.n` give `R log Q = y n - O(n log y)`. So the size `Q ^ R` of
  the integers in `Parameters` matches `exp (y n)`, and the main terms agree.
* `Q ^ (-w / 2)`, the relative error in distances, is exponentially small in `y`. The lower bound of
  CS multiplies distances by a constant with a factor at most `exp (y / 64)` (`mul_distance_le`).
-/

open Filter NumberField FiltrationCone
open scoped NNReal

noncomputable section

namespace HeightUpperBound

variable (L : Type) [Field L] [NumberField L]

/-- **The choice of the parameters.** Let `-1` be a square in `L`. For large `y`, all `n ≥ exp y`
and all `ϖ > 0` there are constants `S` (`HeightBoundParameters`) with the scale `ϖ`, made for
integers of `L` whose conjugates have size at most `exp (y n)`. Their prime `Q` and their integers
`S.n`, `w` and `R = w S.n` satisfy the following.
* `S.n = 16 n`, which is more than `Tents` needs to treat `n` intervals.
* `y ≤ Q` and `log Q ≤ 2 log y`. So the range `(ϖ / Q, ϖ]` has room for intervals of any fixed
  ratio, and the error term of the height is small.
* `R log Q ≤ y n ≤ (R + 2 S.n) log Q`. So the bound for the height, with the factor `R log Q` and
  for integers of size up to `Q ^ (R + 2 S.n)`, gives one with the factor `y n` for the given ones.
* `y³ exp (y / 64) ≤ √(Q ^ w)`. So the relative error `1 / √(Q ^ w)` in distances is exponentially
  small. -/
theorem eventually_exists_heightBoundParameters [square : Fact (IsSquare (-1 : L))] :
    ∀ᶠ y : ℝ in atTop, ∀ n : ℕ, Real.exp y ≤ n → ∀ ϖ > (0 : ℝ),
      ∃ S : HeightBoundParameters L, S.ϖ = ϖ ∧ S.n = 16 * n ∧ y ≤ S.Q ∧
      Real.log S.Q ≤ 2 * Real.log y ∧ S.R * Real.log S.Q ≤ y * n ∧
      Real.exp (y * n) ≤ S.cubeSide 2 ∧ y ^ 3 * Real.exp (y / 64) ≤ √(S.Q ^ S.w) := by
  -- Take a prime `Q` between `y` and `2 y`, unramified as it exceeds the discriminant, and
  -- `w = ⌊y / (16 log Q)⌋`; then `R log Q = w · 16 n · log Q` is nearly `y n`.
  filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop (|discr L| : ℝ),
    Real.eventually_mul_log_le_self (64 * 10)] with y le_y discr_le log_le n le_n ϖ ϖ_pos
  have y_pos : 0 < y := by linarith
  obtain ⟨Q, prime, floor_lt, le_floor⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ⌊y⌋₊ (Nat.floor_pos.2 (by linarith)).ne'
  have lt_Q : y < Q := Nat.lt_of_floor_lt floor_lt
  have Q_le : Q ≤ y ^ 2 := by
    grw [le_floor, Nat.cast_mul, Nat.floor_le y_pos.le, Nat.cast_two, show 2 ≤ y by linarith, sq]
  have not_dvd : ¬(Q : ℤ) ∣ discr L := not_dvd_discr_of_lt (mod_cast discr_le.trans_lt lt_Q)
  obtain ⟨I, sq_eq⟩ := square.out
  have integral : IsIntegral ℤ I :=
    .of_pow two_pos (by simpa [sq, ← sq_eq] using isIntegral_one.neg)
  lift Q to ℕ+ using prime.pos
  lift ϖ to ℝ≥0 using ϖ_pos.le
  have log_Q_le : Real.log Q ≤ 2 * Real.log y := by simpa using Real.log_le_log (by positivity) Q_le
  have log_pos : 0 < 16 * Real.log Q := mul_pos (by norm_num) (Real.log_pos (by linarith))
  obtain ⟨w, mul_le, lt_mul⟩ : ∃ w : ℕ, w * (16 * Real.log Q) ≤ y ∧
      y < (w + 1) * (16 * Real.log Q) :=
    ⟨_, (le_div_iff₀ log_pos).1 (Nat.floor_le (by positivity)),
      (div_lt_iff₀ log_pos).1 (Nat.lt_floor_add_one _)⟩
  have three_le_w : 3 ≤ w := by
    by_contra! lt
    grw [Nat.le_of_lt_succ lt, Nat.cast_two] at lt_mul
    linarith
  have entropy_le : (w + 9) * Real.log Q ≤ y := by linarith
  have pow_le_n : (Q : ℝ) ^ (2 * (3 * w + 1)) ≤ n := by
    grw [← le_n, Real.pow_le_iff_le_log (by positivity) (by positivity), Real.log_exp]
    push_cast
    linarith
  let S : HeightBoundParameters L :=
    { Q, w, ϖ, n := 16 * n, I := ⟨I, integral⟩, I_sq := Subtype.ext ((sq I).trans sq_eq.symm)
      prime, not_dvd, ϖ_pos, le_Q := le_y.trans lt_Q.le, three_le_w
      mul_log_le := entropy_le.trans lt_Q.le
      pow_le_n := le_mul_of_one_le_of_le (by norm_num) (mod_cast pow_le_n) }
  refine ⟨S, rfl, rfl, lt_Q.le, log_Q_le, ?price, ?cube, ?error⟩
  case price =>
    push_cast [S]
    linear_combination (n : ℝ) * mul_le
  case cube =>
    rw [← Real.le_log_iff_exp_le (by positivity), Nat.cast_pow, Real.log_pow]
    push_cast [S]
    linear_combination (n : ℝ) * (lt_mul.le + log_pos.le)
  case error =>
    -- Take logarithms: `log y` is small against `y`.
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    calc Real.log (y ^ 3 * Real.exp (y / 64)) = 3 * Real.log y + y / 64 := by
          simp [Real.log_mul, y_pos.ne']
      _ ≤ w * Real.log Q / 2 := by linarith
      _ = Real.log √(S.Q ^ S.w) := by rw [Real.log_sqrt (by positivity), Real.log_pow]

end HeightUpperBound


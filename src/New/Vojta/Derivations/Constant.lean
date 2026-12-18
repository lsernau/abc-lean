import Lib.Height.Linear
import Lib.Elimination.Tactic
import Lib.Height.Absolute
import Lib.Polynomial.Derivative.Jacobian
import Lib.Growth.Ackermann
import Lib.NumberField.Discriminant.Bounds

/-!
# The constant in the error term of Vojta's inequality

This file defines the constant `E = inequalityConstant a B` of the arithmetic derivations theorem
(step 11 of the overview; `Derivations.Main` has the plan of the folder). Let `F / k` be number
fields and `x` a point over `F` that is algebraic over `n` of its coordinates. The constant is for
`a ≥ n + [F : k]` and equations of *size* `B` (degree at most `B`, `ℓ¹`-norm at most `2 ^ B`). It
has two jobs. The `n` coordinates must have no relation of size `E`, and heights are measured
against a bound `J ≥ E η_E`. Here `η_E = degreeDiscrError k E = (1 + log [k : ℚ]) ^ E + δ_k`
(`Lib.NumberField.Discriminant.Basic`), with `δ_k` the logarithmic root discriminant. So `E η_E` is
the error in Vojta's inequality `h_K + h_D ≤ N⁽¹⁾ + ε h_A + δ_F - δ_k + E η_E + O(1)` of step 12,
for points over `F` off a proper closed subset of a variety of dimension `n` with divisors `K`
(canonical), `D` (normal crossings) and `A` (big),
where `N⁽¹⁾` counts once the primes at which the point meets `D`. Apart from the explicit
constants in Vojta's conjecture, later files use only that `E` is large and at most five
exponentials of a polynomial in `a` and `B` (`inequalityConstant_le_tower`), so that it costs a
fixed number of levels of a fast scale (`inequalityConstant_le_size`).
-/

open Real Growth

namespace Vojta

/-- The constant `E` in the error term `E * degreeDiscrError k E` of Vojta's inequality:
`2 ^ 2 ^ 2 ^ y` (`tower 3 y`) for `y = (B + a + 2) ^ (2 ^ ((100 (a + 1)) ^ 4))`. Here `B` bounds the
size of the equations of the point (degree at most `B`, `ℓ¹`-norm at most `2 ^ B`), and `a` the
dimension plus the degree `[F : k]` of its field over `k`. The numerals are loose: `y` must exceed
what `s = 400 (a + 1) ^ 2` levels of a growth scale make of `B + a`. Each level raises a bound to a
power that doubles with the level, and the result is at most `(B + a + 2) ^ 2 ^ (s ^ 2 + s)`
(`exists_growthScale_of_inequalityConstant_le`). -/
def inequalityConstant (a B : ℕ) : ℕ := tower 3 ((B + a + 2) ^ 2 ^ (100 * (a + 1)) ^ 4)

/-- The constant is at most five exponentials to base `2` of `B + a + (100 (a + 1)) ^ 4`. -/
theorem inequalityConstant_le_tower (a B : ℕ) :
    inequalityConstant a B ≤ tower 5 (B + a + (100 * (a + 1)) ^ 4) := by
  have base_le : B + a + 2 ≤ 2 ^ 2 ^ (B + a) :=
    (Nat.succ_le_succ Nat.lt_two_pow_self).trans Nat.lt_two_pow_self
  rw [inequalityConstant, ← tower_tower 3 2]
  refine tower_mono le_rfl ?_
  grw [base_le, ← pow_mul, ← pow_add]
  rfl

open Size in
/-- On the scale `𝒮 s = ack 5 s` the constant for data of level `s` has level `s + 20`: ten levels
for the polynomial, and two for each of the five exponentials. -/
theorem inequalityConstant_le_size {s t : ℕ} (le : s + 20 ≤ t := by omega) :
    inequalityConstant (𝒮 s) (𝒮 s) ≤ 𝒮 t :=
  (inequalityConstant_le_tower ..).trans <| 𝒮.le_size_of_level_le
    (absorbs_id.tower_le (s := s + 10) (by small) 5) le

/-- If `m < B + a` and `G = 2 ^ 2 ^ 2 ^ m`, then `12 (log G! + 1)` is at most the constant. In
`Inequality.Scheme.Main` the integer `G!` bounds the loss in passing from a place to a valuation of
the function field. -/
theorem mul_log_factorial_le_inequalityConstant {a B m : ℕ} (lt : m < B + a) :
    12 * (log (tower 3 m).factorial + 1) ≤ inequalityConstant a B := by
  -- Along the sequence `T s = 2 ^ 2 ^ 2 ^ s` a square, a sum and a product cost one level each,
  -- and the factor `12` is at most `T 1 = 16`.
  let T := GrowthScale.fixedTower 0
  have twelve_le : 12 ≤ T (m + 1) := le_trans (by decide) (T.mono le_add_self)
  calc 12 * (log (T m).factorial + 1) ≤ 12 * (T m ^ 2 + 1) := by grw [log_factorial_le_sq]
    _ ≤ T (m + 3) := by small
    _ ≤ _ := mod_cast T.mono ((Nat.le_self_pow (Nat.two_pow_pos _).ne' _).trans' (by omega))

/-- The constant is at least `(B + a) ^ 4`, which covers the factorial in a determinant at the
infinite places (`Inequality.LogJacobianBound`). -/
theorem pow_four_le_inequalityConstant (a B : ℕ) : (B + a) ^ 4 ≤ inequalityConstant a B := calc
  _ ≤ (B + a + 2) ^ (100 * (a + 1)) := by gcongr ?_ ^ ?_ <;> omega
  _ ≤ _ := by
    grw [inequalityConstant, ← le_tower, ← Nat.lt_two_pow_self.le, ← Nat.le_self_pow four_ne_zero]

theorem le_inequalityConstant (a B : ℕ) : B ≤ inequalityConstant a B := by
  grw [← pow_four_le_inequalityConstant, ← Nat.le_self_pow four_ne_zero, ← le_self_add]

end Vojta

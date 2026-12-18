import Theorems.Mordell
import Theorems.PerfectPowers
import Theorems.Riemann
import Theorems.Roth

/-!
# Examples

Four short uses of the theorems in `Theorems`. Each is a special case or an immediate consequence,
and shows how the hypotheses are supplied from Mathlib. Each needs only the one import named in its
docstring.
-/

open Theorems Polynomial

/-- A Dirichlet L-function has no real zero between `1 / 2` and `1`: there is no Siegel zero.
Import `Theorems.Riemann`. -/
example {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {β : ℝ} (lt : 1 / 2 < β) (lt_one : β < 1) :
    χ.LFunction β ≠ 0 := fun zero ↦
  lt.ne' (generalizedRiemannHypothesis χ zero (by simpa using lt.trans' one_half_pos) lt_one)

/-- Catalan's equation `x ^ m - y ^ n = 1` has finitely many solutions with `x, y, m, n > 1`
(Tijdeman). Import `Theorems.PerfectPowers`. -/
example : {(x, y, m, n) : ℕ × ℕ × ℕ × ℕ |
    1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ x ^ m = y ^ n + 1}.Finite :=
  pillai_perfect_powers one_pos

/-- Finitely many rationals approximate the cube root of two to the order `9 / 4`, which is below
the exponents of Thue, Siegel and Dyson. Import `Theorems.Roth`. -/
example {α : ℝ} (cube : α ^ 3 = 2) :
    {q : ℚ | |α - q| < 1 / (q.den : ℝ) ^ (2 + 1 / 4 : ℝ)}.Finite := by
  have algebraic : IsAlgebraic ℚ α :=
    ⟨X ^ 3 - C 2, X_pow_sub_C_ne_zero three_pos 2, by simp [cube]⟩
  have irrational : Irrational α := by
    refine irrational_nrt_of_notint_nrt 3 2 (by simpa using cube) ?_ three_pos
    rintro ⟨y, rfl⟩
    have int_cube : y ^ 3 = 2 := mod_cast cube
    obtain le | lt := le_or_gt y 1
    · nlinarith [sq_nonneg y, sq_nonneg (y + 1)]
    · nlinarith [sq_nonneg y]
  exact roth algebraic irrational (by norm_num)

/-- The curve `y ^ 2 = x ^ 5 - 2`, of genus two, has finitely many rational points.
Import `Theorems.Mordell`. -/
example : {(x, y) : ℚ × ℚ | y ^ 2 = x ^ 5 - 2}.Finite := by
  have squarefree : Squarefree (X ^ 5 - C 2 : ℚ[X]) :=
    (separable_X_pow_sub_C 2 (by norm_num) two_ne_zero).squarefree
  simpa using mordell_hyperelliptic squarefree (by rw [natDegree_X_pow_sub_C])

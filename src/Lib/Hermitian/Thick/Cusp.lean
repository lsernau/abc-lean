import Lib.Automorphic.Cusp.Growth
import Lib.LinearAlgebra.PositiveForm.Basic
import Lib.Hermitian.Slice.SpecialPoint
import Lib.Hermitian.Cusp.TranslateSize
import Lib.Hermitian.Thick.Net

/-!
# Estimates for a point in cusp position

This file relates a point `y` of a hermitian symmetric domain to a thick point `x`: one at which
every nonzero integral vector of the Lie algebra `ℤⁿ` has squared Hodge norm at least `1 / b`. A
cusp position of `y` is an expression `y = exp (i ∑ t_j ad N_j) · x`, with depths `t_j ≥ 0` and
commuting nilpotent integral vectors `N_j`, the generators of a `Cusp`, such that `∑ r_j N_j` has
Hodge norm at most the largest `|r_j|` at `x`; the complex group acts through the compact dual.

Here a cusp position is given; every point has one, for a `b` bounded in terms of the rank and the
discriminant (`exists_cuspPosition`, in `Lib.Hermitian.Cusp.Descent`). The real translates
`exp (∑ r_j ad N_j) x` are thick, with `9 b` in place of `b`
(`CuspPosition.isThick_of_isTranslate`), since up to an integral automorphism all `|r_j| ≤ 1`. The
Petersson norm at `y` of a function of weight `k` is bounded by that at `x` of its slash by this
exponential, with a loss `κ ^ (n k)` if the Hodge norms at `x` and `y` agree up to `κ`
(`CuspPosition.peterssonNorm_le_norm_slashValue`). These facts enter the maximum principle, which
bounds an automorphic form by its values at thick points.

Reference: for the qualitative statements, Borel, Introduction aux groupes arithmétiques, 1969, §12;
Ash, Mumford, Rapoport, Tai, Smooth Compactifications of Locally Symmetric Varieties, 1975, Chapter
III, §4.
-/

open Matrix Complex Set

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {b : ℕ}

namespace CuspPosition

variable (c : D.CuspPosition y b)

/-! ### The real translates of the thick point -/

/-- Let `y = exp (i ∑ t_j ad N_j) · x` be a cusp position: nonzero integral vectors have squared
Hodge norm at least `1 / b` at `x`. At the real translates `w = exp (∑ r_j ad N_j) x` they have
squared norm at least `1 / Z`, for any `Z ≥ 9 b`. -/
theorem isThick_of_isTranslate {Z : ℝ} (le : b * 3 ^ 2 ≤ Z) {r : Fin c.m → ℝ} {w}
    (hw : D.IsTranslate (c.translation fun j => r j) c.x w) : D.IsThick Z w := by
  -- Even integral parameters give an integral automorphism `γ`, and the remainders `r'` are at
  -- most one.
  have hx := c.isThick.mem
  obtain ⟨γ, move⟩ := c.exists_isTranslate_act fun j => round (r j / 2)
  let r' (j) := r j - 2 * round (r j / 2)
  have norm_le : ‖r'‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
    abs_le.2 (by grind [abs_le.1 (abs_sub_round (r j / 2))])
  -- The translation by `r'` takes `c.x` to a point `w'` within `e < 3`, and `w = γ w'`.
  let w' := D.innerAut ℝ (c.combination r') *ᵥ c.x
  have near : D.HodgeNormsComparable 3 c.x w' :=
    (hodgeNormsComparable_innerAut_of_hodgeNormSq_le hx zero_le_one
      (by grw [c.hodgeNormSq_sum_le r', norm_le])).mono Real.exp_one_lt_three.le
  have translate : D.IsTranslate (c.translation fun j => r' j) c.x w' :=
    c.translation_ofReal r' ▸ (isRealAut_innerAut _).isTranslate hx
  obtain rfl : w = γ • w' := hw.unique (by simpa [r'] using move translate)
  exact (c.isThick.of_hodgeNormsComparable near le).act_of_mem_aut γ

/-! ### The depth -/

/-- Let `c` write `y = exp (i ∑ t_j ad N_j) · x`, with depths `t_j ≥ 0` and vectors `N_j` that are
short at `x`: `|∑ r_j N_j|_x ≤ ‖r‖` in the sup norm. Then the Hodge norms at `x` and `y` agree up to
the factor `1 + ‖t‖ / 2`. -/
theorem hodgeNormsComparable : D.HodgeNormsComparable (1 + ‖c.depth‖ / 2) c.x y := by
  -- In a polydisc at `x` the point `y` is `(i (1 + l_j))`, and `1 < 1 + l_j ≤ 1 + ‖t‖ / 2`.
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc c.isThick.mem c.depth_nonneg
  have pos (j) : 0 < 1 + l j := by positivity [hl j]
  have le (j) : l j ≤ ‖c.depth‖ / 2 :=
    P.le_half_of_hodgeNormSq_le (norm_nonneg _) (by grw [← eq, c.hodgeNormSq_sum_le]) j
  have near : D.HodgeNormsComparable (1 + ‖c.depth‖ / 2) c.x (P.point (1 + l ·)) :=
    (P.hodgeNormsComparable_point_iff_le (by simpa) (by simp [div_nonneg])).2 (by simpa)
  rwa [← c.isTranslate.unique (Cusp.isTranslate_point eq pos)] at near

/-- Let `y = g · x`, with `g = exp (i ∑ t_j ad N_j)`, be a cusp position, and let the Hodge norms at
`x` and `y` agree up to `κ`. The Petersson norm of weight `k` of `f` at `y` is at most `κ ^ (n k)`
times that at `x` of the slash of `f` by `g`, the absolute value of `slashValue` at `i t`. -/
theorem peterssonNorm_le_norm_slashValue {κ : ℝ} (near : D.HodgeNormsComparable κ c.x y) (k : ℕ)
    (f) : D.peterssonNorm k f y ≤ κ ^ (n * k) * ‖c.slashValue k f c.x (I * c.depth ·)‖ := by
  -- In a polydisc at `x` the point `y` is `(i (1 + l_j))`, so the factors `1 + l_j` are at most
  -- `κ`. This bounds the volume factor, by which the two norms differ.
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc c.isThick.mem c.depth_nonneg
  have pos (j) : 0 < 1 + l j := by positivity [hl j]
  have y_eq : y = P.point (1 + l ·) := c.isTranslate.unique (Cusp.isTranslate_point eq pos)
  have le : ∀ j, 1 + l j ≤ κ :=
    (P.hodgeNormsComparable_point_iff_le (by simpa) near.one_le).1 (y_eq ▸ near)
  have volume : P.volumeFactor (1 + l ·) ≤ κ ^ n := by
    simpa [Polydisc.volumeFactor] using
      P.volumeFactor_le_pow_mul (c := (1 + l ·)) (c' := 1) near.one_le (by simp [pos, le])
  set N := ‖c.slashValue k f c.x (I * c.depth ·)‖
  calc _ = N * P.volumeFactor (1 + l ·) ^ k :=
        Cusp.peterssonNorm_eq_norm_slashValue_mul eq pos c.isTranslate (by simp)
    _ ≤ N * (κ ^ n) ^ k := by
        gcongr
        exact (P.volumeFactor_pos pos).le
    _ = κ ^ (n * k) * N := by ring

end CuspPosition

end HermitianDatum

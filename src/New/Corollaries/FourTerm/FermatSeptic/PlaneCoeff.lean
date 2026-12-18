import New.Corollaries.FourTerm.FermatSeptic.Tangent

/-!
# A plane through the tangent line of the Fermat septic surface

This file defines the main object of the proof that on a curve of genus at most one on `∑ xᵢ⁷ = 0`
some ratio `xᵢ / xⱼ` is constant: at each point a plane `∑ Eₖ yₖ = 0` through the tangent line. It
is `η²` times the tangent plane of the surface, minus multiples of the two planes that join the
tangent line to the vertices `(1, 0, 0, 0)` and `(0, 0, 1, 0)`; these correct the failure of the
arithmetic derivative `δ` (file `Fontaine`) to be additive. Later files show that these planes
reduce to one plane, which then contains the reduced curve.

Let `D x` be a tangent vector at `x` over an ultrametric field, with Plücker coordinates `Wᵢⱼ`,
`f = max |Wᵢⱼ|` and `Aᵢⱼ = xⱼ Wᵢⱼ / xᵢ⁶`. Of `δ x` only the *area* `η` enters, the canonical 2-form
on `D x` and `δ x`. The identities of this file hold whatever the number `η` is. Put
`Eₖ = xₖ⁶ (η² - Aₖ₀ A₀₁ - Aₖ₂ A₂₃)`. As `δ` is not additive, `η²` depends on the order of the
coordinates; the two products cancel this up to smaller terms (file `Reordering`). Main result
(`minor_planeCoeff`): `xₖ⁶ Eₗ - xₗ⁶ Eₖ = Wₖₗ P` with `P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃`, so that the
plane contains the tangent line. The estimates for `P` in terms of `E` that follow compare orders in
`SepticForms` and `Reordering`, and find vanishing minors at the end of the proof.
-/

open Equiv IsUltrametricDist TwoAdic

noncomputable section

namespace FermatSeptic

namespace Tangent

section Field

variable {F : Type*} [Field F] (T : Tangent F)

/-- The area `η = A₀₁ (δ log x₁⁷ - δ log (x₀⁷ + x₁⁷)) + A₂₃ (δ log x₃⁷ - δ log (x₂⁷ + x₃⁷))`, with
`Aᵢⱼ = xⱼ Wᵢⱼ / xᵢ⁶` (`planeTerm`) and `δ log a = δ a / a`. If `δ` is a derivation and
`x₂⁷ + x₃⁷ ≠ 0`, then `η = ± 7 det (x, D x, δ x) / x₀⁶`, the determinant taken in the coordinates
`1`, `2`, `3`. This is the canonical 2-form of the surface on the vectors `D x` and `δ x`. If `δ` is
additive only up to errors, the formula depends on the order of the coordinates. -/
def area : F :=
  letI term (i j) := T.planeTerm i j *
    (T.δ (T.x j ^ 7) / T.x j ^ 7 - T.δ (T.x i ^ 7 + T.x j ^ 7) / (T.x i ^ 7 + T.x j ^ 7))
  term 0 1 + term 2 3

/-- The coefficients `Eₖ = xₖ⁶ (η² - Aₖ₀ A₀₁ - Aₖ₂ A₂₃)` of a plane `∑ Eₖ yₖ = 0` through the
tangent line, where `Aᵢⱼ = xⱼ Wᵢⱼ / xᵢ⁶` (`planeTerm`). They have degree zero in `x`
and weight two in the vector. The errors of the sum rule for `δ` add to `η²` products of two `Aᵢⱼ`
that depend on the order of the coordinates, and the two terms subtracted leave an expression that
nearly does not (`Tangent.congruentAtScale_symmetricArea`). So the `Eₖ` glue along a curve; scaled
and reduced, they give a constant plane that contains the reduction of the curve.

The case `k = 0`, where `E₀ / x₀⁶ = η² - A₀₂ A₂₃` as `A₀₀ = 0`, shows how the formula is found. The
area is `η₀ = ∑ᵢ A₀ᵢ δ log xᵢ⁷`, which is symmetric in `1, 2, 3`, plus two error terms
(`area_sub_symmetricArea`). Their squares are nearly `A₀₂² x₃⁷ / x₂⁷ = A₀₂ A₀₃ - A₀₂ A₂₃` and
`-A₀₁² = A₀₁ A₀₂ + A₀₁ A₀₃`. So modulo two `η² - A₀₂ A₂₃ ≡ η₀² + A₀₁ A₀₂ + A₀₁ A₀₃ + A₀₂ A₀₃`, and
the right side is symmetric. The term `xₖ⁶ η²` is a multiple of the tangent plane of the surface,
and only the products tilt `E`: the `xₖ⁶ Aₖ₀ = x₀ Wₖ₀` are the coefficients of the plane through the
tangent line and `(1, 0, 0, 0)`. -/
def planeCoeff (k : Fin 4) : F := T.x k ^ 6 *
  (T.area ^ 2 - (T.planeTerm k 0 * T.planeTerm 0 1 + T.planeTerm k 2 * T.planeTerm 2 3))

/-- **The plane contains the tangent line.** The minors of `E` with the tangent plane are
proportional to the Plücker coordinates of that line: `xₖ⁶ Eₗ - xₗ⁶ Eₖ = Wₖₗ P`, where
`P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃`. -/
theorem minor_planeCoeff (k l : Fin 4) :
    minor T.planeCoeff T.x k l = T.plucker k l * T.pluckerPairSum := by
  simp only [minor, planeCoeff, pluckerPairSum, planeTerm, plucker]
  field [T.ne_zero]

/-- The permutation `i ↦ 2 + i`, which exchanges the pairs `01` and `23`, keeps the area. -/
theorem area_addLeft : (T.perm (.addLeft 2)).area = T.area := add_comm (T.planeTerm 2 3 * _) _

/-- The exchange `i ↦ 2 + i` of the pairs `01` and `23` keeps the plane coefficients `Eₖ`. -/
theorem planeCoeff_addLeft (k : Fin 4) :
    (T.perm (.addLeft 2)).planeCoeff k = T.planeCoeff (2 + k) := by
  rw [planeCoeff, area_addLeft, add_comm (_ * _)]
  rfl

end Field

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {T : Tangent Ω} (h : T.IsSorted)
include h

/-- In a sorted order of the coordinates (`IsSorted`) `f |P| ≤ max |E_k|`, where `f` is the largest
norm of a Plücker coordinate `W_kl` and `P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃`; for the minors of `E` are the
`W_kl P`. -/
theorem norm_plucker_mul_norm_pluckerPairSum_le :
    ‖T.plucker‖ * ‖T.pluckerPairSum‖ ≤ ‖T.planeCoeff‖ :=
  norm_plucker_mul_le_of_minor_eq h.norm_x T.minor_planeCoeff

variable [Fact (‖(2 : Ω)‖ < 1)] {t : ℝ}

/-- `P²` is `∑ E_k x_k⁸` modulo two, for `P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃` and the plane coefficients
`E_k` (`planeCoeff`). Precisely, let `|2| < 1`, let the order be sorted and let all `|E_k| ≤ t²`
with `t > 0`. If `|∑ E_k x_k⁸| < t²`, then `|P| < t`. In the file `Main` the `E_k` reduce to
constants for which the sum vanishes, and this lemma then makes minors vanish. -/
theorem norm_pluckerPairSum_lt_of_norm_sum_lt (pos : 0 < t) (le : ‖T.planeCoeff‖ ≤ t ^ 2)
    (small : ‖∑ k, T.planeCoeff k * T.x k ^ 8‖ < t ^ 2) : ‖T.pluckerPairSum‖ < t := by
  have close : ‖T.pluckerPairSum * T.pluckerPairSum - ∑ k, T.planeCoeff k * T.x k ^ 8‖ < t ^ 2 :=
    norm_pluckerPairSum_mul_sub_lt T.minor_planeCoeff 1 (pow_pos pos 2) fun i j _ ↦ by
      grw [norm_mul, norm_mul, norm_x_pow_le_one h.norm_x, h.norm_x_le_one,
        norm_le_pi_norm T.planeCoeff, le, mul_one, mul_one]
  exact lt_of_pow_lt_pow_left₀ 2 pos.le (by simpa [sq] using norm_add_lt_of_both_lt close small)

/-- If `|2| < 1`, then in a sorted order `|P| < t` if `|E| < t²`, since `|∑ E_k x_k⁸| ≤ |E|`. So
where the `Eₖ` are small, the results of `RatioLogDeriv` apply. -/
theorem norm_pluckerPairSum_lt (pos : 0 < t) (lt : ‖T.planeCoeff‖ < t ^ 2) :
    ‖T.pluckerPairSum‖ < t :=
  norm_pluckerPairSum_lt_of_norm_sum_lt h pos lt.le <| lt.trans_le' <|
    norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ ↦ by
      grw [norm_mul, norm_x_pow_le_one h.norm_x, norm_le_pi_norm T.planeCoeff, mul_one]

/-- Let `|2| < 1` and `f = max |W_kl|`, let `t²` bound the plane coefficients `E_k` (`planeCoeff`),
and let `|x₂| f ≤ t`. Then the values of `P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃` in two orders of the
coordinates by decreasing norm differ by less than `t² / f`. With `minor_planeCoeff` this carries
the comparison of two orders from one coefficient `Eₖ` to the others (file `Reordering`). -/
theorem norm_pluckerPairSum_perm_sub_lt_div (le : ‖T.planeCoeff‖ ≤ t ^ 2)
    (scale : T.scaledPluckerNorm ≤ t) {σ : Perm (Fin 4)} (h' : (T.perm σ).IsSorted) :
    ‖(T.perm σ).pluckerPairSum - T.pluckerPairSum‖ < t ^ 2 / ‖T.plucker‖ := by
  -- In each sorted order `P x₀⁶` is close to `∑ W₀ₖ xₖ⁸`, whose terms are at most
  -- `s = t² / f ≥ ν² f`.
  set s := t ^ 2 / ‖T.plucker‖
  have pos := T.norm_plucker_pos
  have scale_pos := T.scaledPluckerNorm_pos
  have s_pos : 0 < s := div_pos (pow_pos (scale_pos.trans_le scale) 2) pos
  have sq_le : ‖T.x 2‖ ^ 2 * ‖T.plucker‖ ≤ s := (le_div_iff₀ pos).2 <|
    calc _ = T.scaledPluckerNorm ^ 2 := by
          rw [scaledPluckerNorm]
          ring
      _ ≤ t ^ 2 := by gcongr
  have term_le (k) : ‖T.plucker 0 k * T.x k ^ 8‖ ≤ s := by
    obtain rfl | rfl | two_le : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    · simp [s_pos.le]
    · -- Here `x₀ x₁ W₀₁ = P - x₂ x₃ W₂₃`, and `f |P| ≤ |E|`.
      have sum_le : ‖T.pluckerPairSum‖ ≤ s :=
        (le_div_iff₀' pos).2 ((norm_plucker_mul_norm_pluckerPairSum_le h).trans le)
      have snd_le : ‖T.x 2 * T.x 3 * T.plucker 2 3‖ ≤ s := by
        grw [norm_mul, norm_mul, h.three_le 2, norm_plucker_le, ← sq, sq_le]
      calc _ = ‖T.pluckerPairSum - T.x 2 * T.x 3 * T.plucker 2 3‖ := by
            simp [pluckerPairSum, h.norm_x_zero, h.norm_x_one]
        _ ≤ s := norm_sub_le_of_both_le sum_le snd_le
    · calc _ ≤ ‖T.x 2‖ ^ 8 * ‖T.plucker‖ := by
            grw [norm_mul, norm_pow, norm_plucker_le, h.norm_x_le (.inr two_le), mul_comm]
        _ ≤ s := by
            grw [pow_le_pow_of_le_one (m := 2) (norm_nonneg _) (h.norm_x_le_one 2) (by simp), sq_le]
  have close {τ} (sorted : (T.perm τ).IsSorted) :
      ‖(T.perm τ).pluckerPairSum * T.x 0 ^ 6 - ∑ k, T.plucker 0 k * T.x k ^ 8‖ < s := by
    refine norm_pluckerPairSum_mul_sub_lt (T.minor_plucker 0) τ s_pos fun i j hij ↦ ?_
    have smaller : ‖T.x (τ j)‖ ≤ ‖T.x (τ i)‖ := sorted.antitone hij
    calc ‖T.plucker 0 (τ i) * T.x (τ i) * T.x (τ j) ^ 7‖
        ≤ ‖T.plucker 0 (τ i) * T.x (τ i) ^ 8‖ := by
          grw [norm_mul, norm_pow, smaller, ← norm_pow, ← norm_mul, mul_assoc, ← pow_succ']
      _ ≤ s := term_le (τ i)
  -- Subtract the two orders; the sum cancels, and `|x₀| = 1`.
  simpa [← sub_mul, h.norm_x_zero] using! norm_sub_lt_of_both_lt (close h') (close (τ := 1) h)

end Tangent

end FermatSeptic

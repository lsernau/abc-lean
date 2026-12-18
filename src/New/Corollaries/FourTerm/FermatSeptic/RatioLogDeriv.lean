import New.Corollaries.FourTerm.FermatSeptic.Tangent

/-!
# Logarithmic derivatives of the coordinate ratios

This file serves the proof that on a curve of genus at most one on `∑ xᵢ⁷ = 0` some ratio `xᵢ / xⱼ`
is constant, in the case to be refuted that the plane coefficients `Eₖ` are small. The expressions
`Hₖ` of `SepticForms` are built from the `D log (xᵢ / xⱼ)` that omit a smallest coordinate. Several
coordinates may be smallest, and it is shown that the choice hardly matters.

Let `|2| < 1`, `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1` and `ν = |x₂|`, and let `Wᵢⱼ` be the Plücker
coordinates of a tangent vector `D x`. Then `Λᵢⱼ = Wᵢⱼ / (xₖ xₗ) = -Λⱼᵢ` belongs to the *opposite*
pair `k l`. By pairings, up to a common sign:
* `01|23`: `Λ₂₃ = D log (x₁ / x₀)` and `Λ₀₁ = D log (x₃ / x₂)`;
* `02|13`: `Λ₁₃ = D log (x₀ / x₂)` and `Λ₀₂ = D log (x₁ / x₃)`;
* `03|12`: `Λ₀₃ = D log (x₂ / x₁)` and `Λ₁₂ = D log (x₃ / x₀)`.

So the `Λₗ₃` omit `x₃`. The two `Λ` of a pairing have the sum `P / ∏ xᵢ`
modulo two, where `P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃`. Let `t ≥ ν max |Wᵢⱼ|` and `|P| < t`; the latter
follows from `|E| < t²` (`norm_pluckerPairSum_lt`). Main result
(`IsSorted.congruentAtScale_ratioLogDeriv`): if `|x₂| = |x₃|`, then `Λ₀₂` and `Λ₁₃` differ by less
than their bound `t / ν²`, and likewise for any smallest coordinate in place of `x₃`. Second result
(`IsSorted.norm_plucker_three_eq`, for `SepticForms`): off the tubes the `Wₖ₃` attain their bounds
if `P` is small.
-/

open Equiv IsUltrametricDist TwoAdic

namespace FermatSeptic.Tangent

section Field

variable {F : Type*} [Field F] (T : Tangent F)

/-- The logarithmic derivative `Λᵢⱼ` of the ratio of the *opposite* pair `k l`: it is
`Wᵢⱼ / (xₖ xₗ)` for `i ≠ j`, and zero for `i = j`. For a vector `D x` it is `± D log (xₖ / xₗ)`; for
example `Λ₀₃ = D log (x₂ / x₁)` and `Λ₁₂ = D log (x₃ / x₀)`. It is unchanged when the point is
scaled. -/
def ratioLogDeriv (i j : Fin 4) : F :=
  T.x i * T.x j * T.plucker i j / ∏ k, T.x k

theorem ratioLogDeriv_perm (σ : Perm (Fin 4)) (i j : Fin 4) :
    (T.perm σ).ratioLogDeriv i j = T.ratioLogDeriv (σ i) (σ j) := by
  simp [ratioLogDeriv, plucker_perm, prod_comp σ T.x]

end Field

variable {Ω : Type*} [NormedField Ω] {T : Tangent Ω} {k l m : Fin 4} {t : ℝ}

namespace IsSorted

variable [IsUltrametricDist Ω] (h : T.IsSorted)
include h

/-- In a sorted order `|Λₖ₃| = |xₖ| |Wₖ₃| / ν`. -/
theorem norm_ratioLogDeriv (k : Fin 4) :
    ‖T.ratioLogDeriv k 3‖ = ‖T.x k‖ * ‖T.plucker k 3‖ / ‖T.x 2‖ := by
  simp [ratioLogDeriv, Fin.prod_univ_four, h.norm_x_zero, h.norm_x_one]
  field [T.ne_zero]

variable (le : T.scaledPluckerNorm ≤ t)
include le

/-- In a sorted order `|Λₖ₃| ≤ |xₖ|⁷ t / ν²` for `t ≥ ν f`. This is the scale at which `Λₖ₃` is
compared with other numbers. -/
theorem congruentAtScale_ratioLogDeriv_self (k : Fin 4) :
    CongruentAtScale (‖T.x k‖ ^ 7 * (t / ‖T.x 2‖ ^ 2)) (T.ratioLogDeriv k 3)
      (T.ratioLogDeriv k 3) := by
  have ⟨_, _⟩ := And.intro (T.norm_x_pos 2) (T.scaledPluckerNorm_pos.trans_le le)
  refine .refl (by positivity [T.norm_x_pos k]) ?_
  grw [h.norm_ratioLogDeriv, h.norm_plucker_le_pow_mul le_rfl (h.three_le k), ← le,
    scaledPluckerNorm]
  exact le_of_eq (by field)

/-! ### The logarithmic derivatives when `P` is small -/

variable [Fact (‖(2 : Ω)‖ < 1)] (small : ‖T.pluckerPairSum‖ < t)
include small

/-- **Any smallest coordinate may be omitted from the ratios.** Let `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1`,
and let the tangent vector `D x` have the Plücker coordinates `Wᵢⱼ`, with `t ≥ |x₂| max |Wᵢⱼ|` and
`|x₀ x₁ W₀₁ + x₂ x₃ W₂₃| < t`. The number `Λₖₘ` (`ratioLogDeriv`) is the logarithmic derivative
along the vector of the ratio `xᵢ / xⱼ` of the two other coordinates, up to sign; it omits `xₘ`. Let
`xₘ` be as small as `x₃`, and let the pairs `k m` and `l 3` split the four indices in the same way
(`pairing`). Then `Λₖₘ` and `Λₗ₃` are at most `r = |xₗ|⁷ t / |x₂|²` and differ by less than `r`
(`CongruentAtScale`). For example, this holds for `Λ₀₂` and `Λ₁₃` if `|x₂| = |x₃|`. -/
theorem congruentAtScale_ratioLogDeriv (least : ‖T.x m‖ ≤ ‖T.x 3‖)
    (same : pairing k m = pairing l 3) :
    CongruentAtScale (‖T.x l‖ ^ 7 * (t / ‖T.x 2‖ ^ 2)) (T.ratioLogDeriv k m)
      (T.ratioLogDeriv l 3) := by
  have norm_pos : 0 < ‖T.x 2‖ := T.norm_x_pos 2
  set r := ‖T.x l‖ ^ 7 * (t / ‖T.x 2‖ ^ 2)
  have old : CongruentAtScale r (T.ratioLogDeriv l 3) (T.ratioLogDeriv l 3) :=
    h.congruentAtScale_ratioLogDeriv_self le l
  -- The pair `k m` is `l 3` or `3 l`, or both `Λ` vanish, or `k, m, l, 3` are distinct.
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨σ, rfl, rfl, rfl, last⟩ :
      k = l ∧ m = 3 ∨ k = 3 ∧ m = l ∨ k = m ∧ l = 3 ∨
        ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = m ∧ σ 2 = l ∧ σ 3 = 3 := by
    clear * - same
    revert k l m
    decide +kernel
  · -- The pairs are equal.
    exact old
  · -- As `|2| < 1`, the sign in `W₃ₘ = -Wₘ₃` does not matter.
    simpa [ratioLogDeriv, T.plucker_comm m 3, mul_comm (T.x 3), neg_div] using old.neg
  · -- Both sides are zero, as `Wₖₖ = W₃₃ = 0`.
    simpa [ratioLogDeriv] using old
  -- The pairs are opposite. Then `|x₂| = |x₃|`, and `xₗ` is a unit, so that `r = t / ν²`.
  have norm_eq : ‖T.x 3‖ = ‖T.x 2‖ :=
    (h.three_le 2).antisymm ((h.antitone (by grind [σ.injective])).trans least)
  have unit : ‖T.x (σ 2)‖ = 1 := by
    obtain lt | lt : σ 2 < 2 ∨ σ 1 < 2 := by grind [σ.injective]
    · exact h.norm_x_eq_one_of_lt_two lt
    · exact h.norm_x_eq_one ((h.norm_x_eq_one_of_lt_two lt).ge.trans least) _
  -- It is enough that the sum of the two `Λ` is less than `r`. It is the `P` of their pairing over
  -- `∏ xᵢ`.
  refine .trans ⟨by simpa using old.norm_le, ?_⟩ old.neg
  have pairSum_lt : ‖(T.perm σ).pluckerPairSum‖ < t := by
    simpa using norm_add_lt_of_both_lt ((h.norm_pluckerPairSum_perm_sub_lt σ).trans_le le) small
  calc ‖T.ratioLogDeriv (σ 0) (σ 1) - -T.ratioLogDeriv (σ 2) 3‖
    _ = ‖(T.perm σ).pluckerPairSum / ∏ i, T.x i‖ := by
        simp only [ratioLogDeriv, pluckerPairSum, plucker_perm, perm_x, last, add_div,
          sub_neg_eq_add]
    _ = ‖(T.perm σ).pluckerPairSum‖ / ‖T.x 2‖ ^ 2 := by
        simp [Fin.prod_univ_four, h.norm_x_zero, h.norm_x_one, norm_eq, sq]
    _ < t / ‖T.x 2‖ ^ 2 := by gcongr
    _ = r := by simp [r, unit]

omit le small in
/-- Let `f = max |Wᵢⱼ|` and `|x₀ x₁ W₀₁ + x₂ x₃ W₂₃| < |x₂| f` in a sorted order. If the vector does
not point nearly along a line of the surface (`OffTubes`), then `|Wₖ₃| = |xₖ|⁶ f` for all `k ≠ 3`:
these Plücker coordinates attain their bounds. -/
theorem norm_plucker_three_eq (off : T.OffTubes) (small : ‖T.pluckerPairSum‖ < T.scaledPluckerNorm)
    (ne : k ≠ 3) : ‖T.plucker k 3‖ = ‖T.x k‖ ^ 6 * ‖T.plucker‖ := by
  -- Otherwise take the order `i j k 3` with a unit `xᵢ`. In it `P` is still small, so it passes the
  -- test for a tube with `ν = |x₂|`.
  refine (h.norm_plucker_le_pow_mul le_rfl (h.three_le k)).eq_of_not_lt fun lt ↦ ?_
  obtain ⟨σ, first, rfl, last⟩ : ∃ σ : Perm (Fin 4), σ 0 < 2 ∧ σ 2 = k ∧ σ 3 = 3 := by
    clear * - ne
    revert k
    decide +kernel
  have le (i) (ne : i ≠ 3 := by simp) : ‖T.x 2‖ ≤ ‖T.x (σ i)‖ := h.antitone (by grind [σ.injective])
  have still_small : ‖(T.perm σ).pluckerPairSum‖ < T.scaledPluckerNorm := by
    simpa using norm_add_lt_of_both_lt (h.norm_pluckerPairSum_perm_sub_lt σ) small
  have tube : (T.perm σ).InTube (pairing 2 3) :=
    inTube_of_norm_pluckerPairSum_lt (by simp [h.norm_x])
      (unit := h.norm_x_eq_one_of_lt_two first)
      (three_le := by simpa [last] using h.three_le 2) (le_one := le 1) (le_two := le 2)
      (small := by simpa using! still_small)
      (snd := by simpa [plucker_perm, last] using lt)
  exact off.perm σ _ tube

end IsSorted

end FermatSeptic.Tangent

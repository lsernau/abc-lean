import New.Corollaries.FourTerm.FermatSeptic.PlaneCoeff
import New.Corollaries.FourTerm.FermatSeptic.Fontaine

/-!
# Change of the order of coordinates

This file serves the proof that on a curve of genus at most one on `∑ xᵢ⁷ = 0` some ratio `xᵢ / xⱼ`
is constant. That proof attaches to each point a plane `∑ Eₖ yₖ = 0` through the tangent line, by a
formula that depends on an *order*, a permutation `w` of the coordinates. It is shown here that the
`Eₖ`, divided by a bound `t²`, have the same reduction in all orders by decreasing norm in which the
tangent line is small enough against `t`, so that they glue along the curve.

Let `0 < |2| < 1`, let `Wᵢⱼ` be the Plücker coordinates of the tangent line, and
`Aᵢⱼ = xⱼ Wᵢⱼ / xᵢ⁶` the `j`-th term, at `x`, of the plane through it and the `i`-th vertex. Let `δ`
be a map whose error `ε = δ (a + b) - δ a - δ b` has `|ε² - a b| < |a|²` for `|b| ≤ |a| ≠ 0`
(`IsArithmeticDeriv`), and `δ log a = δ a / a`. The *area*
`η = A₀₁ (δ log x₁⁷ - δ log (x₀⁷ + x₁⁷)) + A₂₃ (δ log x₃⁷ - δ log (x₂⁷ + x₃⁷))` reads the equation
grouped as `(x₀⁷ + x₁⁷) + (x₂⁷ + x₃⁷) = 0`, and `Eₖ = xₖ⁶ (η² - Aₖ₀ A₀₁ - Aₖ₂ A₂₃)`. Idea: `η` is
the symmetric sum `∑ᵢ Aₙᵢ δ log xᵢ⁷` plus three terms `A ε / a`, which alone depend on the grouping.
Squaring is additive modulo two, the squares of these terms are nearly products of two `A`, and the
products in `Eₖ` cancel their unsymmetric part.
In an order with `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1` these `A` are at most `|x₂| f`, `f = max |Wᵢⱼ|`
(`scaledPluckerNorm`). Main result (`Tangent.norm_planeCoeff_perm_sub_lt`): let two such orders have
`|Eₖ| ≤ t²` and `|x₂| f ≤ t`, as holds later off the tubes. Then the two coefficients of
each coordinate differ by less than `t²`. In a tube, where `|x₂| f ≤ t` is not shown, only the
exchange of the pairs `01` and `23` occurs, and it keeps `E` exactly (`Tangent.planeCoeff_addLeft`
in `PlaneCoeff`). Read by `CurveJets` and `ReduceToConstants`.
-/

open Equiv IsUltrametricDist TwoAdic FermatSeptic.Tangent

noncomputable section

namespace FermatSeptic

variable {Ω : Type*} [NormedField Ω] {w : Perm (Fin 4)} {i j : Fin 4}

/-! ### The area spanned with an arithmetic derivative -/

namespace Tangent

section Field

variable {F : Type*} [Field F] (T : Tangent F) (n : Fin 4)

/-- The symmetric area `∑ᵢ Aₙᵢ δ log xᵢ⁷`. It is symmetric in the coordinates other than the
`n`-th, and equals `η` if `δ` is additive; see `area_sub_symmetricArea`. -/
def symmetricArea : F := ∑ i, T.planeTerm n i * (T.δ (T.x i ^ 7) / T.x i ^ 7)

theorem symmetricArea_perm : (T.perm w).symmetricArea n = T.symmetricArea (w n) :=
  sum_comp w fun i ↦ T.planeTerm (w n) i * (T.δ (T.x i ^ 7) / T.x i ^ 7)

/-- The terms of one plane give those of all: `Aᵢⱼ = Aₙⱼ - Aₙᵢ xⱼ⁷ / xᵢ⁷`. -/
theorem planeTerm_eq_sub (i j : Fin 4) :
    T.planeTerm i j = T.planeTerm n j - T.planeTerm n i * (T.x j ^ 7 / T.x i ^ 7) := by
  simp only [planeTerm, plucker, minor]
  field [T.ne_zero]

/-- The area `η` depends on the order of the coordinates only through three errors of the sum rule
for the map `δ`. Let `d(a, b) = (δ (a + b) - δ a - δ b) / a` (`sumRuleError`), `δ 0 = 0`,
`u = x₂⁷ + x₃⁷` and `Aₙᵢ = xᵢ Wₙᵢ / xₙ⁶`. Then `η - ∑ᵢ Aₙᵢ δ log xᵢ⁷` is
`Aₙ₀ d(x₀⁷, x₁⁷) + Aₙ₂ d(x₂⁷, x₃⁷) + (Aₙ₀ + Aₙ₁) d(-u, u)`. -/
theorem area_sub_symmetricArea (zero : T.δ 0 = 0) :
    letI d := sumRuleError T.δ
    letI z := T.planeTerm n
    T.area - T.symmetricArea n = z 0 * d (T.x 0 ^ 7) (T.x 1 ^ 7) +
      z 2 * d (T.x 2 ^ 7) (T.x 3 ^ 7) +
      (z 0 + z 1) * d (-(T.x 2 ^ 7 + T.x 3 ^ 7)) (T.x 2 ^ 7 + T.x 3 ^ 7) := by
  -- Each pair gives its error and a multiple of `l u = δ u / u` for its sum `u`. As the terms `z`
  -- have the sum zero, these two multiples make up the third error.
  let d := sumRuleError T.δ
  let l (u : F) := T.δ u / u
  set z := T.planeTerm n
  have pair (i j) (hij : i ≠ j) :
      T.planeTerm i j * (l (T.x j ^ 7) - l (T.x i ^ 7 + T.x j ^ 7)) -
        (z i * l (T.x i ^ 7) + z j * l (T.x j ^ 7)) =
        z i * d (T.x i ^ 7) (T.x j ^ 7) - (z i + z j) * l (T.x i ^ 7 + T.x j ^ 7) := by
    rw [T.planeTerm_eq_sub n]
    simp only [z, d, sumRuleError, l]
    field [T.ne_zero, T.pow_add_pow_ne_zero hij]
  set t := T.x 2 ^ 7 + T.x 3 ^ 7
  have ne : t ≠ 0 := T.pow_add_pow_ne_zero (by simp)
  have neg : T.x 0 ^ 7 + T.x 1 ^ 7 = -t := T.pow_add_pow_eq_neg
  have third : d (-t) t = l t - l (T.x 0 ^ 7 + T.x 1 ^ 7) := by
    simp only [d, sumRuleError, l, neg, neg_add_cancel, zero]
    field
  have sum_eq : z 0 + z 1 + z 2 + z 3 = 0 := by rw [← Fin.sum_univ_four, T.sum_planeTerm]
  simp only [area, symmetricArea, Fin.sum_univ_four]
  linear_combination pair 0 1 (by simp) + pair 2 3 (by simp) - (z 0 + z 1) * third - l t * sum_eq

end Field

/-! ### Two orders by decreasing norm

From here on `δ` is an arithmetic derivative, the order is sorted (`h`), all `|Eₖ| ≤ t²` (`le`), and
`|x₂| f ≤ t` (`scale`). -/

variable {T : Tangent Ω} [IsUltrametricDist Ω] [Fact (‖(2 : Ω)‖ < 1)] [CharZero Ω]
  (hδ : IsArithmeticDeriv T.δ) (h : T.IsSorted) {t : ℝ}
  (le : ‖T.planeCoeff‖ ≤ t ^ 2) (scale : T.scaledPluckerNorm ≤ t)
include hδ h le scale

/-- The plane coefficient `Eₙ` (`planeCoeff`) of a unit coordinate is close to an expression that
does not depend on the order, in `Aₙᵢ = xᵢ Wₙᵢ / xₙ⁶` (`planeTerm`) and `ηₙ = ∑ᵢ Aₙᵢ δ log xᵢ⁷`
(`symmetricArea`). Precisely, let `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1 = |xₙ|`, all `|Eₖ| ≤ t²` and
`|x₂| f ≤ t`, where `f` is the largest norm of a Plücker coordinate. Then `xₙ⁶ (ηₙ² + (∑ Aₙᵢ²) / 2)`
differs from `Eₙ` by less than `t²`. -/
theorem congruentAtScale_symmetricArea {n : Fin 4} (unit : ‖T.x n‖ = 1) :
    CongruentAtScale (t ^ 2) (T.x n ^ 6 * (T.symmetricArea n ^ 2 + (∑ i, T.planeTerm n i ^ 2) / 2))
      (T.planeCoeff n) := by
  -- The difference `η - ηₙ` is a sum of three multiples `c * d a b` of errors of the sum rule.
  -- Their squares are close to `c² b / a`, and squaring is additive modulo two.
  have z_le (i) : ‖T.planeTerm n i‖ ≤ t :=
    (h.norm_planeTerm_le (by simp [unit, h.norm_x_le_one])).trans scale
  let d := sumRuleError T.δ
  have rule {a b c : Ω} (ne : a ≠ 0) (le : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ t) :
      CongruentAtScale (t ^ 2) ((c * d a b) ^ 2) (c ^ 2 * (b / a)) := by
    rw [mul_pow]
    exact (hδ ne le).const_mul (pow_pos (T.scaledPluckerNorm_pos.trans_le scale) 2)
      (by grw [norm_pow, hc, mul_one])
  set z := T.planeTerm n
  let u := T.x 2 ^ 7 + T.x 3 ^ 7
  have ne : u ≠ 0 := T.pow_add_pow_ne_zero (by simp)
  have pair {i j} (le : ‖T.x j‖ ≤ ‖T.x i‖) : CongruentAtScale (t ^ 2)
      ((z i * d (T.x i ^ 7) (T.x j ^ 7)) ^ 2) (z i * z j - z i * T.planeTerm i j) := by
    have eq : z i * z j - z i * T.planeTerm i j = z i ^ 2 * (T.x j ^ 7 / T.x i ^ 7) := by
      rw [T.planeTerm_eq_sub n]
      ring
    exact eq ▸ rule (by simp [T.ne_zero]) (by grw [norm_pow, norm_pow, le]) (z_le i)
  have sign : CongruentAtScale (t ^ 2) (((z 0 + z 1) * d (-u) u) ^ 2) (-(z 0 + z 1) ^ 2) := by
    simpa [div_neg, ne] using
      rule (neg_ne_zero.2 ne) (norm_neg u).ge (norm_add_le_of_both_le (z_le 0) (z_le 1))
  -- Write `Eₙ = xₙ⁶ (η² - e)` and `q = (∑ zᵢ²) / 2`. The three terms add up to `-(e + q)`.
  let e := z 0 * T.planeTerm 0 1 + z 2 * T.planeTerm 2 3
  have plane_eq : T.planeCoeff n = T.x n ^ 6 * (T.area ^ 2 - e) := rfl
  set q := (∑ i, z i ^ 2) / 2
  have total : -(e + q) = z 0 * z 1 - z 0 * T.planeTerm 0 1 + (z 2 * z 3 - z 2 * T.planeTerm 2 3) +
      -(z 0 + z 1) ^ 2 := by
    have sum_eq : ∑ i, z i = 0 := T.sum_planeTerm n
    simp only [e, q, Fin.sum_univ_four] at sum_eq ⊢
    linear_combination (z 0 + z 1 - z 2 - z 3) / 2 * sum_eq
  have errors : CongruentAtScale (t ^ 2) ((T.symmetricArea n - T.area) ^ 2) (-(e + q)) := by
    rw [sub_sq_comm, area_sub_symmetricArea T n hδ.map_zero, total]
    exact ((pair (h.antitone zero_le_one)).add_sq (pair (h.three_le 2))).add_sq sign
  -- To add `η²` it must be at most `t²`, as `Eₙ` and `e` are.
  have plane_le : ‖T.planeCoeff n‖ ≤ t ^ 2 := (norm_le_pi_norm _ n).trans le
  have lower {i j} (le : ‖T.x j‖ ≤ ‖T.x i‖) : ‖z i * T.planeTerm i j‖ ≤ t ^ 2 := by
    grw [sq, norm_mul_le_of_le (z_le i) ((h.norm_planeTerm_le le).trans scale)]
  have area_le : ‖T.area ^ 2‖ ≤ t ^ 2 := by
    rw [← sub_add_cancel (T.area ^ 2) e]
    exact norm_add_le_of_both_le (by simpa [plane_eq, unit] using plane_le)
      (norm_add_le_of_both_le (lower (h.antitone zero_le_one)) (lower (h.three_le 2)))
  -- Square `ηₙ = η + (ηₙ - η)`, and remove the unit `xₙ⁶`.
  have square : CongruentAtScale (t ^ 2) (T.symmetricArea n ^ 2) (T.area ^ 2 + -(e + q)) := by
    simpa only [add_sub_cancel] using (CongruentAtScale.refl errors.pos area_le).add_sq errors
  refine ⟨plane_le, ?_⟩
  calc _ = ‖T.x n ^ 6 * (T.symmetricArea n ^ 2 - (T.area ^ 2 + -(e + q)))‖ := by
        rw [plane_eq]
        ring_nf
    _ < t ^ 2 := by simpa [unit] using square.norm_sub_lt

/-- **The plane `∑ Eₖ yₖ = 0` through the tangent line hardly depends on the order.** Let the given
order of the coordinates and its permutation by `w` have `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1`. In both
let the coefficients `Eₖ` (`planeCoeff`) be at most `t²`, and `|x₂| f ≤ t`, where `f` is the largest
norm of a Plücker coordinate. Then the coefficients of the same coordinate, which has the index `k`
in the new order and `w k` in the old, differ by less than `t²`. -/
theorem norm_planeCoeff_perm_sub_lt (h' : (T.perm w).IsSorted)
    (le' : ‖(T.perm w).planeCoeff‖ ≤ t ^ 2) (scale' : (T.perm w).scaledPluckerNorm ≤ t)
    (k : Fin 4) : ‖(T.perm w).planeCoeff k - T.planeCoeff (w k)‖ < t ^ 2 := by
  -- The first coordinate `x (w 0)` of the new order is a unit. Its two coefficients are close to
  -- one symmetric expression.
  set I := T.perm w
  have unit : ‖T.x (w 0)‖ = 1 := h'.norm_x_zero
  have new := I.congruentAtScale_symmetricArea hδ h' le' scale' (n := 0) unit
  have old := T.congruentAtScale_symmetricArea hδ h le scale unit
  rw [← sum_comp w, ← symmetricArea_perm] at old
  have first : ‖I.planeCoeff 0 - T.planeCoeff (w 0)‖ < t ^ 2 := (new.symm.trans old).norm_sub_lt
  -- The others follow from the minors `xₙ⁶ Eₖ - xₖ⁶ Eₙ = Wₙₖ P` with `n = w 0`.
  have minors : T.x (w 0) ^ 6 * (I.planeCoeff k - T.planeCoeff (w k)) =
      T.x (w k) ^ 6 * (I.planeCoeff 0 - T.planeCoeff (w 0)) +
        T.plucker (w 0) (w k) * (I.pluckerPairSum - T.pluckerPairSum) := by
    have ⟨new, old⟩ := And.intro (I.minor_planeCoeff 0 k) (T.minor_planeCoeff (w 0) (w k))
    simp only [minor, I, perm_x, plucker_perm] at new old
    linear_combination new - old
  calc _ = ‖T.x (w 0) ^ 6 * (I.planeCoeff k - T.planeCoeff (w k))‖ := by simp [unit]
    _ < t ^ 2 := by
      rw [minors]
      refine norm_add_lt_of_both_lt ?_ ?_
      · grw [norm_mul, norm_pow, h.norm_x_le_one, one_pow, one_mul, first]
      · grw [norm_mul, norm_plucker_le, mul_comm, ← lt_div_iff₀ T.norm_plucker_pos]
        exact T.norm_pluckerPairSum_perm_sub_lt_div h le scale h'

end Tangent

end FermatSeptic

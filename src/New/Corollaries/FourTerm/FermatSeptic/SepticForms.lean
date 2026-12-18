import New.Corollaries.FourTerm.FermatSeptic.PlaneCoeff
import New.Corollaries.FourTerm.FermatSeptic.RatioLogDeriv

/-!
# Three forms of weight seven in the tangent vector

This file serves the proof that on a curve of genus at most one on `∑ xᵢ⁷ = 0` some ratio is
constant. That proof divides the coefficients `Eₖ` of a plane (`planeCoeff`) by a bound `t²` and
reduces them to constants, which must not all vanish. For this it adds `H₀, H₁, H₂`, rational
expressions (*forms*) of degree zero in the point and of *weight* (degree in the vector) seven.
Later `t` is the least number with `|E| ≤ t²` and `|H| ≤ t⁷` at all points of the curve; here it is
any such bound at one vector (`IsBoundedBy`). Either some `|Eₖ|` attains `t²`, and the reduced plane
is not zero; or the `Hₖ` reduce to constants, not all zero, which `PlaneNonzero` excludes.

Let `|2| < 1`, `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1`, `ν = |x₂|` and `f = max |Wᵢⱼ|`. The
`Λₖ₃ = ± D log (xᵢ / xⱼ)` (`ratioLogDeriv`) have the sum zero and the product `g`. One would take
`g² Λₖ₃`: the product of the three is `g⁷`, which leads to a Fermat equation of degree seven. But
near a line `x₀⁷ + x₁⁷ = x₂⁷ + x₃⁷ = 0` (`InTube`) either pair can be the larger, so two orders meet
where all `xᵢ` are units, and the exchange `0 ↔ 2`, `1 ↔ 3` changes `g²`. So `Hₖ = (Y Λ₀₃)² Λₖ₃`
with `Y = (η² - A₀₁ A₁₀ - A₂₃ A₃₂) (x₁ x₃)⁵ / (x₀ x₂)²`, which is invariant and equals `Λ₁₃ Λ₂₃`
plus a multiple of `E₁`. Main results: if `ν f ≤ t` and `|E| < t²`, then `|Hₖ - g² Λₖ₃| < t⁷`
(`congruentAtScale_weightSevenForm`). So the `H` of two orders agree
(`congruentAtScale_weightSevenForm_perm`), and if `|x₂| = |x₃|`, then `H₀ H₁ (H₀ + H₁ (x₃ / x₂)⁷)`
is nearly a seventh power (`congruentAtScale_fermat`). Off the tubes the bounds for `E` and `H`
imply `ν f ≤ t` (`IsBoundedBy.scaledPluckerNorm_le`), and in a tube, if the norms decrease in both
orders, the exchange hardly changes the `H`
(`IsBoundedBy.congruentAtScale_weightSevenForm_addLeft`).
-/

open Equiv IsUltrametricDist TwoAdic

noncomputable section

namespace FermatSeptic.Tangent

/-! ### The forms and their bounds -/

section Field

variable {F : Type*} [Field F] (T : Tangent F)

/-- The form `Y = Λ₁₃ Λ₂₃ + x₃⁵ E₁ / (x₁ (x₀ x₂)²)`, of weight two (its degree in the vector) and of
degree zero in the point. Here the `Λ` are logarithmic derivatives of ratios of coordinates
(`ratioLogDeriv`) and `E₁` is a plane coefficient (`planeCoeff`). The second term is there so that
the exchange `0 ↔ 2`, `1 ↔ 3` of coordinates keeps `Y`: the sum equals
`(η² - A₀₁ A₁₀ - A₂₃ A₃₂) (x₁ x₃)⁵ / (x₀ x₂)²`, and the exchange keeps `η`
(`Tangent.weightTwoForm_addLeft`). -/
def weightTwoForm : F := T.ratioLogDeriv 1 3 * T.ratioLogDeriv 2 3 +
  T.x 3 ^ 5 / (T.x 1 * (T.x 0 * T.x 2) ^ 2) * T.planeCoeff 1

/-- The exchange `i ↦ 2 + i` of the pairs `01` and `23` keeps `Y`. -/
theorem weightTwoForm_addLeft : (T.perm (.addLeft 2)).weightTwoForm = T.weightTwoForm := by
  -- Write `Y` in a form that is visibly symmetric.
  have symmetric (T : Tangent F) : T.weightTwoForm =
      (T.area ^ 2 - (T.planeTerm 0 1 * T.planeTerm 1 0 + T.planeTerm 2 3 * T.planeTerm 3 2)) *
        (T.x 1 * T.x 3) ^ 5 / (T.x 0 * T.x 2) ^ 2 := by
    simp only [weightTwoForm, planeCoeff, ratioLogDeriv, planeTerm, plucker, minor,
      Fin.prod_univ_four]
    field [T.ne_zero]
  rw [symmetric, symmetric, area_addLeft, add_comm, mul_comm (T.x 1), mul_comm (T.x 0)]
  rfl

/-- The form `Hₖ = (Y Λ₀₃)² Λₖ₃`, of weight seven (its degree in the vector) and of degree zero in
the point. There is one for each pairing `k 3 | i j` of the indices, `k = 0, 1, 2`, with
`Λₖ₃ = ± D log (xᵢ / xⱼ)` (`ratioLogDeriv`); the fourth index gives `H₃ = 0`. On a curve these forms
reduce to constants if the plane coefficients `Eₖ` are small, and then `Y Λ₀₃` (`weightTwoForm`) is
nearly `g = Λ₀₃ Λ₁₃ Λ₂₃`, so that `Hₖ` is nearly `g² Λₖ₃`.

Why `g² Λₖ₃`: in a sorted order let `ν = |x₂|`, `f = max |Wᵢⱼ|` and `μ = ν f`. Then `Λ₀₃` and `Λ₁₃`
are at most `μ / ν²`, with a pole where `x₂` vanishes, while `|Λ₂₃| ≤ ν⁵ μ` and so `|g| ≤ ν μ³`.
Thus `|gᵐ Λₖ₃| ≤ ν ^ (m - 2) μ ^ (3 m + 1)`, without a pole from `m = 2` on. The product of the
three `gᵐ Λₖ₃` is `g ^ (3 m + 1)`, a seventh power for `m = 2`, and this turns the identity
`x₀⁷ Λ₂₃ = x₂⁷ Λ₀₃ - x₃⁷ Λ₀₂` into a Fermat equation (`congruentAtScale_fermat`). -/
def weightSevenForm (k : Fin 4) : F :=
  (T.weightTwoForm * T.ratioLogDeriv 0 3) ^ 2 * T.ratioLogDeriv k 3

/-- `H₀ + H₁ + H₂ = 0`, since the three `Λₖ₃` have the sum zero. -/
theorem sum_weightSevenForm : ∑ k, T.weightSevenForm k = 0 := by
  -- The sum of the `Λₖ₃` is a multiple of `∑ xₖ W₃ₖ = 0`.
  have slopes : ∑ k, T.ratioLogDeriv k 3 = 0 := by
    simp [ratioLogDeriv, ← Finset.sum_div, mul_right_comm _ (T.x 3), ← Finset.sum_mul,
      T.plucker_comm 3, T.sum_mul_plucker]
  simp [weightSevenForm, ← Finset.mul_sum, slopes]

end Field

variable {Ω : Type*} [NormedField Ω] {T : Tangent Ω} {k l m : Fin 4} {t : ℝ}

variable (T t) in
/-- The number `t` bounds the four plane coefficients `Eₖ` and the three forms `Hₖ` according to
their weights (degrees in the vector): `|E| ≤ t²` and `|H| ≤ t⁷`. -/
structure IsBoundedBy : Prop where
  /-- `|Eₖ| ≤ t²` for all `k`. -/
  planeCoeff_le : ‖T.planeCoeff‖ ≤ t ^ 2
  /-- `|Hₖ| ≤ t⁷` for all `k`. -/
  weightSevenForm_le : ‖T.weightSevenForm‖ ≤ t ^ 7

/-- A bound is positive, because `E₁` and `H₀` do not both vanish. -/
theorem IsBoundedBy.pos (bound : T.IsBoundedBy t) : 0 < t := by
  have nonneg : 0 ≤ t :=
    (Odd.pow_nonneg_iff (by decide)).1 ((norm_nonneg _).trans bound.weightSevenForm_le)
  refine nonneg.lt_of_ne' fun zero ↦ ?_
  have plane_zero : T.planeCoeff = 0 := by simpa [zero] using bound.planeCoeff_le
  have form_zero : T.weightSevenForm = 0 := by simpa [zero] using bound.weightSevenForm_le
  -- But if `E₁ = 0`, then `H₀` is a product of factors `Λₖ₃`, which are not zero.
  simpa [weightSevenForm, weightTwoForm, ratioLogDeriv, plane_zero, T.ne_zero,
    Finset.prod_eq_zero_iff] using congrFun form_zero 0

variable [IsUltrametricDist Ω]

/-- **Where the plane coefficients are small, `Hₗ` is nearly `g² Λₗ₃`**, with `g = Λ₀₃ Λ₁₃ Λ₂₃`
(`ratioLogDeriv`). In a sorted order let `|E| < t²`, and let `|Λₗ₃| ≤ rₗ = |xₗ|⁷ t / |x₂|²`, as
holds if `t ≥ |x₂| max |Wᵢⱼ|`. The `Λₗ₃` may be replaced by any numbers `cₗ` with `|cₗ - Λₗ₃| < rₗ`:
one has `|Hₗ| ≤ t⁷` and `|(c₀ c₁ c₂)² cₗ - Hₗ| < t⁷`. -/
theorem congruentAtScale_weightSevenForm (h : T.IsSorted) (lt : ‖T.planeCoeff‖ < t ^ 2)
    {c : Fin 4 → Ω} (close : ∀ l,
      CongruentAtScale (‖T.x l‖ ^ 7 * (t / ‖T.x 2‖ ^ 2)) (c l) (T.ratioLogDeriv l 3)) (l : Fin 4) :
    CongruentAtScale (t ^ 7) ((c 0 * c 1 * c 2) ^ 2 * c l) (T.weightSevenForm l) := by
  -- The difference `Y - Λ₁₃ Λ₂₃` is a multiple of `E₁`, hence less than the bound `|x₂|³ t²` of
  -- `Λ₁₃ Λ₂₃`. So `Y ≡ c₁ c₂`.
  have norm_pos := T.norm_x_pos 2
  have product : CongruentAtScale (‖T.x 2‖ ^ 3 * t ^ 2) (c 1 * c 2)
      (T.ratioLogDeriv 1 3 * T.ratioLogDeriv 2 3) :=
    ((close 1).mul (close 2)).mono (le_of_eq (by simp [h.norm_x_one, field]))
  have sub_lt := calc ‖T.weightTwoForm - T.ratioLogDeriv 1 3 * T.ratioLogDeriv 2 3‖
    _ = ‖T.x 3‖ ^ 5 / ‖T.x 2‖ ^ 2 * ‖T.planeCoeff 1‖ := by
        simp [weightTwoForm, h.norm_x_zero, h.norm_x_one]
    _ < ‖T.x 2‖ ^ 5 / ‖T.x 2‖ ^ 2 * t ^ 2 := by grw [h.three_le 2, norm_le_pi_norm T.planeCoeff, lt]
    _ = ‖T.x 2‖ ^ 3 * t ^ 2 := by field
  have weightTwo : CongruentAtScale (‖T.x 2‖ ^ 3 * t ^ 2) (c 1 * c 2) T.weightTwoForm :=
    product.trans (.symm ⟨product.norm_le, sub_lt⟩)
  -- Multiply the congruences of the factors. Their scales multiply to `|xₗ|⁷ t⁷`.
  rw [mul_rotate]
  refine (((weightTwo.mul (close 0)).pow 2).mul (close l)).mono ?_
  have pos : 0 < t := by simpa [h.norm_x_zero, norm_pos] using (close 0).pos
  calc _ = ‖T.x l‖ ^ 7 * t ^ 7 := by simp [h.norm_x_zero, field]
    _ ≤ t ^ 7 := by grw [h.norm_x_le_one, one_pow, one_mul]

variable [Fact (‖(2 : Ω)‖ < 1)]

/-- **Where the plane coefficients are small, the forms `H` hardly depend on the order.** Let the
given order of the coordinates and its permutation by `σ` be sorted, and let `|x₂| max |Wᵢⱼ| ≤ t`
and `|E| < t²` in both. Then their forms `H` of the same pairing differ by less than `t⁷`. -/
theorem congruentAtScale_weightSevenForm_perm (h : T.IsSorted) (le : T.scaledPluckerNorm ≤ t)
    (lt : ‖T.planeCoeff‖ < t ^ 2) {σ : Perm (Fin 4)} (h' : (T.perm σ).IsSorted)
    (le' : (T.perm σ).scaledPluckerNorm ≤ t) (lt' : ‖(T.perm σ).planeCoeff‖ < t ^ 2)
    (same : pairing (σ k) (σ 3) = pairing l 3) :
    CongruentAtScale (t ^ 7) ((T.perm σ).weightSevenForm k) (T.weightSevenForm l) := by
  -- Both forms are congruent to `g² Λ (σ k)`, formed from the `Λ` that omit the smallest coordinate
  -- `x (σ 3)`.
  let Λ (i) := T.ratioLogDeriv i (σ 3)
  let g := Λ (σ 0) * Λ (σ 1) * Λ (σ 2)
  have new : CongruentAtScale (t ^ 7) (g ^ 2 * Λ (σ k)) ((T.perm σ).weightSevenForm k) := by
    simpa only [ratioLogDeriv_perm] using
      congruentAtScale_weightSevenForm h' lt' (h'.congruentAtScale_ratioLogDeriv_self le') k
  -- In the old order `|P| < t`, so `Λₗ₃ ≡ Λ (p l)` for the partner `p l` of `σ 3` in the same
  -- pairing.
  let p (l) := partner (pairing l 3) (σ 3)
  have small : ‖T.pluckerPairSum‖ < t :=
    norm_pluckerPairSum_lt h (T.scaledPluckerNorm_pos.trans_le le) lt
  have least : ‖T.x (σ 3)‖ ≤ ‖T.x 3‖ := by simpa using h'.three_le (σ.symm 3)
  have partners : ({σ 0, σ 1, σ 2} : Multiset (Fin 4)) = {p 0, p 1, p 2} := by
    clear * - p
    revert σ
    decide +kernel
  have factors : g = Λ (p 0) * Λ (p 1) * Λ (p 2) := by
    simpa [g, mul_assoc] using congr(($partners).map Λ |>.prod)
  have old : CongruentAtScale (t ^ 7) (g ^ 2 * Λ (σ k)) (T.weightSevenForm l) := by
    rw [factors, show σ k = p l by simp [p, ← same]]
    exact congruentAtScale_weightSevenForm h lt
      (fun _ ↦ h.congruentAtScale_ratioLogDeriv le small least (by simp [p])) l
  exact new.symm.trans old

/-- **A Fermat equation from the forms** `Hₖ` (`weightSevenForm`). Let `|2| < 1` and
`|x₃| = |x₂| ≤ |x₁| = |x₀| = 1`. Let `t` bound `|x₂|` times the Plücker coordinates, and let the
plane coefficients be less than `t²`. Let `a`, `b` be at most `t⁷`, with `|H₀ - a|, |H₁ - b| < t⁷`.
Then `(Λ₀₃ Λ₀₂ Λ₂₃ x₀ / x₂)⁷` differs from `a² b + a b² (x₃ / x₂)⁷` by less than `t²¹`. For
constants `a`, `b` of norm `t⁷` this reduces to a point of a Fermat curve of degree seven. -/
theorem congruentAtScale_fermat (h : T.IsSorted) (le : T.scaledPluckerNorm ≤ t)
    (lt : ‖T.planeCoeff‖ < t ^ 2) (three : ‖T.x 3‖ = ‖T.x 2‖) {a b : Ω}
    (ha : CongruentAtScale (t ^ 7) (T.weightSevenForm 0) a)
    (hb : CongruentAtScale (t ^ 7) (T.weightSevenForm 1) b) :
    letI Λ := T.ratioLogDeriv
    CongruentAtScale ((t ^ 7) ^ 3) ((T.x 0 / T.x 2 * (Λ 0 3 * Λ 0 2 * Λ 2 3)) ^ 7)
      (a * b * a + a * b * b * (T.x 3 / T.x 2) ^ 7) := by
  -- As `x₂` is smallest too, `Λ₀₂` may replace `Λ₁₃`, so that `H₀ ≡ g² Λ₀₃` and `H₁ ≡ g² Λ₀₂` with
  -- `g = Λ₀₃ Λ₀₂ Λ₂₃`.
  set Λ := T.ratioLogDeriv
  set g := Λ 0 3 * Λ 0 2 * Λ 2 3
  set ξ := T.x 3 / T.x 2
  have small : ‖T.pluckerPairSum‖ < t :=
    norm_pluckerPairSum_lt h (T.scaledPluckerNorm_pos.trans_le le) lt
  have form := congruentAtScale_weightSevenForm h lt (c := ![Λ 0 3, Λ 0 2, Λ 2 3, Λ 3 3]) fun l ↦ by
    fin_cases l <;> exact h.congruentAtScale_ratioLogDeriv le small (by simp [three]) rfl
  have fst : CongruentAtScale (t ^ 7) (g ^ 2 * Λ 0 3) a := (form 0).trans ha
  have snd : CongruentAtScale (t ^ 7) (g ^ 2 * Λ 0 2) b := (form 1).trans hb
  -- Multiply the equation `x₀⁷ Λ₂₃ = x₂⁷ Λ₀₃ - x₃⁷ Λ₀₂` by `g⁶ Λ₀₃ Λ₀₂`.
  have plane : (T.x 0 / T.x 2) ^ 7 * Λ 2 3 = Λ 0 3 - ξ ^ 7 * Λ 0 2 := by
    simp only [Λ, ξ, ratioLogDeriv, plucker, minor]
    field [T.ne_zero]
  have last : CongruentAtScale (t ^ 7) (ξ ^ 7 * -(g ^ 2 * Λ 0 2)) (ξ ^ 7 * b) :=
    snd.neg.const_mul fst.pos (by simp [ξ, three, T.ne_zero])
  convert (fst.mul snd).mul (fst.add last) using 1
  · ring
  · linear_combination g ^ 6 * Λ 0 3 * Λ 0 2 * plane
  · ring

namespace IsBoundedBy

variable (bound : T.IsBoundedBy t) (h : T.IsSorted)
include bound h

/-- **Off the tubes the forms bound the vector**: if `|E| ≤ t²` and `|H| ≤ t⁷` in a sorted order and
the vector is not close to a line of the surface (`OffTubes`), then `|x₂| max |Wᵢⱼ| ≤ t`. -/
theorem scaledPluckerNorm_le (off : T.OffTubes) : T.scaledPluckerNorm ≤ t := by
  -- Otherwise `g² Λ₀₃ ≡ H₀ ≡ 0` at the scale `μ = ν f`. But `|P| < μ`, so the `Λₖ₃` attain their
  -- bounds.
  by_contra! lt
  set μ := T.scaledPluckerNorm
  have := bound.pos
  have plane_lt : ‖T.planeCoeff‖ < μ ^ 2 := by grw [bound.planeCoeff_le, lt]
  let g := T.ratioLogDeriv 0 3 * T.ratioLogDeriv 1 3 * T.ratioLogDeriv 2 3
  have septic : CongruentAtScale (μ ^ 7) (g ^ 2 * T.ratioLogDeriv 0 3) (T.weightSevenForm 0) :=
    congruentAtScale_weightSevenForm h plane_lt (h.congruentAtScale_ratioLogDeriv_self le_rfl) 0
  have small : ‖T.pluckerPairSum‖ < μ := norm_pluckerPairSum_lt h T.scaledPluckerNorm_pos plane_lt
  have attained : ‖g ^ 2 * T.ratioLogDeriv 0 3‖ = μ ^ 7 := by
    simp [μ, g, scaledPluckerNorm, h.norm_ratioLogDeriv,
      h.norm_plucker_three_eq off small, h.norm_x_zero, h.norm_x_one]
    field [T.ne_zero]
  refine (septic.norm_lt ?_).ne attained
  grw [norm_le_pi_norm T.weightSevenForm, bound.weightSevenForm_le, lt]

/-- **In a tube the exchange `i ↦ 2 + i` of the pairs `01` and `23` hardly changes the forms**
`Hₖ = (Y Λ₀₃)² Λₖ₃` (`weightSevenForm`). Let `|E| ≤ t²` and `|H| ≤ t⁷`, let the vector point nearly
along a line `x₀⁷ + x₁⁷ = x₂⁷ + x₃⁷ = 0` (`InTube`), and let the norms of the coordinates decrease
(`IsSorted`) before and after the exchange. Then each `Hₖ` changes by less than `t⁷`. -/
theorem congruentAtScale_weightSevenForm_addLeft (tube : T.InTube (pairing 2 3))
    (h' : (T.perm (.addLeft 2)).IsSorted) (k : Fin 4) :
    CongruentAtScale (t ^ 7) ((T.perm (.addLeft 2)).weightSevenForm k) (T.weightSevenForm k) := by
  -- Both pairs may come first, so all coordinates are units.
  have unit (i) : ‖T.x i‖ = 1 := h.norm_x_eq_one h'.norm_x_one.ge i
  -- The `Λ` of one pairing are congruent at the scale `f = |Λ₀₃|`, and `|Y|² f³ = |H₀|`.
  set f := ‖T.plucker‖
  have small : ‖T.pluckerPairSum‖ < f :=
    norm_add_lt_of_both_lt (by simp [unit, f, tube.lt 0 1 rfl]) (by simp [unit, f, tube.lt 2 3 rfl])
  have slope (k) : CongruentAtScale f (T.ratioLogDeriv (2 + k) 1) (T.ratioLogDeriv k 3) := by
    simpa [unit] using h.congruentAtScale_ratioLogDeriv (by simp [scaledPluckerNorm, unit, f]) small
      (by simp [unit]) (pairing_two_add k)
  have large : ‖T.plucker 0 3‖ = f :=
    tube.norm_plucker_eq h.norm_x (unit 0) (unit 3) (by simp) (by decide)
  -- The exchange keeps `Y` and turns `Λ₀₃² Λₖ₃` into `Λ₂₁² Λₘ₁` with `m = 2 + k`. Multiply the
  -- congruences of three `Λ`, and then both sides by `Y²`.
  have product : CongruentAtScale (f ^ 2 * f) (T.ratioLogDeriv 2 1 ^ 2 * T.ratioLogDeriv (2 + k) 1)
      (T.ratioLogDeriv 0 3 ^ 2 * T.ratioLogDeriv k 3) := ((slope 0).pow 2).mul (slope k)
  have scale_le :=
    calc ‖T.weightTwoForm ^ 2‖ * (f ^ 2 * f) = ‖T.weightSevenForm 0‖ := by
          simp [weightSevenForm, h.norm_ratioLogDeriv, unit, mul_pow, mul_assoc, large]
      _ ≤ t ^ 7 := (norm_le_pi_norm _ 0).trans bound.weightSevenForm_le
  simpa only [weightSevenForm, weightTwoForm_addLeft, ratioLogDeriv_perm, mul_pow, mul_assoc] using!
    product.const_mul (pow_pos bound.pos 7) scale_le

omit [Fact (‖(2 : Ω)‖ < 1)] in
/-- Let `t⁷` bound the three forms `Hₖ` (`IsBoundedBy`), let the vector point nearly along a line
`x₀⁷ + x₁⁷ = x₂⁷ + x₃⁷ = 0` (`InTube`), and let all coordinates be units. Then the form `H₂`
(`weightSevenForm`), which vanishes along the line, does not attain the bound: `|H₂| < t⁷`. -/
theorem norm_weightSevenForm_two_lt (tube : T.InTube (pairing 2 3)) (unit : ∀ i, ‖T.x i‖ = 1) :
    ‖T.weightSevenForm 2‖ < t ^ 7 := by
  -- Along the line `W₂₃` vanishes while `W₀₃` is largest, so `|Λ₂₃| < |Λ₀₃|`.
  have large : ‖T.plucker 0 3‖ = ‖T.plucker‖ :=
    tube.norm_plucker_eq h.norm_x (unit 0) (unit 3) (by simp) (by decide)
  have slope : ‖T.ratioLogDeriv 2 3‖ < ‖T.ratioLogDeriv 0 3‖ := by
    simpa [h.norm_ratioLogDeriv, unit, large] using (tube.lt 2 3 rfl).2
  -- Either `H₂ = 0`, or multiplication by `|Y Λ₀₃|² > 0` gives `|H₂| < |H₀|`.
  obtain zero | ne := eq_or_ne (T.weightSevenForm 2) 0
  · simp [zero, bound.pos]
  have lt : ‖T.weightSevenForm 2‖ < ‖T.weightSevenForm 0‖ := by
    simp only [weightSevenForm, norm_mul]
    exact mul_lt_mul_of_pos_left slope (norm_pos_iff.2 (left_ne_zero_of_mul ne))
  grw [lt, norm_le_pi_norm T.weightSevenForm, bound.weightSevenForm_le]

/-- Let `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1`, let `t` bound the plane coefficients `Eₖ` and the forms
`Hₖ` (`IsBoundedBy`), and let `|∑ Eₖ xₖ⁸| < t²`. Then each index `i` has a `j ≠ i` whose minor
`xᵢ⁶ Eⱼ - xⱼ⁶ Eᵢ` is less than `t²`. At the end of the proof this makes minors of the constant plane
vanish (`ConstantPlane.exists_minor_eq_zero`). -/
theorem exists_norm_minor_planeCoeff_lt (small : ‖∑ k, T.planeCoeff k * T.x k ^ 8‖ < t ^ 2)
    (i : Fin 4) : ∃ j ≠ i, ‖minor T.planeCoeff T.x i j‖ < t ^ 2 := by
  -- The minor is `Wᵢⱼ P`, with `P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃`.
  simp only [minor_planeCoeff, norm_mul]
  have partner : ∀ a ≠ 0, ∃ j ≠ i, pairing i j = a := by decide +revert
  have ⟨_, pos⟩ := And.intro bound.pos T.norm_plucker_pos
  by_cases! off : ∀ a, ¬T.InTube a
  · -- Off the tubes take the partner in `01|23`. Then `|Wᵢⱼ| ≤ ν f ≤ t` and `|P| < t`.
    obtain ⟨j, ne, pair⟩ := partner (pairing 2 3) (by simp)
    have pair_lt : ‖T.pluckerPairSum‖ < t :=
      norm_pluckerPairSum_lt_of_norm_sum_lt h bound.pos bound.planeCoeff_le small
    refine ⟨j, ne, ?_⟩
    grw [h.norm_plucker_le_of_pairing pair, bound.scaledPluckerNorm_le h off, pair_lt, sq]
  · -- In a tube take the partner in its pairing. Then `|Wᵢⱼ| < f` and `f |P| ≤ |E| ≤ t²`.
    obtain ⟨a, tube⟩ := off
    obtain ⟨j, ne, pair⟩ := partner a tube.ne_zero
    have pair_le : ‖T.pluckerPairSum‖ ≤ t ^ 2 / ‖T.plucker‖ := by
      grw [le_div_iff₀' pos, norm_plucker_mul_norm_pluckerPairSum_le h, bound.planeCoeff_le]
    refine ⟨j, ne, ?_⟩
    grw [pair_le, (tube.lt i j pair).2, mul_div_cancel₀ _ pos.ne']

end IsBoundedBy

end FermatSeptic.Tangent

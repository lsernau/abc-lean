import New.Corollaries.FourTerm.FermatSeptic.CurveJets

/-!
# Jet differentials on a 2-adic curve reduce to constants

On a compact Riemann surface with a holomorphic vector field `D`, an expression in `x`, `D x`,
`D² x` that has no poles and is unchanged by scaling `x` is constant. This file proves a 2-adic
substitute. It is the central step of the proof that on a curve of genus at most one on `∑ xᵢ⁷ = 0`
some ratio is constant; `PlaneNonzero` and `FermatSeptic.Main` turn the constants into a fixed plane
and a contradiction.

Let `|2| < 1`, and let the curve have the vector field `D` and an arithmetic derivative `δ`
(`CurveWithTwoDerivatives`); points are `K`-embeddings `v : L → Ω`. The fields `K` and `Ω` are
algebraically closed, of characteristic zero, and `Ω` has a Gauss point over `K` (`HasGaussPoint`).
An order of the coordinates is used where `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1`, and near a line of the
surface only if it lists pair after pair (`chartDomain`). Let `Wᵢⱼ = ± (xₖ D xₗ - xₗ D xₖ)` and
`Λᵢⱼ = Wᵢⱼ / (xₖ xₗ)` for the opposite pair `k l`, let `Aᵢⱼ = xⱼ Wᵢⱼ / xᵢ⁶`
(`Tangent.planeTerm`), and let the *area* `η` be the value of the canonical 2-form on `D x`, `δ x`.
Then `Eₖ = xₖ⁶ (η² - Aₖ₀ A₀₁ - Aₖ₂ A₂₃)` are
the coefficients of a plane through the tangent line. The `Hₖ = (Y Λ₀₃)² Λₖ₃`, with
`Y = (η² - A₀₁ A₁₀ - A₂₃ A₃₂) (x₁ x₃)⁵ / (x₀ x₂)²`, serve to show later that it is not zero. These
seven *forms* have the weights (degrees in `D x`) two and seven. Main result
(`exists_congruentAtScale_planeCoeff`): if a norm `t > 0` has `|E| ≤ t²` and `|H| ≤ t⁷` everywhere
(`IsBoundedBy`), then `|Eₖ - cₖ| < t²` for constants `cₖ`. If `|E| < t²` everywhere, the same holds
for the `H` with `t⁷`. Idea: `η` is a linear form in `δ` that vanishes at `D`, so it is a limit of
functions, and the forms are analytic. Those of two orders agree up to smaller terms, so their
reductions glue to a regular function on the special fibre of a model of a covering of the curve,
which is constant (`exists_congr_const_of_mem_analyticOn`).
-/

open Berkovich Equiv Filter IsUltrametricDist TwoAdic
open scoped algebraMap

namespace FermatSeptic.CurveWithTwoDerivatives

variable {K Ω F : Type*} [NontriviallyNormedField K] [NormedField Ω] [NormedAlgebra K Ω]
  [Field F] [Algebra K F] [IsUltrametricDist Ω] (X : CurveWithTwoDerivatives K Ω F) [CharZero K]

/-- The algebraic closure of the function field. -/
local notation "L" => AlgebraicClosure F

/-! ### The forms of a chart are limits of functions -/

section Analytic

variable (σ : Perm (Fin 4))

/-- The function `x₀⁴ Wᵢⱼ / xₘ⁶` on the curve, with the coordinates in the order `σ`. The forms of
the chart are polynomials in these, the `xᵢ / xⱼ` and the area. -/
noncomputable def pluckerRatio (i j m : Fin 4) : F :=
  X.x (σ 0) ^ 4 * X.tangent.plucker (σ i) (σ j) / X.x (σ m) ^ 6

/-- The expression `x₀⁴ Wᵢⱼ / xₘ⁶` has degree zero, so the scaling factor of the jet cancels. -/
theorem apply_pluckerRatio (i j m : Fin 4) (v : Point K Ω L) : v (X.pluckerRatio σ i j m) =
    (X.jet v σ).x 0 ^ 4 * (X.jet v σ).plucker i j / (X.jet v σ).x m ^ 6 := by
  simp [pluckerRatio, Tangent.plucker_perm, plucker_tangentAt, x_tangentAt, field]

/-- On the domain of a chart the function `xᵢ / xⱼ` is bounded if `j < 2` or `j ≤ i`. -/
theorem div_mem_boundedRing {i j : Fin 4} (le : j < 2 ∨ j ≤ i) :
    ↑(X.x (σ i) / X.x (σ j)) ∈ boundedRing (X.chartDomain σ) :=
  mem_boundedRing.2 ⟨1, fun v h ↦ by
    simpa [x_tangentAt, div_le_one, X.x_ne_zero] using h.1.norm_x_le le⟩

/-- On the domain of a chart the function `x₀⁴ Wᵢⱼ / xₘ⁶` is bounded if `m ≤ i, j`: one has
`|Wᵢⱼ| ≤ |xₘ|⁶ f`, and `f = max |W|` is bounded. -/
theorem pluckerRatio_mem {i j m : Fin 4} (hi : m ≤ i) (hj : m ≤ j) :
    ↑(X.pluckerRatio σ i j m) ∈ boundedRing (X.chartDomain σ) := by
  obtain ⟨C, bound⟩ := X.exists_norm_plucker_le
  refine mem_boundedRing.2 ⟨C, fun v ⟨h, _⟩ ↦ ?_⟩
  -- In the chart `|x₀| = 1` and `|xᵢ|, |xⱼ| ≤ |xₘ|`, so the denominator cancels.
  rw [apply_pluckerRatio]
  set J := X.jet v σ
  calc ‖J.x 0 ^ 4 * J.plucker i j / J.x m ^ 6‖
      = ‖J.plucker i j‖ / ‖J.x m‖ ^ 6 := by simp [h.norm_x_zero]
    _ ≤ ‖J.plucker‖ := (div_le_iff₀' (pow_pos (J.norm_x_pos m) 6)).2
      (h.norm_plucker_le_pow_mul (h.antitone hi) (h.antitone hj))
    _ ≤ C := by simpa [J] using bound v

/-- **The area is a limit of functions.** Let `η` be the area that `D x` and `δ x` span in the order
`σ` (`Tangent.area`). On the set where this order is used, `x₀³ η` is a uniform limit of bounded
elements of `L` (`analyticOn`). It is a linear form in values of `δ log g = δ g / g` with
bounded coefficients, and the same form in `D log` is zero (`sum_mem_analyticOn`). -/
theorem pow_mul_area_mem_analyticOn :
    (fun v ↦ (X.jet v σ).x 0 ^ 3 * (X.jet v σ).area) ∈ analyticOn (X.chartDomain σ) := by
  -- The coefficients are `± x₀³ A₀₁` and `± x₀³ A₂₃`, where `x₀³ Aᵢⱼ = (xⱼ / x₀) (x₀⁴ Wᵢⱼ / xᵢ⁶)`
  -- is bounded. Here `S` is the tangent vector `D x` over the function field.
  let S := X.tangent.perm σ
  let a (i j) := S.x 0 ^ 3 * S.planeTerm i j
  have coeff {i j} (le : i ≤ j) : ↑(a i j) ∈ boundedRing (X.chartDomain σ) := by
    convert mul_mem (X.div_mem_boundedRing σ (i := j) (j := 0) (by simp))
      (X.pluckerRatio_mem σ le_rfl le) using 1
    simp [a, S, pluckerRatio, Tangent.planeTerm, Tangent.plucker_perm, field]
  -- The linear form `∑ αᵢ l (gᵢ)` is zero at `l = D log`, since the vector `D x` spans no area with
  -- itself, and it is `x₀³ η` at `l = δ log`.
  let α := ![a 0 1, -a 0 1, a 2 3, -a 2 3]
  let g := ![S.x 1 ^ 7, S.x 0 ^ 7 + S.x 1 ^ 7, S.x 3 ^ 7, S.x 2 ^ 7 + S.x 3 ^ 7]
  have α_mem (i) : ↑(α i) ∈ boundedRing (X.chartDomain σ) := by
    fin_cases i <;> simp [α, coeff]
  have relation : ∑ i, α i * (X.D (g i) / g i) = 0 := by
    -- The sum is `x₀³` times the area of `S`.
    have zero : S.area = 0 := X.area_tangent_eq_zero σ
    simp only [Fin.sum_univ_four, α, g, a, S, Tangent.area, Tangent.perm_δ, tangent_δ,
      Matrix.cons_val] at zero ⊢
    linear_combination S.x 0 ^ 3 * zero
  convert X.sum_mem_analyticOn _ _ (X.deriv_div_ne_zero _ _ (by simp))
    (X.div_mem_boundedRing σ (i := 1) (j := 0) (by simp)) α g α_mem relation using 2 with v
  -- It remains to see that the form is `x₀³ η` at `v`. The jet `J` has the coordinates `c xᵢ`.
  -- The factor `c` cancels in `x₀³ Aᵢⱼ` and in `δ log`.
  set J := X.jet v σ
  let c := X.invMaxCoord v
  have a_eq (i j) : v (a i j) = J.x 0 ^ 3 * J.planeTerm i j := by
    simp [a, S, J, Tangent.planeTerm, Tangent.plucker_perm, plucker_tangentAt, x_tangentAt, field]
  have pow_eq (i) : J.x i ^ 7 = c ^ 7 * v (S.x i) ^ 7 := mul_pow ..
  have log_eq (y) : J.δ (c ^ 7 * y) / (c ^ 7 * y) = X.δ v y / y := by
    simp [J, c, mul_div_mul_left]
  simp only [Fin.sum_univ_four, α, g, Matrix.cons_val, map_neg, map_add, map_pow, a_eq,
    Tangent.area, pow_eq, ← mul_add, log_eq]
  ring

/-- The plane coefficients `Eₖ` of a chart are analytic on its domain. -/
theorem planeCoeff_mem_analyticOn (k : Fin 4) :
    (fun v ↦ (X.jet v σ).planeCoeff k) ∈ analyticOn (X.chartDomain σ) := by
  -- `Eₖ` is a polynomial in `x₀³ η` and the values `r`, `V` of the bounded functions `xᵢ / x₀`,
  -- `x₀⁴ Wᵢⱼ / xₘ⁶`.
  let r (i j) (v : Point K Ω L) := v (X.x (σ i) / X.x (σ j) : F)
  let V (i j m) (v : Point K Ω L) := v (X.pluckerRatio σ i j m)
  have eq : (fun v ↦ (X.jet v σ).planeCoeff k) =
      r k 0 ^ 6 * (fun v ↦ (X.jet v σ).x 0 ^ 3 * (X.jet v σ).area) ^ 2 +
        (r 1 0 * V 0 1 0 * V 0 k 0 + r 2 0 * r 3 0 * V 2 3 2 * V 2 k 0) := funext fun v ↦ by
    simp [r, V, ← x_tangentAt_div, -map_div₀, apply_pluckerRatio, Tangent.planeCoeff,
      Tangent.planeTerm, Tangent.plucker, minor]
    field [Tangent.ne_zero]
  rw [eq]
  apply_rules (transparency := .reducible) [add_mem, pow_mem, mul_mem, pow_mul_area_mem_analyticOn,
    apply_mem_analyticOn, div_mem_boundedRing, pluckerRatio_mem] <;> simp

/-- The three forms `Hₖ = (Y Λ₀₃)² Λₖ₃` of weight seven (`Tangent.weightSevenForm`) of a chart are
analytic on its domain. The index `k = 3` gives zero. -/
theorem weightSevenForm_mem_analyticOn (k : Fin 4) :
    (fun v ↦ (X.jet v σ).weightSevenForm k) ∈ analyticOn (X.chartDomain σ) := by
  -- The factors `Λᵢ₃ = xᵢ Wᵢ₃ / (x₀ x₁ x₂)` may be unbounded, but they are monomials in the
  -- ratios of coordinates times the bounded functions `tame i = (x₂ / x₁) x₀⁴ Wᵢ₃ / xᵢ⁶`.
  let J (v) := X.jet v σ
  let ratio (i j) (v : Point K Ω L) := v (X.x (σ i) / X.x (σ j) : F)
  have ratio_eq (i j v) : ratio i j v = (J v).x i / (J v).x j := (X.x_tangentAt_div ..).symm
  let tame (i) := ratio 2 1 * fun v ↦ v (X.pluckerRatio σ i 3 i)
  have tame_mem (i) : tame i ∈ analyticOn (X.chartDomain σ) :=
    mul_mem (apply_mem_analyticOn (X.div_mem_boundedRing σ (by simp)))
      (apply_mem_analyticOn (X.pluckerRatio_mem σ le_rfl i.le_last))
  have slope_eq (i v) :
      (J v).ratioLogDeriv i 3 = ratio 0 2 v ^ 2 * ratio i 0 v ^ 7 * tame i v := by
    simp only [tame, J, ratio_eq, apply_pluckerRatio, Tangent.ratioLogDeriv, Fin.prod_univ_four,
      Pi.mul_apply]
    field [Tangent.ne_zero]
  -- Multiply `Y = Λ₁₃ Λ₂₃ + x₃⁵ E₁ / (x₁ (x₀ x₂)²)` by `Λ₀₃`: the powers of `x₀ / x₂` cancel.
  let y := ratio 1 0 ^ 7 * tame 0 * tame 1 * tame 2 +
    ratio 0 1 * ratio 3 2 ^ 5 * tame 0 * fun v ↦ (J v).planeCoeff 1
  have y_eq (v) : (J v).weightTwoForm * (J v).ratioLogDeriv 0 3 = ratio 2 0 v * y v := by
    simp only [y, Tangent.weightTwoForm, slope_eq, ratio_eq, Pi.add_apply, Pi.mul_apply,
      Pi.pow_apply]
    field [Tangent.ne_zero]
  -- The factor `(x₂ / x₀)²` of `(Y Λ₀₃)²` cancels the pole `(x₀ / x₂)²` of `Λₖ₃`.
  have eq : (fun v ↦ (J v).weightSevenForm k) = y ^ 2 * ratio k 0 ^ 7 * tame k := by
    ext v
    rw [Tangent.weightSevenForm, y_eq, slope_eq]
    simp only [ratio_eq, Pi.mul_apply, Pi.pow_apply]
    field [Tangent.ne_zero]
  rw [eq]
  apply_rules (transparency := .reducible)
    [pow_mem, mul_mem, add_mem, tame_mem, planeCoeff_mem_analyticOn,
    apply_mem_analyticOn, div_mem_boundedRing] <;> simp

end Analytic

/-! ### The forms of two charts agree -/

section Agree

variable {X} [Fact (‖(2 : Ω)‖ < 1)] {t : ℝ} {v : Point K Ω (AlgebraicClosure F)}
  {τ σ : Perm (Fin 4)} (hτ : v ∈ X.chartDomain τ) (hσ : v ∈ X.chartDomain σ)
  (bound : (X.jet v τ).IsBoundedBy t) (bound' : (X.jet v σ).IsBoundedBy t)
include hτ hσ

omit [Fact (‖(2 : Ω)‖ < 1)] hσ in
/-- How two charts overlap. Let `v` lie in the domains of the two orders `τ` and `τ w` of the
coordinates. Either `D x` is not close to a line of the surface (`OffTubes`), or it points nearly
along a line `x₀⁷ + x₁⁷ = x₂⁷ + x₃⁷ = 0` in the order `τ` (`InTube`). Then the change of order `w`
is the identity or the permutation `i ↦ 2 + i`, which exchanges the two pairs: `0 ↔ 2`, `1 ↔ 3`. -/
theorem offTubes_or_exchange {w : Perm (Fin 4)} (hσ : v ∈ X.chartDomain (τ * w)) :
    (X.jet v τ).OffTubes ∨ (X.jet v τ).InTube (pairing 2 3) ∧ (w = 1 ∨ w = .addLeft 2) := by
  by_cases! off : ∀ a, ¬(X.tangentAt v).InTube a
  · exact .inl (.perm off τ)
  -- In a tube both orders list pair after pair, each pair in increasing order.
  obtain ⟨a, tube⟩ := off
  obtain ⟨rfl : a = pairing (τ 2) (τ 3), first, second⟩ := hτ.2 _ tube
  obtain ⟨same, first', second'⟩ := hσ.2 _ tube
  have by_index : ∀ τ w : Perm (Fin 4), τ 0 < τ 1 → τ (w 0) < τ (w 1) → τ 2 < τ 3 →
      τ (w 2) < τ (w 3) → pairing (w 2) (w 3) = pairing 2 3 → w = 1 ∨ w = .addLeft 2 := by
    decide +kernel
  exact .inr ⟨(Tangent.inTube_perm τ).2 tube,
    by_index τ w first first' second second' (by simpa using same.symm)⟩

include bound bound'

/-- Let the coefficients `Eₖ` of the plane through the tangent line (`Tangent.planeCoeff`) be at
most `t²` and the forms `Hₖ` (`Tangent.weightSevenForm`) at most `t⁷` at `v` in two charts. Then the
two `Eₖ` of the same coordinate differ by less than `t²`. -/
theorem congruentAtScale_planeCoeff {i j : Fin 4} (same : σ i = τ j) :
    CongruentAtScale (t ^ 2) ((X.jet v σ).planeCoeff i) ((X.jet v τ).planeCoeff j) := by
  -- Let `σ = τ w`, so that `j = w i` and the jet in the order `σ` is `T.perm w`.
  obtain ⟨w, rfl : τ * w = σ⟩ := mul_left_surjective τ σ
  obtain rfl : w i = j := τ.injective same
  let T := X.jet v τ
  refine ⟨(norm_le_pi_norm _ _).trans bound.planeCoeff_le, ?_⟩
  show ‖(T.perm w).planeCoeff i - T.planeCoeff (w i)‖ < t ^ 2
  obtain off | ⟨-, rfl | rfl⟩ : T.OffTubes ∨ T.InTube (pairing 2 3) ∧ (w = 1 ∨ w = .addLeft 2) :=
    offTubes_or_exchange hτ hσ
  · -- Off the tubes `|x₂| f ≤ t` in both charts, and any two orders by decreasing norm agree.
    have := Algebra.charZero_of_charZero K Ω
    have hδ : IsArithmeticDeriv T.δ := (X.isArithmeticDeriv v).scale (by simp)
    have scale : T.scaledPluckerNorm ≤ t := bound.scaledPluckerNorm_le hτ.1 off
    have scale' : (T.perm w).scaledPluckerNorm ≤ t := bound'.scaledPluckerNorm_le hσ.1 (off.perm w)
    exact T.norm_planeCoeff_perm_sub_lt hδ hτ.1 bound.planeCoeff_le scale
      hσ.1 bound'.planeCoeff_le scale' i
  · -- The charts are equal.
    simp [Tangent.perm, bound.pos]
  · -- The exchange of the pairs keeps the coefficients.
    simp [T.planeCoeff_addLeft, bound.pos]

/-- Let `|E| < t²` and `|H| ≤ t⁷` at `v` in two charts. Then their forms `H` of weight seven that
belong to the same splitting of the indices into two pairs differ by less than `t⁷`. -/
theorem congruentAtScale_weightSevenForm (small : ‖(X.jet v τ).planeCoeff‖ < t ^ 2)
    (small' : ‖(X.jet v σ).planeCoeff‖ < t ^ 2) {i j : Fin 4}
    (same : pairing (σ i) (σ 3) = pairing (τ j) (τ 3)) :
    CongruentAtScale (t ^ 7) ((X.jet v σ).weightSevenForm i) ((X.jet v τ).weightSevenForm j) := by
  -- Let `σ = τ w`, so that the index `i` in the order `σ` is the index `w i` in the order `τ`.
  obtain ⟨w, rfl : τ * w = σ⟩ := mul_left_surjective τ σ
  replace same : pairing (w i) (w 3) = pairing j 3 := (pairing_apply_eq_iff τ ..).1 same
  obtain off | ⟨tube, rfl | rfl⟩ := offTubes_or_exchange hτ hσ
  · -- Off the tubes `|x₂| f ≤ t` in both charts.
    exact Tangent.congruentAtScale_weightSevenForm_perm hτ.1
      (bound.scaledPluckerNorm_le hτ.1 off) small hσ.1
      (bound'.scaledPluckerNorm_le hσ.1 (off.perm w)) small' same
  · -- The charts are equal, and so are the forms.
    obtain rfl : i = j := by simpa using congr(pairing $same 3)
    exact .refl (pow_pos bound.pos 7) ((norm_le_pi_norm _ i).trans bound.weightSevenForm_le)
  · -- The exchange `0 ↔ 2`, `1 ↔ 3` keeps the pairings and hardly changes the forms.
    obtain rfl : i = j := by simpa using congr(pairing $same 3)
    exact bound.congruentAtScale_weightSevenForm_addLeft hτ.1 tube hσ.1 i

end Agree

/-! ### The maximum principle and Liouville's theorem -/

variable [IsAlgClosed K] [IsUltrametricDist K] [IsAlgClosed Ω] [HasGaussPoint K Ω]
  [Curve.IsFunctionField K F]

/-- Let four expressions `φₖ` in `x`, `D x`, `δ x` be analytic on the domain of each chart. Then
their norms have a maximum over all charts and all points of their domains, and it is `tⁿ` for
some `t ≥ 0`. As in the maximum principle `exists_max_of_mem_analyticOn`, the field `Ω` has the
norms of `K` and a generic point of the unit disc (`HasGaussPoint`). -/
theorem exists_max_norm_eq_pow {φ : Tangent Ω → Fin 4 → Ω}
    (analytic : ∀ σ k, (fun v ↦ φ (X.jet v σ) k) ∈ analyticOn (X.chartDomain σ)) {n : ℕ}
    (pos : 0 < n) : ∃ t ≥ 0, (∀ σ, ∀ v ∈ X.chartDomain σ, ‖φ (X.jet v σ)‖ ≤ t ^ n) ∧
      ∃ σ, ∃ v ∈ X.chartDomain σ, ∃ k, ‖φ (X.jet v σ) k‖ = t ^ n := by
  obtain ⟨v₁, -⟩ := X.exists_avoidsFermatCurve (X.deriv_div_ne_zero 0 1 (by simp))
  obtain ⟨σ₁, mem₁⟩ := X.exists_mem_chartDomain v₁
  obtain ⟨⟨σ, k⟩, v, mem, largest⟩ := exists_max_of_mem_analyticOn (ι := Perm (Fin 4) × Fin 4)
    (X.isUnionOfAffinoids_chartDomain ·.1) (fun p ↦ analytic p.1 p.2) ⟨(σ₁, 0), v₁, mem₁⟩
  obtain ⟨t, nonneg, root⟩ : ∃ t ≥ 0, ‖φ (X.jet v σ) k‖ = t ^ n :=
    ⟨_, by positivity, (Real.rpow_inv_natCast_pow (norm_nonneg _) pos.ne').symm⟩
  refine ⟨t, nonneg, fun τ w hw ↦ ?_, σ, v, mem, k, root⟩
  exact (pi_norm_le_iff_of_nonempty _).2 fun j ↦ (largest (τ, j) w hw).trans_eq root

variable [Fact (‖(2 : Ω)‖ < 1)] {t : ℝ}
  (bound : ∀ σ, ∀ v ∈ X.chartDomain σ, (X.jet v σ).IsBoundedBy t)
include bound

/-- **The plane coefficients reduce to constants.** Let `K` and `Ω` be algebraically closed, and let
`Ω` have a Gauss point over `K`. Let `|E| ≤ t²` and `|H| ≤ t⁷` in all charts. Then there is a
constant for each coordinate such that, at all points of the domain of a chart `σ`, the plane
coefficient `Eᵢ` differs by less than `t²` from the constant of the coordinate `σ i`. -/
theorem exists_congruentAtScale_planeCoeff : ∃ c : Fin 4 → K, ∀ σ, ∀ v ∈ X.chartDomain σ, ∀ i,
    CongruentAtScale (t ^ 2) (algebraMap K Ω (c (σ i))) ((X.jet v σ).planeCoeff i) := by
  have constant (k) : ∃ c : K, ∀ σ, ∀ v ∈ X.chartDomain σ,
      CongruentAtScale (t ^ 2) (algebraMap K Ω c) ((X.jet v σ).planeCoeff (σ.symm k)) :=
    exists_congr_const_of_mem_analyticOn X.isUnionOfAffinoids_chartDomain
      (X.planeCoeff_mem_analyticOn · _)
      X.exists_mem_chartDomain fun σ τ v hσ hτ ↦
      congruentAtScale_planeCoeff hτ hσ (bound τ v hτ) (bound σ v hσ) (by simp)
  choose c close using constant
  exact ⟨c, fun σ v hv i ↦ by simpa using close (σ i) σ v hv⟩

/-- **The forms of weight seven reduce to constants**, for `K` and `Ω` as before, if `|E| < t²` and
`|H| ≤ t⁷` in all charts: there is a constant for each splitting of the four indices into two pairs
such that, in each chart `σ`, the form `Hᵢ` differs by less than `t⁷` from the constant of the
splitting that pairs `σ i` with `σ 3`. -/
theorem exists_congruentAtScale_weightSevenForm
    (small : ∀ σ, ∀ v ∈ X.chartDomain σ, ‖(X.jet v σ).planeCoeff‖ < t ^ 2) :
    ∃ c : Fin 4 → K, ∀ σ, ∀ v ∈ X.chartDomain σ, ∀ i, CongruentAtScale (t ^ 7)
      (algebraMap K Ω (c (pairing (σ i) (σ 3)))) ((X.jet v σ).weightSevenForm i) := by
  have constant (a) : ∃ c : K, ∀ σ, ∀ v ∈ X.chartDomain σ, CongruentAtScale (t ^ 7)
      (algebraMap K Ω c) ((X.jet v σ).weightSevenForm (σ.symm (partner a (σ 3)))) :=
    exists_congr_const_of_mem_analyticOn X.isUnionOfAffinoids_chartDomain
      (X.weightSevenForm_mem_analyticOn · _) X.exists_mem_chartDomain fun σ τ v hσ hτ ↦
      congruentAtScale_weightSevenForm hτ hσ (bound τ v hτ) (bound σ v hσ) (small τ v hτ)
        (small σ v hσ) (by simp)
  choose c close using constant
  exact ⟨c, fun σ v hv i ↦ by simpa using close (pairing (σ i) (σ 3)) σ v hv⟩

end FermatSeptic.CurveWithTwoDerivatives

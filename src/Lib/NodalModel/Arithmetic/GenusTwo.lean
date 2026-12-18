import Lib.Curve.SmoothAffine
import Lib.Curve.LowGenus.Fermat
import Lib.NodalModel.Stable
import Lib.NodalModel.MonicPlane

/-!
# A stable curve of genus at least two over the integers

This file gives an example which shows that the hypotheses of `Theorems.bogomolov_miyaoka_yau` can
be met: some curve of genus at least two over `ℚ` has a stable model over `ℤ` (`exists_isStable`).
Stable means that the model is proper with nodal fibres and has an ample dualising sheaf.

The curve is `v² + (x² + x) v = x⁵ + x` (`exampleEquation`), with function field `K`. The equation
is unchanged by `(x, v) ↦ (1 / x, v / x³)`. The model is the closure of `(1 : x : x² : x³ : v)` in
projective space over `ℤ`; it is covered by the charts `ℤ[x, v]` and `ℤ[1 / x, v / x³]`. An explicit
Bézout identity over `ℤ` shows that the singular points of their fibres are nodes. With
`y = 2 v + x² + x`, each of the forms `dx / y` and `x dx / y` generates the dualising sheaf on one
chart and vanishes off it. So this sheaf is ample.
-/

open CategoryTheory AlgebraicGeometry Polynomial NumberField Curve FunctionField NodalModel
open scoped Polynomial.Bivariate

noncomputable section

namespace Curve.GenusTwo

/-! ### The equation -/

/-- The polynomial `v² + (x² + x) v - (x⁵ + x)` that defines the example curve, over a ring `R`. -/
def exampleEquation (R : Type) [CommRing R] : R[X][Y] :=
  Y ^ 2 + C (X ^ 2 + X) * Y - C (X ^ 5 + X)

theorem map_exampleEquation {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (exampleEquation R).map (mapRingHom φ) = exampleEquation S := by
  simp [exampleEquation]

theorem isMonicOfDegree_exampleEquation (k : Type) [Field k] :
    (exampleEquation k).IsMonicOfDegree 2 := by
  unfold exampleEquation
  exact ⟨by compute_degree!, by monicity!⟩

/-- The example equation is irreducible over every field, by Eisenstein's criterion at `x`. -/
theorem irreducible_exampleEquation (k : Type) [Field k] : Irreducible (exampleEquation k) := by
  obtain ⟨degree, monic⟩ := isMonicOfDegree_exampleEquation k
  have prime := (Ideal.span_singleton_prime X_ne_zero).2 (prime_X (R := k))
  refine (monic.isEisensteinAt_of_mem_of_notMem prime.ne_top (fun {n} hn ↦ ?_) ?_).irreducible
    prime monic.isPrimitive (by omega)
  · -- The lower coefficients `-(x⁵ + x)` and `x² + x` are multiples of `x`.
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals simp [exampleEquation, Ideal.mem_span_singleton, X_dvd_iff, coeff_C, -map_pow]
  · -- The first is not a multiple of `x²`.
    simpa [exampleEquation, Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff,
      -map_pow] using ⟨1, by simp⟩

/-- The discriminant `(x² + x)² + 4 (x⁵ + x)` of the example equation as a quadratic in `v`. On the
curve it equals `y²`, where `y = 2 v + x² + x`. -/
def exampleDiscriminant : ℚ[X] := (X ^ 2 + X) ^ 2 + 4 * (X ^ 5 + X)

theorem separable_exampleDiscriminant : exampleDiscriminant.Separable := by
  -- The quintic and its derivative have no common complex root.
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).2 fun r ↦ ?_
  simp [exampleDiscriminant, map_ofNat, derivative_pow]
  grind

theorem natDegree_exampleDiscriminant : exampleDiscriminant.natDegree = 5 := by
  unfold exampleDiscriminant
  compute_degree!

/-! ### The two charts -/

section Example

variable {K : Type} [Field K] [Algebra ℚ K] {x v : K}
  (R : Type) [CommRing R] [Algebra R K]

omit [Algebra ℚ K] in
/-- Let `ρ = (1 : x : x² : x³ : v)` be a point of projective space over `K`. On the standard chart
number `j` its closure over `R` has the ring `chart R ρ j = R[ρ i / ρ j : i]`. For the coordinate
`1` this is `R[x, v]`, and for the coordinate `x³` it is `R[1 / x, v / x³]`. -/
theorem chart_eq_adjoin (hx : x ≠ 0) :
    chart R ![1, x, x ^ 2, x ^ 3, v] 0 = Algebra.adjoin R {x, v} ∧
      chart R ![1, x, x ^ 2, x ^ 3, v] 3 = Algebra.adjoin R {x⁻¹, v / x ^ 3} := by
  -- In both cases the ratios are `1`, `t`, `t²`, `t³`, `w`, where `t` and `w` are the generators.
  have first : x / x ^ 3 = x⁻¹ ^ 2 := by field
  have second : x ^ 2 / x ^ 3 = x⁻¹ := by field
  constructor
  all_goals
    -- An algebra `A` contains all five ratios if and only if it contains `t` and `w`.
    refine eq_of_forall_ge_iff fun A ↦ ?_
    rw [chart_le_iff, Algebra.adjoin_le_iff]
    simp +contextual [Fin.forall_fin_succ, Set.insert_subset_iff, first, second, hx, ← inv_pow,
      pow_mem, iff_def]

variable (h : IsMonicPlaneModel (exampleEquation ℚ) x v)
include h

/-- The coordinates `x`, `v` satisfy the example equation. -/
theorem sq_add_mul_eq : v ^ 2 + (x ^ 2 + x) * v = x ^ 5 + x := by
  simpa [exampleEquation, sub_eq_zero] using h.aevalAeval_eq_zero

/-- The partial derivative of the equation with respect to `v` is `y = 2 v + x² + x`. So the form of
the plane model is `dx / y`. -/
theorem derivY_eq : h.derivY = 2 * v + (x ^ 2 + x) := by
  simp [exampleEquation, derivative_pow]

/-- The function `y = 2 v + x² + x` is a square root of the discriminant. -/
theorem sq_eq_aeval : h.derivY ^ 2 = aeval x exampleDiscriminant := by
  simp [derivY_eq h, exampleDiscriminant, map_ofNat]
  linear_combination 4 * sq_add_mul_eq h

/-- **The symmetry of the equation.** Let `x`, `v` generate `K` over `ℚ`, with `x` transcendental,
and satisfy the example equation (`IsMonicPlaneModel`). Then the coordinates `1 / x`, `v / x³` at
infinity also generate `K` and satisfy this equation. -/
theorem isMonicPlaneModel_exampleEquation_inv :
    IsMonicPlaneModel (exampleEquation ℚ) x⁻¹ (v / x ^ 3) := by
  have hx := h.transcendental.ne_zero
  have generates : IntermediateField.adjoin ℚ {x, v} ≤ .adjoin ℚ {x⁻¹, v / x ^ 3} :=
    le_of_forall_ge fun E ↦ by
    simp only [IntermediateField.adjoin_le_iff, Set.pair_subset_iff, SetLike.mem_coe, inv_mem_iff]
    exact fun ⟨x_mem, mem⟩ ↦ ⟨x_mem, by simpa [hx] using mul_mem mem (pow_mem x_mem 3)⟩
  have root : aevalAeval x⁻¹ (v / x ^ 3) (exampleEquation ℚ) = 0 := by
    simp [exampleEquation]
    field_simp
    linear_combination sq_add_mul_eq h
  exact { h with
    transcendental := IsAlgebraic.inv_iff.not.2 h.transcendental
    aeval_eq_zero := by rwa [Bivariate.aeval_equivMvPolynomial]
    adjoin_eq_top := eq_top_mono generates h.adjoin_eq_top }

/-- The form of the plane model at infinity is `-x dx / y`. -/
theorem formRatio_form_inv :
    formRatio (isMonicPlaneModel_exampleEquation_inv h).form h.form = -x := by
  suffices eq : (isMonicPlaneModel_exampleEquation_inv h).form = -x • h.form by
    rw [eq, formRatio_smul_self h.form_ne_zero]
  simp only [IsMonicPlaneModel.form, derivY_eq, diff, Derivation.leibniz_inv]
  match_scalars
  field [h.transcendental.ne_zero]

/-- For a subring `R` of `ℚ`, the affine curve `v² + (x² + x) v = x⁵ + x` with the ring `R[x, v]`
has at worst nodes over `R` (`IsNodal`), and `dx / y` generates its dualising sheaf: the Jacobian
derivation `δ` of the equation satisfies `da = δ a • dx / y`, where `y = 2 v + x² + x`. -/
theorem exists_isNodal_exampleChart [Algebra R ℚ] [FaithfulSMul R ℚ]
    [IsScalarTower R ℚ K] : ∃ δ : Derivation R (Algebra.adjoin R {x, v}) _,
      IsNodal δ ∧ ∀ a, diff ℚ a.1 = (δ a).1 • h.form := by
  -- Let `G` be the equation, `H` its Hessian and `s` the discriminant. On the curve `s = G_Y²`,
  -- `s' = (4 x + 2) G_Y - 4 G_X` and `s'' = 4 G_Y - 2 H`. Over `ℤ` there is a Bézout identity
  -- `a s + b s' / 2 + c s'' / 2 = 1`, so `G_X`, `G_Y` and `H` generate the unit ideal.
  let x' : Algebra.adjoin R {x, v} := ⟨x, Algebra.subset_adjoin (.inl rfl)⟩
  let v' : Algebra.adjoin R {x, v} := ⟨v, Algebra.subset_adjoin (.inr rfl)⟩
  let a := 120 * x' + 850
  let b := -76 * x' ^ 2 - 1805 * x' - 17
  let c := 7 * x' ^ 3 + 366 * x' ^ 2 + 17 * x' + 35
  -- Substituting for `s`, `s'` and `s''` gives the coefficients of `G_X`, `G_Y` and `H`.
  let α := -2 * b
  let β := a * (2 * v' + x' ^ 2 + x') + b * (2 * x' + 1) + 2 * c
  let γ := -c
  have bezout : α * aevalAeval x v (Bivariate.derivX (exampleEquation ℚ)) + β * h.derivY +
      γ * h.hessian = 1 := by
    -- On expanding, the two sides differ by the multiple `4 a G` of the equation.
    have numeral (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Algebra.adjoin R {x, v}).1 = ofNat(n) := rfl
    simp [α, β, γ, a, b, c, x', v', numeral, hessian_bivariate, exampleEquation, derivative_pow,
      -Nat.cast_ofNat]
    linear_combination 4 * (120 * x + 850) * sq_add_mul_eq h
  exact h.exists_isNodal ⟨exampleEquation R, map_exampleEquation _⟩ one_ne_zero (by simp)
    (one_mem _) α β γ bezout

/-- A valuation ring of `K` that contains `x` contains both coordinates, since `v` is integral over
`ℤ[x]`. -/
theorem pair_subset_of_mem {W : ValuationSubring K} (hx : x ∈ W) : {x, v} ⊆ (W : Set K) :=
  have integral : Algebra.adjoin ℤ {x, v} ≤ integralOver ℤ {x} :=
    h.adjoin_le_integralOver ⟨exampleEquation ℤ, map_exampleEquation _⟩
  (Algebra.adjoin_le_iff.1 integral).trans (W.integralOver_subset (intCast_mem W) (by simpa))

/-- The affine curve `v² + (x² + x) v = x⁵ + x` over `ℚ`, with the ring `ℚ[x, v]`, is smooth. -/
theorem smooth_adjoin_of_exampleEquation : Algebra.Smooth ℚ (Algebra.adjoin ℚ {x, v}) := by
  -- By the Jacobian criterion the values of `δ = y d / dx` must generate the unit ideal. The
  -- discriminant `s` is `(δ x)²`, so `s' = 2 δ (δ x)`, and these two are coprime.
  obtain ⟨δ, nodal, diff_eq⟩ := exists_isNodal_exampleChart ℚ h
  let x' : Algebra.adjoin ℚ {x, v} := ⟨x, Algebra.subset_adjoin (by simp)⟩
  have δ_x : (δ x').1 = h.derivY :=
    smul_left_injective K h.form_ne_zero ((diff_eq x').symm.trans h.derivY_smul_form.symm)
  have ne : δ x' ≠ 0 := fun zero ↦ h.derivY_ne_zero (δ_x.symm.trans congr($zero))
  have sq_eq : aeval x' exampleDiscriminant = δ x' ^ 2 :=
    Subtype.ext (by simp [δ_x, ← sq_eq_aeval h, x'])
  have derivative_eq : aeval x' exampleDiscriminant.derivative = 2 * δ (δ x') :=
    mul_right_cancel₀ ne (by simpa [mul_assoc, mul_comm (δ x')] using congr(δ $sq_eq))
  obtain ⟨a, b, bezout⟩ : IsCoprime (δ x' ^ 2) (2 * δ (δ x')) := by
    rw [← sq_eq, ← derivative_eq]
    exact IsCoprime.map separable_exampleDiscriminant (aeval x').toRingHom
  rw [nodal.smooth_iff, Ideal.eq_top_iff_one, ← bezout]
  simp [sq, ← mul_assoc, add_mem, Ideal.mul_mem_left, Ideal.mem_span_range_self]

/-- Each valuation ring `W` that contains `ℚ[x]` is a local ring of the smooth affine curve
`ℚ[x, v]`: it is the localisation (`localAt`) of this ring at the centre of `W`. -/
theorem coe_localAt_exampleChart {W : ValuationSubring K} (hW : W.IsOver ℚ) (hx : x ∈ W) :
    (localAt (Algebra.adjoin ℚ {x, v}) W : Set K) = W :=
  have := h.isFunctionField
  have := smooth_adjoin_of_exampleEquation h
  have : IsFractionRing (Algebra.adjoin ℚ {x, v}) K :=
    Subalgebra.isFractionRing_of_adjoin_eq_top h.adjoin_eq_top Algebra.subset_adjoin
  (dominates_localAt ((adjoin_subset_iff hW).2 (pair_subset_of_mem h hx))).coe_eq_of_formallySmooth

/-- On a separated model of `K`, an affine open set with the ring `R[x, v]` is the set of all points
where `x` is regular. -/
theorem mem_iff_mem_stalk {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of R)} [IsSeparated f]
    {η : Spec (.of K) ⟶ 𝒳} {model : IsModel f η} {U : 𝒳.Opens}
    (hU : model.IsAffineChart U (Algebra.adjoin R {x, v})) (y : 𝒳) : y ∈ U ↔ x ∈ model.stalk y := by
  refine ⟨fun mem ↦ hU.le_stalk mem (Algebra.subset_adjoin (.inl rfl)), fun regular ↦ ?_⟩
  -- A valuation ring with the centre `y` contains `x`, hence the ring of the chart.
  obtain ⟨W, centre⟩ := model.exists_isCentre y
  exact hU.mem_of_subset centre <|
    pair_subset_of_mem h ((model.dominates_stalk centre).subset regular)

end Example

/-! ### The model -/

open Bivariate in
/-- The equation `v² + (x² + x) v = x⁵ + x` is a monic plane model of the function field of a smooth
projective curve over `ℚ`. -/
theorem exists_smoothCurve_exampleEquation :
    ∃ (C : SmoothCurve ℚ) (x v : C.field), IsMonicPlaneModel (exampleEquation ℚ) x v := by
  -- The equation stays irreducible over larger fields, so `ℚ` is the field of constants.
  obtain ⟨degree, monic⟩ := isMonicOfDegree_exampleEquation ℚ
  obtain ⟨K, _, _, x, v, plane⟩ := exists_isPlaneModel_of_irreducible
    ((irreducible_exampleEquation ℚ).map (equivMvPolynomial ℚ))
    (by simp [degreeOf_one_equivMvPolynomial, degree])
  have := plane.isFunctionField
  have : IsIntegrallyClosedIn ℚ K := plane.isIntegrallyClosedIn_of_irreducible_map <| by
    rw [← equivMvPolynomial_map, map_exampleEquation]
    exact (irreducible_exampleEquation _).map _
  obtain ⟨C, ⟨e⟩⟩ := exists_smoothCurve ℚ K
  exact ⟨C, e x, e v, plane.map e, monic⟩

/-- **A stable curve over the integers.** There is a smooth projective curve of genus at least two
over `ℚ` that has a stable model over `ℤ`. -/
theorem exists_isStable : ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ)))
    (i : C.X ⟶ 𝒳), 2 ≤ C.genus ∧ IsStable C f i := by
  -- Take the smooth curve of the equation, with its two plane models.
  obtain ⟨C, x, v, h⟩ := exists_smoothCurve_exampleEquation
  have h' := isMonicPlaneModel_exampleEquation_inv h
  have hx : x ≠ 0 := h.transcendental.ne_zero
  -- Over `ℚ` both are smooth, so the monomials embed the curve. Take its closure over `R = ℤ`.
  let R := 𝓞 ℚ
  obtain ⟨𝒳, f, i, model, U, fibre, _, _, isChart⟩ :=
    C.exists_proper_model_chart R (ρ := ![1, x, x ^ 2, x ^ 3, v]) fun W hW ↦ by
      obtain ⟨finite, infinite⟩ := chart_eq_adjoin (v := v) ℚ hx
      obtain mem | mem := W.mem_or_inv_mem x
      · exact ⟨0, one_ne_zero, finite ▸ coe_localAt_exampleChart h hW mem⟩
      · exact ⟨3, pow_ne_zero 3 hx, infinite ▸ coe_localAt_exampleChart h' hW mem⟩
  have hU : model.IsAffineChart (U 0) (Algebra.adjoin R {x, v}) :=
    (chart_eq_adjoin R hx).1 ▸ isChart 0 one_ne_zero
  have hU' : model.IsAffineChart (U 3) (Algebra.adjoin R {x⁻¹, v / x ^ 3}) :=
    (chart_eq_adjoin R hx).2 ▸ isChart 3 (pow_ne_zero 3 hx)
  -- These two charts cover it, because a valuation ring contains `x` or `1 / x`.
  have covered (y) : y ∈ U 0 ∨ y ∈ U 3 := by
    obtain ⟨W, centre⟩ := model.exists_isCentre y
    exact (W.mem_or_inv_mem x).imp (fun mem ↦ hU.mem_of_subset centre (pair_subset_of_mem h mem))
      fun mem ↦ hU'.mem_of_subset centre (pair_subset_of_mem h' mem)
  -- Both are nodal, and the forms of the plane models generate the dualising sheaf.
  obtain ⟨δ, nodal, dual⟩ := exists_isNodal_exampleChart R h
  obtain ⟨δ', nodal', dual'⟩ := exists_isNodal_exampleChart R h'
  have nodalModel : IsModel C f i := .of_isNodal fibre fun y ↦ by
    obtain hy | hy := covered y
    · exact ⟨hU.toAffineChart, δ, hU.range_fromSpec.ge hy, nodal⟩
    · exact ⟨hU'.toAffineChart, δ', hU'.range_fromSpec.ge hy, nodal'⟩
  -- The ratio of the generators is `-x`. The charts are the sets where `x` and `1 / x` are regular.
  have ratio : formRatio h'.form h.form = -x := formRatio_form_inv h
  have finite (y) : y ∈ U 0 ↔ formRatio h'.form h.form ∈ model.stalk y := by
    rw [ratio, neg_mem_iff, mem_iff_mem_stalk R h hU]
  have infinite (y) : y ∈ U 3 ↔ formRatio h.form h'.form ∈ model.stalk y := by
    rw [← inv_formRatio h'.form_ne_zero h.form_ne_zero, ratio, inv_neg, neg_mem_iff,
      mem_iff_mem_stalk R h' hU']
  have stable : IsStable C f i := nodalModel.isStable_of_mem_iff
    ⟨U 0, _, hU, _, δ, nodal, dual⟩ ⟨U 3, _, hU', _, δ', nodal', dual'⟩ covered finite infinite
  -- The genus is at least two, as `y²` is a separable quintic in `x`.
  have genus_ge : 2 ≤ genus ℚ C.field := two_le_genus_of_pow_eq_aeval (N := 1)
    h.transcendental.diff_ne_zero separable_exampleDiscriminant
    (by simp [natDegree_exampleDiscriminant]) (sq_eq_aeval h)
  exact ⟨C, 𝒳, f, i, genus_ge.trans_eq C.genus_eq_genus_field.symm, stable⟩

end Curve.GenusTwo


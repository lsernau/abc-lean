import Lib.Modular.Functions.OverValuationRing
import Lib.Modular.Functions.TorsionReduction
import Lib.Valuation.LocalAt

/-!
# The modular function `λ`

This file studies Legendre's function `λ = (e₃ - e₁) / (e₂ - e₁)` on `ℍ`, where the `eᵢ` are the
values of `℘ / (2 π) ^ 2` at the points of order two (`torsionValue`). Vieta's formulas express `E₄`
and `E₆` by the `eᵢ` (`vieta_torsionValue_two`), and `Δ = 16 ∏ (eᵢ - eⱼ)²`. So the invariant `j` is
a rational function of `λ` (`legendreJ_modularLambda`), and `λ` classifies the orbits of `Γ(2)`
(`modularLambda_eq_iff`).

In even level `N` the function `12 ^ 12 λ` is defined over `ℤ` on the canonical model of `Y(N)`
(`exists_apply_eq_mul_modularLambda`). At a valuation ring that contains `j τ` and in which `6` is a
unit, the points of order two have distinct reductions, so `λ` and `λ - 1` are units
(`valuation_modularLambda`). The function `λ` is the local parameter of
`Lib.Modular.Functions.LocalIntersection`.

Reference: Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009, III.1.
-/

open UpperHalfPlane ModularForm Matrix Real PeriodPair SetLike
open scoped MatrixGroups CongruenceSubgroup

namespace Modular

/-! ### The function `λ` -/

local notation "e₁" => torsionValue 2 ![1, 0]
local notation "e₂" => torsionValue 2 ![0, 1]
local notation "e₃" => torsionValue 2 ![1, 1]

/-- Legendre's modular function `λ = (e₃ - e₁) / (e₂ - e₁)` of level two, where `e₁`, `e₂`, `e₃` are
the values of `℘ / (2 π) ^ 2` at `1 / 2`, `τ / 2`, `(1 + τ) / 2`. With this order of the `eᵢ` the
classical function `θ₂⁴ / θ₃⁴`, which vanishes at `∞`, is `1 - λ`. -/
noncomputable def modularLambda (τ : ℍ) : ℂ := (e₃ τ - e₁ τ) / (e₂ τ - e₁ τ)

/-- The `j`-invariant of the Legendre curve `y² = x (x - 1) (x - l)`, as a rational function of
`l`. At `l = 0` and `l = 1` the value is `0`, by division by zero. -/
def legendreJ {K : Type*} [Field K] (l : K) : K := 256 * (l ^ 2 - l + 1) ^ 3 / (l * (l - 1)) ^ 2

theorem map_legendreJ {K L F : Type*} [Field K] [Field L] [FunLike F K L] [RingHomClass F K L]
    (f : F) (l : K) : f (legendreJ l) = legendreJ (f l) := by
  simp [legendreJ, map_ofNat]

variable {N : ℕ} {τ τ' : ℍ} {O : ValuationSubring ℂ}

/-! ### The invariants as functions of `λ` -/

/-- The values `e₁`, `e₂`, `e₃` are distinct. -/
theorem torsionValue_two_sub_ne_zero (τ : ℍ) :
    e₂ τ - e₁ τ ≠ 0 ∧ e₃ τ - e₁ τ ≠ 0 ∧ e₃ τ - e₂ τ ≠ 0 := by
  simp (disch := decide) [sub_eq_zero, torsionValue_eq_iff]

open WeierstrassCurve in
/-- **Vieta's formulas** for the cubic `864 x³ - 18 E₄ x - E₆`, whose roots are the `eᵢ`. -/
theorem vieta_torsionValue_two (τ : ℍ) : e₁ τ + e₂ τ + e₃ τ = 0 ∧
    E₄ τ = -48 * (e₁ τ * e₂ τ + e₁ τ * e₃ τ + e₂ τ * e₃ τ) ∧
    E₆ τ = 864 * (e₁ τ * e₂ τ * e₃ τ) := by
  -- The abscissa of a point of order two is a root of the cubic.
  have root (a) (ha : a ≠ 0 := by decide) :
      864 * torsionValue 2 a τ ^ 3 = 18 * E₄ τ * torsionValue 2 a τ + E₆ τ := by
    obtain ⟨e, -, abscissa⟩ := exists_isTorsionBasis (one_smul _ (weierstrassCurve τ)) 2
    obtain ⟨y, hy, point⟩ := abscissa a ha
    have isRoot := Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hy <| by
      rw [← point, ← map_add, CharTwo.add_self_eq_zero, map_zero]
    rw [Polynomial.IsRoot, eval_toPoly_twoTorsionPolynomial] at isRoot
    simp only [weierstrassCurve, b₂, b₄, b₆, VariableChange.one_def, Units.val_one] at isRoot
    linear_combination 216 * isRoot
  -- The three roots are distinct, so they determine the coefficients.
  grind only [torsionValue_two_sub_ne_zero τ, root ![1, 0], root ![0, 1], root ![1, 1]]

/-- The discriminant form by the roots of the cubic: `Δ = 16 ∏ (eᵢ - eⱼ)²`, over `i < j`. -/
theorem discriminant_eq_prod_sub_sq (τ : ℍ) :
    discriminant τ = 16 * ((e₂ τ - e₁ τ) * (e₃ τ - e₁ τ) * (e₃ τ - e₂ τ)) ^ 2 := by
  obtain ⟨sum, h₄, h₆⟩ := vieta_torsionValue_two τ
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, h₄, h₆, eq_neg_of_add_eq_zero_right sum]
  ring

/-- One has `λ - 1 = (e₃ - e₂) / (e₂ - e₁)`. -/
theorem modularLambda_sub_one (τ : ℍ) : modularLambda τ - 1 = (e₃ τ - e₂ τ) / (e₂ τ - e₁ τ) := by
  rw [modularLambda, div_sub_one (torsionValue_two_sub_ne_zero τ).1, sub_sub_sub_cancel_right]

/-- The function `λ` omits the values `0` and `1`, as the `eᵢ` are distinct. -/
theorem modularLambda_ne_zero (τ : ℍ) : modularLambda τ ≠ 0 ∧ modularLambda τ - 1 ≠ 0 := by
  rw [modularLambda_sub_one, modularLambda]
  simp [torsionValue_two_sub_ne_zero]

/-- The formula `j = 256 (λ² - λ + 1)³ / (λ (λ - 1))²`. -/
theorem legendreJ_modularLambda (τ : ℍ) : legendreJ (modularLambda τ) = jInvariant τ := by
  -- Write both sides in the `eᵢ`, clear denominators and eliminate `e₃ = -(e₁ + e₂)`.
  obtain ⟨sum, h₄, -⟩ := vieta_torsionValue_two τ
  rw [legendreJ, modularLambda_sub_one, modularLambda, jInvariant, h₄, discriminant_eq_prod_sub_sq]
  field_simp [torsionValue_two_sub_ne_zero τ]
  rw [eq_neg_of_add_eq_zero_right sum]
  ring

/-- **The function `λ` classifies the orbits of `Γ(2)`.** -/
theorem modularLambda_eq_iff : modularLambda τ = modularLambda τ' ↔ ∃ g ∈ Γ(2), g • τ = τ' := by
  constructor
  · -- Let `c ^ 2` be the ratio of the two values of `e₂ - e₁`. Then the `eᵢ` differ by `c ^ 2`, and
    -- by Vieta's formulas `E₄`, `E₆` differ by `c` to their weights. So `τ' = g τ` with the
    -- automorphy factor `c`.
    intro eq
    obtain ⟨sum, E₄_eq, E₆_eq⟩ := vieta_torsionValue_two τ
    obtain ⟨sum', E₄_eq', E₆_eq'⟩ := vieta_torsionValue_two τ'
    have ne := (torsionValue_two_sub_ne_zero τ).1
    have ne' := (torsionValue_two_sub_ne_zero τ').1
    obtain ⟨c, second⟩ : ∃ c, e₂ τ' - e₁ τ' = c ^ 2 * (e₂ τ - e₁ τ) :=
      (IsAlgClosed.exists_pow_nat_eq _ two_pos).imp fun _ h => (div_eq_iff ne).1 h.symm
    -- Multiply by `λ τ' = λ τ`, since `e₃ - e₁ = λ (e₂ - e₁)`.
    have third : e₃ τ' - e₁ τ' = c ^ 2 * (e₃ τ - e₁ τ) := by grind [modularLambda]
    have scales (a) : torsionValue 2 a τ' = c ^ 2 * torsionValue 2 a τ := by
      obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = ![1, 0] ∨ a = ![0, 1] ∨ a = ![1, 1] := by
        decide +revert
      · simp
      -- The three numbers `eᵢ τ' - c ^ 2 * eᵢ τ` are equal and have sum zero, so they vanish.
      all_goals grind only
    obtain ⟨h₄, h₆⟩ : c ^ 4 * E₄ τ = E₄ τ' ∧ c ^ 6 * E₆ τ = E₆ τ' := by
      simp only [E₄_eq, E₄_eq', E₆_eq, E₆_eq', scales]
      constructor <;> ring
    obtain ⟨g, rfl, rfl⟩ := exists_smul_eq_and_denom_eq h₄ h₆
    -- The `eᵢ` are distinct, so `g` fixes each point of order two up to sign. So `g ≡ ± 1 ≡ 1`.
    have sign : reduce 2 g * 1 = 1 ∨ reduce 2 g * 1 = -1 :=
      eq_or_eq_neg_of_mulVec (mul_mulVec_eq_zero_iff · _ 1 (isUnit_reduce 2 g)) fun a ne ne' =>
        (torsionValue_eq_iff (τ := g • τ) ne ne').1
          (by rw [mul_one, one_mulVec, torsionValue_smul, scales])
    exact ⟨g, mem_Gamma_iff_reduce.2 (by simpa [CharTwo.neg_eq] using sign), rfl⟩
  · -- An element of `Γ(2)` multiplies all `eᵢ` by the same factor.
    rintro ⟨g, hg, rfl⟩
    have law (a) : torsionValue 2 a (g • τ) = denom g τ ^ 2 * torsionValue 2 a τ := by
      rw [← torsionValue_smul, mem_Gamma_iff_reduce.1 hg, one_mulVec]
    simp only [modularLambda, law, ← mul_sub]
    exact (mul_div_mul_left _ _ (pow_ne_zero 2 (denom_ne_zero g τ))).symm

/-! ### Integrality -/

/-- In every even level `N`, the function `12 ^ 12 λ` is defined over `ℤ`: it is `f 1` for an
arithmetic modular function `f`, which is a family indexed by the matrices modulo `N`. The factor
clears the denominators `12 ^ 2` of six values of `℘` at points of order two. -/
theorem exists_apply_eq_mul_modularLambda [NeZero N] (even : 2 ∣ N) :
    ∃ f ∈ arithmeticForms N 0, ∀ τ, f 1 τ = 12 ^ 12 * modularLambda τ := by
  -- Since `Δ = 16 ∏ (eᵢ - eⱼ)²`, the form `λ Δ` is `16 (e₂ - e₁) (e₃ - e₁)³ (e₃ - e₂)²`, which is
  -- arithmetic of level two up to the factor `12 ^ 12`. Divide it by `Δ` and raise the level.
  let d (a b : Fin 2 → ZMod 2) := torsionForm a - torsionForm b
  have power (a b) (n : ℕ) : d a b ^ n ∈ arithmeticForms 2 (n • 2) :=
    pow_mem_graded n
      (sub_mem (torsionForm_mem_arithmeticForms _) (torsionForm_mem_arithmeticForms _))
  let F := 16 • (d ![0, 1] ![1, 0] ^ 1 * d ![1, 1] ![1, 0] ^ 3 * d ![1, 1] ![0, 1] ^ 2)
  have form : F ∈ arithmeticForms 2 (1 • 2 + 3 • 2 + 2 • 2) :=
    nsmul_mem (mul_mem_graded (mul_mem_graded (power ..) (power ..)) (power ..)) 16
  have formula (τ) : F 1 τ = 12 ^ 12 * modularLambda τ * discriminant τ := by
    -- Unfolded, this is `16 u v³ w² = (v / u) * 16 (u v w)²` for the three differences `u`, `v`,
    -- `w`.
    simp [F, d, modularLambda, discriminant_eq_prod_sub_sq, map_ofNat, -mulVec_fin_two]
    field [(torsionValue_two_sub_ne_zero τ).1]
  obtain ⟨f, hf, f_eq⟩ := form.exists_apply_eq_mul_div 0 0 1 rfl
  obtain ⟨f', hf', f'_eq⟩ := hf.exists_of_dvd even
  exact ⟨f', hf', fun τ => by simp [f'_eq, map_one, f_eq, formula, discriminant_ne_zero]⟩

/-- If `N` is even and `6 N` is a unit of `O`, then `λ` is a modular function of level `N` over
`O`. -/
theorem modularLambda_mem_modularFunctions [NeZero N] (even : 2 ∣ N)
    (hN : O.valuation (6 * N) = 1) : modularLambda ∈ modularFunctions N O := by
  -- The function `12 ^ 12 λ` is over `O`, and the unit `12 ^ 12` cancels.
  obtain ⟨f, hf, f_eq⟩ := exists_apply_eq_mul_modularLambda even
  have unit : IsUnit (12 : O) :=
    (O.valuation_eq_one_iff _).2 (mod_cast valuation_six_mul_of_dvd hN even)
  have eq : (12 : O) ^ 12 • modularLambda = f 1 := (funext f_eq).symm
  rw [← Subalgebra.mem_toSubmodule, ← Submodule.smul_mem_iff_of_isUnit _ (unit.pow 12), eq]
  exact hf.mem_modularFunctions

/-- If `12` is a unit of `O` and `j τ ∈ O`, then `λ τ` and `λ τ - 1` are units of `O`: the Legendre
curve `y² = x (x - 1) (x - λ)` has good reduction. -/
theorem valuation_modularLambda (twelve : O.valuation 12 = 1) (hj : jInvariant τ ∈ O) :
    O.valuation (modularLambda τ) = 1 ∧ O.valuation (modularLambda τ - 1) = 1 := by
  -- The points of order two stay distinct modulo `O`, so their abscissae `κ eᵢ` differ by units,
  -- where `κ = 12 ^ 2 / η ^ 4`.
  let κ : ℂ := (6 * (2 : ℕ)) ^ 2 / η τ ^ 4
  have unit (a b) (ha : a ≠ 0) (hb : b ≠ 0) (distinct : ¬(a = b ∨ a = -b)) :
      O.valuation (κ * (torsionValue 2 a τ - torsionValue 2 b τ)) = 1 := by
    simpa only [κ, div_mul_eq_mul_div, O.valuation_eq_one_iff, AddSubgroupClass.coe_sub, abscissa,
      ← sub_div, ← mul_sub] using isUnit_abscissa_sub (mod_cast twelve) hj ha hb distinct
  -- Both numbers are quotients of two differences `eᵢ - eⱼ` with `i ≠ j`, so of two such units.
  have scale (x y : ℂ) : O.valuation (x / y) = O.valuation (κ * x) / O.valuation (κ * y) := by
    rw [← map_div₀, mul_div_mul_left _ _ (by simp [κ, eta_ne_zero τ.im_pos])]
  rw [modularLambda_sub_one, modularLambda]
  simp (disch := decide) only [scale, unit, div_one, and_self]

end Modular

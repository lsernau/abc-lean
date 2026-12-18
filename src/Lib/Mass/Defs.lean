import Lib.Curve.Extension.BranchSet

/-!
# The mass of a pluricanonical form

This file defines the `L^(2/n)` size of an `n`-fold differential on a complex curve. The curve is
given by its function field `F` over `ℂ`, its points are the places of `F`, and the differential is
written `φ (dt)ⁿ` with `φ, t ∈ F`. Its mass is the integral of `|φ (dt)ⁿ|^(2/n)` over the curve
(`mass`), defined as the integral over the `t`-line of the sum of `|φ|^(2/n)` over the fibre. The
mass quasinorm is the power `n/2` of twice the mass (`massQuasinorm`), as `|dt ∧ dt̄|` is twice
Lebesgue measure; multiplying the form by `c ∈ ℂ` multiplies it by `|c|` (`massQuasinorm_smul`).
`Lib.Mass.Parameter` shows that the mass does not depend on `t`, and `Lib.Mass.Scheme` writes it as
an integral over the complex points of a scheme.

Reference: Narasimhan, Simha, Manifolds with ample canonical class, Invent. Math. 5, 1968, as quoted
in Finski, Submultiplicative norms and filtrations on section rings, arXiv 2210.03039, (1.9).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The power `r / n` of `t ^ n` is `t ^ r`. -/
theorem ENNReal.pow_rpow_div_natCast {n : ℕ} (hn : n ≠ 0) (t : ℝ≥0∞) (r : ℝ) :
    (t ^ n) ^ (r / n) = t ^ r := by
  rw [← rpow_natCast_mul, mul_div_cancel₀ _ (mod_cast hn)]

namespace Curve

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- The mass of the form `φ (dt)ⁿ`: the integral of `|φ (dt)ⁿ|^(2/n)` over the curve, possibly
infinite. It is computed as the Lebesgue integral over `T ∈ ℂ` of the sum of `|φ(Q)|^(2/n)` over the
places `Q` with `t(Q) = T`. For `n = 1` it is the square of the `L²` norm of `φ dt`, up to
normalisation. -/
def mass (t : F) (n : ℕ) (φ : F) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' Q : fibre ℂ t T, ‖Q.1.value φ‖ₑ ^ (2 / n : ℝ)

/-- The `L^(2/n)` quasinorm of the form `φ (dt)ⁿ` for the measure `|dt ∧ dt̄|`, which is twice
Lebesgue measure: twice the mass, to the power `n/2`. An infinite mass is counted as zero. -/
def massQuasinorm (t : F) (n : ℕ) (φ : F) : ℝ := (2 * (mass t n φ).toReal) ^ (n / 2 : ℝ)

variable {t φ : F} {n : ℕ}

theorem massQuasinorm_nonneg : 0 ≤ massQuasinorm t n φ := Real.rpow_nonneg (by positivity) _

/-- Multiplying an `n`-fold differential by `c ∈ ℂ` multiplies its mass by `|c|^(2/n)`. -/
theorem mass_smul (c : ℂ) : mass t n (c • φ) = ‖c‖ₑ ^ (2 / n : ℝ) * mass t n φ := by
  rw [mass, mass, ← lintegral_const_mul' _ _ (by finiteness)]
  simp [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 / n), ENNReal.tsum_mul_left]

/-- Multiplying an `n`-fold differential by `c ∈ ℂ` multiplies its mass quasinorm by `|c|`. -/
theorem massQuasinorm_smul (c : ℂ) (hn : 0 < n) :
    massQuasinorm t n (c • φ) = ‖c‖ * massQuasinorm t n φ := by
  simp [massQuasinorm, mass_smul c, ← ENNReal.toReal_rpow, mul_left_comm (2 : ℝ), Real.mul_rpow,
    Real.rpow_nonneg, ← Real.rpow_mul, hn.ne']

/-- For almost every `T ∈ ℂ`, the function `φ` is regular at all places where `t` takes the value
`T`, since `φ` has finitely many poles. -/
theorem ae_forall_valuation_le_one [IsFunctionField ℂ F] (t φ : F) :
    ∀ᵐ T : ℂ, ∀ Q ∈ fibre ℂ t T, Q.1 φ ≤ 1 := by
  have finite_values : ((fun Q : Place ℂ F ↦ Q.value t) '' {Q | 1 < Q.1 φ}).Finite :=
    (finite_setOf_one_lt_valuation φ).image _
  filter_upwards [finite_values.countable.ae_notMem volume] with T hT Q hQ
  by_contra! pole
  exact hT ⟨Q, pole, fibre.value_eq hQ⟩

end Curve

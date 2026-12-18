import Lib.Curve.VectorField.TangentField
import Lib.Valuation.LocalAt

/-!
# Integral multiples of logarithmic forms

Let `K / F` be a field extension and `U` a valuation ring of `K`. A differential `θ ∈ Ω[K⁄F]` is an
integral multiple of a logarithmic form at `U` (`IsIntegralLogForm`) if `θ = c du / u` with `c ∈ U`
and `u ∈ K`; this imitates a pole of order at most one. It holds if `db = a θ` for some `a ≠ 0` that
divides `b` in `U` (`isIntegralLogForm_of_valuation_le`). The example is the node `x y = π` with the
dualising form `θ = dx / x`.

The criterion is applied to nodal charts (`Lib.NodalModel.BaseChange`) and in
`New.Curves.SharpMordell.Family.CotangentLine`.
-/

open FunctionField

noncomputable section

namespace Curve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {θ : Ω[K⁄F]}
  {U : ValuationSubring K} {a b : K}

/-- The differential `θ` is an integral multiple of a logarithmic form at the valuation ring `U`: it
is `c du / u` for some `c ∈ U` and some function `u`. This imitates a differential with at most a
simple pole. -/
def IsIntegralLogForm (U : ValuationSubring K) (θ : Ω[K⁄F]) : Prop :=
  ∃ c ∈ U, ∃ u : K, θ = c • u⁻¹ • diff F u

/-- An integral multiple of a logarithmic form at `U` remains one when multiplied by an element of
`U`. -/
theorem IsIntegralLogForm.smul (hθ : IsIntegralLogForm U θ) (ha : a ∈ U) :
    IsIntegralLogForm U (a • θ) := by
  obtain ⟨c, hc, u, rfl⟩ := hθ
  exact ⟨a * c, mul_mem ha hc, u, (mul_smul a c _).symm⟩

/-- If `db = a θ` with `a ≠ 0`, and `a` divides `b` in `U`, then `θ = (b / a) db / b` is an integral
multiple of a logarithmic form at `U`. -/
theorem isIntegralLogForm_of_valuation_le (diff_eq : diff F b = a • θ) (ne : a ≠ 0)
    (le : U.valuation b ≤ U.valuation a) : IsIntegralLogForm U θ := by
  refine ⟨b / a, (U.valuation_le_iff_div_mem ne).1 le, b, ?_⟩
  obtain rfl | b_ne := eq_or_ne b 0
  · simpa [ne] using diff_eq.symm
  · rw [diff_eq]
    match_scalars
    field_simp

end Curve

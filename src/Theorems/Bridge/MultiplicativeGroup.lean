import Lib.Abelian.LogGroup.Basic

/-!
# The multiplicative group as a group with a logarithmic form

The multiplicative group over a field `k` lies in `ℙ²` by `t ↦ (1 : t : 1 / t)`, on the conic
`x₁ x₂ = x₀²`, with the boundary `x₀ = 0` and the invariant form `dt / t`. These data make a
`Faltings.GroupWithLogForms` (`multiplicativeGroup`). This gives
`Theorems.exists_groupWithLogForms_multiplicative`.
-/

open MvPolynomial Projectivization
open scoped LinearAlgebra.Projectivization

namespace Theorems.Bridge

variable {L : Type} [Field L]

/-- The point `(1 : t : 1 / t)` of the projective plane. -/
def unitPoint (t : Additive Lˣ) : ℙ L (Fin 3 → L) :=
  .mk L ![1, t.toMul, (↑t.toMul : L)⁻¹] (by simp)

theorem hasCoordinates_unitPoint {t : Additive Lˣ} {x : Fin 3 → L} :
    (unitPoint t).HasCoordinates x ↔ ∃ c : L, c ≠ 0 ∧ x = ![c, c * t.toMul, c / t.toMul] := by
  have has : (unitPoint t).HasCoordinates ![1, t.toMul, (↑t.toMul : L)⁻¹] := ⟨_, rfl⟩
  refine ⟨fun hx ↦ (has.proportional hx).imp (by simp [div_eq_mul_inv]), ?_⟩
  rintro ⟨c, ne, rfl⟩
  simpa [div_eq_mul_inv] using has.smul ne

/-- The multiplicative group in `ℙ²`. The quotient of two points is `(x₀ y₀ : x₁ y₂ : x₂ y₁)`, and
the form `dt / t` is `x₂ dx₁`, `-dx₀ / x₀` and `dx₀ / x₀` in the three charts. -/
noncomputable def multiplicativeGroup (k : Type) [Field k] : Faltings.GroupWithLogForms k 2 where
  Point L _ _ := Additive Lˣ
  group _ _ _ := inferInstance
  proj := ⟨unitPoint, fun t u eq ↦ by
    obtain ⟨c, -, same⟩ := (hasCoordinates_unitPoint (t := u)).1 ⟨_, eq⟩
    obtain rfl : 1 = c := congrFun same 0
    exact Units.ext (by simpa using! congrFun same 1)⟩
  ι := Unit
  equation _ := X 1 * X 2 - X 0 ^ 2
  boundaryCoords b := if b = 0 then ∅ else {0}
  exists_has_iff {L _ _ x} := by
    suffices (∃ t, (unitPoint t).HasCoordinates x) ↔ x 1 * x 2 = x 0 ^ 2 ∧ x 0 ≠ 0 by
      simpa [sub_eq_zero, Fin.exists_fin_succ]
    simp only [hasCoordinates_unitPoint]
    constructor
    · rintro ⟨t, c, ne, rfl⟩
      exact ⟨by simp [field], ne⟩
    · rintro ⟨conic, ne⟩
      have ne' : x 1 ≠ 0 := left_ne_zero_of_mul (conic ▸ pow_ne_zero 2 ne)
      refine ⟨.ofMul (.mk0 _ (div_ne_zero ne' ne)), x 0, ne, funext fun l ↦ ?_⟩
      fin_cases l <;> simp [field, ← conic]
  κ := Unit
  law _ := ![X (.inl 0) * X (.inr 0), X (.inl 1) * X (.inr 2), X (.inl 2) * X (.inr 1)]
  complete hx hy := by
    obtain ⟨c, hc, rfl⟩ := hasCoordinates_unitPoint.1 hx
    obtain ⟨d, hd, rfl⟩ := hasCoordinates_unitPoint.1 hy
    refine ⟨⟨(), 0, by simp [hc, hd]⟩, fun _ _ _ ↦
      hasCoordinates_unitPoint.2 ⟨c * d, mul_ne_zero hc hd, funext fun l ↦ ?_⟩⟩
    fin_cases l <;> simp [field]
  α := Unit
  formCoeff _ := ![![0, X 2, 0], ![-1, 0, 0], ![1, 0, 0]]
  logDeriv {L _ _} := .mk' (fun (t : Additive Lˣ) D _ ↦ D t.toMul / t.toMul) fun t u ↦ by
    ext
    simp [field, add_comm]
  value_eq {L _ _ t x b} hx one D _ := by
    obtain ⟨c, hc, rfl⟩ := hasCoordinates_unitPoint.1 hx
    -- In the three charts the factor `c` is `1`, `1 / t` and `t`.
    fin_cases b
    · obtain rfl : c = 1 := one
      simp [Fin.sum_univ_three, field]
    · obtain rfl : c = (↑t.toMul : L)⁻¹ := eq_inv_of_mul_eq_one_left one
      simp [Fin.sum_univ_three, D.leibniz_inv, field]
    · obtain rfl : c = t.toMul := (div_eq_one_iff_eq t.toMul.ne_zero).1 one
      simp [Fin.sum_univ_three]
  spanning t D zero := by
    have constant : D t.toMul = 0 := by simpa using congrFun zero ()
    exact ⟨_, ⟨_, rfl⟩, fun l ↦ by fin_cases l <;> simp [D.leibniz_inv, constant]⟩

end Theorems.Bridge

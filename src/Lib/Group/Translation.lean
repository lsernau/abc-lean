import Mathlib

/-!
# Translations in `SL(2, R)`

This file defines the upper unipotent matrices `!![1, t; 0, 1]` over a commutative ring `R`, which
act by Möbius transformations as the translations `z ↦ z + t`. Multiplying two of them adds their
parameters, so they give a homomorphism from the additive group of `R` to `SL(2, R)`
(`Matrix.SpecialLinearGroup.translation`). Conjugation by an upper triangular matrix multiplies the
parameter by a square (`inv_mul_translation_mul`). Translations are used over `ℝ` for the stabiliser
of a cusp (`Lib.Group.Cusped`), over `ℤ/N` for the action on `q`-expansions
(`Lib.Modular.Functions.Basic`), and over `𝔽_p` for generating sets of `SL(2, 𝔽_p)`
(`Lib.Modular.Hecke.Expander`).
-/

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The homomorphism from the additive group of `R` to `SL(2, R)` that sends `t` to
`!![1, t; 0, 1]`, the matrix of the translation `z ↦ z + t`. -/
def translation : AddChar R SL(2, R) where
  toFun t := ⟨!![1, t; 0, 1], by simp⟩
  map_zero_eq_one' := Subtype.ext one_fin_two.symm
  map_add_eq_mul' s t := Subtype.ext (show _ = !![1, s; 0, 1] * !![1, t; 0, 1] by simp [add_comm])

@[simp] theorem coe_translation (t : R) : (translation t).1 = !![1, t; 0, 1] := rfl

/-- Conjugation by an upper triangular matrix with the lower right entry `d` multiplies the
parameter of a translation by `d ^ 2`. -/
theorem inv_mul_translation_mul {γ : SL(2, R)} (zero : γ 1 0 = 0) (t : R) :
    γ⁻¹ * translation t * γ = translation (γ 1 1 ^ 2 * t) := by
  apply ext
  simp [adjugate_fin_two, vecMul, dotProduct, zero]
  grind [(det_fin_two γ.1).symm.trans γ.det_coe]

end Matrix.SpecialLinearGroup

import Mathlib

/-!
# The modular invariant `j`

This file defines the modular invariant `j = E₄ ^ 3 / Δ` on the upper half-plane `ℍ` (`jInvariant`)
and proves its first properties. It is holomorphic and invariant under `SL(2, ℤ)`. Its derivative is
`-2 π i E₄ ^ 2 E₆ / Δ` (`normalizedDeriv_jInvariant`); classically, it vanishes only where
`j = 0` or `j = 1728`, which is not proved here. The theory of modular functions in `Lib.Modular`
builds on this file, starting with the `q`-expansions of `Lib.Modular.Expansions.Holomorphic`.

Reference: Serre, A Course in Arithmetic, 1973, ch. VII.
-/

open UpperHalfPlane ModularForm Derivative
open scoped MatrixGroups Manifold Modular

namespace Modular

variable {f : ℍ → ℂ}

/-- A holomorphic function on `ℍ` is analytic as a function of a complex variable. -/
theorem analyticAt_ofComplex (hf : MDiff f) (τ : ℍ) : AnalyticAt ℂ (fun z => f (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.1 hf).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

/-- If `f` is holomorphic on `ℍ` and `γ ∈ SL(2, ℤ)`, then `τ ↦ f (γ τ)` is holomorphic. -/
theorem _root_.MDifferentiable.comp_smul (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ : ℍ => f (γ • τ) :=
  hf.comp (mdifferentiable_smul (g := γ) (by simp))

/-! ### Transformation laws -/

/-- A modular form of level one and weight `k`, such as `E₄` or `E₆`, has
`F (g τ) = (c τ + d) ^ k F τ`. -/
theorem levelOne_smul {k : ℤ} (F : ModularForm 𝒮ℒ k) (g : SL(2, ℤ)) (τ : ℍ) :
    F (g • τ) = denom g τ ^ k * F τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) F ⟨g, rfl⟩ τ

/-- The discriminant `Δ` has weight `12`: `Δ (g τ) = (c τ + d) ^ 12 Δ τ`. -/
theorem discriminant_smul (g : SL(2, ℤ)) (τ : ℍ) :
    discriminant (g • τ) = denom g τ ^ 12 * discriminant τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant ⟨g, rfl⟩ τ

/-! ### The invariant -/

/-- The modular invariant `j = E₄ ^ 3 / Δ`: the `j`-invariant of the elliptic curve
`ℂ / (ℤ + ℤ τ)`. -/
noncomputable def jInvariant (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

/-- The defining equation `j Δ = E₄ ^ 3`. -/
theorem jInvariant_mul_discriminant (τ : ℍ) : jInvariant τ * discriminant τ = E₄ τ ^ 3 :=
  div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem mdifferentiable_discriminant : MDiff discriminant :=
  CuspFormClass.holo CuspForm.discriminant

/-- The function `j` is holomorphic on `ℍ`. -/
theorem mdifferentiable_jInvariant : MDiff jInvariant :=
  ((ModularFormClass.holo E₄).pow 3).div mdifferentiable_discriminant discriminant_ne_zero

/-- The function `j` is invariant under `SL(2, ℤ)`. -/
theorem jInvariant_smul (g : SL(2, ℤ)) (τ : ℍ) : jInvariant (g • τ) = jInvariant τ := by
  rw [jInvariant, jInvariant, levelOne_smul, discriminant_smul, zpow_ofNat, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 (denom_ne_zero g τ))

open EisensteinSeries in
/-- The derivative of `j`: `D j = -E₄ ^ 2 E₆ / Δ`, where `D = (2 π i)⁻¹ d / dτ`. -/
theorem normalizedDeriv_jInvariant (τ : ℍ) :
    normalizedDerivOfComplex jInvariant τ = -(E₄ τ ^ 2 * E₆ τ / discriminant τ) := by
  -- Differentiate `j Δ = E₄ ^ 3`, using `DΔ = E₂ Δ` and Ramanujan's `3 DE₄ = E₂ E₄ - E₆`.
  have j_mul : jInvariant * discriminant = ⇑E₄ ^ 3 := funext jInvariant_mul_discriminant
  have leibniz : D jInvariant τ * discriminant τ + jInvariant τ * (E2 τ * discriminant τ) =
      3 * E₄ τ ^ 2 * (3⁻¹ * (E2 τ * E₄ τ - E₆ τ)) := by
    simpa [j_mul, normalizedDerivOfComplex_pow _ _ (ModularFormClass.holo E₄),
      normalizedDerivOfComplex_discriminant, normalizedDerivOfComplex_E₄] using
      congr($(normalizedDerivOfComplex_mul _ _ mdifferentiable_jInvariant
        mdifferentiable_discriminant) τ).symm
  rw [← neg_div, eq_div_iff (discriminant_ne_zero τ)]
  linear_combination leibniz - E2 τ * jInvariant_mul_discriminant τ

end Modular

import Lib.Theta.Marking.Basic

/-!
# The transformation law of theta functions

This file proves the transformation law of theta functions under `Sp(2g, ℤ)`. A matrix `γ` of this
group, acting on real coordinates `x`, is an isomorphism from the torus of `τ` to that of `γ τ`.
Here `γ = (A B; C D)` takes `τ` to `γ τ = (D τ - C) (A - B τ)⁻¹`, which is Siegel's action of the
inverse transpose of `γ`.
Theta functions are taken in the unitary normalisation `U_c` (`unitaryTheta`): they are multiplied
by a Gaussian factor that makes their absolute values periodic.

The function `U_c` of `τ` at `x` is a constant `κ(γ, τ)` times a phase times `U_{η + γ c}` of `γ τ`
at `γ x`, where the half-integer characteristic `η` depends on `γ` modulo two (`unitaryTheta_smul`).
This is the reciprocity law of `Lib.Theta.Marking.Basic` for the identity of `ℂ`. So `γ` takes each
theta function of an even level `M`, one with a characteristic `c / M`, to another such function, up
to `κ` and a root of unity. Of `κ` this file proves only that it is not zero; classically it is an
eighth root of unity times `det (A - B τ) ^ (-1/2)`. The other files of this folder treat the
matrices that fix these functions up to `κ` alone, and the absolute value of `κ`.

Reference: Mumford, Tata Lectures on Theta I, 1983, ch. II §5; Igusa, Theta Functions, 1972;
Birkenhake, Lange, Complex Abelian Varieties, 2004.
-/

open Matrix Heisenberg

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace SiegelSpace

variable (τ : SiegelSpace ι) (γ : symplecticGroup ι ℤ)

/-- The transformation law for the characteristic zero: `θ(τ; x; 0)` is a nonzero constant times
`U_η(γ τ; γ x)`. This is Shimura's reciprocity law for the identity of `ℂ`, extended from rational
`x` by continuity. -/
theorem exists_theta_eq_mul_unitaryTheta : ∃ κ ≠ 0, ∀ x, τ.theta x 0 =
    κ * (γ • τ).unitaryTheta (thetaShift (γ.1.map (↑))).toReal (γ.1.map (↑) *ᵥ x) := by
  obtain ⟨κ, ne, conj⟩ := (τ.isMarking_one_smul γ).exists_isConjugateFunction_theta
  use κ, ne
  intro x
  simpa [Function.comp_def] using! conj.map_eq_of_continuous
    (continuous_theta_comp continuous_const continuous_id)
    (((γ • τ).isHolomorphicSection_unitaryTheta _).smul _).continuous x

/-- The theta multiplier `κ(γ, τ)`: the nonzero constant in the transformation law
`θ(τ; x; 0) = κ(γ, τ) U_η(γ τ; γ x)` for all `x ∈ ℝ^{2g}`. On the left is the theta constant of `τ`
with real characteristic `x` (`theta` at `z = 0`). On the right is the unitary theta function of
`γ τ` at `γ x`, with the half-integer characteristic `η` given by `γ` modulo two (`thetaShift`). -/
def thetaMultiplier : ℂ := (τ.exists_theta_eq_mul_unitaryTheta γ).choose

theorem thetaMultiplier_ne_zero : τ.thetaMultiplier γ ≠ 0 :=
  (τ.exists_theta_eq_mul_unitaryTheta γ).choose_spec.1

/-- **The transformation law.** The unitary theta function `U_c` of `τ` with real characteristic `c`
at `x` is `κ(γ, τ)` times the twisted translate by `γ c` of the function `U_η` of `γ τ`, at `γ x`.
This translate is `exp (π i E(η, γ c)) U_{η + γ c}`. The half-integer vector `η`, the *shift* of
`γ = (A B; C D)`, is given by the diagonals of `A Bᵀ` and `C Dᵀ` modulo two (`thetaShift`). -/
theorem unitaryTheta_smul (c x : ι ⊕ ι → ℝ) : τ.unitaryTheta c x =
    τ.thetaMultiplier γ * twistedTranslation (-J ι ℤ) (γ.1.map (↑) *ᵥ c)
      ((γ • τ).unitaryTheta (thetaShift (γ.1.map (↑))).toReal) (γ.1.map (↑) *ᵥ x) := by
  -- Translate the law for `c = 0` by `c`. As `γ` preserves `E`, this is the translation by `γ c` on
  -- the right.
  let V x := (γ • τ).unitaryTheta (thetaShift (γ.1.map (↑))).toReal (γ.1.map (↑) *ᵥ x)
  have law : ∀ x, τ.theta x 0 = τ.thetaMultiplier γ * V x :=
    (τ.exists_theta_eq_mul_unitaryTheta γ).choose_spec.2
  have form : γ.1ᵀ * -J ι ℤ * γ.1 = -J ι ℤ := by simp [SymplecticGroup.mem_iff'.1 γ.2]
  calc τ.unitaryTheta c x
    _ = τ.thetaMultiplier γ * twistedTranslation (-J ι ℤ) c V x := by
      simp only [unitaryTheta_eq_twistedTranslation τ, twistedTranslation_apply, law, mul_left_comm]
    _ = _ := by rw [← form, twistedTranslation_comp, form]

omit τ in
/-- **The transformation law at an even level.** The matrix `γ` takes each unitary theta function of
an even level `M` to another one, up to the theta multiplier: it takes the characteristic `c` to
some `c'`, with a root of unity `ζ` as factor. Neither depends on `τ`. -/
theorem exists_unitaryThetaVector_eq_thetaMultiplier_mul {M : ℕ} [NeZero M] (even : Even M)
    (c : ThetaChar ι M) : ∃ (ζ : rootsOfUnity (2 * M ^ 2) ℂ) (c' : ThetaChar ι M),
      ∀ (τ : SiegelSpace ι) x, τ.unitaryThetaVector M x c =
        τ.thetaMultiplier γ * (ζ : ℂˣ) * (γ • τ).unitaryThetaVector M (γ.1.map (↑) *ᵥ x) c' := by
  -- For `c = l / M`, translate the function with the characteristic `η` of level `M` by `γ l / M`.
  let η := (thetaShift (γ.1.map (↑))).raiseLevel M
  obtain ⟨l, -, hl⟩ := c.exists_toReal_eq_div
  obtain ⟨k, translate⟩ := exists_twistedTranslation_unitaryThetaVector_eq (γ.1 *ᵥ l) η
  refine ⟨rootsOfUnity.mkOfPowEq _ (thetaRootOfUnity_zpow_pow k), η + (↑) ∘ (γ.1 *ᵥ l),
    fun τ x => ?_⟩
  calc τ.unitaryTheta c.toReal x
    _ = τ.thetaMultiplier γ * twistedTranslation (-J ι ℤ) ((γ.1 *ᵥ l) · / M)
        ((γ • τ).unitaryThetaVector M · η) (γ.1.map (↑) *ᵥ x) := by
      simp only [τ.unitaryTheta_smul γ, hl, map_intCast_mulVec_div, unitaryThetaVector, η,
        ThetaChar.toReal_raiseLevel even.two_dvd]
    _ = _ := by simp [translate, mul_assoc]

end SiegelSpace

end

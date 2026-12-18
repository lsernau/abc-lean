import Lib.Theta.Transformation.Law
import Lib.Theta.Identities.Riemann

/-!
# The transformation law for theta functions of level `M`

This file gives a subgroup of finite index of `Sp(2g, ℤ)` that fixes the theta functions of level
`M`, those with characteristics `c / M`, up to one common factor. The subgroup is
`thetaNullStabilizer`; it contains the principal congruence subgroup of level `2 M²`.

For `γ` in it, the theta functions of level `M` of `τ` at `x` are `κ(γ, τ)` times those of `γ τ` at
`γ x` (`unitaryThetaVector_smul`). This is the law for `γ ≡ 1` modulo two, combined with the
invariance of the characteristics. At `x = 0` it shows that the theta nulls (theta constants) of `τ`
and of `γ τ` are proportional (`proportional_thetaNull_smul`), so that for even `M` they define a
map on the quotient of Siegel space. Models of Siegel modular varieties are built on this map.

Reference: Igusa, Theta Functions, 1972.
-/

open Complex Matrix
open scoped Real

noncomputable section

open symplecticGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}

variable (ι M) in
/-- The group of integral symplectic matrices `γ` congruent to `1` modulo `2 M` such that, for every
`τ` and every integer vector `l`, the characteristics `γ l / M` and `l / M` give the same theta
function. It fixes the theta nulls of level `M` as a projective point. For even `M` the two
conditions together force `γ ≡ 1` modulo `M²` and give Igusa's group `Γ(M², 2 M²)`; this is not
proved or used here. -/
def thetaNullStabilizer : Subgroup (symplecticGroup ι ℤ) where
  carrier := {γ | γ ∈ congruenceSubgroup ι (2 * M) ∧ ∀ (τ : SiegelSpace ι) (l : ι ⊕ ι → ℤ),
    τ.theta ((γ.1 *ᵥ l) · / M) = τ.theta (l · / M)}
  mul_mem' hγ hδ := ⟨mul_mem hγ.1 hδ.1, by simp [← mulVec_mulVec, hγ.2, hδ.2]⟩
  one_mem' := ⟨one_mem _, by simp⟩
  inv_mem' {γ} hγ :=
    ⟨inv_mem hγ.1, fun τ l => by simpa [← Submonoid.coe_mul] using (hγ.2 τ (γ⁻¹.1 *ᵥ l)).symm⟩

variable [NeZero M]

/-- The principal congruence subgroup of level `2 M²` lies in the stabiliser of the theta nulls of
level `M`. -/
theorem congruenceSubgroup_le_thetaNullStabilizer :
    congruenceSubgroup ι (2 * M ^ 2) ≤ thetaNullStabilizer ι M := fun γ hγ =>
  ⟨MonoidHom.congruenceSubgroup_anti ⟨M, by ring⟩ hγ, fun τ l => τ.theta_intCast_div_congr <| by
    -- The vectors `γ l` and `l` are congruent modulo `2 M²`.
    rw [intCast_comp_mulVec, show γ.1.map ((↑) : ℤ → ZMod (2 * M ^ 2)) = 1 from hγ, one_mulVec]⟩

namespace SiegelSpace

variable (τ : SiegelSpace ι) {γ : symplecticGroup ι ℤ} (hγ : γ ∈ thetaNullStabilizer ι M)
include hγ

/-- **The transformation law at level `M`.** For `γ` in the stabiliser of the theta nulls, the theta
functions of level `M` of `τ` at `x` are `κ(γ, τ)` times those of `γ τ` at `γ x`. They are taken in
the unitary normalisation, in which their absolute values are periodic. -/
theorem unitaryThetaVector_smul (x : ι ⊕ ι → ℝ) :
    τ.unitaryThetaVector M x = τ.thetaMultiplier γ • (γ • τ).unitaryThetaVector M
      (γ.1.map (↑) *ᵥ x) := by
  -- The shift is zero, as `γ ≡ 1` modulo two, and `γ c` gives the same function as `c`.
  ext c
  have zero : thetaShift (γ.1.map (↑)) = 0 :=
    (congrArg _ (MonoidHom.congruenceSubgroup_anti (dvd_mul_right ..) hγ.1)).trans thetaShift_one
  obtain ⟨l, -, toReal_eq⟩ := c.exists_toReal_eq_div
  have same : (γ • τ).theta (γ.1.map (↑) *ᵥ c.toReal) = (γ • τ).theta c.toReal := by
    rw [toReal_eq, map_intCast_mulVec_div, hγ.2]
  rw [unitaryThetaVector, τ.unitaryTheta_smul γ, zero, twistedTranslation_unitaryTheta]
  simp [unitaryThetaVector, unitaryTheta, same, ThetaChar.toReal_zero, symplecticPhase]

/-- For `γ` in the stabiliser of the theta nulls, the theta nulls of level `M` of `τ` and of `γ τ`
differ by a common nonzero factor. -/
theorem proportional_thetaNull_smul : Proportional (τ.thetaNull M) ((γ • τ).thetaNull M) :=
  .symm ⟨_, τ.thetaMultiplier_ne_zero γ, by simpa using τ.unitaryThetaVector_smul hγ 0⟩

end SiegelSpace

end

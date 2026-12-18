import Lib.Automorphic.Weight.Slash
import Lib.Complex.Holomorphic.Osgood
import Lib.Complex.RiemannDomain.Holomorphic
import Lib.Hermitian.Model.Basic
import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.BoundedDomain.Holomorphic
import Lib.Hermitian.SpecialPoint.Basic

/-!
# The domain covers the image of a model

This file shows that a model maps its arithmetic quotient homeomorphically onto its image in
projective space. `X ⊆ ℝⁿ` is the hermitian symmetric domain of the datum `D`, and a model (`Model`)
is an immersion `θ` of `X` whose fibres are the orbits of an arithmetic group `Γ` of level three,
and `Γ \ X` is proper over a Zariski open neighbourhood of the image.
The cone over a subset of `X` consists of the nonzero multiples of its vectors `θ y`.

The cone over a slice (a weakly special subdomain) is an immersed manifold
(`Model.isImmersed_cone_slice`). The group acts freely, so `X` covers `Γ \ X`, and by properness
this quotient has the topology of the image (`Model.isUniformization`). Branches of subvarieties,
rigidity and the Ax–Schanuel theorem lift holomorphic maps through this covering.
-/

open Matrix MvPolynomial Set Topology

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}

namespace Model

variable (P : D.Model)

/-! ### Fibres -/

theorem proportional_act {γ : D.aut} (hγ : γ ∈ P.Γ) (hy : y ∈ D.domain) :
    Proportional (P.θ y) (P.θ (γ • y)) :=
  (P.proportional_iff y hy _ (act_mem_domain γ hy)).2 ⟨γ, hγ, rfl⟩

/-! ### Immersion -/

theorem continuousOn_θ : ContinuousOn P.θ D.domain :=
  continuousOn_pi.2 fun i => (P.isHolomorphic i).continuousOn

/-- The cone over the image of a slice, the weakly special subdomain `X ∩ (y + U ⊗ ℝ)`, is the image
of a connected open set under an analytic immersion, of dimension one more than the slice. -/
theorem isImmersed_cone_slice (hU : D.IsNormalisedSubalgebra U y) :
    (coneOver P.θ (D.slice U y)).IsImmersed (D.sliceDim U + 1) :=
  hU.nonempty_sliceChart.elim fun χ => χ.isImmersed_coneOver (self_mem_slice hU.mem)
    fun _ => P.isLocalEmbedding.isProjectiveImmersionAt χ (sep_subset ..)

/-! ### Covering -/

@[simp] theorem coe_smul (γ : P.Γ) (y : D.domain) : (γ • y).1 = γ.1 • y.1 := rfl

instance : ContinuousConstSMul P.Γ D.domain :=
  ⟨fun _ => (continuous_const.matrix_mulVec continuous_subtype_val).subtype_mk _⟩

/-- **A model uniformizes its image.** -/
theorem isUniformization : IsUniformization P.Γ fun y : D.domain => P.θ y :=
  P.isLocalEmbedding.isUniformization P.isSemiproperAt
    (fun y y' => (P.proportional_iff y y.2 y' y'.2).trans (by simp [Subtype.ext_iff]))
    fun y γ fixed => Subtype.ext
      (eq_one_of_act_eq le_rfl (P.le_congruenceSubgroup γ.2) y.2 congr($fixed))

end Model

end HermitianDatum

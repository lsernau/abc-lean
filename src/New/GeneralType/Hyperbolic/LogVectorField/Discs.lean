import Lib.Analysis.Integral.Semicontinuous
import Lib.Complex.Plurisubharmonic.Average
import New.GeneralType.Hyperbolic.LogVectorField.Basic
import Lib.Complex.HermitianNorm
import Lib.Complex.Holomorphic.LeftInverse
import Lib.Projective.Cone.Proportional

/-!
# Discs on a model with logarithmic vector fields

This file defines the discs through which hyperbolicity enters the proof that hyperbolic varieties
are of logarithmic general type. Let `C` be a `LogVectorFieldModel`: the affine cone over a
projective variety, with polynomial vector fields in place of the logarithmic tangent bundle. A
*field* is a row of coefficients in these. Besides the definitions there are only lemmas on
compactness, continuity and holomorphy.

Discs are *equicontinuous* at `x` if those with centre `x` stay in a bounded part of the chart `0`
for a fixed time (`HasEquicontinuousDiscsAt`). This is the definition to remember: hyperbolicity
gives it (`LogVectorField.Equicontinuity`), and `LowerBound` derives from it that the metric is
finite at `x`.
-/

open MvPolynomial FunctionField SeveralVariables Filter Topology Metric Matrix

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} (C : LogVectorFieldModel M)

/-- A *disc through `x`*, a point of the chart `0`: a holomorphic map from the closed unit disc to
the interior of the cone, whose centre has the homogeneous coordinates of `x`. It is a lift to the
cone of a disc in the model with centre `x`. In `X z l` the first argument is the time and the
second the index of a coordinate; the comments write `X₀(z)` for `X z 0`. -/
structure IsDiscThrough (x : M.Point) (X : ℂ → C.AmbientSpace) : Prop where
  /-- The map is holomorphic near the closed unit disc. -/
  analyticOnNhd : AnalyticOnNhd ℂ X (closedBall 0 1)
  /-- Its values lie in the interior. -/
  mem : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.interior
  /-- The centre has the homogeneous coordinates of `x`. -/
  center : X 0 = x ∘ C.coord

/-- Discs are *equicontinuous* at `x` if those through `x` stay in a bounded part of the chart `0`
for a fixed time: for some `R` and all small `z`, every such disc has `‖X z‖ < R |X₀(z)|`. By
Cauchy's estimate the maps `X z / X₀(z)` are then equicontinuous at `0` in the usual sense, and
their derivatives at `0` are bounded (`HasEquicontinuousDiscsAt.exists_normSq_velocity_le`). This
holds for `ℙ¹` minus three points and fails for `ℂ`, which has the discs `z ↦ t z` for all `t`.
In this form hyperbolicity enters the estimates (`hasEquicontinuousDiscsAt_of_hyperbolicModulo`). -/
def HasEquicontinuousDiscsAt (x : M.Point) : Prop :=
  ∃ R, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ X, C.IsDiscThrough x X → ‖X z‖ < R * ‖X z 0‖

variable {C}

/-- **The variety is compact.** Let the property `P a y` depend only on the line through `y`. If it
holds near each point of the cone for all `a` far enough along the filter `l`, then it holds on the
whole cone for all `a` far enough along `l`. -/
theorem eventually_forall_mem_cone {α : Type*} {l : Filter α} {P : α → C.AmbientSpace → Prop}
    (smul : ∀ a y (t : ℂ), t • y ≠ 0 → P a y → P a (t • y))
    (locally : ∀ z : C.cone, ∀ᶠ u in l ×ˢ 𝓝 z, P u.1 u.2) : ∀ᶠ a in l, ∀ y ∈ C.cone, P a y := by
  -- The points of norm `1` are the zeros on the sphere of the forms that vanish at `x`. So they
  -- form a compact set, which meets every line.
  let forms := {F : MvPolynomial _ k | ∃ d, F.IsHomogeneous d ∧ aeval C.x F = 0}
  have compact : IsCompact (C.cone ∩ sphere 0 1) := by
    convert (isCompact_sphere 0 1).inter_left
      (ComplexPoint.isClosed_zeroLocus (.span forms)) using 1
    -- The two sets agree, since a point of the sphere is nonzero.
    exact Set.ext fun y ↦ and_congr_left fun unit ↦ by
      simp [zeroLocus_span, forms, IsProjectiveSpecialization, ne_of_mem_sphere unit one_ne_zero]
  rw [← Subtype.image_preimage_coe, ← Subtype.isCompact_iff] at compact
  filter_upwards [compact.eventually_forall_mem (P := (P · ·)) fun z _ ↦ locally z] with a unit y hy
  -- The point `y` is `‖y‖` times the point `‖y‖⁻¹ • y` of norm `1`.
  have ne : (‖y‖ : ℂ) ≠ 0 := by simpa using hy.1
  simpa [ne] using smul a _ ‖y‖ (by simp [hy.1])
    (unit ⟨_, smul_mem_cone hy (inv_ne_zero ne)⟩ (by simp [norm_smul, hy.1]))

/-- The centre of a disc lies in the chart `0`. -/
theorem IsDiscThrough.chart {x X} (hX : C.IsDiscThrough x X) : X 0 0 ≠ 0 := by simp [hX.center]

/-- The boundary of a disc lies on the cone. -/
theorem IsDiscThrough.mem_cone {x X} (hX : C.IsDiscThrough x X) (z : Circle) : X z ∈ C.cone :=
  (hX.mem z (by simp)).1

/-! ### Fields along holomorphic maps -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Y : E → C.AmbientSpace}
  {c : E → C.FieldCoeffs} {z : E} (hY : AnalyticAt ℂ Y z) (hc : AnalyticAt ℂ c z)

/-- A holomorphic row times a matrix with holomorphic rows is holomorphic. -/
theorem _root_.AnalyticAt.vecMul {κ τ} [Fintype κ] [Fintype τ] {c : E → κ → ℂ}
    {A : E → Matrix κ τ ℂ} (hc : AnalyticAt ℂ c z) (hA : ∀ p, AnalyticAt ℂ (A · p) z) :
    AnalyticAt ℂ (fun t ↦ c t ᵥ* A t) z :=
  .pi fun j ↦ Finset.analyticAt_fun_sum _ fun p _ ↦
    (analyticAt_pi_iff.1 hc p).mul (analyticAt_pi_iff.1 (hA p) j)

include hY hc

/-- The values of a holomorphic field along a holomorphic map are holomorphic. -/
theorem _root_.AnalyticAt.vecMul_values : AnalyticAt ℂ (fun t ↦ c t ᵥ* C.values (Y t)) z :=
  hc.vecMul fun _ ↦ .pi fun _ ↦ .aeval_mvPolynomial (analyticAt_pi_iff.1 hY) _

theorem _root_.AnalyticAt.relation : AnalyticAt ℂ (fun t ↦ c t ᵥ* C.relation (Y t)) z := by
  simp only [vecMul_relation]
  exact (((analyticAt_pi_iff.1 hY 0).pow _).smul hc).sub <|
    (hY.vecMul_values hc).vecMul fun _ ↦ analyticAt_const

end

@[fun_prop]
theorem continuous_fieldAt : Continuous fun q : _ × C.FieldCoeffs ↦ C.fieldAt q.1 q.2 :=
  continuous_snd.matrix_vecMul (continuous_matrix fun _ _ ↦ (ComplexPoint.continuous_aeval _).fst')

@[fun_prop]
theorem continuous_values : Continuous C.values :=
  continuous_matrix fun _ _ ↦ ComplexPoint.continuous_aeval _

end Hyperbolic.LogVectorFieldModel

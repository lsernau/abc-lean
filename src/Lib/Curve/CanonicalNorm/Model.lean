import Lib.Curve.CanonicalNorm.Basic
import Lib.CurveFamily.Node.Basic
import Lib.StableReduction.Stability.LogSection

/-!
# The canonical norm and nodal models

This file identifies the unit ball of the canonical norm with the pluricanonical sections of a nodal
model. Let `F` be a function field of one variable over an algebraically closed field `Ω` with a
valuation ring `W`, and let `M` be a model of `F` over `W` whose special fibre has only ordinary
double points. A regular form `φ (dx)ⁿ` is *integral* (`canonicalBall`) if it has norm at most one
at all Gauss points over `W`; the components of the special fibre are finitely many of them.

The integral forms are the sections of the `n`-th power of the dualising sheaf
(`Model.IsNodal.mul_mem_sections_iff`), by the maximum principle for forms
(`Model.IsSemistable.isLogSection`). This is used to compute the degrees of the Hodge bundles of a
family of curves, as in Noether's formula.

Reference: Temkin, Metrization of differential pluriforms on Berkovich analytic spaces, 2016, arXiv
1410.3079, Theorem 8.2.4; Mustață, Nicaise, Weight functions on non-archimedean analytic spaces,
2015.
-/

namespace Curve

variable {Ω F : Type*} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsFunctionField Ω F]
  {W : ValuationSubring Ω} {x φ : F} {n : ℕ} {M : Model W F}

/-- Let `θ` generate the dualising sheaf of a model at the centre of a valuation ring `U` that lies
over `W`. Then an integral form `φ (dx)ⁿ` is a regular multiple of `θⁿ` there. -/
theorem Model.IsDualisingGeneratorAt.mul_formRatio_pow_mem_of_mem_canonicalBall
    {U : ValuationSubring F} {θ} (hθ : M.IsDualisingGeneratorAt ∅ (M.localRing U) θ)
    (hφ : φ ∈ canonicalBall W x n) (hU : U.LiesOver W) :
    φ * formRatio (diff Ω x) θ ^ n ∈ M.localRing U :=
  hθ.mul_formRatio_pow_mem hU (fun V _ _ ↦ hφ.2 V) fun Q _ ↦ by simpa using hφ.1 Q

namespace Model.IsNodal

variable (hM : M.IsNodal)
include hM

/-- **The integral forms** of weight `n` (`canonicalBall`) are the sections of the `n`-th
power of the dualising sheaf `ω` of a nodal model. Here `ω` is the divisor of `df`, for a
function `f` that is separating on the components, and forms are written as multiples of `(df)ⁿ`. -/
theorem mul_mem_sections_iff (hx : diff Ω x ≠ 0) {f : F} (hf : M.IsSeparatingOnComponents f) :
    φ * derivation Ω f x ^ n ∈ M.sections (n • divForm (diff Ω f)) ↔ φ ∈ canonicalBall W x n := by
  -- On a component `df` has norm one.
  have norm (V) (hV : V ∈ M.components) :
      φ * derivation Ω f x ^ n ∈ V.ring ↔ V.norm φ * V.formNorm (diff Ω x) ^ n ≤ 1 := by
    simp [← V.norm_le_one_iff, derivation_apply, V.norm_formRatio (hf V hV).formNorm_diff]
  -- So a section is a regular form that has norm at most one on the components.
  rw [mem_sections, mul_derivation_pow_mem_pluricanonical_iff hx hf.diff_ne_zero,
    forall₂_congr norm]
  refine and_congr_right fun regular ↦ ⟨fun integral ↦ ?_, fun integral V _ ↦ integral V⟩
  -- By the maximum principle the bound on the components holds at all Gauss points.
  have log : IsLogSection W ∅ (diff Ω x) n φ :=
    hM.isLogSection (by simpa using regular) integral
  exact log.norm_le_one W Subtype.property

/-- On a nodal model, the local coefficient of an integral form at a closed point `p`, one that lies
on some branch, is in the local ring of that point. -/
theorem localCoeff_mem (hφ : φ ∈ canonicalBall W x n) {p} (hp : (M.branchesAt p).Nonempty) :
    M.localCoeff p x n φ ∈ p := by
  obtain ⟨b, -, rfl⟩ := hp
  exact (hM.isDualisingGeneratorAt_dualisingForm b).mul_formRatio_pow_mem_of_mem_canonicalBall hφ
    b.liesOver

end Model.IsNodal

end Curve

import Lib.Valuation.AbsoluteValue.Real
import Lib.Valuation.AbsoluteValue.Basic
import Lib.Valuation.Gauss.ValuationRing

/-!
# A field that contains the generic point of the unit disc

This file constructs the large field `Ω` in which the points of a Berkovich curve take their values.
Let `K` be an algebraically closed field of characteristic zero with a nontrivial ultrametric norm.
A generic point of the unit disc, or Gauss point, is an element `z` of a normed extension such that
`‖P(z)‖` is the largest norm of a coefficient of `P`, for every polynomial `P` over `K`.

There is a complete, algebraically closed ultrametric extension `Ω` of `K` that contains such a
point and whose norms are all norms of elements of `K` (`exists_hasGaussPoint`). It is the
completion of an algebraically closed transcendental extension of `K` for an extension of the Gauss
norm. The class `HasGaussPoint` records the Gauss point and the equality of norms; it is assumed in
`Lib.Berkovich.Curve`.
-/

open IsUltrametricDist UniformSpace.Completion

namespace Berkovich

/-- The normed extension `Ω` of `K` contains a Gauss point, that is, a generic point of the unit
disc over `K`, and its norm takes the same values as that of `K`. These are the properties that let
embeddings into `Ω` represent the components of the special fibres of models of a curve. -/
class HasGaussPoint (K Ω : Type*) [NormedField K] [NormedField Ω] [NormedAlgebra K Ω]
    [IsUltrametricDist Ω] : Prop where
  /-- At some `z ∈ Ω`, every polynomial over `K` has the norm of its largest coefficient. -/
  exists_isGaussFamily : ∃ z : Ω, NormedField.valuation.IsGaussFamily K fun _ : Unit ↦ z
  /-- Every element of `Ω` has the norm of an element of `K`. -/
  exists_norm_eq (z : Ω) : ∃ a : K, ‖a‖ = ‖z‖

/-- An algebraically closed, nontrivially normed ultrametric field `K` of characteristic zero has a
complete, algebraically closed ultrametric extension with the same norms that contains a generic
point of the unit disc. -/
theorem exists_hasGaussPoint.{u} (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CharZero K] [IsAlgClosed K] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : NormedAlgebra K Ω)
      (_ : IsUltrametricDist Ω), IsAlgClosed Ω ∧ CompleteSpace Ω ∧ HasGaussPoint K Ω := by
  -- Extend the Gauss norm of `K(z)` to the algebraic closure `L`. Its completion is still
  -- algebraically closed.
  obtain ⟨L, _, _, _, V, z, comap_eq, gauss, basis⟩ :=
    FunctionField.exists_isAlgClosed_isGaussFamily (NormedField.valuation (K := K)) Unit
  let : NormedField L := V.toAbsoluteValue.toNormedField
  have norm_eq (x : L) : ‖x‖ = V x := rfl
  have constant (a : K) : V (algebraMap K L a) = ‖a‖₊ := congr($comap_eq a)
  let : NormedAlgebra K L :=
    ⟨fun a x ↦ by simp [Algebra.smul_def, norm_eq, constant]⟩
  let Ω := UniformSpace.Completion L
  let : NontriviallyNormedField Ω := ⟨NormedSpace.exists_lt_norm K Ω 1⟩
  have : IsUltrametricDist Ω := .of_normedAlgebra K
  have : CharZero Ω := Algebra.charZero_of_charZero K Ω
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, .of_denseRange (K := L) denseRange_coe,
    inferInstance, ⟨z (), ?_⟩, fun y ↦ ?_⟩
  · have restrict : NormedField.valuation.comap (algebraMap L Ω) = V :=
      Valuation.ext fun x ↦ NNReal.eq (norm_coe x)
    exact Valuation.isGaussFamily_comap_algebraMap_iff.1 (restrict ▸ gauss)
  -- As spheres are open, an element of the completion has the norm of some `x` in `L`.
  obtain rfl | ne := eq_or_ne y 0
  · exact ⟨0, by simp⟩
  obtain ⟨x, close⟩ :=
    denseRange_coe.exists_mem_open (isOpen_sphere (0 : Ω) (norm_ne_zero_iff.2 ne)) ⟨y, by simp⟩
  obtain ⟨a, eq⟩ := gauss.exists_map_eq_map_algebraMap basis x
  exact ⟨a, by simpa [norm_eq, eq, constant] using close⟩

end Berkovich

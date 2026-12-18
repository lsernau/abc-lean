import Lib.Valuation.Place.Chevalley
import Lib.Valuation.IntegralClosure.Basic
import Lib.Valuation.Place.Specialization

/-!
# Extending a specialization

This file extends a specialization of a family of elements to a place, and so to further elements.
Here `K` and `F` are fields over a ring `R`, and `F` is algebraically closed. A family `x` in `K`
*specializes* to a family `y` in `F` (`SpecializesOver R x y`) if every polynomial over `R` that
vanishes at `x` vanishes at `y`. A *place* `π` (`PlaceOver R K F`) is an `R`-homomorphism to `F`
from a valuation ring `π.ring` of `K`, with the maximal ideal as kernel; it is *finite* on that
ring, and its value at `a` is `π.toSpecialization a`.

By Chevalley's theorem, if `x` specializes to `y`, some place is finite at `x` and has the values
`y` there (`SpecializesOver.exists_placeOver`). Over a ground field the place is finite on every
algebraic extension `E` in `K`, so the specialization is one over `E` for some embedding of `E` in
`F` (`SpecializesOver.exists_algebra_values`). This is used in elimination theory, for instance in
`Lib.Elimination.Specialization.GenericUpTo`.

Reference: Zariski, Samuel, *Commutative Algebra II*, 1960, ch. VI; Lang, *Introduction to Algebraic
Geometry*, 1958, ch. I.
-/

open MvPolynomial FunctionField Set

variable {R K F σ : Type*} [CommRing R] [Field K] [Field F] [IsAlgClosed F]
  [Algebra R K] [Algebra R F] {x : σ → K} {y : σ → F}

/-- If `x` specializes to a family `y` in an algebraically closed field, then some place is finite
at every `x i` and has the value `y i` there. -/
theorem SpecializesOver.exists_placeOver (h : SpecializesOver R x y) : ∃ π :
    PlaceOver R K F, ∀ i, x i ∈ π.ring ∧ π.toSpecialization (x i) = y i := by
  obtain ⟨π, hπ⟩ := (MvPolynomial.aeval x).exists_placeOver (MvPolynomial.aeval y) h
  exact ⟨π, fun i ↦ by simpa using hπ (X i)⟩

/-- **A specialization extends to algebraic constants.** Let `E` be an algebraic extension of the
field `k` inside `K`. If `x` specializes over `k` to a family `y` in an algebraically closed field
`F`, it does so over `E` for some `k`-embedding of `E` in `F`. -/
theorem SpecializesOver.exists_algebra_values {k : Type*} (E : Type*) [Field k] [Field E]
    [Algebra k E] [Algebra k K] [Algebra k F] [Algebra E K] [IsScalarTower k E K]
    [Algebra.IsAlgebraic k E] (h : SpecializesOver k x y) :
    ∃ (_ : Algebra E F) (_ : IsScalarTower k E F), SpecializesOver E x y := by
  -- A place `π` that induces the specialization is finite on `E`, so it gives an embedding `ψ`.
  obtain ⟨π, hπ⟩ := h.exists_placeOver
  let j := IsScalarTower.toAlgHom k E K
  have mem : π.ring.IsOver E := .of_isIntegral π.algebraMap_mem E
  let ψ : E →ₐ[k] F := (π.isAlgHomOn.toAlgHom (range_subset_iff.2 mem)).comp j.rangeRestrict
  -- Along `ψ` the place is a homomorphism over `E`, and `y` is the family of values of `x`.
  algebraize [ψ.toRingHom]
  have hom : IsAlgHomOn E π.toSpecialization π.toSpecialization.domain :=
    ⟨π.isAlgHomOn.1, mem, fun _ ↦ rfl⟩
  exact ⟨_, .of_algHom ψ, hom.specializesOver_of_apply_eq hπ⟩

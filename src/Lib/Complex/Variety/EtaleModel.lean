import Lib.CommAlg.Localization.AdjoinInv
import Lib.CommAlg.Localization.HomOn
import Lib.Derivation.Jacobian
import Lib.Derivation.Taylor
import Lib.Complex.Variety.FiniteEtale

/-!
# Étale models of a function field and their complex points

This file presents a function field `K / k` as a finite unramified cover of an open part of affine
space, so that complex analysis applies to its elements. An étale model (`EtaleModel`) is a
subalgebra with field of fractions `K` that is finite and étale over `k[ξ, 1 / Δ]`, for coordinates
`ξ` indexed by `σ` and a polynomial `Δ`. The elements of this subalgebra are the regular functions.

The coordinates are a transcendence basis of `K` (`EtaleModel.isTranscendenceBasis`). For `k ⊆ ℂ`
and finite `σ`, the complex points of the model form a Riemann domain over `ℂ^σ`
(`M.etale.domain`), on which the regular functions are holomorphic.
`Lib.Complex.Variety.EtaleModelExistence` shows that models exist.
-/

open MvPolynomial Topology
open FunctionField (partials)

/-- An étale model of the function field `K / k` with the coordinates `ξ`: an affine variety with
function field `K` that `ξ` makes finite and étale over the complement of a hypersurface `Δ = 0` in
`𝔸^σ`. An example is the curve `y² = f(x)` without the zeros of `f`, with coordinate `x` and
`Δ = f`, in characteristic zero and for `f` not a square. -/
structure EtaleModel (k : Type*) {K σ : Type*} [Field k] [Field K] [Algebra k K] (ξ : σ → K) where
  /-- The coordinate ring. Its elements are called the regular functions of the model. -/
  ring : Subalgebra k K
  /-- The field `K` is the field of fractions of the coordinate ring. -/
  [isFractionRing : IsFractionRing ring K]
  /-- The coordinates are regular, so they define a map to `𝔸^σ`. -/
  coord_mem (i : σ) : ξ i ∈ ring
  /-- The polynomial `Δ` whose zero set is removed from `𝔸^σ`. -/
  discr : MvPolynomial σ k
  /-- The coordinate ring is a finite étale algebra over `k[ξ, 1 / Δ]`. -/
  finiteEtale : Algebra.FiniteEtaleAway (fun i ↦ (⟨ξ i, coord_mem i⟩ : ring)) discr

namespace EtaleModel

attribute [instance] isFractionRing

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] {ξ : σ → K}
  (M : EtaleModel k ξ)

/-- The coordinates `ξ` as regular functions. -/
abbrev coord (i : σ) : M.ring := ⟨ξ i, M.coord_mem i⟩

/-- The coordinate ring is étale over the polynomial ring `k[ξ]`. -/
theorem etale : Algebra.IsEtaleCoordinates k M.coord :=
  M.finiteEtale.etale

instance [Finite σ] : Algebra.Smooth k M.ring := M.etale.smooth

include M in
/-- A field with an étale model in finitely many coordinates is finitely generated over `k`. -/
theorem fg_field [Finite σ] : Algebra.EssFiniteType k K :=
  have : Algebra.EssFiniteType M.ring K := .of_isLocalization K (nonZeroDivisors M.ring)
  .comp k M.ring K

include M in
/-- The coordinates of a model are a transcendence basis of the field. -/
theorem isTranscendenceBasis : IsTranscendenceBasis k ξ :=
  have : Algebra.IsAlgebraic M.ring K := IsLocalization.isAlgebraic K (nonZeroDivisors M.ring)
  M.etale.isTranscendenceBasis.algebraMap_comp (A := K)

/-- In characteristic zero and for finitely many coordinates, the partial derivatives of `K` with
respect to the coordinates extend those of the coordinate ring. -/
theorem coe_partials [CharZero k] [Fintype σ] (r : σ) (a : M.ring) :
    partials k M.coord r a = partials k ξ r a := by
  classical
  set δ := partials k ξ r
  have chain : δ a = ∑ i, (partials k M.coord i a : K) • δ (ξ i) :=
    M.etale.apply_algHom M.ring.val δ a
  simp [chain, δ, M.isTranscendenceBasis.1.partials_apply]

/-! ### Complex points -/

variable [Algebra k ℂ]

/-- The complex points of the model: the `k`-algebra homomorphisms from its coordinate ring to `ℂ`,
with the topology of pointwise convergence. -/
abbrev Point : Type _ := ComplexPoint k M.ring

variable [Fintype σ]

/-- A tuple of regular functions is a holomorphic map on the complex points. -/
theorem holomorphic_comp {ν : Type*} [Fintype ν] (y : ν → M.ring) :
    M.etale.domain.Holomorphic (· ∘ y) :=
  fun x ↦ .pi fun i ↦ ComplexPoint.holomorphic_apply M.etale (y i) x

/-- The algebraic partial derivatives compute the derivative of a tuple `y` of regular functions in
each direction `v`. -/
theorem fderiv_comp {ν : Type*} [Fintype ν] (y : ν → M.ring) (x : M.Point) (v : σ → ℂ) :
    M.etale.domain.fderiv ℂ (· ∘ y) x v = ∑ r, v r • x ∘ partials k M.coord r ∘ y := by
  -- The `i`-th coordinate is the `i`-th component of the projection.
  have coords (i) : M.etale.domain.fderiv ℂ (· (M.coord i)) x v = v i := by
    simpa [RiemannDomain.fderiv_proj] using!
      M.etale.domain.holomorphic_proj.fderiv_map (.proj i) x v
  -- The derivative of the tuple is the tuple of the derivatives.
  ext c
  calc _ = M.etale.domain.fderiv ℂ (· (y c)) x v :=
        ((M.holomorphic_comp y).fderiv_map (.proj c) x v).symm
    _ = _ := by
        rw [ComplexPoint.fderiv_apply M.etale (ComplexPoint.holomorphic_apply M.etale)]
        simp [coords, mul_comm]

end EtaleModel

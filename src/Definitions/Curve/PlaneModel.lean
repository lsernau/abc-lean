import Mathlib

/-!
# Plane models of function fields

A curve over a perfect field is birational to a plane curve `G(x, y) = 0`. This file defines
what that means for a field extension `K / k`, in practice the function field of a curve over `k`:
two elements `x`, `y` generate `K`, and `G` is their irreducible equation (`Curve.IsPlaneModel`).
The plane curve may be singular.
-/

open IntermediateField MvPolynomial

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `G` is an irreducible polynomial with `G(x, y) = 0`, where `x` is transcendental over `k`. So
`(x, y)` is a generic point of the plane curve `G = 0`, which is not a union of vertical lines; the
elements `x` and `y` need not generate `K`. They determine `G` up to a nonzero factor in `k`. -/
structure IsIrreducibleEquation (G : MvPolynomial (Fin 2) k) (x y : K) : Prop where
  /-- The polynomial `G` is irreducible over `k`, not necessarily over an algebraic closure. -/
  irreducible : Irreducible G
  /-- The first coordinate `x` is transcendental over `k`: it is not a constant function. -/
  transcendental : Transcendental k x
  /-- The equation `G(x, y) = 0` holds. -/
  aeval_eq_zero : aeval ![x, y] G = 0

/-- `G(x, y) = 0` is a plane model of `K / k`: it is an irreducible equation and `K = k(x, y)`. So
`K` is the function field of the plane curve `G = 0`, with coordinate functions `x` and `y`. -/
structure IsPlaneModel (G : MvPolynomial (Fin 2) k) (x y : K) :
    Prop extends IsIrreducibleEquation G x y where
  /-- The coordinates generate `K` over `k`. -/
  adjoin_eq_top : k⟮x, y⟯ = ⊤

end Curve

import Lib.Polynomial.Derivative.Directional

/-!
# The Jacobian matrix and the Zariski tangent space

This file defines the Zariski tangent space of a set of polynomials over a ring `R` at a point `x`
with coordinates in a field `F` that is an `R`-algebra (`zariskiTangentSpace`).

At a common zero `x` of a family `ρ` it is the kernel of the Jacobian matrix
`Derivation.jacobian pderiv ρ` at `x` (`zariskiTangentSpace_range`). These notions are
used for smooth systems of equations (`Lib.Projective.Smooth.System`) and for tangent vectors in
`New.Vojta`.
-/

namespace MvPolynomial

variable {R F ι κ : Type*} [CommRing R] [Field F] [Algebra R F] [Fintype ι]

/-- The Zariski tangent space at `x` to the scheme over `F` defined by those polynomials of `S` that
vanish at `x`: the vectors in whose direction each of them has derivative zero at `x`. The
polynomials of `S` that do not vanish at `x` impose no condition. -/
noncomputable def zariskiTangentSpace (S : Set (MvPolynomial ι R)) (x : ι → F) :
    Submodule F (ι → F) where
  carrier := {u | ∀ P ∈ S, aeval x P = 0 → derivAlong x u P = 0}
  add_mem' := by simp +contextual
  zero_mem' := by simp
  smul_mem' := by simp +contextual

/-- At a common zero `x` of the polynomials `ρ i`, their Zariski tangent space is the kernel of
their Jacobian matrix. -/
theorem zariskiTangentSpace_range {ρ : κ → MvPolynomial ι R} {x : ι → F}
    (zero : ∀ i, aeval x (ρ i) = 0) : zariskiTangentSpace (.range ρ) x =
      ((Derivation.jacobian pderiv ρ).map (aeval x)).mulVecLin.ker := by
  ext u
  simp [zariskiTangentSpace, zero, _root_.funext_iff, Matrix.mulVec, dotProduct, derivAlong_apply,
    mul_comm]

end MvPolynomial

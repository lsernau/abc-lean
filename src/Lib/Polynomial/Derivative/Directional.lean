import Lib.Derivation.Basic

/-!
# Directional derivatives of polynomials

This file defines the derivative of a polynomial at a point in a direction and proves the rules of
calculus for it. Here `P` is a polynomial in finitely many variables over a commutative ring `R`,
and the point `x` and the direction `v` have coordinates in a commutative `R`-algebra `A`. The
derivative `derivAlong x v P` is `∑ l, v l * (∂P/∂X l)(x)`; no topology is involved.

It is bilinear in `v` and `P`, obeys the product rule, and satisfies the chain rule for a
renaming of the variables (`derivAlong_rename`) and for a derivation
(`Derivation.apply_aeval_eq_derivAlong`). Over a complete normed field it is the Fréchet
derivative (`hasFDerivAt_aeval`). It is used for Jacobian matrices and
Zariski tangent spaces (`Lib.Polynomial.Derivative.Jacobian`) and for smoothness of projective
varieties.
-/

namespace MvPolynomial

variable {σ τ R A : Type*} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A]

/-- The derivative of the polynomial `P` at the point `x` in the direction `v`: the sum of the
partial derivatives of `P` at `x`, weighted by the coordinates of `v`. It is bilinear. -/
noncomputable def derivAlong (x : σ → A) : (σ → A) →ₗ[A] MvPolynomial σ R →ₗ[R] A :=
  Fintype.linearCombination A fun l ↦ (aeval x).toLinearMap ∘ₗ (pderiv l).toLinearMap

variable (x v : σ → A) (P Q : MvPolynomial σ R)

theorem derivAlong_apply : derivAlong x v P = ∑ l, v l * aeval x (pderiv l P) := by
  simp [derivAlong, Fintype.linearCombination_apply]

@[simp] theorem derivAlong_C (r : R) : derivAlong x v (C r : MvPolynomial σ R) = 0 := by
  simp [derivAlong_apply]

@[simp] theorem derivAlong_one : derivAlong x v (1 : MvPolynomial σ R) = 0 := by
  simp [derivAlong_apply]

@[simp] theorem derivAlong_X (l : σ) : derivAlong x v (X l : MvPolynomial σ R) = v l := by
  classical
  simp [derivAlong_apply, Pi.single_apply, apply_ite]

/-- The product rule for directional derivatives. -/
theorem derivAlong_mul :
    derivAlong x v (P * Q) = derivAlong x v P * aeval x Q + aeval x P * derivAlong x v Q := by
  simp only [derivAlong_apply, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (aeval x P)]

/-! ### Chain rules -/

/-- The chain rule for a renaming `f` of the variables: the point and the direction are composed
with `f`. -/
theorem derivAlong_rename [Fintype τ] (f : τ → σ) (P : MvPolynomial τ R) :
    derivAlong x v (rename f P) = derivAlong (x ∘ f) (v ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P t hP => simp [derivAlong_mul, hP, aeval_rename]

/-- The chain rule for an `R`-derivation `D`: `D (P(x))` is the derivative of `P` at `x` in the
direction `D x`. -/
theorem _root_.Derivation.apply_aeval_eq_derivAlong (D : Derivation R A A) (x : σ → A)
    (P : MvPolynomial σ R) : D (aeval x P) = derivAlong x (D ∘ x) P := by
  simp [D.map_aeval_eq_sum_pderiv, derivAlong_apply, mul_comm]

/-- Over a complete normed field, `v ↦ derivAlong x v P` is the Fréchet derivative of `P` at `x`. -/
theorem hasFDerivAt_aeval {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Algebra R 𝕜]
    (P : MvPolynomial σ R) (x : σ → 𝕜) :
    HasFDerivAt (aeval · P) ((derivAlong x).flip P).toContinuousLinearMap x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using (hasFDerivAt_const _ x).congr_fderiv (by ext; simp)
  | add P Q hP hQ => simpa using hP.fun_add hQ
  | mul_X P i hP =>
    simpa using (hP.fun_mul (hasFDerivAt_apply i x)).congr_fderiv
      (by ext; simp [derivAlong_mul, add_comm, mul_comm])

end MvPolynomial

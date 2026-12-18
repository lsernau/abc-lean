import Lib.Polynomial.Derivative.Directional

/-!
# Derivations acting on the coefficients of a polynomial

This file proves the chain rule for the value of a polynomial when a derivation acts both on the
point and on the coefficients. For a `k`-derivation `δ` of a commutative ring `R` and a polynomial
`P` over `R`, `δ.onCoeffs P` is the polynomial obtained by applying `δ` to each coefficient.

Let `D` be a `k`-derivation of an `R`-algebra `A` that extends `δ`. Then `D (P(x))` is the value at
`x` of `δ.onCoeffs P` plus the derivative of `P` at `x` in the direction `D x`. The same holds
with a linear combination of several `δ` (`Derivation.apply_aeval_eq_sum_add_derivAlong`). The proof
is by induction on `P`. The file is used in `Lib.Birational.BaseLocus` and
`Lib.Projective.Hypersurface.Orbit`.
-/

namespace MvPolynomial

variable {k σ R A : Type*} [CommRing k] [CommRing R] [CommRing A] [Algebra k R]
    (δ : Derivation k R R)

@[simp] theorem onCoeffs_monomial (α : σ →₀ ℕ) (a : R) :
    δ.onCoeffs (monomial α a) = monomial α (δ a) := δ.onCoeffs_single ..

@[simp] theorem onCoeffs_C (a : R) :
    δ.onCoeffs (C a : MvPolynomial σ R) = C (δ a) := δ.onCoeffs_single ..

@[simp] theorem onCoeffs_X (i : σ) : δ.onCoeffs (X i) = 0 := by
  simp [X]

/-- **The chain rule** for a derivation that also acts on the coefficients. Let `D` act on `R` as a
combination of derivations `δ l` with weights `c l ∈ A`. Then `D (P(x))` is the same combination of
the values at `x` of `P` with `δ l` applied to its coefficients, plus the derivative of `P` at `x`
in the direction `D x`. -/
theorem _root_.Derivation.apply_aeval_eq_sum_add_derivAlong {ρ : Type*} [Fintype ρ] [Fintype σ]
    [Algebra R A] [Algebra k A] {D : Derivation k A A} (δ : ρ → Derivation k R R) (c : ρ → A)
    (extension : ∀ r, D (algebraMap R A r) = ∑ l, δ l r • c l) (x : σ → A) (P : MvPolynomial σ R) :
    D (aeval x P) = ∑ l, aeval x ((δ l).onCoeffs P) * c l + derivAlong x (D ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [extension, Algebra.smul_def]
  | add P Q hP hQ => simp [hP, hQ, add_mul, Finset.sum_add_distrib, add_add_add_comm]
  | mul_X P i hP =>
    simp [hP, derivAlong_mul, mul_add, Finset.mul_sum, mul_assoc]
    ring

end MvPolynomial

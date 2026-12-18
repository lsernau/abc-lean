import Lib.Polynomial.Divisibility.Relations
import Lib.Field.Transcendence.Derivation
import Mathlib

/-!
# Bivariate polynomials: evaluation and partial derivatives

This file supplies the calculus of polynomials in `R[X][Y]` over a commutative ring `R`, for the
files on plane curves and on elimination. The derivative in `Y` is `Polynomial.derivative`, and
`derivX` is the derivative in `X`. Coefficients, degrees and values are compared with those in
`MvPolynomial (Fin 2) R`, where `X` is the variable `0` and `Y` the variable `1`. With Mathlib's
comparison of the derivatives this gives the chain rule `δ G(x, y) = G_X(x, y) δ x + G_Y(x, y) δ y`
for a derivation `δ` (`Derivation.map_aevalAeval`).
-/

open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]

/-! ### The partial derivatives -/

/-- The partial derivative in `X`: differentiate each coefficient. -/
noncomputable abbrev derivX : Derivation R R[X][Y] R[X][Y] := derivative'.onCoeffs

@[simp] theorem derivX_map_C (q : R[X]) : derivX (q.map C) = 0 := by
  ext n : 2
  simp

/-- The partial derivatives in `X` and in `Y` commute. -/
theorem derivative_derivX (G : R[X][Y]) :
    derivative (derivX G) = derivX (derivative G) := by
  ext n : 2
  simp [coeff_derivative, mul_comm]

/-- The derivative in `X` commutes with a change of the coefficient ring. -/
theorem derivX_map (φ : R →+* S) (G : R[X][Y]) :
    derivX (G.map (mapRingHom φ)) = (derivX G).map (mapRingHom φ) :=
  AddMonoidAlgebra.ext (Finsupp.ext (by simp))

/-- The two partial derivatives, in `X` and in `Y`, like `MvPolynomial.pderiv`. -/
noncomputable abbrev partials : Fin 2 → Derivation R R[X][Y] R[X][Y] :=
  ![derivX, derivative'.restrictScalars R]

/-! ### Comparison with `MvPolynomial (Fin 2) R` -/

/-- The coefficient of `G` at the exponent `a`, as a polynomial in two variables, is its coefficient
of `X ^ a 0 * Y ^ a 1`. -/
theorem coeff_equivMvPolynomial (G : R[X][Y]) (a : Fin 2 →₀ ℕ) :
    (equivMvPolynomial R G).coeff a = (G.coeff (a 1)).coeff (a 0) := by
  -- Both sides are additive, so let `G` be a monomial `r X ^ i Y ^ j`.
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add P Q hP hQ => simp [hP, hQ]
    | monomial i r =>
      rw [coeff_monomial, Finsupp.single_apply]
      split_ifs <;> simp [← C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, Finsupp.ext_iff, eq_comm, *]

theorem equivMvPolynomial_map (φ : R →+* S) (G : R[X][Y]) :
    equivMvPolynomial S (G.map (mapRingHom φ)) = MvPolynomial.map φ (equivMvPolynomial R G) := by
  ext a
  simp [coeff_equivMvPolynomial, MvPolynomial.coeff_map]

/-- Evaluation at `(x, y)` is the same in both rings, as `equivMvPolynomial` is evaluation at the
two variables. -/
theorem aeval_equivMvPolynomial (x y : A) (G : R[X][Y]) :
    MvPolynomial.aeval ![x, y] (equivMvPolynomial R G) = aevalAeval x y G :=
  have same : (MvPolynomial.aeval ![x, y]).comp (equivMvPolynomial R) = aevalAeval x y := by
    ext <;> simp
  congr($same G)

/-- The degree in the variable `1` is the degree in `Y`. -/
theorem degreeOf_one_equivMvPolynomial (G : R[X][Y]) :
    (equivMvPolynomial R G).degreeOf 1 = G.natDegree := by
  refine eq_of_forall_ge_iff fun n ↦ ?_
  rw [MvPolynomial.degreeOf_le_iff, natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro le i lt
    ext j
    simpa [coeff_equivMvPolynomial, lt.not_ge] using le (.single 0 j + .single 1 i)
  · intro zero a mem
    by_contra! lt
    simp [coeff_equivMvPolynomial, zero _ lt] at mem

/-! ### Evaluation at a point -/

/-- A bivariate polynomial has the same value at `(x, y)` in `MvPolynomial (Fin 2) R` and in
`R[X][Y]`. -/
theorem eval_equivMvPolynomial (x y : R) (G : R[X][Y]) :
    MvPolynomial.eval ![x, y] (equivMvPolynomial R G) = G.evalEval x y := by
  rw [← coe_aevalAeval_eq_evalEval, ← aeval_equivMvPolynomial, MvPolynomial.aeval_eq_eval]

/-- Evaluation at a point is unchanged by an extension of the coefficients. -/
theorem aevalAeval_map_algebraMap [Algebra R S] [Algebra S A] [IsScalarTower R S A] (x y : A)
    (G : R[X][Y]) :
    aevalAeval x y (G.map (mapRingHom (algebraMap R S))) = aevalAeval x y G := by
  simp only [← aeval_equivMvPolynomial, equivMvPolynomial_map, MvPolynomial.aeval_map_algebraMap]

/-- Evaluation at `(x, y)` is substitution of `x` in the coefficients, then evaluation at `y`. -/
theorem aevalAeval_eq_eval₂ (x y : A) (G : R[X][Y]) :
    aevalAeval x y G = G.eval₂ (aeval x : R[X] →ₐ[R] A).toRingHom y := by
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, eval₂_add, hP, hQ]
  | monomial n p => simp [← C_mul_X_pow_eq_monomial]

/-! ### The chain rule -/

/-- **The chain rule** `δ p(x, y) = p_X(x, y) δ x + p_Y(x, y) δ y`, for a derivation `δ` of `A`. -/
theorem _root_.Derivation.map_aevalAeval (δ : Derivation R A A) (x y : A) (p : R[X][Y]) :
    δ (aevalAeval x y p) =
      aevalAeval x y (derivX p) * δ x + aevalAeval x y (derivative p) * δ y := by
  simpa only [Fin.sum_univ_two, pderiv_zero_equivMvPolynomial, pderiv_one_equivMvPolynomial,
    aeval_equivMvPolynomial] using! δ.map_aeval_eq_sum_pderiv ![x, y] (equivMvPolynomial R p)

end Polynomial.Bivariate

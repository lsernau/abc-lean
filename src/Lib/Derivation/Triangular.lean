import Lib.Polynomial.Multivariate.TaylorMatrix

/-!
# A determinant of Taylor coefficients

Let `R` be a commutative ring with elements `a j`, and let `F` be a power series over `R`. For
multi-indices `μ`, `ν` with entries less than `d`, the matrix of the coefficients of `X ^ μ` in
`(a + X) ^ ν F` has as determinant a power of `F(0)` (`det_coeff_prod_pow_mul`), since it is a
product of two triangular matrices. If `F` is the Taylor series of `f` in étale coordinates `t`, the
entries are the `∂ ^ μ (t ^ ν f) / μ!`, and no derivative of `f` occurs in the determinant. The
theorem is used to bound heights by interpolation in
`New.Period.Translates.AuxiliaryForms.BorderedInterpolation`.
-/

open Matrix MvPowerSeries
open MvPolynomial (boxExponent)

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- Let `μ` and `ν` run over the `n` multi-indices with entries less than `d`. The matrix of the
coefficients of `X ^ μ` in `(a + X) ^ ν F` has the determinant `F(0) ^ n`. -/
theorem MvPowerSeries.det_coeff_prod_pow_mul (a : σ → R) (d : ℕ) (F : MvPowerSeries σ R) :
    (of fun ν μ : σ → Fin d => ((∏ j, (C (a j) + X j) ^ (ν j : ℕ)) * F).coeff (boxExponent μ)).det =
      constantCoeff F ^ Fintype.card (σ → Fin d) := by
  -- By the binomial theorem the matrix is a Taylor matrix times the matrix `Q` for the `X ^ κ F`.
  set m : (σ → Fin d) ↪ _ := boxExponent
  have binomial (ν : σ → Fin d) :
      ∏ j, (C (a j) + X j) ^ (ν j : ℕ) = ∑ κ, taylorMatrix a κ ν • monomial (m κ) 1 := by
    have expansion := MvPolynomial.taylor_monomial_boxExponent a ν
    rw [MvPolynomial.monomial_eq] at expansion
    simpa [add_comm] using congr(MvPolynomial.coeToMvPowerSeries.ringHom $expansion)
  let Q := of fun κ μ => (monomial (m κ) 1 * F).coeff (m μ)
  -- The Taylor matrix has determinant one, and `Q` is triangular.
  have det_taylor : (taylorMatrix a : Matrix (σ → Fin d) _ R).det = 1 :=
    det_submatrix_taylorMatrix a (.refl _)
  have triangular (μ κ) (ne : Q κ μ ≠ 0) : μ = κ ∨ m κ < m μ :=
    have le : m κ ≤ m μ := by_contra fun not_le => ne (by simp [Q, coeff_monomial_mul, not_le])
    le.eq_or_lt.imp_left fun same => m.injective same.symm
  calc _ = ((taylorMatrix a)ᵀ * Q).det := by
        congr with ν μ
        simp [binomial, Q, Matrix.mul_apply, Finset.sum_mul]
    _ = Qᵀ.det := by simp [det_taylor]
    _ = ∏ μ, Q μ μ := det_eq_prod_diag_of_triangular _ triangular
    _ = _ := by simp [Q, coeff_monomial_mul]

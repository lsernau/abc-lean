import Lib.Group.AddChar

/-!
# The power series with given power sums

Let `A` be a `ℚ`-algebra. If `η M = ∑ αᵢ ^ M` are the power sums of finitely many `αᵢ ∈ A`, then
`∏ (1 - αᵢ X) = exp (-∑ η M X ^ M / M)`, the sum taken over `M ≥ 1`. This file studies the right
side for an arbitrary sequence `η` (`ofPowerSums`).

It turns sums of sequences into products, as `exp (g + h) = exp g * exp h` (`subst_add_exp`), and it
commutes with ring homomorphisms (`map_ofPowerSums`). For the power sums of the `a`-th roots of `w`
the exponent is `log (1 - w X ^ a)`, so the series is the binomial `1 - w X ^ a`
(`ofPowerSums_binomial`). `Lib.PowerSeries.PolarProduct` uses these facts to find binomial factors
of a series in two variables.
-/

open scoped PowerSeries

namespace PowerSeries

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] {g h : A⟦X⟧}

theorem constantCoeff_subst_exp (hg : constantCoeff g = 0) :
    constantCoeff ((exp A).subst g) = 1 :=
  (constantCoeff_subst_of_constantCoeff_zero hg _).trans constantCoeff_exp

/-- For series without constant term, `exp (g + h) = exp g * exp h`. -/
theorem subst_add_exp (hg : constantCoeff g = 0) (hh : constantCoeff h = 0) :
    (exp A).subst (g + h) = (exp A).subst g * (exp A).subst h := by
  -- After multiplication by the unit `exp (-(g + h))`, both sides have the derivative `0` and the
  -- constant term `1`.
  have : HasUniqueDiv A := .of_module_rat A
  have chain {g} (hg : constantCoeff g = 0) :
      derivative ((exp A).subst g : A⟦X⟧) = (exp A).subst g * derivative g := by
    rw [derivative_subst (.of_constantCoeff_zero' hg), derivative_exp]
  have unit : IsUnit ((exp A).subst (-(g + h)) : A⟦X⟧) := by
    simp [isUnit_iff_constantCoeff, constantCoeff_subst_exp, hg, hh]
  refine unit.mul_right_cancel (derivative.ext ?_ (by simp [constantCoeff_subst_exp, hg, hh]))
  -- Each side is multiplied by the sum of the derivatives of its exponents, which is zero.
  simp [chain, hg, hh]
  ring

/-- The series `exp (-∑ η M X ^ M / M)`, the sum taken over `M ≥ 1`, as a map that turns sums of
sequences into products. If `η M = ∑ αᵢ ^ M`, it is `∏ (1 - αᵢ X)`. The term `η 0` plays no role. -/
noncomputable def ofPowerSums : AddChar (ℕ → A) A⟦X⟧ where
  toFun η := (exp A).subst (mk fun M => -(M : ℚ)⁻¹ • η M)
  map_zero_eq_one' := by simpa using! subst_zero_eq_C_constantCoeff (f := exp A)
  map_add_eq_mul' η ξ := by
    rw [← subst_add_exp (by simp) (by simp)]
    simp only [Pi.add_apply, smul_add]
    rfl

theorem constantCoeff_ofPowerSums (η : ℕ → A) : constantCoeff (ofPowerSums η) = 1 :=
  constantCoeff_subst_exp (by simp)

/-- A ring homomorphism `φ`, applied to the coefficients, takes the series with power sums `η M` to
the series with power sums `φ (η M)`. -/
theorem map_ofPowerSums (φ : A →+* B) (η : ℕ → A) :
    map φ (ofPowerSums η) = ofPowerSums fun M => φ (η M) := by
  -- The map `φ` commutes with substitution, fixes `exp` and acts on the exponent `g` termwise.
  let g : A⟦X⟧ := mk fun M => -(M : ℚ)⁻¹ • η M
  have exponent : map φ g = mk fun M => -(M : ℚ)⁻¹ • φ (η M) := by
    ext
    simp [g, map_rat_smul]
  calc map φ ((exp A).subst g) = (map φ (exp A)).subst (map φ g) :=
        map_subst (.of_constantCoeff_zero' (by simp [g])) _
    _ = _ := by
        rw [map_exp, exponent]
        rfl

/-- For `a ≠ 0`, the binomial `1 - w X ^ a` has the power sums of the `a`-th roots of `w`: they are
`a w ^ k` for `M = k a`, and zero if `a` does not divide `M`. -/
theorem ofPowerSums_binomial {a : ℕ} (ha : a ≠ 0) (w : A) :
    ofPowerSums (fun M : ℕ => ∑ x ∈ M.divisorsAntidiagonal with x.2 = a, a • w ^ x.1) =
      1 - C w * X ^ a := by
  -- The exponent is `-∑ w ^ k X ^ (a k) / k = l (X ^ a)`, for `l = log (1 - w X)`.
  simp only [Finset.sum_filter, Finset.sum_ite_eq',
    Nat.sum_divisorsAntidiagonal' fun k b : ℕ => if b = a then a • w ^ k else 0]
  let l := rescale (-w) (log A)
  have coeff_l (k : ℕ) : coeff k l = -(k : ℚ)⁻¹ • w ^ k := by
    simp +contextual [l, div_eq_mul_inv, pow_succ, ← mul_assoc, ← mul_pow, Algebra.smul_def,
      mul_comm (w ^ k)]
  have exponent : (mk fun M : ℕ => -(M : ℚ)⁻¹ • if a ∈ M.divisors then a • w ^ (M / a) else 0) =
      expand a ha l := ext fun M => by
    by_cases dvd : a ∣ M
    · obtain ⟨k, rfl⟩ := dvd
      simp +contextual [coeff_l, ha, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, -nsmul_eq_mul]
    · simp [dvd, coeff_expand]
  -- Substitute `-w X` in `exp (log (1 + X)) = 1 + X`, and then `X ^ a`.
  have linear : (exp A).subst l = rescale (-w) (1 + X) := by
    simp only [l, ← subst_exp_log, rescale_eq_subst, subst_comp_subst_apply .log (.smul_X' _)]
  have small : HasSubst l := .of_constantCoeff_zero' (by simpa using coeff_l 0)
  calc _ = (exp A).subst (expand a ha l) := congr((exp A).subst $exponent)
    _ = expand a ha ((exp A).subst l) := (expand_subst a ha small _).symm
    _ = _ := by simp [linear, sub_eq_add_neg, expand_C]

end PowerSeries

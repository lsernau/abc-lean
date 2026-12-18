import Lib.Padic.Ring.Basic
import Lib.Valuation.Congruence
import Lib.Valuation.Gauss.Norm

/-!
# The `p`-adic Schwarz lemma and three circles theorem

This file bounds the values of a power series `F` in several variables with integral coefficients. A
point is a ring homomorphism `w` on the series, and its coordinates `w (X i)` lie in an ideal `J`.
If `F` has order at least `N`, then `w F` lies in `J ^ N` (Schwarz lemma,
`MvPowerSeries.map_mem_pow`). Now let coefficients and values lie in a valuation ring with infinite
residue field, complete for `J`, let points fix the coefficients, and let `c ≠ 0` lie in `J`. If
`c ^ m` divides the values of `F` on the polydisc of radius `|c|`, then `c ^ (m - d)` divides its
coefficients of degree `d`, as a polynomial attains its Gauss norm (Cauchy's estimates,
`MvPowerSeries.pow_sub_degree_dvd_coeff`). So its values on the larger polydisc with coordinates in
`J` lie in `J ^ m` (a form of the three circles theorem,
`MvPowerSeries.map_mem_pow_three_circles`). The results are used
in `New.Period.Display.Transfer`, to pass from high vanishing at one point to smallness at another.

Reference: Robba, Lemmes de Schwarz et lemmes d'approximations p-adiques en plusieurs variables,
Invent. Math. 48, 1978.
-/

open IsLocalRing

variable {σ A B : Type} [Fintype σ] [CommRing A] [CommRing B] {m : ℕ} {F : MvPowerSeries σ A}

namespace MvPowerSeries

/-- **The Schwarz lemma.** At a point with coordinates in `J`, a series of order at least `m` has
its value in `J ^ m`. -/
theorem map_mem_pow {J : Ideal B} {w : MvPowerSeries σ A →+* B} (mem : ∀ i, w (X i) ∈ J)
    (order : F ∈ idealOfVars σ A ^ m) : w F ∈ J ^ m :=
  Ideal.map_mem_pow (idealOfVars_le_iff.2 mem) order

variable {K : Type} [Field K] {O : ValuationSubring K} [Infinite (ResidueField O)] {J : Ideal O}
  [IsAdicComplete J O] {F : MvPowerSeries σ O} {c : O} (ne : c ≠ 0) (c_mem : c ∈ J)
  (values : ∀ u : MvPowerSeries σ O →+* O, u.comp C = .id O → (∀ i, c ∣ u (X i)) → c ^ m ∣ u F)
include ne c_mem values

/-- **Cauchy's estimates.** Let `O` be a valuation ring with infinite residue field that is complete
for an ideal `J`, and let `c ≠ 0` lie in `J`. If `c ^ m` divides all values of the series `F` on the
closed polydisc of radius `|c|`, then `c ^ (m - d)` divides its coefficients of degree `d`. -/
theorem pow_sub_degree_dvd_coeff (α : σ →₀ ℕ) : c ^ (m - α.degree) ∣ coeff α F := by
  obtain le | lt := le_or_gt m α.degree
  · simp [le]
  -- Let `Q` be the truncation of `F` below the degree `m`, and `P = Q(c X)`. At each integral point
  -- `s` off the zeros of some `R ≠ 0` over the residue field, `P(s)` is as large as each
  -- coefficient.
  let Q := truncTotal m F
  let P := ∑ β ∈ Q.support, MvPolynomial.monomial β (c ^ β.degree * Q.coeff β)
  obtain ⟨R, R_ne, -, largest⟩ := O.maximum_principle (P.map O.subtype)
  obtain ⟨s, off⟩ : ∃ s : σ → O, R.eval (residue O ∘ s) ≠ 0 :=
    residue_surjective.comp_left.exists.1 (not_forall.1 (mt MvPolynomial.funext R_ne))
  have dvd : P.eval s ∣ P.coeff α := O.dvd_iff_valuation_le.2 <|
    (largest s off α).trans_eq congr(O.valuation $(MvPolynomial.map_eval O.subtype ..)).symm
  have coefficient : P.coeff α = c ^ α.degree * coeff α F := by
    classical simp +contextual [P, Q, coeff_truncTotal _ lt]
  -- Modulo `c ^ m` the value `P(s) = Q(c s)` is the value of `F` at the point `u = c s`.
  obtain ⟨u, ⟨u_C, u_X⟩, -⟩ := existsUnique_eval (.id O) fun i ↦ J.mul_mem_right (s i) c_mem
  have polynomial : u.comp MvPolynomial.coeToMvPowerSeries.ringHom = MvPolynomial.eval (c * s ·) :=
    MvPolynomial.ringHom_ext (by simpa using RingHom.congr_fun u_C) (by simp [u_X])
  have value : u Q = P.eval s := congr($polynomial Q).trans <| by
    simp [P, Q.eval_eq', MvPolynomial.eval_monomial, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, mul_assoc, mul_left_comm]
  have tail : c ^ m ∣ u (F - Q) := Ideal.mem_span_singleton_pow.1 <|
    map_mem_pow (by simp [u_X, Ideal.mem_span_singleton]) (sub_truncTotal_mem_idealOfVars_pow ..)
  rw [map_sub, value, dvd_sub_right (values u u_C (by simp [u_X]))] at tail
  -- So `c ^ m` divides `P(s)` and the coefficient of `P`. Cancel `c ^ |α|`.
  rw [← mul_dvd_mul_iff_left (pow_ne_zero α.degree ne), ← pow_add, Nat.add_sub_cancel' lt.le]
  exact tail.trans (dvd.trans coefficient.dvd)

/-- **A form of the three circles theorem.** Let `O` be a valuation ring with infinite residue field
that is complete for an ideal `J`, and let `c ≠ 0` lie in `J`. If `c ^ m` divides all values of the
series `F` on the closed polydisc of radius `|c|`, then its value at each point `w` that fixes the
coefficients and has coordinates in `J` lies in `J ^ m`. -/
theorem map_mem_pow_three_circles {w : MvPowerSeries σ O →+* O} (w_C : w.comp C = .id O)
    (mem : ∀ i, w (X i) ∈ J) : w F ∈ J ^ m := by
  -- The series lies in `(J, X) ^ m`, and `w` maps `(J, X)` into `J`.
  have le : J.comap constantCoeff ≤ J.comap w := fun G small ↦ by
    simpa using add_mem (eqModIdeal_comp_constantCoeff w_C mem G) small
  exact Ideal.map_mem_pow le <| mem_comap_constantCoeff_pow_iff.2 fun α ↦
    Ideal.mem_of_dvd _ (pow_sub_degree_dvd_coeff ne c_mem values α) (J.pow_mem_pow c_mem _)

end MvPowerSeries

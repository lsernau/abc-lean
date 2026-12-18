import Lib.Elimination.Arithmetic.CommonHypersurface
import Lib.Arithmetic.LandauBound
import Lib.Field.Transcendence.Derivation
import Lib.Polynomial.Derivative.Bivariate
import Lib.Valuation.Basic

/-!
# Values of a polynomial in two variables at integer points

This file defines the value of a polynomial in two variables, over any ring, at a point of `ℤ × ℤ`
(`BinaryValues.value`).

The values of finitely many polynomials in `ℚ[u, v]` have a common denominator
(`exists_mul_value_eq_intCast`). Hence modulo `ℤ` they have a common period in both variables
(`exists_value_add_smul_eq_value_add_intCast`), and a composition `P(g)` with `deg P ≠ 1` takes few
values (`hasLandauBound_aeval`). The folder `New.Corollaries.IntegerValues`, which counts the values
of `f`, uses these facts. A polynomial of degree at most two is written by its six coefficients
(`exists_eq_conic`). The last section has the chain rule for Jacobians (`jacobian_aevalAeval`),
where `jacobian D ![u, v]` is the Jacobian determinant of `u`, `v` along two derivations `D`.
-/

open MvPolynomial Filter Set
open FunctionField (jacobian jacobian_fin_two)
open scoped Polynomial

namespace BinaryValues

/-- A binary polynomial: a polynomial in `u = X 0` and `v = X 1` with rational coefficients. -/
abbrev Poly := MvPolynomial (Fin 2) ℚ

variable {R R' ι : Type*} [CommRing R] [CommRing R'] [Finite ι]

/-- The value of a polynomial in two variables at an integer point. -/
noncomputable def value (f : MvPolynomial (Fin 2) R) (z : ℤ × ℤ) : R := eval ![(z.1 : R), z.2] f

/-- An integer point as a point of the real plane. -/
def toReal (z : ℤ × ℤ) : ℝ × ℝ := (z.1, z.2)

/-- Values at integer points commute with a change of the coefficients. -/
theorem value_map (φ : R →+* R') (f : MvPolynomial (Fin 2) R) (z : ℤ × ℤ) :
    value (f.map φ) z = φ (value f z) := by
  rw [value, value, map_eval]
  congr 2 with i
  fin_cases i <;> simp

/-- The value of the composition `P(g)` at `z` is `P(g(z))`. -/
theorem value_aeval (g : Poly) (P : ℚ[X]) (z : ℤ × ℤ) : value (P.aeval g) z = P.eval (value g z) :=
  (Polynomial.aeval_algHom_apply (aeval _) g P).symm

attribute [local instance] algebraMvPolynomial in
/-- The values of finitely many polynomials `fᵢ` at the integer points have a common denominator
`D`: the numbers `D fᵢ(z)` are the values of polynomials `Fᵢ` with integer coefficients. -/
theorem exists_mul_value_eq_intCast (f : ι → Poly) :
    ∃ D > (0 : ℤ), ∃ F : ι → MvPolynomial (Fin 2) ℤ, ∀ i z, D * value (f i) z = value (F i) z := by
  -- `ℚ[u, v]` is the localisation of `ℤ[u, v]` at the positive integers, so that one `D` serves
  -- for all `i`: `Fᵢ = D fᵢ`.
  obtain ⟨⟨_, D, pos, rfl⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finite ((Submonoid.pos ℤ).map (C (σ := Fin 2))) f
  choose F hF using integral
  refine ⟨D, pos, F, fun i z ↦ ?_⟩
  calc D * value (f i) z = value (C D • f i) z := by simp [value, Algebra.smul_def]
    _ = value (F i) z := (congr(value $(hF i) z)).symm.trans (value_map ..)

open Asymptotics Real in
/-- The values at the integers of a rational polynomial whose degree is not one have a Landau bound:
`O(N / √(log N))` of them have absolute value at most `N`. -/
theorem _root_.Polynomial.hasLandauBound_range_eval {R : ℚ[X]} (degree : R.natDegree ≠ 1) :
    (range fun k : ℤ ↦ R.eval (k : ℚ)).HasLandauBound := by
  obtain constant | two_le : R.natDegree = 0 ∨ 2 ≤ R.natDegree := by omega
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 constant
    exact .of_finite (by simp)
  -- In degree at least two, `k² = O(R(k))`, so that `k² ≤ C max |R(k)| 1` for all integers `k`.
  have growth : (.X ^ 2 : ℚ[X]).eval =O[Bornology.cobounded ℚ] R.eval :=
    Polynomial.isBigO_cobounded_of_degree_le
      (by simpa [R.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt two_le)])
  have infinite : Tendsto (Int.cast : ℤ → ℚ) cofinite (Bornology.cobounded ℚ) :=
    tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_norm_cocompact_atTop (E := ℤ))
  obtain ⟨C, C_pos, bound⟩ : ∃ C > 0, ∀ k : ℤ, k ^ 2 ≤ C * max ‖R.eval (k : ℚ)‖ 1 := by
    simpa [Int.norm_eq_abs] using
      bound_of_isBigO_cofinite ((growth.comp_tendsto infinite).prod_rightl fun _ ↦ (1 : ℝ))
  -- So the values up to `N` are taken in the interval `|k| ≤ r = √(C N)`.
  refine .of_cardLE_rpow (A := 2 * √C + 1) (by positivity) one_half_lt_one fun N hN ↦ ?_
  let r := √(C * N)
  have r_nonneg : 0 ≤ r := by positivity
  have count : (Icc ⌈-r⌉ ⌊r⌋).ncard ≤ (2 * √C + 1) * N ^ (1 / 2 : ℝ) := by
    rw [ncard_Icc, ← sqrt_eq_rpow]
    linarith [le_of_abs_le (Int.abs_card_Icc_ceil_floor_sub_le (neg_le_self r_nonneg)),
      sqrt_mul C_pos.le N, one_le_sqrt.2 (one_le_two.trans hN)]
  refine (CardLE.image ⟨finite_Icc .., count⟩ fun k ↦ R.eval (k : ℚ)).mono ?_ le_rfl
  rintro _ ⟨⟨k, rfl⟩, small : ‖R.eval (k : ℚ)‖ ≤ N⟩
  have le : |(k : ℝ)| ≤ r := abs_le_sqrt (by grw [bound, max_le small (by linarith)])
  exact ⟨k, (abs_le.1 le).imp Int.ceil_le.2 Int.le_floor.2, rfl⟩

/-- **Compositions take few values.** If the degree of `P` is not one, the values of `P(g)` on `ℤ²`
have a Landau bound: `O(N / √(log N))` of them have absolute value at most `N`. -/
theorem hasLandauBound_aeval (g : Poly) {P : ℚ[X]} (degree : P.natDegree ≠ 1) :
    (range (value (P.aeval g))).HasLandauBound := by
  -- If `D g` takes integer values, these are values of `R = P(X / D)` at integers.
  obtain ⟨D, pos, G, hG⟩ := exists_mul_value_eq_intCast ![g]
  let R := P.comp (.C (D : ℚ)⁻¹ * .X)
  have R_degree : R.natDegree ≠ 1 := by simpa [R, Polynomial.natDegree_comp, pos.ne'] using degree
  refine (R.hasLandauBound_range_eval R_degree).mono (range_subset_iff.2 fun z ↦ ?_)
  exact ⟨value (G 0) z, by simp [R, ← hG, pos.ne', value_aeval]⟩

/-- The values of finitely many polynomials `fᵢ` have a common period modulo `ℤ`: for some `M > 0`,
the differences `fᵢ(z + M w) - fᵢ(z)` are integers for all integer points `z` and `w`. -/
theorem exists_value_add_smul_eq_value_add_intCast (f : ι → Poly) :
    ∃ M > (0 : ℤ), ∀ i z w, ∃ n : ℤ, value (f i) (z + M • w) = value (f i) z + n := by
  -- Let `Fᵢ = D fᵢ` have integer coefficients. On the line `z + T w` it is a polynomial in `T`
  -- (`onLine`), whose values at `D` and `0` are congruent modulo `D`.
  obtain ⟨D, pos, F, hF⟩ := exists_mul_value_eq_intCast f
  refine ⟨D, pos, fun i z w ↦ ?_⟩
  obtain ⟨n, hn⟩ : D ∣ value (F i) (z + D • w) - value (F i) z := by
    simpa [value, eval_onLine] using (onLine ![z.1, z.2] ![w.1, w.2] (F i)).sub_dvd_eval_sub D 0
  refine ⟨n, mul_left_cancel₀ (Int.cast_ne_zero.2 pos.ne') ?_⟩
  rw [mul_add, hF, hF]
  exact mod_cast eq_add_of_sub_eq' hn

/-! ### Polynomials of degree at most two -/

/-- The polynomial `a u² + b u v + c v² + d u + e v + g`, the general one of degree at most two. -/
noncomputable def conic (a b c d e g : ℚ) : Poly :=
  C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C g

/-- A polynomial of degree at most two is a `conic`. -/
theorem exists_eq_conic {f : Poly} (hf : f.totalDegree ≤ 2) :
    ∃ a b c d e g : ℚ, f = conic a b c d e g := by
  -- Each monomial of `f` is a multiple of one of the six `u ^ i v ^ j` with `i + j ≤ 2`.
  suffices f ∈ Submodule.span ℚ {X 0 ^ 2, X 0 * X 1, X 1 ^ 2, X 0, X 1, 1} by
    simpa [conic, Submodule.mem_span_insert, Submodule.mem_span_singleton, smul_eq_C_mul, add_assoc]
  refine f.as_sum ▸ sum_mem fun m hm ↦ ?_
  have le_two : m 0 + m 1 ≤ 2 := totalDegree_le_iff_fin_two.1 hf m hm
  rw [monomial_eq, ← smul_eq_C_mul, m.prod_fintype _ (by simp), Fin.prod_univ_two]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨_, _⟩ : m 0 ≤ 2 ∧ m 1 ≤ 2 := by omega
  interval_cases m 0 <;> interval_cases m 1 <;> simp_all

/-! ### The chain rule -/

open Polynomial Polynomial.Bivariate in
/-- The chain rule for polynomials written in `R[X][Y]`: the Jacobian of `G(u, v)` and `H(u, v)` is
that of `G` and `H`, evaluated at `(u, v)`, times the Jacobian of `u` and `v`. -/
theorem jacobian_aevalAeval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Fin 2 → Derivation R A A) (u v : A) (G H : R[X][Y]) :
    jacobian D ![aevalAeval u v G, aevalAeval u v H] =
      aevalAeval u v (jacobian partials ![G, H]) * jacobian D ![u, v] := by
  simp only [jacobian_fin_two, Matrix.cons_val, Derivation.map_aevalAeval, map_sub, map_mul,
    Derivation.restrictScalars_apply, derivative'_apply]
  ring

end BinaryValues

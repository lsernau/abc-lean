import New.Period.Translates.AuxiliaryForms.BorderedInterpolation
import Lib.NumberField.Discriminant.SmallField
import Lib.Polynomial.Homogeneous.Homogenize

/-!
# Interpolation on the torus of a number field

This is a tool for `Rotation`, which bounds the terms of a differential operator that have no
derivative along one factor of a domain. There the group `Kˣ` of a number field `K ⊆ ℂ` scales the
coordinates at a CM point by characters `χ j = ∏ φ(u) ^ w j φ`, where `φ` runs over the complex
embeddings of `K`, and the operator gives a polynomial in the `χ j`. Treat the `φ(u)` as independent
variables. The terms wanted are the value at the point `(0, 1, …, 1)` of `ℂ ^ [K : ℚ]`, with `0` at
one embedding `φ₀`. For `K` real quadratic, a polynomial `P(u, u')` in `u` and its conjugate gives
`P(0, 1)`.

Main result (`IsSmallNumberField.hasSmallDenominator_eval`): let the exponents `w j φ` lie in
`{-1, 0, 1}`, with `w j φ₀ ≥ 0`. If polynomials in the `χ j`, of degree less than `e` and at most
`2 ^ τ s`, have values of joint logarithmic height at most `e` (`HasSmallDenominator`) at each
integer `u` of small height, then their values at `(0, 1, …, 1)` have a joint height at most `e`
times a small factor. *Small* means at most a later term of the sequence `τ` whose term `τ s` bounds
the discriminant of `K` (`GrowthScale`). Idea: the integral combinations of a small basis of `K`
form a grid in `ℂ ^ [K : ℚ]`, and polynomials with small values on a grid have small values at small
points.
-/

open NumberField Matrix Module Finset Size MvPolynomial
open scoped Classical

namespace IntermediateField.IsSmallNumberField

variable {K : IntermediateField ℚ ℂ} [NumberField K] {τ : GrowthScale} {s : ℕ}
    (hK : K.IsSmallNumberField τ s)
  (φ₀ : K →+* ℂ)
include hK

/-- **Small integers are interpolation nodes.** A polynomial in the conjugates `φ(u)`, of degree at
most `2 ^ τ (s + 10)`, is zero if it vanishes at each algebraic integer `u ≠ 0` of `K` whose
conjugates are at most `2 ^ τ (s + 30)`. -/
theorem eq_zero_of_forall_eval_eq_zero {Q : MvPolynomial (K →+* ℂ) ℂ}
    (degree : Q.totalDegree ≤ 2 ^ τ (s + 10)) (zero : ∀ u : Kˣ, IsIntegral ℤ u.1 →
      house u.1 ≤ (2 ^ τ (s + 30) : ℕ) → Q.eval (· u.1) = 0) : Q = 0 := by
  -- The combinations `u` of a basis `b` of small integers, with positive integer coefficients, form
  -- a grid: the matrix `A` of the conjugates of `b` is onto.
  obtain ⟨b, hb⟩ := exists_basis_house_le K
  let A := of fun (φ : K →+* ℂ) a => φ (b a)
  have onto : A.mulVec.Surjective := fun x =>
    ⟨_, funext fun φ => (dotProduct_comm ..).trans (sum_mul_embedding_eq b x φ)⟩
  refine eq_zero_of_forall_eval_mulVec onto fun n hn => ?_
  let u := ∑ a, n a * b a
  have ne : u ≠ 0 := fun zero => by
    -- The first coordinate of the sum is a positive integer.
    let a : Fin (finrank ℚ K) := ⟨0, finrank_pos⟩
    simpa [u, ← nsmul_eq_mul, Finsupp.single_apply, (hn a).1.ne'] using congr(b.repr $zero a)
  obtain ⟨integral, sum_le⟩ := isIntegral_and_house_sum_le hb fun a => (hn a).2
  have house_le : house u ≤ (2 ^ τ (s + 30) : ℕ) := by
    grw [sum_le, hK.exp_logDegreeRootDiscr_le, degree, Fintype.card_fin]
    exact mod_cast by small [hK.finrank_le]
  have point : A *ᵥ (n ·) = (· u) := by
    simp [A, u, _root_.funext_iff, mulVec, dotProduct, mul_comm]
  exact point ▸ zero (.mk0 u ne) integral house_le

omit hK in
/-- Clearing the poles. Let `P` have degree at most `d` and let the monomials `χ j = ∏ x_a ^ w j a`
have exponents in `{-1, 0, 1}`, with `w j a₀ ≥ 0`. Then `(∏_{a ≠ a₀} x_a) ^ d P(χ)` is a polynomial
in the `x_a`, of degree at most `2 d` times their number. -/
theorem _root_.MvPolynomial.exists_eval_eq_prod_pow_mul_eval {α σ : Type} [Fintype α] (a₀ : α)
    {w : σ → α → ℤ} (le : ∀ j a, |w j a| ≤ 1) (nonneg : ∀ j, 0 ≤ w j a₀) {d : ℕ}
    {P : MvPolynomial σ ℂ} (degree : P.totalDegree ≤ d) :
    ∃ R : MvPolynomial α ℂ, R.totalDegree ≤ d * (Fintype.card α * 2) ∧
      ∀ x, (∀ a ≠ a₀, x a ≠ 0) →
        R.eval x = (∏ a with a ≠ a₀, x a) ^ d * P.eval fun j => ∏ a, x a ^ w j a := by
  -- Write `χ j = S j / S none` with true monomials `S`, and put these into the homogenised `P`.
  let S (o : Option σ) : MvPolynomial α ℂ :=
    ∏ a, X a ^ (o.elim 0 (w · a) + if a = a₀ then 0 else 1).toNat
  have S_le (o) : (S o).totalDegree ≤ Fintype.card α * 2 := by
    refine (totalDegree_finsetProd ..).trans (sum_le_card_nsmul _ _ 2 fun a _ => ?_)
    rw [totalDegree_X_pow]
    cases o <;> grind
  refine ⟨(P.homogenize none some d).aeval S, ?_, fun x ne => ?_⟩
  · grw [totalDegree_aeval_le_mul S_le, (isHomogeneous_homogenize none some d P).totalDegree_le]
  have denominator : ∏ a with a ≠ a₀, x a = (S none).eval x := by
    simp only [S, prod_filter, map_prod]
    exact prod_congr rfl fun a _ => by by_cases same : a = a₀ <;> simp [same]
  rw [denominator]
  refine (comp_aeval_apply S (aeval x) _).trans (aeval_homogenize degree fun j => ?_)
  -- Compare the exponents of each `x a` in `S j` and in `S none * χ j`.
  simp only [S, map_prod, map_pow, aeval_X, ← prod_mul_distrib, ← zpow_natCast]
  refine prod_congr rfl fun a _ => ?_
  rw [Int.toNat_of_nonneg (by grind)]
  split_ifs with same <;> simp [zpow_add_one₀, *]

/-- **Interpolation on the torus.** Take characters `χ j = ∏ φ(u) ^ w j φ` of `Kˣ`, indexed by
`j : σ`, with exponents in `{-1, 0, 1}` and `w j φ₀ ≥ 0`, and polynomials `P i` of degree at most
`d`, where `d < e` and `d ≤ 2 ^ τ s`. Suppose that at each algebraic integer `u ≠ 0` with conjugates
at most `2 ^ τ (s + 30)` the numbers `P i (χ(u))` have a common denominator such that it and the
numerators have all conjugates at most `2 ^ e` (`HasSmallDenominator`). Then the same holds, with
`e τ (s + 70)` for `e`, at the point where `φ₀(u)` is replaced by `0` and the other `φ(u)` by `1`.
There `χ j` is `0 ^ (w j φ₀)`, that is, `1` if `w j φ₀ = 0` and `0` otherwise. The `30` and `70`
steps of the scale pay for the grid and for the interpolation. -/
theorem hasSmallDenominator_eval {σ ι : Type} {w : σ → (K →+* ℂ) → ℤ} (le : ∀ j φ, |w j φ| ≤ 1)
    (nonneg : ∀ j, 0 ≤ w j φ₀) {d e : ℕ} {P : ι → MvPolynomial σ ℂ}
    (degree : ∀ i, (P i).totalDegree ≤ d) (lt : d < e) (d_le : d ≤ 2 ^ τ s)
    (values : ∀ u : Kˣ, IsIntegral ℤ u.1 → house u.1 ≤ (2 ^ τ (s + 30) : ℕ) →
      HasSmallDenominator e fun i => (P i).eval fun j => ∏ φ, φ u.1 ^ w j φ) :
    HasSmallDenominator (e * τ (s + 70)) fun i => (P i).eval (0 ^ w · φ₀) := by
  -- Clear the poles. The numerators `R i` have small values at the conjugates of small integers,
  -- which are nodes. Interpolation bounds them at the limit, where the cleared factor is one.
  choose R R_le R_eq using fun i => exists_eval_eq_prod_pow_mul_eval φ₀ le nonneg (degree i)
  have few : Fintype.card (K →+* ℂ) ≤ τ.dim s := (Embeddings.card K ℂ).trans_le hK.finrank_le
  let U := {u : Kˣ // IsIntegral ℤ u.1 ∧ house u.1 ≤ (2 ^ τ (s + 30) : ℕ)}
  have conjugate (u : U) (φ : K →+* ℂ) : φ u.1 ∈ smallPolyRoots (τ (s + 32)) ∅ :=
    map_mem_smallPolyRoots_of_house_le (hK.mono le_self_add).finrank_le u.2.1 u.2.2 φ
  -- At a small integer the `R i` are the values of the `P i`, times a power of a small number.
  have numerators (u : U) :
      HasSmallDenominator (e * τ (s + 48)) fun i => (R i).eval (· u.1.val) := by
    have factor : ∏ φ with φ ≠ φ₀, φ u.1 ∈ smallPolyRoots (τ (s + 43)) ∅ :=
      prod_mem_smallPolyRoots
        (by small [(card_le_univ {φ | φ ≠ φ₀}).trans few]) fun φ _ => conjugate u φ
    simpa only [R_eq _ _ fun φ _ => (map_ne_zero φ).2 u.1.ne_zero] using!
      (values u u.2.1 u.2.2).pow_mul factor lt.le
  -- Interpolate to the limit `x`. It and the nodes have height at most `τ (s + 42)`.
  let x (φ) : ℂ := if φ = φ₀ then 0 else 1
  have limit : HasSmallDenominator (τ (s + 42)) x :=
    .of_integrallyDominates fun φ => iteInduction (fun _ => .zero) fun _ => .one
  have nodes (u : U) : HasSmallDenominator (τ (s + 42)) fun φ : K →+* ℂ => φ u.1 :=
    .of_mem_smallPolyRoots (conjugate u) (by small)
  have R_lt : d * (Fintype.card (K →+* ℂ) * 2) < e * τ (s + 48) :=
    Nat.mul_lt_mul_of_lt_of_le lt (by small) (τ.one_le _)
  have interpolated : HasSmallDenominator (e * τ (s + 48) * τ (s + 62)) fun i => (R i).eval x :=
    MvPolynomial.hasSmallDenominator_eval (by small) R_le R_lt (by small) nodes
      (fun _ le zero => hK.eq_zero_of_forall_eval_eq_zero (le.trans (by small))
        fun u integral small => zero ⟨u, integral, small⟩) numerators limit
  have R_limit (i) : (R i).eval x = (P i).eval (0 ^ w · φ₀) := by
    rw [R_eq i x (by simp +contextual [x]), prod_eq_one (by simp +contextual [x])]
    simp [x]
  simpa only [R_limit] using interpolated.of_mul_mul

end IntermediateField.IsSmallNumberField

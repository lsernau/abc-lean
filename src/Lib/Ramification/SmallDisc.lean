import Lib.Complex.Variety.Generic
import Lib.Elimination.Tactic
import Lib.Polynomial.Norm.Exhaustion
import Lib.Ramification.Branch

/-!
# Punctured discs on monomial curves

This file finds punctured discs of explicit radius on a monomial curve `q ↦ (q ^ b i * y i)`, off
the zeros of an integer polynomial `h`. A polynomial has *size* `g` if its degree is at most `g` and
its `ℓ¹`-norm at most `2 ^ g`. Sizes are terms of a fast growing sequence `σ` (`GrowthScale`).

Along the curve `h = J (y) q ^ n + ⋯`, where `J` is the part of `h` of least weight. If `J (y) ≠ 0`,
this term dominates for small `q`, which gives a lower bound for `|h|` up to an explicit radius
(`exists_norm_pow_le_norm_aeval`). For suitable generic `y` the whole punctured unit disc misses
`h = 0`, and the curve and `1 / |h|` are bounded on an outer annulus in terms of the sizes alone
(`exists_forall_exhaustion_le`). The discs serve to study orders of vanishing and monodromy
in `New.Shimura.GaloisOrbit.Families`.
-/

open AffineBranch Complex Function.Periodic Set Size
open scoped UpperHalfPlane

variable {ι : Type} [Fintype ι] {σ : GrowthScale} {s g : ℕ} {b : ι → ℕ}

omit [Fintype ι] in
/-- An integer polynomial whose coefficients are no larger than those of a polynomial of size `g`
has size `g`. -/
theorem Size.PolySizeLE.of_natAbs_coeff_le {P D : MvPolynomial ι ℤ} (small : PolySizeLE g D)
    (le : ∀ α, (P.coeff α).natAbs ≤ (D.coeff α).natAbs) : PolySizeLE g P := by
  have subset : P.support ⊆ D.support := fun α ↦ by grind
  refine ⟨(MvPolynomial.totalDegree_le_of_support_subset subset).trans small.1, ?_⟩
  grw [le, subset, small.2]

/-- Let the integer polynomial `P` have size `g`. If its monomials have weight at least `m`, for the
weights `b`, then it vanishes to order `m` along the monomial curves:
`|P (q ^ b y)| ≤ |q| ^ m 2 ^ g (1 + ‖y‖) ^ g` for `|q| ≤ 1`. -/
theorem Size.PolySizeLE.norm_aeval_weightedSMul_le {P : MvPolynomial ι ℤ} {m : ℕ}
    (small : PolySizeLE g P) (heavy : ∀ α ∈ P.support, m ≤ Finsupp.weight b α) (y : ι → ℂ) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖P.aeval (weightedSMul b q y)‖ ≤ ‖q‖ ^ m * (2 ^ g * (1 + ‖y‖) ^ g) := by
  have norm : (↑(∑ α ∈ P.support, (P.coeff α).natAbs) : ℝ) ≤ 2 ^ g := mod_cast small.2
  grw [← norm, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, P.aeval_def, P.eval₂_eq]
  -- Bound each monomial.
  refine norm_sum_le_of_le _ fun α hα ↦ ?_
  calc _ = ‖q‖ ^ Finsupp.weight b α * ((P.coeff α).natAbs * ∏ i ∈ α.support, ‖y i‖ ^ α i) := by
        simp [weightedSMul, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
          mul_pow, Finset.prod_mul_distrib, pow_mul', mul_left_comm]
    _ ≤ ‖q‖ ^ m * ((P.coeff α).natAbs * (1 + ‖y‖) ^ α.sum fun _ n ↦ n) := by
        grw [pow_le_pow_of_le_one (norm_nonneg q) hq (heavy α hα), norm_le_pi_norm y,
          le_add_of_nonneg_left (a := ‖y‖) zero_le_one, Finset.prod_pow_eq_pow_sum, Finsupp.sum]
    _ ≤ _ := by
        gcongr
        · simp
        · exact (P.le_totalDegree hα).trans small.1

/-- An integer polynomial of size `g` is at most `2 ^ g (1 + ‖y‖) ^ g` at a complex point `y`. -/
theorem Size.PolySizeLE.norm_aeval_le {J : MvPolynomial ι ℤ} (small : PolySizeLE g J)
    (y : ι → ℂ) : ‖J.aeval y‖ ≤ 2 ^ g * (1 + ‖y‖) ^ g := by
  simpa using small.norm_aeval_weightedSMul_le (b := 0) (m := 0) (by simp) y norm_one.le

/-- The radius `|J (y)| / (2 G)`, where `G = 2 ^ g (1 + ‖y‖) ^ g` bounds the values at `y` of the
polynomials of size `g`. Up to this radius a term `J (y) q ^ n` dominates higher terms in `q` whose
coefficients add up to at most `G`. -/
noncomputable def MvPolynomial.dominanceRadius (J : MvPolynomial ι ℤ) (g : ℕ) (y : ι → ℂ) : ℝ :=
  ‖aeval y J‖ / (2 * (2 ^ g * (1 + ‖y‖) ^ g))

theorem Size.PolySizeLE.dominanceRadius_le_one {J : MvPolynomial ι ℤ} (small : PolySizeLE g J)
    (y : ι → ℂ) : J.dominanceRadius g y ≤ 1 :=
  div_le_one_of_le₀ ((small.norm_aeval_le y).trans
    (le_mul_of_one_le_left (by positivity) (by simp))) (by positivity)

/-- **A lower bound along a monomial curve.** Let `D ≠ 0` be an integer polynomial of size `g`, and
let `b i ≤ g`. There is an integer polynomial `J ≠ 0` of size `g` such that
`|D (q ^ b y)| ≥ |q| ^ (g ^ 2 + 1)` whenever `|q|` is at most the radius of `J` at `y`
(`dominanceRadius`). The proof takes for `J` the part of `D` of least weight, for the weights
`b`. -/
theorem MvPolynomial.exists_norm_pow_le_norm_aeval {D : MvPolynomial ι ℤ} (ne : D ≠ 0)
    (small : PolySizeLE g D) (hb : ∀ i, b i ≤ g) :
    ∃ J ≠ 0, PolySizeLE g J ∧ ∀ (y : ι → ℂ) (q : ℂ), ‖q‖ ≤ J.dominanceRadius g y →
      ‖q‖ ^ (g ^ 2 + 1) ≤ ‖aeval (weightedSMul b q y) D‖ := by
  -- The least weight `n` of a monomial of `D` is at most `g ^ 2`.
  classical
  obtain ⟨μ, mem, least⟩ := D.support.exists_min_image (Finsupp.weight b) (by simpa)
  set n := Finsupp.weight b μ
  have n_le := calc n
    _ = ∑ i ∈ μ.support, μ i * b i := rfl
    _ ≤ (μ.sum fun _ m ↦ m) * g := by grw [hb, ← Finset.sum_mul, Finsupp.sum]
    _ ≤ g ^ 2 := by grw [le_totalDegree mem, small.1, sq]
  let J := weightedHomogeneousComponent b n D
  have J_small : PolySizeLE g J := small.weightedHomogeneousComponent n
  refine ⟨J, ne_zero_iff.2 ⟨μ, by simpa [J, coeff_weightedHomogeneousComponent, n] using mem⟩,
    J_small, fun y q inside ↦ ?_⟩
  have hq : ‖q‖ ≤ 1 := inside.trans (J_small.dominanceRadius_le_one y)
  -- Along the curve `J` gives the term `J (y) q ^ n`, and `D - J` vanishes to a higher order.
  let G : ℝ := 2 ^ g * (1 + ‖y‖) ^ g
  have main : aeval (weightedSMul b q y) J = q ^ n * aeval y J :=
    (weightedHomogeneousComponent_isWeightedHomogeneous n D).aeval_weightedSMul q y
  have heavy (α) (hα : α ∈ (D - J).support) : n + 1 ≤ Finsupp.weight b α := by
    -- The monomial occurs in `D` and not in `J`.
    rw [mem_support_iff, coeff_sub, coeff_weightedHomogeneousComponent] at hα
    grind
  have rest : PolySizeLE g (D - J) := small.of_natAbs_coeff_le fun α ↦ by
    -- A coefficient of `D - J` is that of `D` or zero.
    rw [coeff_sub, coeff_weightedHomogeneousComponent]
    grind
  have tail : ‖aeval (weightedSMul b q y) (D - J)‖ ≤ ‖q‖ ^ (n + 1) * G :=
    rest.norm_aeval_weightedSMul_le heavy y hq
  calc ‖q‖ ^ (g ^ 2 + 1) ≤ ‖q‖ ^ (n + 1) := pow_le_pow_of_le_one (norm_nonneg q) hq (by omega)
    _ ≤ ‖q‖ ^ (n + 1) * G := le_mul_of_one_le_right (by positivity) (by bound)
    _ = ‖q‖ ^ n * (‖q‖ * (2 * G)) - ‖q‖ ^ (n + 1) * G := by ring
    _ ≤ ‖aeval (weightedSMul b q y) J‖ - ‖aeval (weightedSMul b q y) (D - J)‖ := by
        grw [main, norm_mul, norm_pow, tail, (le_div_iff₀ (by positivity)).1 inside]
    _ ≤ _ := (norm_sub_le_norm_add ..).trans_eq (by simp)

namespace AffineBranch

variable {y : ι → ℂ} {h : MvPolynomial ι ℤ}

variable (b y) in
/-- The punctured unit disc of the monomial curve, parametrised by the upper half-plane. -/
noncomputable abbrev monomialDisc (u : ℂ) : ι → ℂ := weightedSMul b (qParam 1 u) y

theorem analyticAt_monomialDisc (u : ℂ) : AnalyticAt ℂ (monomialDisc b y) u :=
  .pi fun i ↦ ((differentiable_qParam.pow (b i)).mul_const (y i)).analyticAt u

theorem norm_weightedSMul_le {q : ℂ} (hq : ‖q‖ ≤ 1) : ‖weightedSMul b q y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i ↦ by
    grw [weightedSMul, norm_mul, norm_pow, hq, norm_le_pi_norm y i, one_pow, one_mul]

/-- **A disc far from infinity and from the hypersurface `h = 0`.** Let the term `σ s` of the growth
scale bound the exponents `b i` and the size of `h ≠ 0`. There are algebraically independent `y i`
such that the points `ξ = (q ^ b i * y i)` miss `h = 0` for all `q = exp (2 π i u)` in the punctured
unit disc. On the annulus `exp (-8 π) < |q| < 1`, that is for `0 < im u < 4`, the exhaustion
`2 + ‖ξ‖ + 1 / |h (ξ)|` is at most `2 ^ σ (s + 20)`, which depends on `σ` and `s` alone. -/
theorem exists_forall_exhaustion_le (small : PolySizeLE (σ s) h) (ne : h ≠ 0)
    (hb : ∀ i, b i ≤ σ s) : ∃ y, AlgebraicIndependent ℚ y ∧ ∀ u : ℍ,
      h.aeval (monomialDisc b y u) ≠ 0 ∧
        (u.im < 4 → h.exhaustion (monomialDisc b y u) ≤ 2 ^ σ (s + 20)) := by
  -- The lowest part `J` is a nonzero integer at a bounded integer point `a`, so it is above `1 / 2`
  -- at a generic point `y` near it.
  set g := σ s
  obtain ⟨J, J_ne, hJ, dominates⟩ : ∃ J ≠ 0, PolySizeLE g J ∧ ∀ y q, ‖q‖ ≤ J.dominanceRadius g y →
      ‖q‖ ^ (g ^ 2 + 1) ≤ ‖h.aeval (weightedSMul b q y)‖ :=
    h.exists_norm_pow_le_norm_aeval ne small hb
  obtain ⟨n, n_le, eval_ne⟩ : ∃ n : ι → ℕ, (∀ i, n i ≤ g) ∧ J.eval (fun i ↦ (n i : ℤ)) ≠ 0 := by
    simpa using J.exists_eval_add_natCast_ne_zero J_ne hJ.1 Nat.cast_injective.injOn 0
  let a (i) := Algebra.ofId ℤ ℂ (n i)
  have a_le : ‖a‖ ≤ g := (pi_norm_le_iff_of_nonneg (by positivity)).2 (by simpa [a])
  have one_le : 1 ≤ ‖J.aeval a‖ := by
    rw [← MvPolynomial.comp_aeval_apply]
    simpa using mod_cast Int.one_le_abs eval_ne
  have isOpen : IsOpen {y : ι → ℂ | ‖y‖ < g + 1 ∧ 1 / 2 < ‖J.aeval y‖} :=
    (isOpen_lt continuous_norm continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨y, ⟨near, large⟩, generic⟩ := (dense_setOf_algebraicIndependent ℚ ι).inter_open_nonempty
    _ isOpen ⟨a, a_le.trans_lt (lt_add_one _), one_half_lt_one.trans_le one_le⟩
  -- Slow the curve down by a factor `ρ`, such that the radius `1 / ρ` serves at `y`.
  let ρ : ℝ := 2 ^ σ (s + 6)
  have le_ρ : 2 * (2 * (2 ^ g * (1 + (g + 1)) ^ g)) ≤ ρ := by
    unfold ρ g
    exact_mod_cast (by small)
  have inside : ρ⁻¹ ≤ J.dominanceRadius g y := by
    grw [MvPolynomial.dominanceRadius, ← large, near, div_div, one_div, le_ρ]
  have independent : AlgebraicIndependent ℚ (weightedSMul b (ρ : ℂ)⁻¹ y) := by
    simpa [ρ] using AlgebraicIndependent.weightedSMul generic b (c := (2 ^ σ (s + 6))⁻¹) (by simp)
  refine ⟨_, independent, fun u ↦ ?_⟩
  -- At `u` the slow curve is the curve through `y` at `q = exp (2 π i u) / ρ`.
  rw [monomialDisc, weightedSMul_weightedSMul, mul_comm]
  set q := (ρ : ℂ)⁻¹ * qParam 1 u
  -- Its modulus is `1 / (ρ E)`, where `E = exp (2 π im u)` is at least one.
  let E := Real.exp (2 * Real.pi * u.im)
  have q_eq : ‖q‖ = (ρ * E)⁻¹ := by simp [q, ρ, E, norm_qParam, Real.exp_neg, mul_comm]
  have one_le_E : 1 ≤ E := Real.one_le_exp (by positivity [u.im_pos])
  have q_le : ‖q‖ ≤ J.dominanceRadius g y := by grw [q_eq, ← one_le_E, mul_one, inside]
  have le_value : ((ρ * E) ^ (g ^ 2 + 1))⁻¹ ≤ ‖h.aeval (weightedSMul b q y)‖ := by
    simpa only [q_eq, inv_pow] using dominates y q q_le
  refine ⟨norm_pos_iff.1 (le_value.trans_lt' (by positivity)), fun im_lt ↦ ?_⟩
  -- On the annulus `E ≤ exp (8 π) ≤ exp 32 ≤ ρ`.
  have E_le := calc E
    _ ≤ Real.exp 32 := Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, u.im_pos])
    _ ≤ ρ := Real.exp_le_two_pow (by small)
  have point_le : ‖weightedSMul b q y‖ ≤ g + 1 :=
    (norm_weightedSMul_le (q_le.trans (hJ.dominanceRadius_le_one y))).trans near.le
  calc _ ≤ 2 + (g + 1) + (ρ * E) ^ (g ^ 2 + 1) := by
        grw [MvPolynomial.exhaustion, point_le, ← le_value, inv_inv]
    _ ≤ 2 + (g + 1) + (ρ * ρ) ^ (g ^ 2 + 1) := by grw [E_le]
    _ ≤ 2 ^ σ (s + 20) := by
      unfold ρ g
      exact_mod_cast (by small)

end AffineBranch

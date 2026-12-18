import Lib.Derivation.Basic
import Lib.LaurentSeries.Basic
import Lib.PowerSeries.Adic
import Lib.PowerSeries.Exponential

/-!
# Products of binomials in two variables

This file gives a formal criterion for a power series in two variables to be divisible by a product
of binomials `y ^ d - u x ^ a` (`binomialProduct`). A series in `x` and `y` over a commutative ring
`R` is an element of `R⟦X⟧⟦X⟧`, with `x = X` and `y = C X`. In `R⸨X⸩⟦X⟧` the coefficient of each
power of `x` may have a pole in `y`.

Let `R` be a `ℚ`-algebra. If Laurent series `η M` in `y` have the same poles as the power sums of a
finite product of factors `1 - u x ^ a / y ^ d`, then `exp (-∑ η M x ^ M / M)` times a power of `y`
is a multiple of the product of the `y ^ d - u x ^ a` (`exists_binomialProduct_dvd_eq_ofPowerSums`).
Indeed the power sums of the quotient have no poles, and so the quotient has none.

Two further lemmas turn divisibility into vanishing, for finite sums `∑ cᵢ(x) gᵢ(y)`: a derivative
in `y` lowers the multiplicity of a factor by at most one (`pow_dvd_sum_derivation`), and such a sum
that is a multiple of a binomial is zero on a parametrized branch of its curve
(`sum_expand_mul_eq_zero_of_binomial_dvd`). The results are applied to Hecke correspondences near a
cusp, in `New.Corollaries.Serre.Abel.Series` and `Lib.Modular.Forms.Specialization`.
-/

open Finset
open scoped LaurentSeries

/-- The pairs `(a, d)` of positive integers with `a d ≤ n`: the lattice points under the hyperbola
`a d = n`. -/
def Nat.underHyperbola (n : ℕ) : Finset (ℕ × ℕ) := (Icc 1 n).biUnion Nat.divisorsAntidiagonal

theorem Nat.mem_underHyperbola {n : ℕ} {x : ℕ × ℕ} :
    x ∈ n.underHyperbola ↔ x.1 * x.2 ≠ 0 ∧ x.1 * x.2 ≤ n := by
  simp +contextual [underHyperbola, Nat.one_le_iff_ne_zero, -_root_.mul_eq_zero]

/-- A sum over the points under the hyperbola, sorted by the product `m = a d`. -/
theorem Nat.sum_underHyperbola (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ∑ x ∈ n.underHyperbola, f x = ∑ m ∈ Icc 1 n, ∑ x ∈ m.divisorsAntidiagonal, f x :=
  sum_biUnion fun _ _ _ _ => by grind [disjoint_left, Nat.mem_divisorsAntidiagonal]

namespace PowerSeries

variable {R β : Type*} [CommRing R] [Fintype β]

/-! ### The product and its power sums -/

/-- The product of the binomials `(y ^ d - u b * x ^ a) ^ e a d b` over all positive `a`, `d` with
`a d ≤ N` and all `b`, as a power series in `x` and `y`. It is the equation of the union of the
curves `y ^ d = u b * x ^ a`, taken with the multiplicities `e a d b`. -/
noncomputable def binomialProduct (u : β → R) (e : ℕ → ℕ → β → ℕ) (N : ℕ) : R⟦X⟧⟦X⟧ :=
  ∏ x ∈ N.underHyperbola, ∏ b, (C X ^ x.2 - C (C (u b)) * X ^ x.1) ^ e x.1 x.2 b

variable {e : ℕ → ℕ → β → ℕ} {N : ℕ} (vanish : ∀ a d b, N < a * d → e a d b = 0)
include vanish

/-- Let `u` be an additive character, and let `e a d b = 0` for `a d > N`.
For positive `a` and `d`, the binomial `y ^ d - u b * x ^ a` divides `binomialProduct u e N` with
multiplicity at least `∑ e (a n) (d n) (n • b)`, the sum over `1 ≤ n ≤ m`. The reason is that it
divides the binomial with the indices `(a n, d n, n • b)`. -/
theorem pow_dvd_binomialProduct [AddMonoid β] (u : AddChar β R) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : β) (m : ℕ) : (C X ^ d - C (C (u b)) * X ^ a) ^ ∑ n ∈ Icc 1 m, e (a * n) (d * n) (n • b) ∣
      binomialProduct u e N := by
  -- The factors with the indices `(a n, d n)` occur in the product or are equal to one.
  let factor (x : ℕ × ℕ) : R⟦X⟧⟦X⟧ :=
    ∏ b, (C X ^ x.2 - C (C (u b)) * X ^ x.1) ^ e x.1 x.2 b
  let multiples := (Icc 1 m).image fun n => (a * n, d * n)
  calc _ ∣ ∏ n ∈ Icc 1 m, factor (a * n, d * n) := by
        rw [← prod_pow_eq_pow_sum]
        refine prod_dvd_prod_of_dvd _ _ fun n _ =>
          .trans (pow_dvd_pow_of_dvd ?_ _) (dvd_prod_of_mem _ (mem_univ (n • b)))
        simp [u.map_nsmul_eq_pow, pow_mul, ← mul_pow, sub_dvd_pow_sub_pow]
    _ = ∏ x ∈ multiples, factor x :=
        (prod_image fun n _ n' _ eq => Nat.eq_of_mul_eq_mul_left ha (congrArg Prod.fst eq)).symm
    _ ∣ ∏ x ∈ N.underHyperbola ∪ multiples, factor x :=
        prod_dvd_prod_of_subset _ _ _ subset_union_right
    _ = _ := prod_union_eq_left <| forall_mem_image.2 fun n hn outside => by
        have large : N < a * n * (d * n) := by grind [Nat.mem_underHyperbola, mul_eq_zero]
        simp [factor, vanish _ _ _ large]

/-- **The poles of the power sums give binomial factors.** Let the `η M` be Laurent series in `y`.
Suppose that their terms with a negative exponent are those of the power sums (`ofPowerSums`) of
the product of the `(1 - u b * x ^ a / y ^ d) ^ e a d b` over all positive `a`, `d` and all `b`,
where `e a d b = 0` for `a d > N`. Then `exp (-∑ η M x ^ M / M)` is `S / y ^ ν`, for
`ν = ∑ d * e a d b` and a power series `S` in `x` and `y` divisible by
`∏ (y ^ d - u b * x ^ a) ^ e a d b`. -/
theorem exists_binomialProduct_dvd_eq_ofPowerSums [Algebra ℚ R] (u : β → R) {η : ℕ → R⸨X⸩}
    (poles : ∀ M l : ℕ, l ≠ 0 → (η M).coeff (-l) =
      ∑ x ∈ M.divisorsAntidiagonal with x.1 ∣ l, x.2 * ∑ b, e x.2 (l / x.1) b * u b ^ x.1) :
    ∃ S, binomialProduct u e N ∣ S ∧ ∀ k, coeff k (ofPowerSums η) =
      .single (-(∑ x ∈ N.underHyperbola, ∑ b, x.2 * e x.1 x.2 b : ℕ) : ℤ) 1 * ↑(coeff k S) := by
  set s := N.underHyperbola
  have ne_zero (x) (hx : x ∈ s) : x.1 ≠ 0 := left_ne_zero_of_mul (Nat.mem_underHyperbola.1 hx).1
  -- Let `ξ M` be the power sums of the product of the `1 - w x ^ a`, where `w = u y ^ (-d)`.
  let ι := HahnSeries.ofPowerSeries ℤ R
  let w (d : ℕ) (b : β) : R⸨X⸩ := .single (-d : ℤ) (u b)
  let p (a d b) (M : ℕ) := ∑ y ∈ M.divisorsAntidiagonal with y.2 = a, a • w d b ^ y.1
  let ξ : ℕ → R⸨X⸩ := ∑ x ∈ s, ∑ b, e x.1 x.2 b • p x.1 x.2 b
  have product : ofPowerSums ξ = ∏ x ∈ s, ∏ b, (1 - C (w x.2 b) * X ^ x.1) ^ e x.1 x.2 b := by
    simp +contextual only [ξ, p, AddChar.map_sum_eq_prod, AddChar.map_nsmul_eq_pow,
      ofPowerSums_binomial (ne_zero _ _)]
  -- Each factor is `y ^ (-d)` times a binomial; collect the powers of `y⁻¹`.
  have factor (a d b) : 1 - C (w d b) * X ^ a =
      C (.single (-1) 1) ^ d * map ι (C X ^ d - C (C (u b)) * X ^ a) := by
    simp [ι, w, mul_sub, ← mul_assoc, ← map_mul (C (R := R⸨X⸩)), ← map_pow (C (R := R⸨X⸩))]
  have polar : ofPowerSums ξ =
      C (.single (-1) 1) ^ (∑ x ∈ s, ∑ b, x.2 * e x.1 x.2 b) * map ι (binomialProduct u e N) := by
    simp only [product, factor, binomialProduct, s, map_prod, map_pow, mul_pow, ← pow_mul,
      prod_mul_distrib, prod_pow_eq_pow_sum]
  -- The factor `(a, d)` contributes to `y ^ (-l)` in `ξ M` if `M = k a` and `l = k d` for some `k`.
  have same_poles (M l : ℕ) (hl : l ≠ 0) : (ξ M).coeff (-l) = (η M).coeff (-l) := by
    have one_factor (a d b) : (p a d b M).coeff (-l) =
        ∑ y ∈ M.divisorsAntidiagonal, if y.2 = a ∧ l = y.1 * d then a * u b ^ y.1 else 0 := by
      simp [p, w, sum_filter, apply_ite HahnSeries.coeff, ite_apply, HahnSeries.coeff_single,
        ite_and, ← Int.natCast_mul, -Nat.cast_mul, -nsmul_eq_mul, nsmul_eq_mul (α := R)]
    let c (a d k : ℕ) := a * ∑ b, e a d b * u b ^ k
    have expansion : (ξ M).coeff (-l) =
        ∑ y ∈ M.divisorsAntidiagonal, ∑ x ∈ s with y.2 = x.1 ∧ l = y.1 * x.2, c x.1 x.2 y.1 := by
      -- Add up over the factors, and put the sum over the factorisations outside.
      simp only [ξ, Finset.sum_apply, Pi.smul_apply, HahnSeries.coeff_sum, HahnSeries.coeff_nsmul,
        one_factor]
      simp [c, sum_filter, mul_sum, mul_left_comm, sum_comm (s := M.divisorsAntidiagonal),
        sum_comm (γ := β)]
    -- For a given factorisation `M = k a` only `d = l / k` can occur.
    rw [expansion, poles M l hl, sum_filter]
    refine sum_congr rfl fun (k, a) mem => ?_
    split_ifs with dvd
    · -- The sum is the term of `(a, d)`, which is zero if this pair is not in `s`.
      obtain ⟨d, rfl : l = k * d⟩ := dvd
      obtain ⟨hk, hd⟩ := mul_ne_zero_iff.1 hl
      have outside (notMem : (a, d) ∉ s) (b) : e a d b = 0 := vanish a d b <| by
        grind [Nat.mem_underHyperbola, Nat.mem_divisorsAntidiagonal, mul_eq_zero]
      simp +contextual [c, hk, ← Prod.ext_iff (x := (a, d)), sum_filter, outside]
    · -- If `k` does not divide `l`, the sum is empty.
      exact sum_eq_zero (by grind [dvd_mul_right])
  -- So the `η M - ξ M` are power series `κ M` in `y`.
  have no_poles (M) : ∃ κ : R⟦X⟧, η M = ξ M + ι κ := by
    simpa [sub_eq_iff_eq_add'] using
      LaurentSeries.exists_eq_coe (f := η M - ξ M) <|
        LaurentSeries.le_orderTop_iff.2 fun n neg => by
          obtain ⟨l, rfl⟩ := Int.exists_eq_neg_ofNat neg.le
          simp [same_poles M l (by omega)]
  choose κ coe_κ using no_poles
  -- Take for `S` the product of the binomials times the series with the power sums `κ M`.
  refine ⟨_, dvd_mul_right _ (ofPowerSums κ), fun k => ?_⟩
  have split : ofPowerSums η = ofPowerSums ξ * map ι (ofPowerSums κ) := by
    rw [map_ofPowerSums, ← AddChar.map_add_eq_mul]
    exact congrArg _ (funext coe_κ)
  rw [split, polar, mul_assoc, ← map_mul, ← map_pow, coeff_C_mul, coeff_map]
  simp [ι]

omit vanish

/-! ### Vanishing on a curve -/

variable {c g : β → R⟦X⟧}

/-- A derivative in `y` lowers the multiplicity of a factor by at most one: if `B ^ (μ + 1)` divides
`∑ cᵢ(x) gᵢ(y)`, then `B ^ μ` divides `∑ cᵢ(x) (θ gᵢ)(y)`, for every `R`-derivation `θ` of the power
series in `y`. -/
theorem pow_dvd_sum_derivation (θ : Derivation R R⟦X⟧ R⟦X⟧) {B : R⟦X⟧⟦X⟧} {μ : ℕ}
    (dvd : B ^ (μ + 1) ∣ ∑ i, map C (c i) * C (g i)) : B ^ μ ∣ ∑ i, map C (c i) * C (θ (g i)) := by
  obtain ⟨δ, hδ⟩ := exists_derivation_coeff_eq θ
  have sum_eq : ∑ i, map C (c i) * C (θ (g i)) = δ (∑ i, map C (c i) * C (g i)) :=
    ext fun n => by simp [hδ, ← smul_eq_C_mul, -Derivation.leibniz]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow] at dvd ⊢
  exact sum_eq ▸ δ.apply_mem_pow _ μ dvd

theorem rescale_C (ζ s : R) : rescale ζ (C s) = C s := ext fun n => by simp +contextual [coeff_C]

/-- For `m, n ≠ 0`, the restriction to the curve `x = t ^ m`, `y = ζ t ^ n` is a ring homomorphism
from the power series in `x` and `y` to those in `t`. -/
theorem exists_ringHom_restrict_curve {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (ζ : R) :
    ∃ Φ : R⟦X⟧⟦X⟧ →+* R⟦X⟧,
      ∀ f, Φ (map C f) = expand m hm f ∧ Φ (C f) = expand n hn (rescale ζ f) := by
  -- The series in `t` are `t`-adically complete. So the substitution `y = ζ t ^ n` in the
  -- coefficients extends to a map `Φ` with `Φ x = t ^ m`.
  have small : (X ^ m : R⟦X⟧) ∈ Ideal.span {X} := Ideal.mem_span_singleton.2 (dvd_pow_self X hm)
  obtain ⟨Φ, ⟨on_y, on_X⟩, -⟩ := MvPowerSeries.existsUnique_eval (σ := Unit)
    ((expand n hn).toRingHom.comp (rescale ζ)) fun _ ↦ small
  replace on_y (f) : Φ (C f) = expand n hn (rescale ζ f) := congr($on_y f)
  -- On the series in `x` alone, both sides fix the constants and send `x` to `t ^ m`.
  have constants (s) : Φ (map C (C s)) = expand m hm (C s) := by simp [on_y, rescale_C, expand_C]
  have generator : Φ (map C X) = expand m hm X := by simpa using! on_X ()
  have on_x : Φ.comp (map C) = (expand m hm).toRingHom :=
    MvPowerSeries.ringHom_ext_of_isHausdorff (RingHom.ext constants) (fun _ ↦ generator)
      fun _ ↦ Set.mem_of_eq_of_mem (generator.trans (expand_X ..)) small
  exact ⟨Φ, fun f ↦ ⟨congr($on_x f), on_y f⟩⟩

/-- If `∑ cᵢ(x) gᵢ(y)` is a multiple of `y ^ d - ζ ^ d x ^ a`, then it becomes the zero series in
`t` under the substitution `x = t ^ (r d)`, `y = ζ t ^ (r a)`. Here `a`, `d` and `r` are
positive. -/
theorem sum_expand_mul_eq_zero_of_binomial_dvd {a d r : ℕ} {ζ : R} (ha : r * a ≠ 0) (hd : r * d ≠ 0)
    (dvd : C X ^ d - C (C (ζ ^ d)) * X ^ a ∣ ∑ i, map C (c i) * C (g i)) :
    ∑ i, expand _ hd (c i) * expand _ ha (rescale ζ (g i)) = 0 := by
  -- The substitution `Φ` sends the binomial to zero.
  obtain ⟨Φ, hΦ⟩ := exists_ringHom_restrict_curve hd ha ζ
  have Φ_X : Φ X = X ^ (r * d) := by simpa using (hΦ X).1
  have binomial : Φ (C X ^ d - C (C (ζ ^ d)) * X ^ a) = 0 := by
    simp [hΦ, Φ_X, rescale_C, expand_C]
    ring
  simpa only [binomial, zero_dvd_iff, map_sum, map_mul, hΦ] using map_dvd Φ dvd

end PowerSeries

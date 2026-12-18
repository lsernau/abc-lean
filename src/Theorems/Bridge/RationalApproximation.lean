import Mathlib

/-!
# Elementary facts on rational approximation

Three facts that turn a bound for the denominator of a good approximation into a finiteness theorem:
an irrational algebraic number is a root of an irreducible integer polynomial of degree at least
two; finitely many rationals of bounded denominator lie near a given real number; and the product of
the `p`-adic absolute values of a nonzero integer `n` over a set of primes is at least `1 / |n|`.
-/

open Polynomial

namespace Theorems.Bridge

/-- An irrational real algebraic number is a root of an integer polynomial of degree at least two
that is irreducible over `ℚ`. -/
theorem exists_irreducible_of_irrational {α : ℝ} (algebraic : IsAlgebraic ℚ α)
    (irrational : Irrational α) :
    ∃ f : ℤ[X], 2 ≤ f.natDegree ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧ aeval α f = 0 := by
  -- Clear the denominators of the minimal polynomial.
  have integral := algebraic.isIntegral
  obtain ⟨b, hb, map_eq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  set f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)
  have b_ne : (b : ℚ) ≠ 0 := mod_cast nonZeroDivisors.ne_zero hb
  have multiple : f.map (Int.castRingHom ℚ) = C (b : ℚ) * minpoly ℚ α := by
    simpa using map_eq
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, multiple,
      natDegree_C_mul b_ne, minpoly.two_le_natDegree_iff integral]
    exact irrational
  · rw [multiple, irreducible_isUnit_mul (isUnit_C.2 b_ne.isUnit)]
    exact minpoly.irreducible integral
  · exact IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ α)

/-- Finitely many rationals of bounded denominator lie within distance one of a real number. -/
theorem finite_log_den_le_and_abs_sub_le_one (α B : ℝ) :
    {q : ℚ | Real.log q.den ≤ B ∧ |α - q| ≤ 1}.Finite := by
  -- The numerator and the denominator are both at most some natural number `N`.
  obtain ⟨N, hN⟩ := exists_nat_ge ((|α| + 1) * Real.exp B)
  have pairs : (Set.Icc (-N : ℤ) N ×ˢ Set.Iic N).Finite := Set.toFinite _
  refine (pairs.image fun x ↦ (x.1 / x.2 : ℚ)).subset ?_
  rintro q ⟨log_le, near⟩
  have den_le : (q.den : ℝ) ≤ Real.exp B := Real.le_exp_of_log_le log_le
  have abs_le_add : |(q : ℝ)| ≤ |α| + 1 := by grind
  have num_le_N : |(q.num : ℝ)| ≤ N :=
    calc |(q.num : ℝ)| = |(q : ℝ)| * q.den := by simp [Rat.cast_def, abs_div]
      _ ≤ N := by grw [abs_le_add, den_le, hN]
  have den_le_N : (q.den : ℝ) ≤ N := by nlinarith [abs_nonneg α, Real.exp_pos B]
  exact ⟨(q.num, q.den), ⟨abs_le.1 (mod_cast num_le_N), Set.mem_Iic.2 (mod_cast den_le_N)⟩,
    q.num_div_den⟩

/-- For a nonzero integer `n`, the product of `|n|` and of its `p`-adic absolute values over a
finite set of primes is at least one. -/
theorem one_le_abs_mul_prod_padicNorm {S : Finset ℕ} (prime : ∀ p ∈ S, p.Prime) {n : ℤ}
    (hn : n ≠ 0) : 1 ≤ |(n : ℚ)| * ∏ p ∈ S, padicNorm p n := by
  -- The product is the reciprocal of a divisor of `n`.
  have dvd : ∏ p ∈ S, p ^ padicValInt p n ∣ n.natAbs :=
    Finset.prod_dvd_of_isRelPrime
      (fun p hp r hr ne ↦ Nat.coprime_iff_isRelPrime.1
        (Nat.coprime_pow_primes _ _ (prime p hp) (prime r hr) ne))
      fun p _ ↦ by simp [padicValInt]
  have prod_eq : ∏ p ∈ S, padicNorm p n = ((∏ p ∈ S, p ^ padicValInt p n : ℕ) : ℚ)⁻¹ := by
    simp [hn]
  have abs_pos : 0 < n.natAbs := Int.natAbs_pos.2 hn
  rw [prod_eq, le_mul_inv_iff₀ (mod_cast Nat.pos_of_dvd_of_pos dvd abs_pos), one_mul,
    ← Int.cast_abs, ← Nat.cast_natAbs]
  exact mod_cast Nat.le_of_dvd abs_pos dvd

/-- For a nonzero rational, the product of the `p`-adic absolute values of the numerator and the
denominator over a finite set of primes is at least the inverse square of the height. -/
theorem one_le_height_sq_mul_prod_padicNorm {S : Finset ℕ} (prime : ∀ p ∈ S, p.Prime) {q : ℚ}
    (hq : q ≠ 0) :
    1 ≤ max |(q.num : ℚ)| q.den ^ 2 * ∏ p ∈ S, padicNorm p q.num * padicNorm p q.den := by
  have num := one_le_abs_mul_prod_padicNorm prime (Rat.num_ne_zero.2 hq)
  have den : 1 ≤ q.den * ∏ p ∈ S, padicNorm p q.den := by
    simpa using one_le_abs_mul_prod_padicNorm prime (n := q.den) (by simp)
  have nonneg (x : ℚ) : 0 ≤ ∏ p ∈ S, padicNorm p x :=
    Finset.prod_nonneg fun p _ ↦ padicNorm.nonneg x
  calc 1 ≤ (|(q.num : ℚ)| * ∏ p ∈ S, padicNorm p q.num) * (q.den * ∏ p ∈ S, padicNorm p q.den) :=
        one_le_mul_of_one_le_of_one_le num den
    _ ≤ (max |(q.num : ℚ)| q.den * ∏ p ∈ S, padicNorm p q.num) *
        (max |(q.num : ℚ)| q.den * ∏ p ∈ S, padicNorm p q.den) := by
      have := nonneg q.num
      have := nonneg q.den
      gcongr <;> simp
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      ring

end Theorems.Bridge

import Lib.Combinatorics.CardBound
import Lib.Elimination.Arithmetic.Height

/-!
# One equation for all algebraic numbers of bounded degree and height

This file proves an explicit form of Northcott's finiteness theorem. Heights are absolute
logarithmic Weil heights. For given `d` and `B`, one nonzero integer polynomial, with explicit
bounds on its degree and coefficients, vanishes at all numbers of height at most `B` in all number
fields of degree at most `d` (`Size.exists_common_equation_of_absLogHeight₁_le`). It is the product
of all nonzero integer polynomials of degree at most `d` with coefficients at most
`4 ^ (d (B + 1))`, bounds that the minimal polynomial over `ℤ` of such a number obeys.
Its degree bounds the number of elements of bounded
height in a number field (`NumberField.cardLE_setOf_absLogHeight₁_le`), hence of
polynomials with such coefficients, and later it puts points of small height on one hypersurface.

Reference: Bombieri, Gubler, Heights in Diophantine Geometry, 2006, Theorem 1.6.8.
-/

namespace Size

open MvPolynomial Module NumberField

/-- One nonzero integer polynomial `Q` vanishes at all numbers of height at most `B` in all number
fields of degree at most `d`. Its degree is at most `g = 2 ^ (4 (d + 1)² (B + 1))`, and the absolute
values of its coefficients sum to at most `2 ^ g`. -/
theorem exists_common_equation_of_absLogHeight₁_le (d B : ℕ) :
    ∃ Q : Polynomial ℤ, Q ≠ 0 ∧ Q ∈ smallUnivariatePolys (2 ^ (4 * (d + 1) ^ 2 * (B + 1))) ∅ ∧
      ∀ (F : Type*) [Field F] [NumberField F], finrank ℚ F ≤ d → ∀ a : F, absLogHeight₁ a ≤ B →
        Q.aeval a = 0 := by
  -- Each of the numbers `a` is a root of a nonzero member of the set `T` of integer polynomials of
  -- degree at most `d` with coefficients at most `2 ^ e`. Take a common multiple of these.
  let e := 2 * (d * (B + 1))
  let T := {P : Polynomial ℤ | P.natDegree ≤ d ∧ ∀ i, (P.coeff i).natAbs ≤ 2 ^ e}
  -- A member of `T` is given by `d + 1` integers out of `2 * 2 ^ e + 1 ≤ 2 ^ (e + 2)`.
  have determined : T.InjOn fun P (i : Fin (d + 1)) ↦ P.coeff i := fun _ hP _ hQ eq ↦
    (Polynomial.ext_iff_natDegree_le hP.1 hQ.1).2 fun i le ↦ congrFun eq ⟨i, by omega⟩
  obtain ⟨S, S_eq, few⟩ := determined.exists_finset_card_le_of_abs_le (B := 2 ^ e)
    fun _ hP i ↦ Int.abs_eq_natAbs _ ▸ mod_cast hP.2 i
  replace few : T.ncard ≤ 2 ^ ((e + 2) * (d + 1)) := by
    grw [← S_eq, Set.ncard_coe_finset, few, Fintype.card_fin, pow_mul 2 (e + 2)]
    gcongr
    grind [Nat.two_pow_pos e]
  obtain ⟨Q, Q_ne, small, dvd⟩ := exists_common_multiple_mem_smallPolyValues (S_eq ▸ S.finite_toSet)
    few fun _ hP ↦ polynomial_mem_smallPolyValues_of_coeff (S := ∅) hP.1
      fun i ↦ intCast_mem_smallPolyValues (hP.2 i)
  have exponent_le : (e + 2) * (d + 1) + (e + 2 * d) ≤ 4 * (d + 1) ^ 2 * (B + 1) := by
    simp only [e]
    ring_nf
    omega
  refine ⟨Q, Q_ne, smallPolyValues_mono (Nat.pow_le_pow_right two_pos exponent_le) subset_rfl small,
    fun F _ _ hd a low ↦ ?_⟩
  obtain ⟨f, f_ne, root, mem⟩ := exists_aeval_eq_zero_natAbs_coeff_le hd low
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (dvd f mem f_ne) root

/-- **Northcott's theorem** with a count: for `H ≥ 0`, a number field of degree `d` has at most
`exp (4 (d + 1)² (H + 2))` elements of height at most `H`. -/
theorem _root_.NumberField.cardLE_setOf_absLogHeight₁_le (K : Type*) [Field K] [NumberField K]
    {H : ℝ} (hH : 0 ≤ H) :
    {x : K | absLogHeight₁ x ≤ H}.CardLE (Real.exp (4 * (finrank ℚ K + 1) ^ 2 * (H + 2))) := by
  -- These numbers are roots of one polynomial `Q`, whose degree bounds their number.
  obtain ⟨Q, Q_ne, small, root⟩ := exists_common_equation_of_absLogHeight₁_le (finrank ℚ K) ⌈H⌉₊
  refine .mono ⟨Q.rootSet_finite K, le_rfl⟩ (fun x low ↦ (Polynomial.mem_rootSet_of_ne Q_ne).2
    (root K le_rfl x (low.out.trans (Nat.le_ceil H)))) ?_
  calc _ ≤ (2 ^ (4 * (finrank ℚ K + 1) ^ 2 * (⌈H⌉₊ + 1)) : ℝ) :=
        mod_cast (Q.ncard_rootSet_le K).trans (natDegree_le_of_mem_smallPolyValues small)
    _ ≤ Real.exp (4 * (finrank ℚ K + 1) ^ 2 * (⌈H⌉₊ + 1) : ℕ) := by
        grw [← Real.exp_one_pow, ← Real.exp_one_gt_two]
    _ ≤ _ := by
        push_cast
        grw [Nat.ceil_lt_add_one hH, add_assoc, one_add_one_eq_two]

/-- **Northcott's theorem for polynomials** with a count: for `H ≥ 0` and a number field `K` of
degree `d`, at most `exp ((κ + 1) ^ n * 4 (d + 1)² (H + 2))` polynomials in `n` variables have total
degree at most `κ` and coefficients of height at most `H`. -/
theorem _root_.NumberField.exists_finset_card_le_of_coeff_le (K ι : Type*) [Field K] [NumberField K]
    [Fintype ι] (κ : ℕ) {H : ℝ} (hH : 0 ≤ H) : ∃ T : Finset (MvPolynomial ι K), (T.card : ℝ) ≤
      Real.exp ((κ + 1) ^ Fintype.card ι * (4 * (finrank ℚ K + 1) ^ 2 * (H + 2))) ∧
      ∀ P, P.totalDegree ≤ κ → (∀ m, absLogHeight₁ (P.coeff m) ≤ H) → P ∈ T := by
  -- Each of at most `(κ + 1) ^ n` coefficients lies in the finite set of numbers of small height.
  obtain ⟨finite, few⟩ := cardLE_setOf_absLogHeight₁_le K hH
  obtain ⟨T, card_T, mem_T⟩ := exists_finset_card_le_of_totalDegree_le (σ := ι) finite.toFinset κ
  refine ⟨T, ?_, fun P degree_le low ↦ mem_T P degree_le (by simpa)⟩
  grw [card_T, Nat.cast_pow, ← Set.ncard_eq_toFinset_card _ finite, few, ← Real.exp_nat_mul]
  simp

end Size


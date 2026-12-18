import Lib.Lie.Root.SplitElement
import Lib.Polynomial.Roots.IntegerValued

/-!
# `l`-adic bounds for `exp (ad z)`

This file compares the size of a nilpotent element `z` of a Lie algebra with that of the
automorphism `exp (ad z)`. Here `L` is a Lie algebra structure on `ℤⁿ` and `𝔤_K = Kⁿ` is its
extension to a field `K`. The norm of a vector or matrix is the largest absolute value of an entry.

Let `K` have characteristic zero, and let `B > 0` be an integer. If `‖z‖ ≤ 1 / |B|` for a
nonarchimedean absolute value, then `exp (ad z)` and its inverse have norm at most `1 / |n! Bⁿ|`
(`isBoundedWithInverse_expAdUnit`).
Conversely, let the Killing form be nondegenerate, with good reduction up to `r`
(`HasGoodReductionUpTo`). If `y` and `z` are nilpotent and all `exp (-m ad y) exp (m ad z)`,
`m ∈ ℕ`, are within `ε` of `1`, then `‖z - y‖ ≤ r² ε` (`supNorm_sub_le_of_forall_expAdUnit`),
because `ad (z - y)` is the linear term of a polynomial in `m` with small values.

The bounds are used in `New.Shimura.CanonicalTower.LevelDetection`, and the first also in
`New.Period`. The file also recovers a grading from the sizes of the eigenvalues of a matrix
(`IsGradingElement.ad_mem_adjoin`), for `New.Period.ToralLift`.
-/

open Matrix Polynomial IsUltrametricDist
open scoped Matrix.Norms.Elementwise Nat

noncomputable section

variable {n l : ℕ} [Fact l.Prime]

/-- The sup norm of a vector for the absolute value of a normed field `K`, such as `padicAbs l` on
`ℚ_l`, is Mathlib's norm on `Kⁿ`. -/
theorem supNorm_eq_norm {K : Type} [NormedField K] (x : Fin n → K) :
    (NormedField.toAbsoluteValue K).supNorm x = ‖x‖ := by
  simp [AbsoluteValue.supNorm, Pi.norm_def, Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]

namespace LieLattice

variable {L : LieLattice n}

/-! ### Gradings -/

/-- Let `ad ν` be diagonalisable with integer eigenvalues, and let
`u ^ ν` be the automorphism that multiplies the eigenspace for `k` by `uᵏ`. Let `v u ≠ 1`, for a
nonarchimedean absolute value `v` on `ℂ`. Suppose that the matrix `η` commutes with `ad ν` and
equals `u ^ ν` up to a matrix that is invertible over the valuation ring of `v`. Then `ad ν` is a
polynomial in `η`. -/
theorem IsGradingElement.ad_mem_adjoin {S ν} (graded : L.IsGradingElement ν S)
    {v : AbsoluteValue ℂ ℝ} [Fact (IsNonarchimedean v)] {u : ℂˣ} {η} (nonunit : v u ≠ 1)
    (integral : v.IsBoundedWithInverse 1 ((L.gradingCocharacter ν u)⁻¹ * η))
    (commute : Commute η.1 (L.ad ℂ ν)) : L.ad ℂ ν ∈ Algebra.adjoin ℂ {η.1} := by
  -- An eigenvalue `μ` of `η` in degree `k` has the size `(v u) ^ k`, so determines `k`.
  refine graded.isDiagonalizable.mem_adjoin_of_commute commute.symm fun μ ↦
    Set.subsingleton_of_forall_eq (Real.logb (v u) (v μ) : ℂ) fun a ⟨x, ne, degree, eigen⟩ ↦ ?_
  obtain ⟨k, rfl⟩ := graded.exists_eq_intCast ne degree
  have scaled : ((L.gradingCocharacter ν u)⁻¹ * η).1 *ᵥ x = μ • (u⁻¹).1 ^ k • x := by
    rw [Units.val_mul, ← mulVec_mulVec, eigen, mulVec_smul, ← map_inv,
      gradingCocharacter_mulVec graded (mem_degreePart.2 degree)]
  have isometry : v μ * (v (u⁻¹.1 ^ k) * v.supNorm x) = v.supNorm x := by
    rw [← v.supNorm_smul, ← v.supNorm_smul, ← scaled, integral.supNorm_mulVec_eq]
  have size : v μ = v u ^ k := by
    simpa [← mul_assoc, (v.supNorm_pos ne).ne', mul_inv_eq_one₀, zpow_ne_zero] using isometry
  rw [size, ← Real.rpow_intCast, Real.logb_rpow (v.pos u.ne_zero) nonunit, Complex.ofReal_intCast]

/-! ### Exponentials -/

/-- Over `ℚ_l` the norm of `ad x` is at most that of `x`, since the structure constants are
integers. -/
theorem norm_ad_le (x : Fin n → ℚ_[l]) : ‖L.ad ℚ_[l] x‖ ≤ ‖x‖ := by
  simpa only [matrixNorm_padicAbs, supNorm_eq_norm] using matrixNorm_ad_le (v := padicAbs l)

/-- Over `ℚ_l` the norm of a bracket is at most the product of the norms. -/
theorem norm_lie_le (x y : Fin n → ℚ_[l]) : ‖⁅x, y⁆‖ ≤ ‖x‖ * ‖y‖ := by
  grw [← ad_mulVec, norm_mulVec_le_mul, norm_ad_le]

variable {K : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ} [Fact (IsNonarchimedean v)]
  {z : Fin n → K} {r : ℝ}

/-- For a nonarchimedean absolute value let `B z` be integral, where `B > 0`. Then `n! Bⁿ` times
`exp (ad z)`, or its inverse, is integral. (If `ad z` is not nilpotent, `expAdUnit z` is the
identity.) -/
theorem isBoundedWithInverse_expAdUnit {B : ℕ} (pos : 0 < B) (le : v.supNorm z ≤ (v B)⁻¹) :
    v.IsBoundedWithInverse (v (n ! * B ^ n : ℕ))⁻¹ (L.expAdUnit z) := by
  -- The series stops at degree `n`, its denominators divide `N`, and the inverse is `exp (-z)`.
  set N := n ! * B ^ n
  have den {k} (le : k ≤ n) : (v (k ! * B ^ k : ℕ))⁻¹ ≤ (v N)⁻¹ :=
    inv_anti₀ (by simp [N, n.factorial_ne_zero, pos.ne'])
      (IsNonarchimedean.abs_natCast_le_of_dvd Fact.out (by unfold N; gcongr))
  have bound {z} (le : v.supNorm z ≤ (v B)⁻¹) : v.matrixNorm (L.expAdUnit z).1 ≤ (v N)⁻¹ := by
    obtain one | ⟨-, nilpotent⟩ := L.expAdUnit_eq_one_or z
    · grw [one, Units.val_one, v.matrixNorm_one_le, ← den n.zero_le]
      simp
    rw [val_expAdUnit_eq_sum nilpotent]
    refine v.matrixNorm_sum_le_of_forall_le (by positivity) fun k hk ↦ ?_
    grw [v.matrixNorm_smul, v.matrixNorm_pow_le (matrixNorm_ad_le.trans le),
      ← den (Finset.mem_range.1 hk).le]
    simp [mul_comm]
  exact ⟨bound le, L.expAdUnit_neg (y := z) ▸ bound (v.supNorm_neg.trans_le le)⟩

/-- At good reduction up to `r`, the exponential of an integral vector multiplies norms by at most
`r`. -/
theorem HasGoodReductionUpTo.supNorm_expAdUnit_mulVec_le {d} (hL : L.HasGoodReductionUpTo v d r)
    (le : v.supNorm z ≤ 1) (x) : v.supNorm ((L.expAdUnit z).1 *ᵥ x) ≤ r * v.supNorm x := by
  have unit : (v (n ! * 1 ^ n : ℕ))⁻¹ ≤ r := by
    simpa [inv_le_iff_one_le_mul₀, n.factorial_ne_zero] using hL.abs_le_mul_abs_natCast_mul
      (k := n !) (Nat.factorial_dvd_factorial (by grind [hL.dim_lt])) 1
  exact ((isBoundedWithInverse_expAdUnit one_pos (by simpa)).mono unit).supNorm_mulVec_le

omit [Fact (IsNonarchimedean v)] in
/-- Let `ad y` and `ad z` be nilpotent, and let `f` be a linear form on matrices, such as an entry.
Then `f (exp (t ad y) exp (t ad z))` is a polynomial in `t` of degree at most `2 (n + 1)`, and its
linear coefficient is `f (ad (y + z))`. -/
theorem exists_polynomial_expAdUnit_mul {y} (hy : IsNilpotent (L.ad K y))
    (hz : IsNilpotent (L.ad K z)) (f : Module.Dual K (Matrix (Fin n) (Fin n) K)) :
    ∃ p : K[X], p.natDegree ≤ 2 * (n + 1) ∧ p.coeff 1 = f (L.ad K (y + z)) ∧
      ∀ t, p.eval t = f (L.expAdUnit (t • y) * L.expAdUnit (t • z)).1 := by
  -- Multiply out the two exponential series, cut off after the degree `n + 1`.
  have series {x} (nilpotent : IsNilpotent (L.ad K x)) (t : K) : (L.expAdUnit (t • x)).1 =
      ∑ k ∈ .range (n + 2), (k ! : K)⁻¹ • t ^ k • L.ad K x ^ k := by
    have stops : L.ad K (t • x) ^ (n + 2) = 0 := by
      simp [_root_.smul_pow, pow_add, ad_pow_eq_zero nilpotent]
    simp only [val_expAdUnit_eq_sum stops, map_smul, _root_.smul_pow]
  refine ⟨∑ k ∈ .range (n + 2), ∑ l ∈ .range (n + 2), monomial (k + l)
    (f ((k ! : K)⁻¹ • L.ad K y ^ k * (l ! : K)⁻¹ • L.ad K z ^ l)),
    ?degree, ?linear, fun t ↦ ?value⟩
  case degree =>
    exact natDegree_sum_le_of_forall_le _ _ fun k hk ↦ natDegree_sum_le_of_forall_le _ _ fun l hl ↦
      (natDegree_monomial_le _).trans (by grind)
  case linear => simp [Finset.sum_range_succ', coeff_monomial, ← add_assoc]
  case value =>
    rw [Units.val_mul, series hy, series hz, Finset.sum_mul_sum]
    simp [eval_finsetSum, pow_add, mul_comm, mul_left_comm, mul_assoc]

/-- **Close one-parameter groups have close generators.** Over a field of characteristic zero let
`ad y` and `ad z` be nilpotent, at good reduction up to `r`. If
`‖exp (-m ad y) exp (m ad z) - 1‖ ≤ ε` for all natural `m`, then `‖z - y‖ ≤ r² ε`, however large `y`
and `z` are. -/
theorem HasGoodReductionUpTo.supNorm_sub_le_of_forall_expAdUnit {d y} {ε : ℝ}
    (hL : L.HasGoodReductionUpTo v d r) (hy : IsNilpotent (L.ad K y)) (hz : IsNilpotent (L.ad K z))
    (near : ∀ m : ℕ,
      v.matrixNorm ((L.expAdUnit ((m : K) • y))⁻¹.1 * (L.expAdUnit ((m : K) • z)).1 - 1) ≤ ε) :
    v.supNorm (z - y) ≤ r ^ 2 * ε := by
  have nonneg : 0 ≤ ε := v.matrixNorm_nonneg.trans (near 0)
  have pos := hL.bound_pos
  suffices ∀ i j, v (L.ad K (z - y) i j) ≤ r * ε by
    grw [hL.supNorm_le_mul_matrixNorm_ad, (v.matrixNorm_le_iff (by positivity)).2 this, sq,
      mul_assoc]
  intro i j
  -- The entry `(i, j)` of `exp (-t ad y) exp (t ad z)` is a polynomial `p` in `t` that stays close
  -- to `p 0`, the entry of `1`. So its linear coefficient is small, up to the factorial of its
  -- degree.
  obtain ⟨p, degree_le, linear, value⟩ :=
    exists_polynomial_expAdUnit_mul (y := -y) (by simpa) hz (entryLinearMap K K i j)
  have close (m : ℕ) : v (p.eval (m : K) - p.eval 0) ≤ ε := by
    simpa [value, expAdUnit_neg] using (v.le_matrixNorm i j).trans (near m)
  have small : v ((2 * (n + 1))! * p.coeff 1) ≤ ε :=
    factorial_mul_coeff_one_mem_of_eval_sub_mem
      ((v.toValuation Fact.out).leAddSubgroup ⟨ε, nonneg⟩) degree_le close
  grw [← small, linear, neg_add_eq_sub]
  exact hL.abs_le_mul_abs_natCast_mul (Nat.factorial_dvd_factorial (by grind [hL.dim_lt])) _

end LieLattice

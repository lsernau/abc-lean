import Lib.Chevalley.Basic
import Lib.Lie.Automorphism.InnerGroup
import Lib.Valuation.LinearAlgebra.CongruenceSubgroup
import Lib.Valuation.LinearAlgebra.EigenProjection

/-!
# Norms on a Lie lattice over a valued field

This file compares the norm of a vector in a Lie algebra with the norms of its adjoint map and of
its pairings under the Killing form. Let `L` be a Lie lattice (a Lie ring on `ℤⁿ`), and `K` a field
with a nonarchimedean absolute value `v`; vectors and matrices carry the sup norm. The bracket is
integral, so `‖ad x‖ ≤ ‖x‖`.

The lattice has *good reduction up to `b`* if `(2 d)!` times its Killing discriminant has absolute
value at least `1 / b` (`HasGoodReductionUpTo`). Here `d > n` will bound the degrees of gradings,
and the factorial allows division by their differences. By Cramer's rule the lattice is then
self-dual up to `b`, whence `‖x‖ ≤ b ‖ad x‖` (`HasGoodReductionUpTo.supNorm_le_mul_matrixNorm_ad`).
The notion is used in `Lib.Lie.Norm.Grading` and in the estimates of `New.Period.Denominator`.
-/

open Matrix

noncomputable section

/-! ### Invertible matrices acting on vectors -/

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_mulVec_mulVec (g : GL ι R) (y : ι → R) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := inv_smul_smul g y

theorem mulVec_inv_mulVec (g : GL ι R) (y : ι → R) : g.1 *ᵥ g⁻¹.1 *ᵥ y = y := smul_inv_smul g y

theorem inv_mulVec_eq_iff {g : GL ι R} {y z : ι → R} : g⁻¹.1 *ᵥ y = z ↔ g.1 *ᵥ z = y :=
  (inv_smul_eq_iff (g := g)).trans eq_comm

end Matrix.GeneralLinearGroup

/-! ### Norms of the bracket and of the Killing form -/

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

/-- The Lie lattice has good reduction up to `b` at the absolute value `v`: `(2 d)!` times its
Killing discriminant has absolute value at least `1 / b`, and its rank is less than `d`. So, for
nonarchimedean `v`, dividing by the discriminant or by a nonzero integer of size at most `2 d`
multiplies norms by at most `b`. At a prime greater than `2 d` that does not divide the
discriminant one may take `b = 1`. -/
structure HasGoodReductionUpTo (v : AbsoluteValue K ℝ) (d : ℕ) (b : ℝ) : Prop where
  /-- The rank is less than `d`. -/
  dim_lt : n < d
  /-- `(2 d)!` times the Killing discriminant has absolute value at least `1 / b`. -/
  one_le : 1 ≤ b * v ((2 * d).factorial * (L.killing ℤ).det.natAbs : ℕ)

variable {L} {v : AbsoluteValue K ℝ} [Fact (IsNonarchimedean v)] {d : ℕ} {b b' : ℝ}
  {x y : Fin n → K}

/-- Let `K` have characteristic zero. If `n < d` and the positive integer `q` is a multiple of
`(2 d)!` times the Killing discriminant, then the lattice has good reduction up to `1 / v q`. -/
theorem HasGoodReductionUpTo.of_factorial_mul_det_killing_dvd [CharZero K] {q : ℕ}
    (dim_lt : n < d) (pos : 0 < q)
    (dvd : (2 * d).factorial * (L.killing ℤ).det.natAbs ∣ q) :
    L.HasGoodReductionUpTo v d (v q)⁻¹ := by
  refine ⟨dim_lt, (one_le_inv_mul₀ (v.pos (mod_cast pos.ne'))).2 ?_⟩
  exact IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd

/-- `‖ad x‖ ≤ ‖x‖`, because the structure constants are integers. -/
theorem matrixNorm_ad_le : v.matrixNorm (L.ad K x) ≤ v.supNorm x := by
  rw [L.ad_eq_sum]
  refine v.matrixNorm_sum_le_of_forall_le v.supNorm_nonneg fun i _ ↦ ?_
  grw [v.matrixNorm_smul, v.matrixNorm_map_intCast_le_one, mul_one, v.le_supNorm]

/-- `‖[x, y]‖ ≤ ‖x‖ ‖y‖`. -/
theorem supNorm_lie_le : v.supNorm ⁅x, y⁆ ≤ v.supNorm x * v.supNorm y :=
  v.supNorm_mulVec_le_of_le matrixNorm_ad_le y

/-- The Killing form satisfies `|B(x, y)| ≤ ‖ad x‖ ‖y‖`. -/
theorem abs_killing_le_matrixNorm_ad :
    v (x ⬝ᵥ L.killing K *ᵥ y) ≤ v.matrixNorm (L.ad K x) * v.supNorm y := by
  grw [L.dotProduct_killing_mulVec_eq_trace, v.apply_trace_le_matrixNorm,
    v.matrixNorm_mul_le_mul le_rfl matrixNorm_ad_le]

/-- The Killing form satisfies `|B(x, y)| ≤ ‖x‖ ‖y‖`. -/
theorem abs_killing_le_supNorm :
    v (x ⬝ᵥ L.killing K *ᵥ y) ≤ v.supNorm x * v.supNorm y :=
  abs_killing_le_matrixNorm_ad.trans (mul_le_mul_of_nonneg_right matrixNorm_ad_le v.supNorm_nonneg)

omit [Fact (IsNonarchimedean v)] in
/-- If `|B(x, y)| ≤ r ‖y‖` for all `y`, then `r` bounds the pairings of `x` with the basis
vectors. -/
theorem supNorm_killing_mulVec_le_of_abs_le {r : ℝ} (nonneg : 0 ≤ r)
    (le : ∀ y, v (x ⬝ᵥ L.killing K *ᵥ y) ≤ r * v.supNorm y) : v.supNorm (L.killing K *ᵥ x) ≤ r :=
  (v.supNorm_le_iff nonneg).2 fun i ↦ by
    simpa only [L.killing_comm x, single_one_dotProduct, v.supNorm_single, map_one, mul_one] using
      le (Pi.single i 1)

open LieModule LieSubalgebra in
/-- Let `h` and `y` commute, over an algebraically closed field. If `r ≥ 0` and `|c| ≤ r` for all
eigenvalues `c` of `ad h`, then the Killing form satisfies `|B(h, y)| ≤ r ‖y‖`. -/
theorem abs_killing_le_of_commute [IsAlgClosed K] {h} {r : ℝ} (commute : ⁅h, y⁆ = 0)
    (nonneg : 0 ≤ r) (le : ∀ c ∈ spectrum K (L.ad K h), v c ≤ r) :
    v (h ⬝ᵥ L.killing K *ᵥ y) ≤ r * v.supNorm y := by
  -- `B(h, y) = ∑ m_χ χ(h) χ(y)` over the weights `χ` of the abelian algebra `A` that `h` and `y`
  -- generate. The values of a weight are eigenvalues, so `|χ(h)| ≤ r` and `|χ(y)| ≤ ‖ad y‖ ≤ ‖y‖`.
  let A := lieSpan K _ {h, y}
  have : IsLieAbelian A :=
    isLieAbelian_lieSpan_iff.2 (by simp [commute, lie_eq_zero_comm.1 commute])
  let h' : A := ⟨h, subset_lieSpan (by simp)⟩
  let y' : A := ⟨y, subset_lieSpan (by simp)⟩
  have weights : killingForm K _ h y =
      ∑ χ : Weight K A _, Module.finrank K (genWeightSpace _ χ) • (χ h' * χ y') :=
    traceForm_eq_sum_finrank_nsmul_mul K A _ h' y'
  rw [← killingForm_eq, weights]
  have ultra : IsNonarchimedean v := Fact.out
  refine ultra.abs_sum_le_of_forall_le (mul_nonneg nonneg v.supNorm_nonneg) fun χ _ ↦ ?_
  obtain ⟨x, ne, eigen⟩ := exists_forall_lie_eq_smul K A _ χ
  have mem (a : A) : χ a ∈ spectrum K (L.ad K a) :=
    mem_spectrum_iff_exists_mulVec_eq.2 ⟨x, ne, eigen a⟩
  grw [ultra.nsmul_le (by simp [mul_nonneg]), map_mul, le _ (mem h'),
    abs_le_matrixNorm_of_mem_spectrum (mem y'), matrixNorm_ad_le]

namespace HasGoodReductionUpTo

variable (hL : L.HasGoodReductionUpTo v d b)
include hL

omit [Fact (IsNonarchimedean v)] in
/-- Good reduction up to `b` implies good reduction up to every `b' ≥ b`. -/
theorem mono (le : b ≤ b') : L.HasGoodReductionUpTo v d b' where
  dim_lt := hL.dim_lt
  one_le := hL.one_le.trans (by gcongr)

omit [Fact (IsNonarchimedean v)] in
theorem bound_pos : 0 < b := pos_of_mul_pos_left (one_pos.trans_le hL.one_le) (v.nonneg _)

/-- Every divisor of `(2 d)!` times the Killing discriminant has absolute value at least `1 / b`. -/
theorem one_le_mul_abs_of_dvd {k : ℕ} (dvd : k ∣ (2 * d).factorial * (L.killing ℤ).det.natAbs) :
    1 ≤ b * v k := by
  have pos := hL.bound_pos
  grw [← IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd, ← hL.one_le]

omit [Fact (IsNonarchimedean v)] in
/-- Good reduction up to some `b` implies that the Killing form is nondegenerate. -/
theorem isKilling : L.IsKilling := fun zero => by
  simpa [zero, one_pos.not_ge] using hL.one_le

/-- The inverse of a nonzero integer in `[-2 d, 2 d]` has absolute value at most `b`. -/
theorem inv_abs_intCast_le {k : ℤ} (ne : k ≠ 0) (le : k.natAbs ≤ 2 * d) : (v k)⁻¹ ≤ b := by
  rw [← v.apply_natAbs_eq]
  have dvd : k.natAbs ∣ (2 * d).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 ne) le
  have one_le : 1 ≤ b * v k.natAbs := hL.one_le_mul_abs_of_dvd (dvd.mul_right _)
  simpa using mul_inv_le_of_le_mul₀ (v.nonneg _) hL.bound_pos.le one_le

theorem one_le_bound : 1 ≤ b := by simpa using hL.one_le_mul_abs_of_dvd (one_dvd _)

/-- Division by a divisor `k` of `(2 d)!` multiplies absolute values by at most `b`. -/
theorem abs_le_mul_abs_natCast_mul {k : ℕ} (dvd : k ∣ (2 * d).factorial) (x : K) :
    v x ≤ b * v (k * x) := by
  have unit : 1 ≤ b * v k := hL.one_le_mul_abs_of_dvd (dvd.mul_right _)
  grw [map_mul, ← mul_assoc, ← unit, one_mul]

/-- The lattice is self-dual up to `b`: `‖x‖` is at most `b` times the largest absolute value of a
Killing pairing of `x` with a basis vector. -/
theorem supNorm_le_mul_supNorm_killing : v.supNorm x ≤ b * v.supNorm (L.killing K *ᵥ x) := by
  have pos := hL.bound_pos
  have det : 1 ≤ b * v (L.killing ℤ).det := by
    rw [← v.apply_natAbs_eq]
    exact hL.one_le_mul_abs_of_dvd (dvd_mul_left ..)
  -- By Cramer's rule `|det B| ‖x‖ ≤ ‖B x‖` for the integer matrix `B`.
  have cramer : v (L.killing ℤ).det * v.supNorm x ≤ v.supNorm (L.killing K *ᵥ x) :=
    L.map_killing (Int.castRingHom K) ▸ v.abs_det_mul_supNorm_le _ x
  grw [← cramer, ← mul_assoc]
  exact le_mul_of_one_le_left v.supNorm_nonneg det

/-- **A vector is bounded by its adjoint map**: with good reduction up to `b`, `‖x‖ ≤ b ‖ad x‖`. -/
theorem supNorm_le_mul_matrixNorm_ad : v.supNorm x ≤ b * v.matrixNorm (L.ad K x) := by
  have pos := hL.bound_pos
  grw [hL.supNorm_le_mul_supNorm_killing,
    supNorm_killing_mulVec_le_of_abs_le v.matrixNorm_nonneg fun _ ↦ abs_killing_le_matrixNorm_ad]

end HasGoodReductionUpTo

end LieLattice

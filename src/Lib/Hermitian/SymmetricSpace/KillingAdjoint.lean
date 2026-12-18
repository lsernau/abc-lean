import Lib.Hermitian.Automorphism.RealApproximation

/-!
# Adjoints for the Killing form and the Hilbert–Schmidt norm

This file defines a trace that is invariant under the automorphisms of a semisimple Lie algebra and
serves as the square of a Hilbert–Schmidt norm of an operator. Let `𝔤` be a Lie algebra on `ℤⁿ`
(`LieLattice`) with nondegenerate Killing form `B`. For a matrix `m` acting on `𝔤` over a field of
characteristic zero, write `m'` for its adjoint for `B` (`killingAdjoint`). The number `tr (m m')`
(`killingNormSq`) does not change when `m` is multiplied by an automorphism of `𝔤` on either side.

A point `y` of a hermitian symmetric domain of `𝔤` has a Cartan involution `θ` and a positive
definite *Hodge form* `-B(u, θ v)`. If `m` is real and commutes with `θ`, then `m'` is also the
adjoint for this form, so `tr (m m')` is the square of the Hilbert–Schmidt norm of `m` at `y`. This
is not proved here: `Lib.Hermitian.Slice.Commutant` compares the adjoints for a rational Hodge
class `m`, which commutes with `ad y` (`IsHodgeMatrix.transpose_mul`). The trace is used to bound
Hodge classes there and in `New.Period.Translates`.
-/

open Matrix

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] (m : Matrix (Fin n) (Fin n) K)

variable (L) in
/-- The adjoint `m' = B⁻¹ mᵀ B` of a matrix `m`, where `B` is the Gram matrix of the Killing form.
If that form is nondegenerate, then `B(m u, v) = B(u, m' v)` for all `u` and `v`. -/
noncomputable abbrev killingAdjoint : Matrix (Fin n) (Fin n) K :=
  (L.killing K)⁻¹ * mᵀ * L.killing K

variable (L) in
/-- The number `tr (m m')`, with `m'` the adjoint of `m` for the Killing form. If `m` is real and
commutes with `ad y` for a point `y` of a hermitian domain, it is the squared Hilbert–Schmidt norm
of `m` for the Hodge form at `y`. -/
noncomputable abbrev killingNormSq : K := trace (m * L.killingAdjoint m)

theorem map_killingNormSq {E : Type} [Field E] (f : K →+* E) :
    f (L.killingNormSq m) = L.killingNormSq (m.map f) := by
  rw [AddMonoidHom.map_trace]
  simp only [Matrix.map_mul, map_nonsing_inv, map_killing, transpose_map]

variable [CharZero K] (hL : L.IsKilling) {g : GL (Fin n) K} (hg : g ∈ L.autGroup K)
include hL

/-- The defining property of the adjoint: `B(u, m v) = B(m' u, v)`. -/
theorem IsKilling.dotProduct_killing_mulVec (u v : Fin n → K) :
    u ⬝ᵥ L.killing K *ᵥ m *ᵥ v = L.killingAdjoint m *ᵥ u ⬝ᵥ L.killing K *ᵥ v := by
  have := (hL.isUnit_killing K).invertible
  simp [dotProduct_mulVec, vecMul_mulVec, transpose_nonsing_inv, L.isSymm_killing.eq, mul_assoc]

/-- The adjoint of a product is the product of the adjoints in the opposite order. -/
theorem IsKilling.killingAdjoint_mul (m' : Matrix (Fin n) (Fin n) K) :
    L.killingAdjoint (m * m') = L.killingAdjoint m' * L.killingAdjoint m := by
  have := (hL.isUnit_killing K).invertible
  simp [killingAdjoint, mul_assoc]

/-- The adjoint of a rational matrix `M` becomes integral when it is multiplied by the denominator
of `M` and by the Killing discriminant `Δ`, since `Δ B⁻¹` is the adjugate of `B`. -/
theorem IsKilling.exists_map_intCast_eq_smul_killingAdjoint (M : Matrix (Fin n) (Fin n) ℚ) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      A.map (↑) = ((L.killing ℤ).det * M.den : K) • L.killingAdjoint (M.map ((↑) : ℚ → K)) := by
  have adjugate : (L.killing ℤ).adjugate.map (↑) = ((L.killing ℤ).det : K) • (L.killing K)⁻¹ := by
    rw [← L.map_intCast_killing K, inv_map_intCast, smul_inv_smul₀ (mod_cast hL.det_ne_zero)]
  have numerator : M.numᵀ.map (↑) = (M.den : K) • (M.map ((↑) : ℚ → K))ᵀ := by
    simp [transpose_map, map_num_eq_smul]
  use (L.killing ℤ).adjugate * M.numᵀ * L.killing ℤ
  rw [map_mul_intCast, map_mul_intCast, adjugate, numerator, map_intCast_killing]
  simp [smul_smul, mul_comm]

/-- The Killing projection onto a subspace is self-adjoint. -/
theorem IsKilling.killingAdjoint_proj {V : Submodule K (Fin n → K)} :
    L.killingAdjoint (L.proj V) = L.proj V := by
  have := (hL.isUnit_killing K).invertible
  simp [killingAdjoint, mul_assoc, transpose_orthogonalProj_mul (.inl L.isSymm_killing)]

/-- For the Killing projection `π` onto a subspace, `tr (π π')` is the rank of `π`, as `π` is
self-adjoint and idempotent. -/
theorem IsKilling.killingNormSq_proj {V : Submodule K (Fin n → K)} :
    L.killingNormSq (L.proj V) = (L.proj V).rank := by
  have idempotent := (L.killing K).isIdempotentElem_orthogonalProj V
  rw [killingNormSq, hL.killingAdjoint_proj, idempotent, idempotent.trace_eq_rank]

include hg

/-- An automorphism preserves the Killing form, so its adjoint is its inverse. -/
theorem IsKilling.killingAdjoint_of_mem_autGroup : L.killingAdjoint g.1 = g⁻¹.1 := by
  have := (hL.isUnit_killing K).invertible
  refine (g.isUnit.mul_left_inj).1 ?_
  simp [killingAdjoint, mul_assoc, IsHom.transpose_mul_killing_mul hg g.isUnit]

/-- For an automorphism `g` the number `tr (g g')` is the dimension `n`. -/
theorem IsKilling.killingNormSq_of_mem_autGroup : L.killingNormSq g.1 = n := by
  simp [killingNormSq, hL.killingAdjoint_of_mem_autGroup hg]

/-- The number `tr (m m')` does not change when `m` is multiplied by an automorphism on the left. -/
theorem IsKilling.killingNormSq_aut_mul : L.killingNormSq (g.1 * m) = L.killingNormSq m := by
  rw [killingNormSq, hL.killingAdjoint_mul, hL.killingAdjoint_of_mem_autGroup hg, ← mul_assoc,
    mul_assoc g.1, trace_units_conj]

/-- The number `tr (m m')` does not change when `m` is multiplied by an automorphism on the
right. -/
theorem IsKilling.killingNormSq_mul_aut : L.killingNormSq (m * g.1) = L.killingNormSq m := by
  rw [killingNormSq, hL.killingAdjoint_mul, hL.killingAdjoint_of_mem_autGroup hg, mul_assoc,
    Units.mul_inv_cancel_left]

end LieLattice

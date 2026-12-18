import Lib.GeometryOfNumbers.ReducedBasis
import Lib.LinearAlgebra.PositiveForm.WeaklyReduced

/-!
# Reduction of positive definite quadratic forms

This file finds a good basis of `ℤ ^ n` for a real positive definite form `Q`; the form in the basis
of the columns of `U` is `Q.gramCols U = Uᵀ Q U`. A form is *weakly reduced* with constant `C`
(`IsWeaklyReduced`) if `|Q(m, eᵢ)| ≤ C Q(m, m)` for all integer vectors `m` and unit vectors `eᵢ`.

In some basis `Q` is weakly reduced with `C = n` (`PosDef.exists_isWeaklyReduced`), so uniformly
positive if no integer vector is short (`PosDef.exists_dotProduct_le`). The reduction theory of
arithmetic groups and of Siegel space uses these results.
-/

/-- The constant `(4 ^ g) ^ (2 g + 1)` in the reduction theory of positive definite forms in `g`
variables: if a form is at least `1` on nonzero integer vectors, then in a reduced basis the sum of
the squares is at most this number times the form. -/
def reductionConstant (g : ℕ) : ℕ := (4 ^ g) ^ (2 * g + 1)

theorem reductionConstant_pos (g : ℕ) : 0 < reductionConstant g := by
  unfold reductionConstant
  positivity

/-- On a growth scale `σ`, the reduction constant of a dimension `g ≤ σ.dim s` is at most
`σ (s + 3)`. -/
theorem reductionConstant_le (σ : GrowthScale) {s g : ℕ} (hg : g ≤ σ.dim s) :
    reductionConstant g ≤ σ (s + 3) :=
  GrowthScale.pow_le_size_succ_of_le_dim
    (by rw [show 4 = 2 * 2 from rfl, mul_pow]; small) (by simp only [two_mul]; small)

namespace Matrix

variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}

local notation "n" => Fintype.card ι

/-- **Coordinates are bounded by lengths.** Let `Q` be weakly reduced with an integer constant `C`.
If `Q(v, m) ≤ √a Q(m, m)` for all integral `m`, then `v ⬝ᵥ v ≤ 4 n (2 n C)²ⁿ a`. -/
theorem IsWeaklyReduced.dotProduct_le_of_mem_cell {C : ℕ} (hQ : Q.IsWeaklyReduced C) {v a}
    (ha : 0 ≤ a) (hv : v ∈ Q.cell √a) : v ⬝ᵥ v ≤ 4 * n * (2 * n * C) ^ (2 * n) * a := by
  -- Each of the `n` coordinates is at most `2 (2 n C)ⁿ √a`.
  grw [dotProduct_self_le_card_mul_norm_sq, hQ.norm_le_of_mem_cell a.sqrt_nonneg hv, mul_pow,
    Real.sq_sqrt ha]
  push_cast
  exact le_of_eq (by ring)

variable [DecidableEq ι] (hQ : Q.PosDef)
include hQ

/-- **Reduction.** In some basis of `ℤ ^ n` a positive definite form is weakly reduced with constant
`n`. -/
theorem PosDef.exists_isWeaklyReduced : ∃ U : GL ι ℤ, (Q.gramCols U.1).IsWeaklyReduced n := by
  -- The members of a reduced basis `b` lie in the cell. They are the columns of `U`.
  obtain ⟨c, pos, long⟩ := hQ.exists_pos_le_dotProduct_intCast
  obtain ⟨b, reduced⟩ := (Q.toLinearMap₂' ℤ).exists_basis_apply_le
    (by simp [toLinearMap₂'_int_apply, hQ.isHermitian.isSymm.dotProduct_mulVec_comm]) pos
    (by simpa only [toLinearMap₂'_int_apply] using long) (Module.finrank_fintype_fun_eq_card ℤ)
  let e := Fintype.equivFin ι
  let U := (Pi.basisFun ℤ ι).toMatrix (b.reindex e.symm)
  have : Invertible U := Module.Basis.invertibleToMatrix ..
  have col_eq (j) : U.col j = b (e j) := funext (by simp [U, Module.Basis.toMatrix_apply])
  refine ⟨unitOfInvertible U, hQ.isWeaklyReduced_gramCols fun j m ↦ ?_⟩
  simpa [col_eq, toLinearMap₂'_int_apply] using reduced (e j) m

variable {r : ℝ} (hr : 0 ≤ r)
include hr

/-- A form without short integer vectors is uniformly positive in a reduced basis (as in Mahler's
criterion): if `r Q(a) ≥ 1` for all nonzero integer vectors `a`, then in some basis
`v ⬝ᵥ v ≤ r * reductionConstant n * Q(v)` for all real vectors `v`. -/
theorem PosDef.exists_dotProduct_le
    (long : ∀ a : ι → ℤ, a ≠ 0 → 1 ≤ r * ((↑) ∘ a ⬝ᵥ Q *ᵥ (↑) ∘ a)) :
    ∃ U : GL ι ℤ, ∀ v, v ⬝ᵥ v ≤ r * reductionConstant n * (v ⬝ᵥ Q.gramCols U.1 *ᵥ v) := by
  -- The cell holds a ball, and in a reduced basis its points have small coordinates. The factor
  -- `4 n (2 n²)²ⁿ` is at most the reduction constant, as `4 n ≤ 4 ^ n` and `2 n² ≤ 4 ^ n`.
  refine hQ.exists_isWeaklyReduced.imp fun U reduced v ↦ ?_
  set q := v ⬝ᵥ Q.gramCols U.1 *ᵥ v
  have nonneg : 0 ≤ q := reduced.posDef.posSemidef.dotProduct_mulVec_nonneg v
  have square : √(r * q) ^ 2 = r * q := Real.sq_sqrt (by positivity)
  have cell : v ∈ (Q.gramCols U.1).cell √(r * q) :=
    mem_cell_gramCols <| hQ.posSemidef.mem_cell long
      (by simpa only [q, Matrix.gramCols, dotProduct_transpose_mul_mul_mulVec] using square.ge)
      (by positivity)
  have large : 2 * n * n ≤ 4 ^ n := by
    simpa [sq, pow_mul, mul_assoc] using
      Nat.le_of_succ_le (Nat.two_mul_sq_add_one_le_two_pow_two_mul n)
  have constant : 4 * n * (2 * n * n) ^ (2 * n) ≤ reductionConstant n := by
    grw [large, Nat.mul_le_pow (a := 4) (by simp), reductionConstant, pow_succ']
  grw [reduced.dotProduct_le_of_mem_cell (by positivity) cell, ← constant]
  push_cast
  exact le_of_eq (by ring)

end Matrix

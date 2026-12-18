import Lib.InnerProduct.GramDet
import Lib.LinearAlgebra.Nilpotent.Basic

/-!
# The Frobenius inner product

This file proves the matrix inequalities behind the negative curvature of Hodge metrics and of
Siegel space. Complex matrices carry the inner product `⟪A, B⟫ = tr (Aᴴ B)`, whose norm is the
Frobenius norm. The main result says that nilpotent matrices are uniformly far from normal: for each
size there is `κ > 0` with `κ ‖T‖² ≤ ‖[Tᴴ, T]‖` for all nilpotent `T`
(`Matrix.exists_norm_le_norm_lie_of_isNilpotent`). It follows by compactness, since a normal
nilpotent matrix is zero, and is used in `Lib.Hodge.Variation.Higgs`. The bound `‖V‖⁴ ≤ n ‖V Vᴴ‖²`
for `n × n` matrices is used for the curvature of the Bergman metric of Siegel space.

Reference: Sabbah, Schnell, Degenerating complex variations of Hodge structure, 2022, §57.
-/

open scoped ComplexOrder InnerProductSpace

namespace Matrix

open scoped Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The squared Frobenius norm is the sum of the squared absolute values of the entries. -/
theorem frobenius_norm_sq_eq_sum (A : Matrix m n ℂ) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

/-- The inner product `tr (Aᴴ B)` that defines the Frobenius norm. -/
noncomputable scoped instance Norms.Frobenius.innerProductSpace :
    InnerProductSpace ℂ (Matrix m n ℂ) where
  inner A B := (Aᴴ * B).trace
  norm_sq_eq_re_inner A := by
    rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
    simp [trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply]
  conj_inner_symm A B := by simp [← Complex.star_def, ← trace_conjTranspose]
  add_left A B C := by simp [Matrix.add_mul]
  smul_left A B c := by simp

/-- The Frobenius inner product of `A` and `B` is `tr (Aᴴ B)`. -/
theorem inner_eq_trace (A B : Matrix m n ℂ) : ⟪A, B⟫_ℂ = (Aᴴ * B).trace := rfl

theorem frobenius_norm_sq_eq_trace (A : Matrix m n ℂ) : ‖A‖ ^ 2 = (Aᴴ * A).trace.re :=
  norm_sq_eq_re_inner (𝕜 := ℂ) A

/-- For the Frobenius inner product, the adjoint of `B ↦ U B V` is `A ↦ Uᴴ A Vᴴ`. -/
theorem inner_mul_mul (A B U V : Matrix n n ℂ) : ⟪A, U * B * V⟫_ℂ = ⟪Uᴴ * A * Vᴴ, B⟫_ℂ := by
  simp only [inner_eq_trace, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc,
    trace_mul_comm V]

variable [DecidableEq n]

/-- An `n × n` matrix satisfies `‖V‖² ≤ n ‖V Vᴴ‖² / ‖V‖²` in the Frobenius norm. This is the source
of the bound `-2 / n` for the holomorphic sectional curvature of Siegel space, in the metric with
the potential `-log det Im τ`. -/
theorem norm_sq_le_card_mul_norm_mul_conjTranspose (V : Matrix n n ℂ) :
    ‖V‖ ^ 2 ≤ Fintype.card n * (‖V * Vᴴ‖ ^ 2 / ‖V‖ ^ 2) := by
  obtain rfl | ne := eq_or_ne V 0
  · simp
  have cauchySchwarz : ‖V‖ ^ 2 ≤ ‖(1 : Matrix n n ℂ)‖ * ‖V * Vᴴ‖ := by
    simpa [inner_eq_trace, frobenius_norm_sq_eq_trace, trace_mul_comm V]
      using re_inner_le_norm (𝕜 := ℂ) 1 (V * Vᴴ)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), ← sq]
  grw [cauchySchwarz, mul_pow]
  simp [frobenius_norm_sq_eq_trace (1 : Matrix n n ℂ)]

/-- A normal nilpotent matrix vanishes. -/
theorem eq_zero_of_isNilpotent_of_commute {T : Matrix n n ℂ} (hT : IsNilpotent T)
    (normal : Commute Tᴴ T) : T = 0 := by
  have trace_eq := (isNilpotent_trace_of_isNilpotent (normal.isNilpotent_mul_left hT)).eq_zero
  exact trace_conjTranspose_mul_self_eq_zero_iff.1 trace_eq

/-- Nilpotent matrices are uniformly far from normal: for each size there is `κ > 0` such that every
nilpotent matrix `T` satisfies `κ ‖T‖ ≤ ‖[Tᴴ, T]‖ / ‖T‖` in the Frobenius norm. -/
theorem exists_norm_le_norm_lie_of_isNilpotent (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ κ > 0, ∀ T : Matrix n n ℂ, IsNilpotent T → κ * ‖T‖ ≤ ‖⁅Tᴴ, T⁆‖ / ‖T‖ := by
  -- A normal nilpotent matrix is zero. So `f T = ‖[Tᴴ, T]‖` has a positive minimum on the compact
  -- set `C` of nilpotent matrices of norm one, and it is homogeneous of degree two.
  let f (T : Matrix n n ℂ) := ‖Tᴴ * T - T * Tᴴ‖
  have homogeneous (r : ℝ) (T) : f (r • T) = r ^ 2 * f T := by
    simp [f, smul_smul, ← smul_sub, norm_smul, sq]
  let C := Metric.sphere 0 1 ∩ {T : Matrix n n ℂ | T ^ Fintype.card n = 0}
  have compact : IsCompact C :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have pos : ∀ T ∈ C, 0 < f T := by
    rintro T ⟨unit, nilpotent⟩
    refine norm_sub_pos_iff.2 fun normal ↦ ?_
    simp [eq_zero_of_isNilpotent_of_commute ⟨_, nilpotent⟩ normal] at unit
  obtain ⟨κ, κ_pos, le⟩ := compact.exists_forall_le' (f := f) (by fun_prop) pos
  refine ⟨κ, κ_pos, fun T hT ↦ ?_⟩
  obtain rfl | ne := eq_or_ne T 0
  · simp
  have mem : ‖T‖⁻¹ • T ∈ C :=
    ⟨by simp [norm_smul, ne], pow_eq_zero_of_isNilpotent_of_card_le (hT.smul _) le_rfl⟩
  calc κ * ‖T‖ ≤ ‖T‖⁻¹ ^ 2 * f T * ‖T‖ := by grw [le _ mem, homogeneous]
    _ = f T / ‖T‖ := by field_simp

end Matrix

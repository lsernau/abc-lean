import Lib.Hermitian.Datum.Faithful
import Lib.Hermitian.SpecialPoint.Basic
import Lib.Hermitian.Siegel.Datum

/-!
# The size and the base point of the Siegel datum

This file gives explicit bounds for the integers that describe Siegel space as a hermitian symmetric
domain. The Siegel datum of genus `g = |ι|` is the Lie algebra `𝔰𝔭_{2g}(ℤ)` with the base point that
corresponds to `τ = i · 1`. It is *faithful*: no nonzero rational element acts trivially on the
domain (`Siegel.isFaithful_datum`). It has *size* at most `(2 g + 1)²`: this bounds its rank, its
structure constants and the coordinates of its base point (`Siegel.sizeLE_datum`). Its base point is
a special point (`Siegel.isSmallWithSpecialBasePoint_datum`), as it is half of an integer vector
with entries `0` and `± 1` (`Siegel.exists_base_eq`).

The bounds hold because the basis matrices have entries `0` or `± 1`, and twice the base point has
the matrix `J`. The results are used in
`Lib.Hermitian.Siegel.Reduction` and `Lib.Hermitian.Siegel.Tower`.
-/

open Matrix

namespace Siegel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Siegel datum is faithful: a rational element of `𝔰𝔭` that commutes with every point of the
domain is zero. -/
theorem isFaithful_datum : (datum ι).IsFaithful := fun q commute => by
  simpa [funext_iff] using eq_zero_of_forall_periodPoint_lie fun τ => commute _
    (periodPoint_mem_domain τ)

/-- The base point is half of an integer vector with entries `0` and `± 1`. -/
theorem exists_base_eq : ∃ m : Fin (spDim ι) → ℤ,
    (∀ i, (m i).natAbs ≤ 1) ∧ (datum ι).base = (2⁻¹ : ℝ) • (↑) ∘ m := by
  -- The matrix of the base point is `J / 2`.
  refine ⟨ofMatrix (J ι ℤ), fun i => ?_, ?_⟩
  · simp [ofMatrix, J_squared, Matrix.one_apply, apply_ite (Int.natAbs · ≤ 1)]
  · simpa [datum, periodPoint, complexStructure_imDiagonal_one, map_intCast_J] using
      ofMatrix_map (Int.castRingHom ℝ) (J ι ℤ)

/-- The structure constants of `𝔰𝔭_{2g}(ℤ)` are at most `4 g` in absolute value. -/
theorem natAbs_structureConstant_le (i j k : Fin (spDim ι)) :
    ((lieLattice ι).c i j k).natAbs ≤ 4 * Fintype.card ι := by
  -- Each is an entry of a commutator of two matrices with entries `0` or `± 1`.
  have coordinate : ofMatrix ⁅spBasis i, spBasis k⁆ j = (lieLattice ι).c i j k := rfl
  have product_le (i k : Fin (spDim ι)) :=
    natAbs_mul_apply_le (natAbs_spBasis_le i) (natAbs_spBasis_le k)
  obtain ⟨a, b, entry⟩ := exists_abs_ofMatrix ⁅spBasis i, spBasis k⁆ j
  rw [← coordinate, Int.natAbs_eq_natAbs_iff.2 (abs_eq_abs.1 entry)]
  grw [Ring.lie_def, Matrix.sub_apply, Int.natAbs_sub_le, product_le, product_le, Fintype.card_sum]
  omega

omit [DecidableEq ι] in
theorem spDim_le : spDim ι ≤ (2 * Fintype.card ι + 1) ^ 2 := by
  rw [spDim, Sym2.card, Fintype.card_sum, ← two_mul]
  exact Nat.choose_le_pow _ _

variable {b : ℕ} (le : (2 * Fintype.card ι + 1) ^ 2 ≤ b)
include le

/-- If `(2 g + 1)² ≤ b`, then the Siegel datum of genus `g` has size at most `b`: its rank and the
absolute values of its structure constants and of the coordinates of its base point are at most
`b`. -/
theorem sizeLE_datum : (datum ι).SizeLE b where
  dim_le := spDim_le.trans le
  natAbs_le i j k := (natAbs_structureConstant_le i j k).trans (by lia)
  norm_base_le := (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 fun i => by
    obtain ⟨m, m_le, eq⟩ := exists_base_eq (ι := ι)
    have half : ‖(datum ι).base i‖ = 2⁻¹ * |(m i : ℝ)| := by simp [eq]
    grw [half, Int.natAbs_le_iff_abs_cast_le.1 (m_le i), ← show 1 ≤ b by lia]
    norm_num

/-- If `(2 g + 1)² ≤ b`, then the Siegel datum of genus `g` has size at most `b`, and its base point
lies in the real span of a commutative rational subalgebra spanned by integer vectors with entries
at most `b` in absolute value. -/
theorem isSmallWithSpecialBasePoint_datum : (datum ι).IsSmallWithSpecialBasePoint b := by
  -- The subalgebra is the line through twice the base point, which is an integer vector `m`.
  obtain ⟨m, m_le, eq⟩ := exists_base_eq (ι := ι)
  let U := ℚ ∙ ((↑) : ℤ → ℚ) ∘ m
  have small : U.SpanSizeLE 1 := Submodule.spanSizeLE_span_singleton m_le
  have commutative : U ≤ U.centralizer := by
    simp [U, Submodule.mem_centralizer_span_singleton_iff]
  have mem : (datum ι).base ∈ U.realSpan :=
    eq ▸ U.realSpan.smul_mem _
      (U.algebraMap_comp_mem_piBaseChange_iff.2 (Submodule.mem_span_singleton_self _))
  exact ⟨sizeLE_datum le, U, small.mono (by lia), commutative, mem⟩

end Siegel

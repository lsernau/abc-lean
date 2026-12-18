import Lib.Elimination.Arithmetic.Height
import Lib.Elimination.Tactic
import Lib.Elimination.Derivation.Tangent
import Lib.Elimination.Root.ChangeOfBasis
import Lib.Elimination.Root.Bound
import Lib.LinearAlgebra.Denominator.Local
import Lib.LinearAlgebra.Determinant.MaximalMinors
import Lib.LinearAlgebra.Small.Span

/-!
# Rational matrices with bounded numerators and denominators

This file bounds the heights that arise when a rational matrix is inverted, cleared of denominators
or used to pull back a subspace. A matrix has *size* at most `g` (`RatSizeLE`) if each entry is a
root of a nonzero integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`; in effect,
`g` bounds the logarithms of the numerators and denominators.

A matrix of size at most `B` has the common denominator `(2 ^ B)!`, with numerators bounded in terms
of `B` (`RatSizeLE.exists_common_denominator_le`). If it has at most `B` rows and columns, the
preimage under it of a subspace spanned by integer vectors with entries at most `B` is spanned by
integer vectors bounded in terms of `B` (`SpanSizeLE.comap_of_ratSizeLE`), as one sees by clearing
denominators.

In place of explicit formulas, all bounds are terms of one rapidly increasing sequence `σ 0, σ 1, …`
(`GrowthScale`), in which two steps exponentiate (`σ.Absorbs id`): if `B = σ s`, the resulting bound
is `σ (s + k)` for an absolute constant `k`. The inverse of an `n × n` matrix of size at most `σ s`
has size at most `σ (s + 40)` if `n ^ 2 ≤ σ.dim s`, where `σ.dim s ≤ σ s` is the bound of the scale
for numbers of variables (`RatSizeLE.inv`). The results are used in `Lib.GradedDatum` and
`Lib.Hermitian`, among others.
-/

open Matrix

variable {σ : GrowthScale} {s : ℕ}

namespace Matrix

variable {ι κ : Type} {g g' : ℕ}

/-- The rational matrix `α` has size at most `g`: each entry is a root of a nonzero integer
polynomial of degree at most `g` whose coefficients have absolute values with sum at most `2 ^ g`.
In effect, `g` bounds the logarithms of the numerators and denominators. -/
abbrev RatSizeLE (α : Matrix ι κ ℚ) (g : ℕ) : Prop := ∀ i j, α i j ∈ Size.smallPolyRoots g ∅

theorem RatSizeLE.mono {α : Matrix ι κ ℚ} (hα : α.RatSizeLE g) (le : g ≤ g') : α.RatSizeLE g' :=
  fun i j => Size.smallPolyRoots_mono le subset_rfl (hα i j)

/-- A rational matrix of size at most `g` has the common denominator `(2 ^ g)!`. -/
theorem RatSizeLE.den_dvd [Fintype ι] [Fintype κ] {α : Matrix ι κ ℚ} (hα : α.RatSizeLE g) :
    α.den ∣ (2 ^ g).factorial :=
  den_dvd_iff.2 fun i j ↦
    Nat.dvd_factorial (α i j).den_pos (Size.den_le_of_mem_smallPolyRoots (hα i j))

/-- In a scale with `σ s ≤ σ.dim (s + 1)` for all `s` (`σ.Absorbs id`), the entries of a rational
matrix of size at most `σ s` have absolute value at most `σ (s + 3)`. -/
theorem RatSizeLE.abs_le {α : Matrix ι κ ℚ} (hα : α.RatSizeLE (σ s)) (hσ : σ.Absorbs id) (i : ι)
    (j : κ) : |(α i j : ℝ)| ≤ σ (s + 3) :=
  (Size.norm_le_of_mem_smallPolyRoots (Size.algebraMap_mem_smallPolyRoots (R := ℝ) (hα i j))).trans
    (by small)

/-- In a scale with `σ s ≤ σ.dim (s + 1)` for all `s` (`σ.Absorbs id`), a rational matrix of size at
most `σ s` is `A / d`, where the positive integer `d` and the absolute values of the entries of the
integer matrix `A` are at most `σ (s + 5)`. -/
theorem RatSizeLE.exists_common_denominator_le [Fintype ι] [Fintype κ] (hσ : σ.Absorbs id)
    {α : Matrix ι κ ℚ} (hα : α.RatSizeLE (σ s)) :
    ∃ (d : ℕ) (A : Matrix ι κ ℤ), 0 < d ∧ d ≤ σ (s + 5) ∧ A.map (↑) = (d : ℚ) • α ∧
      ∀ i j, (A i j).natAbs ≤ σ (s + 5) := by
  obtain ⟨A, A_eq⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hα.den_dvd
  refine ⟨(2 ^ σ s).factorial, A, Nat.factorial_pos _, by small, A_eq, fun i j ↦ ?_⟩
  have entry : (A i j : ℝ) = (2 ^ σ s).factorial * α i j := mod_cast congrFun₂ A_eq i j
  rw [Int.natAbs_le_iff_abs_cast_le, entry]
  small [hα.abs_le hσ i j]

/-- In a scale with `σ s ≤ σ.dim (s + 1)` for all `s` (`σ.Absorbs id`), take vectors in `ℚⁿ` whose
entries are roots of nonzero integer polynomials of size `σ s`. Then their span is spanned by
integer vectors with entries at most `σ (s + 5)` in absolute value. -/
theorem _root_.Submodule.spanSizeLE_span_of_mem_smallPolyRoots [Fintype ι] {S : Set (ι → ℚ)}
    (hσ : σ.Absorbs id) (small : ∀ x ∈ S, ∀ i, x i ∈ Size.smallPolyRoots (σ s) ∅) :
    (Submodule.span ℚ S).SpanSizeLE (σ (s + 5)) := by
  refine Submodule.spanSizeLE_span_of_nsmul fun x hx ↦ ?_
  have row_small : (replicateRow Unit x).RatSizeLE (σ s) := fun _ ↦ small x hx
  obtain ⟨d, A, pos, -, A_eq, A_le⟩ := row_small.exists_common_denominator_le hσ
  exact ⟨d, pos, A (), funext fun i ↦ by simpa using congrFun₂ A_eq () i, A_le ()⟩

/-- In a scale with `σ s ≤ σ.dim (s + 1)` for all `s` (`σ.Absorbs id`), the range of a rational
matrix of size at most `σ s` is spanned by integer vectors with entries at most `σ (s + 10)` in
absolute value. -/
theorem spanSizeLE_range [Fintype ι] [Fintype κ] {α : Matrix ι κ ℚ} (hσ : σ.Absorbs id)
    (hα : α.RatSizeLE (σ s)) : α.mulVecLin.range.SpanSizeLE (σ (s + 10)) := by
  rw [range_mulVecLin]
  exact (Submodule.spanSizeLE_span_of_mem_smallPolyRoots hσ
    (Set.forall_mem_range.2 fun j i ↦ hα i j)).mono (by small)

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Let `σ` be a scale (`GrowthScale`). The identity matrix has size at most `σ s`, for every
`s`. -/
theorem ratSizeLE_one : (1 : Matrix ι ι ℚ).RatSizeLE (σ s) := by
  simp [RatSizeLE, Matrix.one_apply, ite_mem, Size.one_mem_smallPolyRoots,
    Size.zero_mem_smallPolyRoots]

/-- Let `σ` be a scale (`GrowthScale`). The inverse of an `n × n` rational matrix of size at most
`σ s`, with `n ^ 2 ≤ σ.dim s`, has size at most `σ (s + 40)`. The inverse of a singular matrix is
`0` by convention. -/
theorem RatSizeLE.inv {α : Matrix ι ι ℚ} (hα : α.RatSizeLE (σ s))
    (card : Fintype.card ι ^ 2 ≤ σ.dim s) : α⁻¹.RatSizeLE (σ (s + 40)) :=
  fun i j => Size.mem_smallPolyRoots_of_le (Size.inv_apply_mem_smallPolyRoots card hα i j)
    (by omega)

end Matrix

/-- The preimage of a rational subspace of bounded height under a matrix of bounded height has
bounded height. The bounds are terms of a rapidly increasing sequence `σ` (by `hσ`, two steps
exponentiate). Let `σ s` bound the numbers of rows and columns of `A`, its size (`RatSizeLE`, in
effect the logarithmic heights of its entries), and the absolute values of the entries of integer
vectors that span `U`.
Then `A⁻¹ U` is spanned by integer vectors with entries at most `σ (s + 13)` in absolute value:
five steps clear the denominators of `A`, and eight solve the resulting integer linear system. -/
theorem Submodule.SpanSizeLE.comap_of_ratSizeLE {ι κ : Type} [Fintype ι] [Fintype κ]
    {U : Submodule ℚ (κ → ℚ)} {A : Matrix κ ι ℚ} (hU : U.SpanSizeLE (σ s))
    (hσ : σ.Absorbs id) (hA : A.RatSizeLE (σ s)) (card : Fintype.card ι ≤ σ s)
    (card' : Fintype.card κ ≤ σ s) : (U.comap A.mulVecLin).SpanSizeLE (σ (s + 13)) := by
  -- Replace `A` by an integer matrix `Z = d A`, which has the same preimage.
  obtain ⟨d, Z, pos, -, Z_eq : Z.map (↑) = (d : ℚ) • A, entry_le⟩ :=
    hA.exists_common_denominator_le hσ
  have integral : (U.comap (Z.map (↑)).mulVecLin).SpanSizeLE (σ (s + 13)) :=
    (hU.mono (by small)).comap (by small) (by small) entry_le
  simpa [Z_eq, Submodule.comap_smul, pos.ne'] using integral

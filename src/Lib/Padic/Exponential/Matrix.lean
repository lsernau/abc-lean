import Lib.Field.Adjoin
import Lib.LinearAlgebra.Congruence.UltrametricMatrix
import Lib.LinearAlgebra.Nilpotent.MatrixExponential
import Lib.Padic.Exponential.Logarithm
import Lib.Valuation.LinearAlgebra.CongruenceSubgroup

/-!
# The logarithm of an `l`-adic matrix

This file transfers algebraic properties from a square matrix `g` over `ℚ_l` to its `l`-adic
logarithm `A`, the limit of `(g ^ k ! - 1) / k !` (`HasPadicLog l g A`).

The logarithm is a polynomial in `g` (`HasPadicLog.mem_adjoin`), as the quotients
`(g ^ k ! - 1) / k !` lie in the closed algebra that `g` generates. Near `1` the matrix `g` is a
polynomial in its logarithm (`HasPadicLog.self_mem_adjoin`), and in general some power of `g` is
(`HasPadicLog.exists_pow_mem_adjoin`). These facts are used for the Lie algebra of a group of
`l`-adic matrices (`Lib.Lie.Padic.Group`), such as the image of a Galois representation.
-/

open Filter Matrix NormedSpace Topology
open scoped Nat

variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {g A : Matrix ι ι ℚ_[l]}

open scoped Norms.Elementwise in
/-- If `g ≡ 1` modulo `l²`, then the norm of `g - 1`, the largest norm of an entry, is less than
`1 / l`, so `g` lies in the disc on which the logarithm inverts the exponential. -/
theorem Matrix.norm_sub_one_lt_one_div {g : GL ι ℚ_[l]}
    (hg : g ∈ padicCongruenceSubgroup l (l ^ 2)) : ‖g.1 - 1‖ < 1 / l :=
  (matrixNorm_padicAbs.ge.trans hg.2).trans_lt (by simpa using Padic.inv_sq_lt_one_div)

/-- A subalgebra of `l`-adic matrices is closed, so it contains the exponentials of its elements. -/
theorem Matrix.exp_mem_subalgebra {S : Subalgebra ℚ_[l] (Matrix ι ι ℚ_[l])} (mem : A ∈ S) :
    exp A ∈ S :=
  exp_mem (R := ℚ_[l]) (s := S) S.toSubmodule.isClosed_of_finiteDimensional mem

/-! ### Properties of the logarithm -/

namespace HasPadicLog

variable (hg : HasPadicLog l g A)
include hg

/-- The logarithm of `g` is a polynomial in `g`. -/
theorem mem_adjoin : A ∈ Algebra.adjoin ℚ_[l] {g} :=
  hg.mem_subalgebra (Algebra.adjoin ℚ_[l] {g}).toSubmodule.isClosed_of_finiteDimensional
    (Algebra.self_mem_adjoin_singleton _ g)

/-- The logarithm of `g` is a polynomial in `g ^ m`, for every `m > 0`. -/
theorem mem_adjoin_pow {m : ℕ} (pos : 0 < m) : A ∈ Algebra.adjoin ℚ_[l] {g ^ m} := by
  simpa [← Nat.cast_smul_eq_nsmul ℚ_[l], pos.ne'] using
    Subalgebra.smul_mem _ (hg.pow m).mem_adjoin (m : ℚ_[l])⁻¹

open scoped Norms.Elementwise in
/-- A matrix `g` with `‖g - 1‖ < 1 / l` is a polynomial in its logarithm. -/
theorem self_mem_adjoin (small : ‖g - 1‖ < 1 / l) : g ∈ Algebra.adjoin ℚ_[l] {A} := by
  rw [← (Padic.exp_eq_of_hasPadicLog small hg).2]
  exact exp_mem_subalgebra (Algebra.self_mem_adjoin_singleton _ A)

open scoped Norms.Elementwise in
/-- Some positive power of `g` is a polynomial in the logarithm of `g`. -/
theorem exists_pow_mem_adjoin : ∃ m > 0, g ^ m ∈ Algebra.adjoin ℚ_[l] {A} := by
  obtain ⟨m, pos, -, exp_eq : exp (m • A) = g ^ m⟩ := hg.exists_exp_nsmul_eq
  refine ⟨m, pos, ?_⟩
  rw [← exp_eq]
  exact exp_mem_subalgebra (nsmul_mem (Algebra.self_mem_adjoin_singleton _ A) m)

end HasPadicLog

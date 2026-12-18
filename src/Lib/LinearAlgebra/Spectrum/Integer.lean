import Lib.Combinatorics.CardBound
import Lib.LinearAlgebra.Denominator.Basic
import Lib.LinearAlgebra.Spectrum.Diagonalizable
import Lib.LinearAlgebra.Subspace.Avoidance
import Lib.Valuation.ZariskiRiemann.Chart
import Lib.Valuation.Extension.Basic
import Lib.Field.Transcendence.Derivation
import Lib.Growth.Scale

/-!
# Commuting matrices with integer eigenvalues

Commuting matrices over a field that are diagonalisable with eigenvalues in a set of
integers are diagonal in one basis, with such integers as entries
(`Matrix.exists_forall_eq_conjDiagonal_intCast`). An example is the adjoint action of commuting
gradings of a Lie algebra (`Lib.Lie.Grading.Commuting`).
-/

/-- Commuting diagonalisable matrices with eigenvalues in a set `S` of integers are diagonal in one
basis, with such integers as diagonal entries. -/
theorem Matrix.exists_forall_eq_conjDiagonal_intCast {K ι τ : Type} [Field K]
    [Fintype ι] [DecidableEq ι] {S : Set ℤ} {A : τ → Matrix ι ι K}
    (commute : ∀ t t', Commute (A t) (A t')) (integer : ∀ t, (A t).IsDiagonalizable ((↑) '' S)) :
    ∃ (P : GL ι K) (w : ι → τ → ℤ), (∀ i t, w i t ∈ S) ∧ ∀ t, A t = conjDiagonal P (w · t) := by
  obtain ⟨P, d, eq⟩ := exists_forall_eq_conjDiagonal_of_commute integer commute
  choose w mem w_eq using fun i t ↦ (integer t).spectrum_subset (a := d t i) (by simp [eq])
  exact ⟨P, w, mem, by simpa only [w_eq] using eq⟩

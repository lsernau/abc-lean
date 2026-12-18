import Mathlib
import Lib.LinearAlgebra.Aeval
import Lib.LinearAlgebra.Denominator.Basic
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.NumberField.Place.ValuationRing
import Lib.Height.Absolute

/-!
# Denominators prime by prime

This file expresses the denominator of a rational matrix `α`, the least common denominator of its
entries, by `l`-adic conditions. It divides `N` if and only if the entries of `N α` have `l`-adic
absolute value at most one for every prime `l` (`Matrix.den_dvd_iff_forall_padic_norm_le_one`). The
reason is that a rational number is an integer if and only if it is an `l`-adic integer for every
`l`.

Users include `Lib.Hermitian.Adele.Denominator` and `Lib.Hermitian.Slice.Denominator`.
-/

/-- The denominator of a rational matrix `α` divides `N` if and only if all entries of `N α` are
`l`-adic integers for every prime `l`. -/
theorem Matrix.den_dvd_iff_forall_padic_norm_le_one {ι κ : Type} [Fintype ι] [Fintype κ]
    {α : Matrix ι κ ℚ} {N : ℕ} :
    α.den ∣ N ↔ ∀ (l : ℕ) [Fact l.Prime] i j, ‖N * (α i j : ℚ_[l])‖ ≤ 1 := by
  simp only [den_dvd_iff, Rat.den_dvd_iff_exists_intCast_eq,
    Rat.exists_intCast_eq_iff_forall_norm_le_one, Rat.cast_mul, Rat.cast_natCast]
  exact ⟨fun le l _ i j ↦ le i j l, fun le i j l _ ↦ le l i j⟩

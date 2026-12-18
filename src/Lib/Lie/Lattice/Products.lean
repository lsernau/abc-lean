import Lib.Derivation.Basic
import Lib.CommAlg.Complete.Approximation
import Lib.Chevalley.Basic
import Lib.Lie.Semisimple.Derivation

/-!
# The Killing products of a family of vectors

This file gives invariants of a family of vectors in a Lie algebra under automorphisms. Let `𝔤` be
the Lie algebra of a Lie lattice `L` (a Lie ring on `ℤⁿ`) over a commutative ring `R`, with Killing
form `B`; a family `uᵢ` is the columns of a matrix `U`. Its *Killing products* are the numbers
`B(uᵢ, uⱼ)` and `B(uᵢ, [uₖ, uⱼ])` (`killingProducts`); they give the Gram matrix and, for a
basis with invertible Gram matrix, the multiplication table.

The products serve as invariants of jets in
`Lib.Automorphic.Jet`, `New.Shimura.SmallForms` and `New.Period.Display`.
-/

open Matrix

namespace LieLattice

variable {n m : ℕ} {L : LieLattice n} {L' : LieLattice m} {R S α β : Type} [CommRing R] [CommRing S]
  {U : Matrix (Fin n) α R}

variable (L U) in
/-- The Killing products of the columns `uᵢ` of `U`, invariants of the family under automorphisms.
With `B` the Killing form, the value at `none` is the Gram matrix `B(uᵢ, uⱼ)`, and the value at
`some c` is the matrix `B(uᵢ, [u_c, uⱼ])`. -/
def killingProducts : Option α → Matrix α α R
  | none => Uᵀ * L.killing R * U
  | some c => Uᵀ * L.killing R * (L.ad R (U.col c) * U)

/-- The Killing products commute with ring homomorphisms. -/
theorem map_killingProducts (f : R →+* S) (o : Option α) :
    (L.killingProducts U o).map f = L.killingProducts (U.map f) o := by
  cases o <;> simp only [killingProducts, Matrix.map_mul, map_killing, map_ad] <;> rfl

/-- The Killing products of vectors with entries in a subring lie in that subring. -/
theorem killingProducts_mem_subring {A : Subring R} (hU : ∀ i a, U i a ∈ A) (o a b) :
    L.killingProducts U o a b ∈ A := by
  let U' : Matrix (Fin n) α A := of fun i a ↦ ⟨U i a, hU i a⟩
  have lift : (L.killingProducts U' o).map Subtype.val = L.killingProducts U o :=
    map_killingProducts A.subtype o
  rw [← lift]
  exact (L.killingProducts U' o a b).2

/-- A homomorphism `E` preserves the Killing products of `U` if `B'(E u, E x) = B(u, x)` for every
column `u` of `U` and every `x`, where `B` and `B'` are the two Killing forms. -/
theorem IsHom.killingProducts_mul {E : Matrix (Fin m) (Fin n) R} (hom : L.IsHom L' E)
    (isometry : (E * U)ᵀ * L'.killing R * E = Uᵀ * L.killing R) :
    L'.killingProducts (E * U) = L.killingProducts U := by
  ext1 (_ | c)
  · rw [killingProducts, ← Matrix.mul_assoc, isometry, killingProducts]
  · rw [killingProducts, col_mul_eq_mulVec_col, ← Matrix.mul_assoc _ E, ← hom, Matrix.mul_assoc E,
      ← Matrix.mul_assoc, isometry, killingProducts]

end LieLattice

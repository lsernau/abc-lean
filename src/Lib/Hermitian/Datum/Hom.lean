import Lib.LinearAlgebra.PositiveForm.Determinant
import Lib.LinearAlgebra.BlockMatrix.DirectSum
import Lib.Hermitian.SymmetricSpace.Cartan

/-!
# Products of hermitian data

This file defines the product of two hermitian data. A datum `D` is a Lie algebra `𝔤` on
`ℤⁿ` (a Lie lattice) with a hermitian symmetric domain. The domain is a connected component of the
set of period points: the `y ∈ 𝔤_ℝ` with `(ad y)³ = -ad y` for which `1 + 2 (ad y)²` is a Cartan
involution.

The bracket and the Killing form of a direct sum are block diagonal, so a pair of period points is
a period point of it (`LieLattice.append_mem_periodPoints`); this gives the product of two data
(`HermitianDatum.prod`). Its properties are in `Datum.Product`.

Reference: Milne, Introduction to Shimura varieties, 2017, §5.
-/

open Matrix

noncomputable section

/-! ### The direct sum of two Lie lattices -/

namespace LieLattice

variable {n n' : ℕ}

/-- The direct sum of two Lie lattices; the first `n` coordinates are those of `L`. -/
@[instance_reducible]
def prod (L : LieLattice n) (L' : LieLattice n') : LieLattice (n + n') where
  c := Fin.append (fun i ↦ directSum finSumFinEquiv (L.c i, 0))
    fun i ↦ directSum finSumFinEquiv (0, L'.c i)
  alt := by simp [Fin.forall_fin_add, directSum_apply, ← L.alt, ← L'.alt]
  jac := by
    -- Block by block, this is the identity for `L`, the identity for `L'`, or `0 = 0`.
    simpa [← Matrix.ext_iff, Fin.forall_fin_add, Fin.sum_univ_add, directSum_apply,
      fromBlocks_multiply, Matrix.sum_apply, -zsmul_eq_mul] using And.intro L.jac L'.jac

variable {R : Type} [CommRing R] {L : LieLattice n} {L' : LieLattice n'}

/-- In a direct sum, `ad (x, x')` is block diagonal with the blocks `ad x` and `ad x'`. -/
theorem ad_prod (x : Fin n → R) (x' : Fin n' → R) :
    (L.prod L').ad R (Fin.append x x') = directSum finSumFinEquiv (L.ad R x, L'.ad R x') := by
  simp [← Matrix.ext_iff, Fin.forall_fin_add, ad_apply, prod, directSum_apply, Fin.sum_univ_add]

/-- The bracket of a direct sum is computed in each summand. -/
theorem append_lie_append (x y : Fin n → R) (x' y' : Fin n' → R) :
    (letI := L.prod L'; ⁅Fin.append x x', Fin.append y y'⁆) = Fin.append ⁅x, y⁆ ⁅x', y'⁆ := by
  simp only [← ad_mulVec, ad_prod, directSum_mulVec_append]

/-- The Killing form of a direct sum is the orthogonal sum of the Killing forms. -/
theorem killing_prod :
    (L.prod L').killing R = directSum finSumFinEquiv (L.killing R, L'.killing R) := by
  simp [← Matrix.ext_iff, Fin.forall_fin_add, killing, prod, directSum_apply, fromBlocks_multiply,
    trace, Fin.sum_univ_add]

/-- The Hodge form of a direct sum at `(x, x')` is the orthogonal sum of the Hodge forms at `x` and
`x'`. -/
theorem hodgeForm_prod (x : Fin n → ℝ) (x' : Fin n' → ℝ) :
    (L.prod L').hodgeForm (Fin.append x x') =
      directSum finSumFinEquiv (L.hodgeForm x, L'.hodgeForm x') := by
  -- The Hodge form is `-K (1 + 2 A²)`, with `K` the Killing form and `A = ad x`. Both are block
  -- diagonal, and `directSum` is an algebra map on pairs of matrices.
  let K := (L.killing ℝ, L'.killing ℝ)
  let A := (L.ad ℝ x, L'.ad ℝ x')
  calc _ = directSum finSumFinEquiv (-(K * (1 + (2 : ℝ) • A ^ 2))) := by
        simp only [map_neg, map_mul, map_add, map_one, map_smul, map_pow]
        rw [hodgeForm, cartanInvolution, ad_prod, killing_prod]
    _ = _ := rfl

/-- A pair of period points is a period point of the direct sum. -/
theorem append_mem_periodPoints {x : Fin n → ℝ} {x' : Fin n' → ℝ} (hx : x ∈ L.periodPoints)
    (hx' : x' ∈ L'.periodPoints) : Fin.append x x' ∈ (L.prod L').periodPoints := by
  constructor
  · simp only [ad_prod, ← map_pow, ← map_neg (directSum _), Prod.pow_mk, Prod.neg_mk, hx.1, hx'.1]
  · rw [hodgeForm_prod]
    exact (hx.2.fromBlocks_zero hx'.2).submatrix finSumFinEquiv.symm.injective

end LieLattice

/-! ### Products -/

namespace HermitianDatum

variable {n n' : ℕ} (D : HermitianDatum n) (D' : HermitianDatum n')

/-- The product of two data: the direct sum of the Lie lattices with the pair of base points. -/
@[reducible]
def prod : HermitianDatum (n + n') where
  toLieLattice := D.toLieLattice.prod D'.toLieLattice
  base := Fin.append D.base D'.base
  base_mem := LieLattice.append_mem_periodPoints D.base_mem D'.base_mem

@[reducible] instance instHAddNat [D : HermitianDatum n] [D' : HermitianDatum n'] :
    HermitianDatum (n + n') :=
  D.prod D'

end HermitianDatum

import Mathlib

/-!
# Block triangular form by a unitary matrix

This file proves a block form of the QR factorisation of a complex matrix. Let `M` be a square
matrix with finite index set `κ`, and let a map `b` from `κ` to a linearly ordered set divide the
indices into blocks. Then there is a unitary matrix `U` such that `U M` is block upper triangular
(`Matrix.exists_blockTriangular_mul`). For the proof, apply the Gram–Schmidt process to the columns
of `M` in an order that refines the order of the blocks. This is applied to matrices of jets in
`New.GeneralType.Hyperbolic.Disc.Division`.

Reference: Horn, Johnson, Matrix Analysis, 2nd ed., §2.1.
-/

namespace Matrix

variable {κ α : Type*} [Fintype κ] [DecidableEq κ]

/-- **Block QR factorisation.** For each complex square matrix `M` and each map `b` from the indices
to a linearly ordered set there is a unitary `U` such that the entries `(i, j)` of `U M` with
`b j < b i` vanish. -/
theorem exists_blockTriangular_mul [LinearOrder α] (M : Matrix κ κ ℂ) (b : κ → α) :
    ∃ U ∈ unitaryGroup κ ℂ, (U * M).BlockTriangular b := by
  -- Order the indices first by `b`.
  let := LinearOrder.lift' (fun i ↦ toLex (b i, Fintype.equivFin κ i))
    fun _ _ eq ↦ (Fintype.equivFin κ).injective congr((ofLex $eq).2)
  let : LocallyFiniteOrderBot κ := .ofIic _ ({j | j ≤ ·}) (by simp)
  have refines {i j} (lt : b j < b i) : j < i := Prod.Lex.left _ _ lt
  -- Express the columns `f` of `M` in their Gram–Schmidt orthonormal basis `o`.
  let e := EuclideanSpace.basisFun κ ℂ
  let f (j) : EuclideanSpace ℂ κ := .toLp 2 (M · j)
  let o := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ) (by simp) f
  have eq : o.toBasis.toMatrix e * M = o.toBasis.toMatrix f :=
    o.toBasis.toMatrix_mul_toMatrix e.toBasis f
  refine ⟨_, o.toMatrix_orthonormalBasis_mem_unitary e, fun i j lt ↦ ?_⟩
  rw [eq]
  exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular _ _ (refines lt)

end Matrix

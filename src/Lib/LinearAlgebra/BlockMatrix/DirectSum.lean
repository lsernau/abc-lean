import Mathlib

/-!
# Direct sums of matrices

This file sets up block diagonal matrices over a commutative ring `R`. The direct sum
`Matrix.directSum e (A, A')`, with rows and columns named by a bijection `e`, is an algebra
homomorphism in the pair `(A, A')`. For the index set `Fin (n + n')` every vector is a concatenation
`Fin.append x x'`, and the direct sum acts on the two parts separately (`directSum_mulVec_append`).
It maps `GL n × GL n'` into `GL (n + n')` (`GeneralLinearGroup.directSum`). The sum of copies of one
matrix `A` is `A ⊗ 1` (`Matrix.tensorOne e A`), again an algebra homomorphism in `A`.

The results are used in `Lib.Hermitian.Datum.Hom`, `Lib.Hermitian.Datum.ExtensionAut`,
`Lib.Hermitian.Model.Product`, `Lib.Theta.Torus.Product` and `Lib.Theta.Torus.Power`.
-/

open Matrix

noncomputable section

/-! ### Appending vectors and rows -/

namespace Fin

variable {m n : ℕ} {α β : Type*}

/-- A property holds for all tuples of length `m + n` if and only if it holds for all
concatenations. -/
theorem forall_append {Q : (Fin (m + n) → α) → Prop} : (∀ p, Q p) ↔ ∀ x x', Q (append x x') :=
  forall_fin_add_pi

/-- A tuple of length `m + n` is the concatenation of tuples of lengths `m` and `n`. -/
theorem exists_eq_append (x : Fin (m + n) → α) :
    ∃ (y : Fin m → α) (z : Fin n → α), x = append y z :=
  ⟨_, _, append_castAdd_natAdd.symm⟩

/-- Applying a function to all entries commutes with concatenation. -/
theorem comp_append (f : α → β) (x : Fin m → α) (y : Fin n → α) :
    f ∘ append x y = append (f ∘ x) (f ∘ y) := by
  simp [funext_iff, forall_fin_add]

variable {x x' : Fin m → α} {y y' : Fin n → α}

/-- A concatenation is zero if and only if both parts are. -/
theorem append_eq_zero_iff [Zero α] : append x y = 0 ↔ x = 0 ∧ y = 0 := by
  simp [funext_iff, forall_fin_add]

/-- Concatenations are subtracted part by part. -/
theorem append_sub_append [Sub α] : append x y - append x' y' = append (x - x') (y - y') := by
  simp [funext_iff, forall_fin_add]

/-- Two concatenations with the same lengths are equal if and only if their parts are. -/
theorem append_inj : append x y = append x' y' ↔ x = x' ∧ y = y' := by
  simp [funext_iff, forall_fin_add]

end Fin

namespace Matrix

section Rows

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R ι' : Type*} (f : ι' → ι) (v : ι → R)

/-- The matrix made of the rows `f i` of the identity matrix sends `v` to `v ∘ f`. -/
theorem one_submatrix_mulVec [Semiring R] : (1 : Matrix ι ι R).submatrix f id *ᵥ v = v ∘ f :=
  funext fun i => congrFun (one_mulVec v) (f i)

/-- The integer matrix made of the rows `f i` of the identity sends a vector `v` over `R` to
`v ∘ f`. -/
theorem map_intCast_submatrix_one_mulVec [Ring R] :
    ((1 : Matrix ι ι ℤ).submatrix f id).map (↑) *ᵥ v = v ∘ f := by
  simp [← submatrix_map, one_submatrix_mulVec]

/-- The rational matrix made of the rows `f i` of the identity sends a vector `v` over `R` to
`v ∘ f`. -/
theorem map_submatrix_one_mulVec [DivisionRing R] :
    ((1 : Matrix ι ι ℚ).submatrix f id).map (↑) *ᵥ v = v ∘ f := by
  simp [← submatrix_map, one_submatrix_mulVec]

end Rows

/-! ### The direct sum of matrices -/

variable {R S : Type} [CommRing R] [CommRing S]

section Index

variable {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
  [DecidableEq κ] {e : ι ⊕ ι' ≃ κ}

variable (e) in
/-- The algebra homomorphism that sends a pair `(A, A')` of square matrices to the block diagonal
matrix with blocks `A` and `A'`. The bijection `e` names its rows and columns. -/
def directSum : Matrix ι ι R × Matrix ι' ι' R →ₐ[R] Matrix κ κ R :=
  .comp (reindexAlgEquiv R R e) <| .ofLinearMap
    { toFun g := fromBlocks g.1 0 0 g.2
      map_add' := by simp [fromBlocks_add]
      map_smul' := by simp [fromBlocks_smul] }
    fromBlocks_one (by simp [fromBlocks_multiply])

variable (A B : Matrix ι ι R) (A' B' : Matrix ι' ι' R)

theorem directSum_apply : directSum e (A, A') = reindex e e (fromBlocks A 0 0 A') := rfl

/-- Two direct sums are equal if and only if their blocks are. -/
theorem directSum_inj : directSum e (A, A') = directSum e (B, B') ↔ A = B ∧ A' = B' := by
  simp only [directSum_apply, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj, true_and]

variable {A A'} in
/-- Applying to all entries a function that keeps `0` commutes with direct sums. -/
theorem map_directSum {f : R → S} (zero : f 0 = 0) :
    (directSum e (A, A')).map f = directSum e (A.map f, A'.map f) := by
  simp [directSum_apply, ← submatrix_map, fromBlocks_map, zero]

theorem transpose_directSum : (directSum e (A, A'))ᵀ = directSum e (Aᵀ, A'ᵀ) := by
  simp [directSum_apply, fromBlocks_transpose]

variable {A A'} in
/-- If both blocks map to the identity under a function that keeps `0`, so does their direct sum. -/
theorem map_directSum_eq_one {f : R → S} (left : A.map f = 1) (right : A'.map f = 1)
    (zero : f 0 = 0 := by simp) : (directSum e (A, A')).map f = 1 := by
  rw [map_directSum zero, left, right, Prod.mk_one_one, _root_.map_one]

end Index

section Power

variable {ι I κ : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [Fintype κ]
  [DecidableEq κ] {e : ι × I ≃ κ}

variable (e) in
/-- The algebra homomorphism `A ↦ A ⊗ 1`: the block diagonal matrix with a block `A` for each index
in `I`. The bijection `e` names its rows and columns. -/
def tensorOne : Matrix ι ι R →ₐ[R] Matrix κ κ R :=
  (reindexAlgEquiv R R ((Equiv.prodComm ..).trans e)).toAlgHom.comp <|
    (kroneckerAlgEquiv I ι R).toAlgHom.comp Algebra.TensorProduct.includeRight

variable (A : Matrix ι ι R)

theorem tensorOne_apply : tensorOne e A = reindex e e (blockDiagonal fun _ ↦ A) :=
  congrArg (reindex _ _) (one_kronecker A)

theorem transpose_tensorOne : (tensorOne e A)ᵀ = tensorOne e Aᵀ := by
  simp [tensorOne_apply]

variable {A}

/-- Each entry of `A ⊗ 1` is `0` or an entry of `A`. -/
theorem tensorOne_apply_induction {p : R → Prop} (zero : p 0) (entry : ∀ i j, p (A i j)) (a b) :
    p (tensorOne e A a b) := by
  simp [tensorOne_apply, blockDiagonal_apply, apply_ite p, zero, entry]

/-- Applying to all entries a function that keeps `0` commutes with `A ↦ A ⊗ 1`. -/
theorem map_tensorOne {f : R → S} (zero : f 0 = 0) :
    (tensorOne e A).map f = tensorOne e (A.map f) := by
  simp [tensorOne_apply, ← submatrix_map, blockDiagonal_map, zero]

/-- If `A` maps to the identity under a function that keeps `0`, such as reduction modulo `N`, so
does `A ⊗ 1`. -/
theorem map_tensorOne_eq_one {f : R → S} (map_eq : A.map f = 1) (zero : f 0 = 0 := by simp) :
    (tensorOne e A).map f = 1 := by
  rw [map_tensorOne zero, map_eq, _root_.map_one]

end Power

variable {n n' : ℕ} (A : Matrix (Fin n) (Fin n) R) (A' : Matrix (Fin n') (Fin n') R)
  (x : Fin n → R) (x' : Fin n' → R)

/-- The action of a block matrix on a concatenated vector. -/
theorem reindex_fromBlocks_mulVec_append (C : Matrix (Fin n) (Fin n') R)
    (C' : Matrix (Fin n') (Fin n) R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A C C' A') *ᵥ Fin.append x x' =
      Fin.append (A *ᵥ x + C *ᵥ x') (C' *ᵥ x + A' *ᵥ x') := by
  ext i
  cases i using Fin.addCases <;> simp [mulVec, dotProduct, Fin.sum_univ_add]

/-- A direct sum acts on a concatenated vector block by block. -/
theorem directSum_mulVec_append :
    directSum finSumFinEquiv (A, A') *ᵥ Fin.append x x' =
      Fin.append (A *ᵥ x) (A' *ᵥ x') := by
  simp only [directSum_apply, reindex_fromBlocks_mulVec_append, zero_mulVec, add_zero, zero_add]

/-- The block diagonal embedding of two general linear groups. -/
def GeneralLinearGroup.directSum : GL (Fin n) R × GL (Fin n') R →* GL (Fin (n + n')) R :=
  (Units.map (Matrix.directSum finSumFinEquiv).toMonoidHom).comp
    MulEquiv.prodUnits.symm.toMonoidHom

/-- The matrix of the image of `(g, g')` is the direct sum of the matrices of `g` and `g'`. -/
@[simp] theorem GeneralLinearGroup.coe_directSum (g : GL (Fin n) R × GL (Fin n') R) :
    (GeneralLinearGroup.directSum g).1 = Matrix.directSum finSumFinEquiv (g.1.1, g.2.1) := rfl

end Matrix

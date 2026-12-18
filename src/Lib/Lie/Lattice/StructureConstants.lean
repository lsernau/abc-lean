import Lib.Lie.Lattice.Products

/-!
# Structure constants and change of basis

This file treats a bracket on `Aⁿ`, for a commutative ring `A`, as a multiplication table on which
`GL(n, A)` acts by change of basis. The table `c` consists of the matrices `c k` of the adjoint
action of the basis vectors; no Lie algebra axioms are imposed.

A change of basis is an isometry of the Killing forms (`transpose_mul_killing_smul_mul`). Hence, if
the Killing form of `c` has unit determinant, an isomorphism over a larger ring from `c` to another
table over `A` is invertible over `A` if its entries lie in `A` (`exists_map_eq`). For a Lie
lattice, a Lie algebra structure on `ℤⁿ`, the stabiliser of its table is its automorphism group
(`LieLattice.smul_table_eq_iff`). These facts are used for self-dual lattices in
`Lib.Chevalley.Building.Apartment` and in `Lib.Padic.Display.GrothendieckMessing`.
-/

open Matrix

/-- The structure constants of a bracket on `Aⁿ`: `c k` is the matrix of `ad` of the `k`-th basis
vector. -/
def StructureConstants (n : ℕ) (A : Type) : Type := Fin n → Matrix (Fin n) (Fin n) A

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

namespace StructureConstants

variable (c : StructureConstants n A) (T : GL (Fin n) A) (f : A →+* B) (v : Fin n → A)

/-- The matrix of `ad v = [v, ·]` for the bracket `c`, as a linear function of `v`. -/
def adjoint : (Fin n → A) →ₗ[A] Matrix (Fin n) (Fin n) A := Fintype.linearCombination A c

theorem adjoint_apply : c.adjoint v = ∑ k, v k • c k := rfl

@[simp] theorem adjoint_single (k : Fin n) : c.adjoint (Pi.single k 1) = c k :=
  (Fintype.linearCombination_apply_single ..).trans (one_smul ..)

/-- The Gram matrix of the Killing form `trace (ad v ∘ ad w)` in the standard basis. -/
noncomputable def killing : Matrix (Fin n) (Fin n) A := LieLattice.traceForm c.adjoint

/-- Extension of scalars: the table obtained by applying the ring map `f` to every constant. -/
def map : StructureConstants n B := fun k ↦ (c k).map f

theorem map_map {B' : Type} [CommRing B'] (g : B →+* B') : (c.map f).map g = c.map (g.comp f) := rfl

theorem map_injective {f : A →+* B} (injective : Function.Injective f) :
    Function.Injective fun c : StructureConstants n A ↦ c.map f :=
  fun _ _ eq ↦ funext fun k ↦ Matrix.map_injective injective (congrFun eq k)

/-- The adjoint action commutes with extension of scalars. -/
theorem map_adjoint : (c.adjoint v).map f = (c.map f).adjoint (f ∘ v) := by
  ext i j
  simp [adjoint_apply, map, Matrix.sum_apply]

/-- The Killing form commutes with extension of scalars. -/
theorem killing_map : (c.map f).killing = c.killing.map f := by
  ext i j
  simp [killing, LieLattice.traceForm, map, ← Matrix.map_mul, trace]

/-- A change of basis: `T • c` is the bracket for which `v ↦ T v` is an isomorphism from `c`. -/
instance : SMul (GL (Fin n) A) (StructureConstants n A) where
  smul T c k := T.1 * c.adjoint (T⁻¹.1.col k) * T⁻¹.1

/-- For the bracket `T • c`, the adjoint action of `v` is `T ∘ ad (T⁻¹ v) ∘ T⁻¹`. -/
theorem adjoint_smul : (T • c).adjoint v = T.1 * c.adjoint (T⁻¹.1 *ᵥ v) * T⁻¹.1 := by
  rw [mulVec_eq_sum, map_sum, Matrix.mul_sum, Matrix.sum_mul, adjoint_apply]
  simp only [op_smul_eq_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

variable {c} in
/-- Two tables with the same adjoint action are equal. -/
theorem ext {c' : StructureConstants n A} (eq : ∀ v, c.adjoint v = c'.adjoint v) : c = c' :=
  funext fun k ↦ by simpa using eq (Pi.single k 1)

instance : MulAction (GL (Fin n) A) (StructureConstants n A) where
  one_smul c := ext fun v ↦ by simp [adjoint_smul]
  mul_smul T T' c := ext fun v ↦ by simp [adjoint_smul, mul_assoc, -coe_units_inv]

variable {c T} in
/-- `T • c = c'` if and only if `T` is a homomorphism from the bracket `c` to `c'`:
`T ∘ ad eₖ = ad' (T eₖ) ∘ T` for every basis vector `eₖ`. -/
theorem smul_eq_iff {c' : StructureConstants n A} :
    T • c = c' ↔ ∀ k, T.1 * c k = c'.adjoint (T.1.col k) * T.1 := by
  rw [smul_eq_iff_eq_inv_smul]
  refine funext_iff.trans (forall_congr' fun k ↦ ?_)
  change c k = T⁻¹.1 * c'.adjoint (T⁻¹⁻¹.1.col k) * T⁻¹⁻¹.1 ↔ _
  rw [inv_inv, mul_assoc, T.eq_inv_mul_iff_mul_eq]

/-- Change of basis commutes with extension of scalars. -/
theorem map_smul : (T • c).map f = T.map f • c.map f := funext fun k ↦ by
  change (T.1 * c.adjoint (T⁻¹.1.col k) * T⁻¹.1).map f = _
  rw [Matrix.map_mul, Matrix.map_mul, map_adjoint]
  rfl

variable {c T} in
/-- If `T` is an isomorphism from `c` to `c'`, then `T ∘ ad v = ad' (T v) ∘ T`. -/
theorem mul_adjoint {c'} (lie : T • c = c') : T.1 * c.adjoint v = c'.adjoint (T.1 *ᵥ v) * T.1 := by
  simp [← lie, adjoint_smul, -coe_units_inv]

/-- A change of basis `T` is an isometry from the Killing form of `c` to that of `T • c`. -/
theorem transpose_mul_killing_smul_mul : T.1ᵀ * (T • c).killing * T.1 = c.killing := by
  refine ext_dotProduct_mulVec fun v w ↦ ?_
  simp only [dotProduct_transpose_mul_mul_mulVec, killing, LieLattice.dotProduct_traceForm_mulVec]
  simpa [adjoint_smul, mul_assoc, -coe_units_inv] using
    trace_units_conj T (c.adjoint v * c.adjoint w)

variable {c T} in
/-- A change of basis `T` divides the determinant of the Killing form by `(det T) ^ 2`. -/
theorem det_sq_mul_det_killing {c'} (lie : T • c = c') :
    T.1.det ^ 2 * c'.killing.det = c.killing.det := by
  simp [← c.transpose_mul_killing_smul_mul T, lie, sq, mul_right_comm]

variable {c f} in
/-- **Isomorphisms descend.** Let the Killing form of `c` have unit determinant, and let `P` be an
isomorphism over a larger ring from `c` to another table `c'` over `A`. A matrix `Q` with entries in
`A` and with `(det Q) ^ 2 = (det P) ^ 2`, for example `P` itself, is invertible over `A`. -/
theorem exists_map_eq {c' : StructureConstants n A} {P Q : GL (Fin n) B}
    (injective : Function.Injective f) (lie : P • c.map f = c'.map f) (unit : IsUnit c.killing)
    (mem : Q.1 ∈ f.range.matrix) (det : Q.1.det ^ 2 = P.1.det ^ 2 := by rfl) :
    ∃ T : GL (Fin n) A, T.map f = Q := by
  -- The square of the determinant `d` divides the determinant of the Killing form of `c`.
  refine Q.exists_map_eq_of_isUnit_det mem fun d eq ↦ ?_
  have square : d ^ 2 * c'.killing.det = c.killing.det := injective <| by
    simpa [RingHom.map_det, eq, det, killing_map] using det_sq_mul_det_killing lie
  rw [isUnit_iff_isUnit_det, ← square] at unit
  exact (isUnit_pow_iff two_ne_zero).1 (isUnit_of_mul_isUnit_left unit)

end StructureConstants

namespace LieLattice

variable (L : LieLattice n) (A)

/-- The multiplication table over `A` of a Lie lattice `L` (a Lie algebra structure on `ℤⁿ`): the
images in `A` of its integer structure constants. -/
def table : StructureConstants n A := fun k ↦ (L.c k).map (↑)

variable {L A}

@[simp] theorem adjoint_table (v : Fin n → A) : (L.table A).adjoint v = L.ad A v := rfl

@[simp] theorem map_table (f : A →+* B) : (L.table A).map f = L.table B :=
  funext fun _ ↦ Matrix.ext fun _ _ ↦ map_intCast f _

@[simp] theorem killing_table : (L.table A).killing = L.killing A := L.killing_eq_traceForm.symm

/-- The stabiliser of the table of a Lie lattice is its group of automorphisms over `A`. -/
theorem smul_table_eq_iff {g : GL (Fin n) A} : g • L.table A = L.table A ↔ g ∈ L.autGroup A :=
  StructureConstants.smul_eq_iff.trans isHom_iff_forall_col.symm

end LieLattice

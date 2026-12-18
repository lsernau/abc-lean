import Lib.Hermitian.Bracket
import Lib.Hermitian.SymmetricSpace.Cartan
import Lib.LinearAlgebra.BaseChange.Basic
import Lib.LinearAlgebra.Spectrum.Diagonalizable
import Lib.Lie.Semisimple.Derivation

/-!
# Gradings of a Lie algebra by the integers

This file develops the grading of a Lie algebra by the eigenspaces of an inner derivation. Here
`𝔤 = Kⁿ` is the Lie algebra over a field `K`, mostly of characteristic zero, with the integer
structure constants `L`. An element `h` is called a grading (`IsGradingElement`) if `ad h` is
diagonalisable with integer eigenvalues. The eigenspace for `k` is the part of degree `k`, and its
vectors are called homogeneous; `degrees h S` is the sum of the parts of degree in `S`.

The projections onto these parts are polynomials in `ad h`, so a subspace stable under `ad h` is
spanned by its homogeneous vectors (`IsGradingElement.le_of_forall_mem_degreePart`). Degrees add
under the bracket, so the map `t ^ h` that multiplies degree `k` by `t ^ k` is an automorphism
(`gradingCocharacter_mem_autGroup`): `t ↦ t ^ h` is the cocharacter with derivative `h`. The file is
the basis for parabolic subalgebras (`Lib.Lie.Grading.Filtration`) and for split tori.
-/

open Matrix Polynomial

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) {K F : Type} [Field K] [Field F]

/-! ### Graded parts and their projections -/

/-- The part of `𝔤` with degrees in `S`: the sum of the eigenspaces of `ad h` for the integers in
`S`. -/
def degrees (h : Fin n → K) (S : Set ℤ) : Submodule K (Fin n → K) :=
  ⨆ k ∈ S, Module.End.eigenspace (L.ad K h).mulVecLin k

/-- The part of degree `k` for `h`: the eigenspace of `ad h` for the integer `k`. -/
abbrev degreePart (h : Fin n → K) (k : ℤ) : Submodule K (Fin n → K) := L.degrees h {k}

/-- `h` is a grading: `ad h` is diagonalisable with integer eigenvalues, so that its eigenspaces
grade the Lie algebra. An example in characteristic zero is the element `h` of an `sl₂`-triple. The
eigenvalues lie in `S`, which by default is all of `ℤ`. -/
abbrev IsGradingElement (h : Fin n → K) (S : Set ℤ := .univ) : Prop := L.degrees h S = ⊤

/-- `h` is a grading with degrees at most `c`: `ad h` is diagonalisable, and its eigenvalues are
integers between `-c` and `c`. -/
abbrev IsBoundedGrading (c : ℕ) (h : Fin n → K) : Prop := L.IsGradingElement h (.Icc (-c) c)

/-- For a grading `h`, the projection onto the part of degree `k` along the other eigenspaces of
`ad h`. -/
def degreeProj (h : Fin n → K) (k : ℤ) : Matrix (Fin n) (Fin n) K := (L.ad K h).eigenProj k

/-- The cocharacters of a subspace `V`, such as the Lie algebra of a torus, each represented by its
derivative: the gradings in `V`. For a split torus of an adjoint group in characteristic zero this
is the cocharacter lattice. -/
def cocharacters (V : Submodule K (Fin n → K)) : Set (Fin n → K) := {ν ∈ V | L.IsGradingElement ν}

variable {L} {c c' : ℕ} {h a b v : Fin n → K} {i j k : ℤ} {t : Kˣ}
  {A B : Matrix (Fin n) (Fin n) K} {V W : Submodule K (Fin n → K)} {S T U : Set ℤ}

theorem mem_degreePart : v ∈ L.degreePart h k ↔ ⁅h, v⁆ = (k : K) • v := by
  simp [degrees]

/-- The part of degree zero for `h` is the centraliser of `h`. -/
theorem mem_degreePart_zero : a ∈ L.degreePart h 0 ↔ ⁅h, a⁆ = 0 := by
  simp [mem_degreePart]

/-- The part with degrees in `S` lies in `V` if and only if the part of each degree `k ∈ S` does. -/
theorem degrees_le : L.degrees h S ≤ V ↔ ∀ k ∈ S, L.degreePart h k ≤ V := by
  simp [degrees]

theorem degrees_mono (le : S ⊆ T) : L.degrees h S ≤ L.degrees h T := biSup_mono le

theorem mem_degrees_of_subset (hv : v ∈ L.degrees h S)
    (le : S ⊆ T := by grind) : v ∈ L.degrees h T :=
  degrees_mono le hv

/-- A vector with degrees in `S` for `h` has degrees in `-S` for `-h`. -/
theorem mem_degrees_neg (hv : v ∈ L.degrees h S) (neg : ∀ i ∈ S, -i ∈ T := by grind) :
    v ∈ L.degrees (-h) T :=
  degrees_le.2 (fun i _ x hx ↦ mem_degrees_of_subset (S := {-i})
    (by simpa [mem_degreePart, -lie_skew] using hx)) hv

/-- A bilinear map sends vectors with degrees in `S` and in `T` into a subspace `N` if it does so
for homogeneous vectors of such degrees. -/
theorem apply_mem_of_mem_degrees {M : Type} [AddCommGroup M] [Module K M] {N : Submodule K M}
    (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] M) (ha : a ∈ L.degrees h S) (hb : b ∈ L.degrees h T)
    (homogeneous : ∀ j ∈ T, ∀ i ∈ S, ∀ a, ⁅h, a⁆ = (i : K) • a → ∀ b, ⁅h,
      b⁆ = (j : K) • b → B a b ∈ N) :
    B a b ∈ N := by
  suffices (L.degrees h S).map₂ B (L.degrees h T) ≤ N from this (Submodule.apply_mem_map₂ B ha hb)
  simpa [degrees, Submodule.map₂_iSup_left, Submodule.map₂_iSup_right, Submodule.map₂_le]

/-- The part with degrees in `S` over an extension field is spanned by that over the ground field,
as base change commutes with sums and with kernels. -/
theorem piBaseChange_degrees (F : Type) [Field F] [Algebra K F] :
    (L.degrees h S).piBaseChange F = L.degrees (algebraMap K F ∘ h) S := by
  have eq_ker {R : Type} [Field R] (h : Fin n → R) :
      L.degrees h S = ⨆ k ∈ S, (L.ad R h - (k : R) • 1).mulVecLin.ker := by
    simp [degrees, Module.End.eigenspace_def, Module.End.one_eq_id]
  simp only [eq_ker, Submodule.gc_piBaseChange.l_iSup₂, Submodule.piBaseChange_ker, ← map_ad]
  simp [Matrix.map_sub, Matrix.map_smul']

/-- A vector has degrees in `S` if and only if it has them over an extension field. -/
theorem comp_mem_degrees_iff (φ : K →+* F) : φ ∘ v ∈ L.degrees (φ ∘ h) S ↔ v ∈ L.degrees h S := by
  let := φ.toAlgebra
  rw [← φ.algebraMap_toAlgebra, ← piBaseChange_degrees,
    Submodule.algebraMap_comp_mem_piBaseChange_iff]

/-- An element is a grading with degrees in `S` if and only if it is one over an extension field. -/
theorem isGradingElement_comp_iff (φ : K →+* F) :
    L.IsGradingElement (φ ∘ h) S ↔ L.IsGradingElement h S := by
  let := φ.toAlgebra
  have eq : L.degrees (φ ∘ h) S = (L.degrees h S).piBaseChange F := (piBaseChange_degrees F).symm
  -- A subspace is the whole space if and only if its base change is.
  simpa [IsGradingElement, eq] using
    Submodule.piBaseChange_le_piBaseChange_iff (L := F) (V := ⊤) (W := L.degrees h S)

/-- Degrees add under the bracket: the bracket of vectors with degrees in `S` and in `T` has degrees
in every set `U` that contains `S + T`. -/
theorem lie_mem_degrees (ha : a ∈ L.degrees h S) (hb : b ∈ L.degrees h T)
    (add : ∀ i ∈ S, ∀ j ∈ T, i + j ∈ U := by grind) : ⁅a, b⁆ ∈ L.degrees h U := by
  refine apply_mem_of_mem_degrees (M := Fin n → K) (LieAlgebra.ad K (Fin n → K)) ha hb
    fun j _ i _ a ha b hb ↦ ?_
  have degree : ⁅a, b⁆ ∈ L.degreePart h (i + j) := by
    rw [mem_degreePart, lie_lie_eq_add_smul ha hb, Int.cast_add]
  exact mem_degrees_of_subset degree

/-- If `v` has degrees in `S`, then `[h, v] - i v` has degrees in `S \ {i}`, as `ad h - i`
multiplies the degree `j` by `j - i`. -/
theorem lie_sub_smul_mem_degrees (hv : v ∈ L.degrees h S) (i : ℤ)
    (other : S \ {i} ⊆ T := by grind) :
    ⁅h, v⁆ - (i : K) • v ∈ L.degrees h T := by
  let A := (L.ad K h).mulVecLin - (i : K) • LinearMap.id
  suffices L.degrees h S ≤ (L.degrees h T).comap A from this hv
  refine degrees_le.2 fun j _ x hx ↦ ?_
  have image : A x = (j - i : K) • x := by simp [A, mem_degreePart.1 hx, sub_smul]
  rw [Submodule.mem_comap, image]
  obtain rfl | ne := eq_or_ne j i
  · simp
  · exact Submodule.smul_mem _ _ (mem_degrees_of_subset hx)

/-- A linear map `α` with `α ∘ ad h = ad h' ∘ α` maps vectors with degrees in `S` for `h` to vectors
with degrees in `S` for `h'`. -/
theorem mulVec_mem_degrees {m : ℕ} {L' : LieLattice m} {α : Matrix (Fin m) (Fin n) K} {h'}
    (intertwines : α * L.ad K h = L'.ad K h' * α) (hv : v ∈ L.degrees h S) :
    α *ᵥ v ∈ L'.degrees h' S := by
  suffices L.degrees h S ≤ (L'.degrees h' S).comap α.mulVecLin from this hv
  refine degrees_le.2 fun k _ x hx ↦ mem_degrees_of_subset (S := {k}) (mem_degreePart.2 ?_)
  simpa [← mulVec_mulVec, mem_degreePart.1 hx, mulVec_smul] using congr($intertwines *ᵥ x).symm

/-- A homomorphism `α` maps vectors with degrees in `S` for `h` to vectors with degrees in `S` for
`α h`. -/
theorem IsHom.mulVec_mem_degrees {m : ℕ} {L' : LieLattice m} {α : Matrix (Fin m) (Fin n) K}
    (hα : L.IsHom L' α) (hv : v ∈ L.degrees h S) : α *ᵥ v ∈ L'.degrees (α *ᵥ h) S :=
  L.mulVec_mem_degrees (hα h) hv

/-- An automorphism `g` carries the part with degrees in `S` for `h` onto that for `g h`. -/
theorem map_degrees {g : GL (Fin n) K} (hg : g ∈ L.autGroup K) :
    (L.degrees h S).map g.1.mulVecLin = L.degrees (g.1 *ᵥ h) S :=
  (Submodule.map_le_iff_le_comap.2 fun _ ↦ IsHom.mulVec_mem_degrees hg).antisymm fun x hx ↦
    ⟨g⁻¹.1 *ᵥ x, by simpa using IsHom.mulVec_mem_degrees (inv_mem hg) hx, by simp⟩

/-- `h` is a grading with degrees in `S` if and only if `ad h` is diagonalisable with eigenvalues in
`S`. -/
theorem isGradingElement_iff_isDiagonalizable :
    L.IsGradingElement h S ↔ (L.ad K h).IsDiagonalizable ((↑) '' S) := by
  rw [IsDiagonalizable, iSup_image, IsGradingElement, degrees]

/-- If `ad h` is diagonal in the basis `P` with integer entries in `S`, then `h` is a grading with
degrees in `S`. -/
theorem isGradingElement_of_ad_eq {P : GL (Fin n) K} {w : Fin n → ℤ}
    (eq : L.ad K h = conjDiagonal P (w ·)) (mem : ∀ i, w i ∈ S) : L.IsGradingElement h S := by
  rw [isGradingElement_iff_isDiagonalizable, eq]
  exact isDiagonalizable_conjDiagonal P _ _ fun i ↦ ⟨w i, mem i, rfl⟩

/-- An eigenvector of `ad h` in the sum of the integer eigenspaces has an integer eigenvalue. -/
theorem exists_eq_intCast_of_mem_degrees {c : K} (mem : v ∈ L.degrees h S)
    (ne : v ≠ 0) (eigen : ⁅h, v⁆ = c • v) : ∃ k : ℤ, c = k := by
  obtain ⟨k, -, rfl⟩ : c ∈ (↑) '' S := mem_of_mem_biSup_eigenspace (by rwa [iSup_image]) ne eigen
  exact ⟨k, rfl⟩

namespace IsGradingElement

variable (graded : L.IsGradingElement h S)
include graded

/-- Every vector has its degrees in any set that contains the degrees of the grading. -/
theorem mem_degrees (v : Fin n → K) (le : S ⊆ T := by grind) : v ∈ L.degrees h T :=
  degrees_mono le (graded.ge trivial)

theorem univ : L.IsGradingElement h := top_unique fun v _ ↦ graded.mem_degrees v

theorem mem_cocharacters (mem : h ∈ V) : h ∈ L.cocharacters V := ⟨mem, graded.univ⟩

/-- If `S` is symmetric about zero, then `-h` is a grading with degrees in `S` too. -/
theorem neg (symm : ∀ i ∈ S, -i ∈ S := by grind) : L.IsGradingElement (-h) S :=
  top_unique fun _ hv ↦ mem_degrees_neg (graded.ge hv) symm

/-- An isomorphism carries a grading to a grading with the same degrees. -/
theorem map {L' : LieLattice n} {g : GL (Fin n) K} (hg : L.IsHom L' g.1) :
    L'.IsGradingElement (g.1 *ᵥ h) S := top_unique fun x _ ↦ by
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit x
  exact hg.mulVec_mem_degrees (graded.ge trivial)

/-- Extension of scalars keeps a grading. -/
theorem comp (φ : K →+* F) : L.IsGradingElement (φ ∘ h) S := (isGradingElement_comp_iff φ).2 graded

/-- Two matrices are equal if they agree on the parts of the degrees that occur. -/
theorem matrix_ext (eq : ∀ k ∈ S, ∀ v ∈ L.degreePart h k, A *ᵥ v = B *ᵥ v) : A = B := by
  have le : L.degrees h S ≤ A.mulVecLin.eqLocus B.mulVecLin := degrees_le.2 eq
  exact ext_iff_mulVec.2 fun v => le (graded.ge trivial)

theorem isDiagonalizable : (L.ad K h).IsDiagonalizable ((↑) '' S) :=
  isGradingElement_iff_isDiagonalizable.1 graded

theorem isSemisimple_ad : Module.End.IsSemisimple (L.ad K h).mulVecLin :=
  graded.isDiagonalizable.isSemisimple

/-- The degrees of a grading are bounded. -/
theorem exists_isBoundedGrading : ∃ c, L.IsBoundedGrading c h := by
  -- In a basis `P` of eigenvectors `ad h` is diagonal, with finitely many integer entries `w i`.
  obtain ⟨P, d, eq⟩ := graded.isDiagonalizable.exists_eq_conjDiagonal
  have integer (i) : ∃ k ∈ S, k = d i := graded.isDiagonalizable.spectrum_subset (by simp [eq])
  choose w _ w_eq using integer
  obtain rfl := funext w_eq
  obtain ⟨c, le⟩ : ∃ c, ∀ i, (w i).natAbs ≤ c := Finite.exists_le _
  exact ⟨c, isGradingElement_of_ad_eq eq (by grind)⟩

/-- The eigenvalues of a grading element are integers. -/
theorem exists_eq_intCast {c : K} : v ≠ 0 → ⁅h, v⁆ = c • v → ∃ k : ℤ, c = k :=
  exists_eq_intCast_of_mem_degrees (graded.ge trivial)

/-- The projection onto degree `k` has its values in the part of degree `k`. -/
theorem degreeProj_mulVec_mem (k : ℤ) (v : Fin n → K) :
    L.degreeProj h k *ᵥ v ∈ L.degreePart h k :=
  mem_degreePart.2 (graded.isDiagonalizable.mulVec_eigenProj_mulVec k v)

/-- Let `A` multiply each degree `k` of the grading `h` by `f k`, and let `B` multiply each degree
`k` of `φ h` by `φ (f k)`. Then `B` is `A` after extension of scalars along `φ`. -/
theorem map_eq (φ : K →+* F) {f : ℤ → K} {A B}
    (hA : ∀ k, ∀ v ∈ L.degreePart h k, A *ᵥ v = f k • v)
    (hB : ∀ k, ∀ v ∈ L.degreePart (φ ∘ h) k, B *ᵥ v = φ (f k) • v) : A.map φ = B := by
  -- The part of degree `k` over `F` is spanned by that over `K`, where `A` is the scalar `f k`.
  let := φ.toAlgebra
  refine (graded.comp φ).matrix_ext fun k _ v hv ↦ ?_
  have acts : A.map φ *ᵥ v = (f k • 1 : Matrix _ _ K).map φ *ᵥ v :=
    Submodule.map_mulVec_eq_of_mem_piBaseChange (by simpa [smul_mulVec] using hA k)
      ((piBaseChange_degrees F).ge hv)
  simpa [hB k v hv, Matrix.map_smul', smul_mulVec] using acts

end IsGradingElement

theorem IsBoundedGrading.mono (grading : L.IsBoundedGrading c h) (le : c ≤ c') :
    L.IsBoundedGrading c' h :=
  top_unique fun v _ ↦ grading.mem_degrees v

/-- The projection onto a degree is a polynomial in `ad h`. -/
theorem degreeProj_mem_adjoin : L.degreeProj h i ∈ Algebra.adjoin K {L.ad K h} :=
  applyFun_mem_adjoin _ _

theorem self_mem_degreePart_zero : h ∈ L.degreePart h 0 := mem_degreePart_zero.2 (lie_self h)

variable [CharZero K]

/-- Vectors with degrees in `S` and in `T` are orthogonal for the Killing form if `0 ∉ S + T`. -/
theorem killing_eq_zero_of_mem_degrees (ha : a ∈ L.degrees h S) (hb : b ∈ L.degrees h T)
    (ne : ∀ j ∈ S, ∀ k ∈ T, j + k ≠ 0 := by grind) : a ⬝ᵥ L.killing K *ᵥ b = 0 := by
  rw [← toBilin'_apply', ← Submodule.mem_bot K]
  refine apply_mem_of_mem_degrees _ ha hb fun k hk j hj a ha b hb ↦ ?_
  simpa [toBilin'_apply'] using killing_eq_zero_of_eigen ha hb (mod_cast ne j hj k hk)

/-- The parts with degrees in two disjoint sets meet trivially. -/
theorem disjoint_degrees
    (disjoint : Disjoint S T := by grind) : Disjoint (L.degrees h S) (L.degrees h T) :=
  ((Module.End.eigenspaces_iSupIndep (L.ad K h).mulVecLin).comp
    Int.cast_injective).disjoint_biSup_biSup disjoint

/-- A vector that has degrees in each of two disjoint sets is zero. -/
theorem eq_zero_of_mem_degrees (hv : v ∈ L.degrees h S) (hv' : v ∈ L.degrees h T)
    (disjoint : Disjoint S T := by grind) : v = 0 :=
  (disjoint_degrees disjoint).le_bot ⟨hv, hv'⟩

/-- Two vectors commute if no sum of their degrees is a degree of the grading. -/
theorem IsGradingElement.lie_eq_zero (graded : L.IsGradingElement h U) (ha : a ∈ L.degrees h S)
    (hb : b ∈ L.degrees h T) (outside : ∀ i ∈ S, ∀ j ∈ T, i + j ∉ U := by grind) : ⁅a, b⁆ = 0 :=
  eq_zero_of_mem_degrees (lie_mem_degrees (U := Uᶜ) ha hb outside) (graded.ge trivial)

/-- `h` is a grading with degrees between `i` and `j` if and only if the product of the `ad h - k`
over these integers is zero. -/
theorem isGradingElement_iff_aeval_eq_zero : L.IsGradingElement h (.Icc i j) ↔
    aeval (L.ad K h) (∏ k ∈ Finset.Icc i j, (X - C k : ℤ[X])) = 0 :=
  isGradingElement_iff_isDiagonalizable.trans isDiagonalizable_iff_aeval_eq_zero

/-- The elements that grade `𝔤` in the degrees `-1, 0, 1` are those with `(ad h)³ = ad h`. -/
theorem isBoundedGrading_one_iff : L.IsBoundedGrading 1 h ↔ L.ad K h ^ 3 = L.ad K h :=
  isGradingElement_iff_isDiagonalizable.trans isDiagonalizable_iff_pow_three

/-- The projection onto degree `k` fixes the vectors of degree `k` and is zero on the other
degrees. -/
theorem degreeProj_mulVec (hv : v ∈ L.degreePart h j) (k : ℤ) :
    L.degreeProj h k *ᵥ v = if j = k then v else 0 := by
  classical
  simp only [degreeProj, eigenProj_mulVec_of_mulVec_eq (mem_degreePart.1 hv), Int.cast_inj]

/-- The projection onto degree `k` is zero on a sum of parts of other degrees. -/
theorem degreeProj_mulVec_eq_zero (hv : v ∈ L.degrees h S) (notMem : k ∉ S) :
    L.degreeProj h k *ᵥ v = 0 := by
  suffices L.degrees h S ≤ (L.degreeProj h k).mulVecLin.ker from this hv
  exact degrees_le.2 fun j hj x hx => by simp [degreeProj_mulVec hx, ne_of_mem_of_not_mem hj notMem]

/-- The projections commute with extension of scalars. -/
theorem IsGradingElement.map_degreeProj [CharZero F] (graded : L.IsGradingElement h S)
    (φ : K →+* F) (k : ℤ) : (L.degreeProj h k).map φ = L.degreeProj (φ ∘ h) k :=
  graded.map_eq φ (f := fun j ↦ if j = k then 1 else 0)
    (fun _ _ hv ↦ by simp [degreeProj_mulVec hv]) fun _ _ hv ↦ by simp [degreeProj_mulVec hv]

/-! ### The cocharacter of a grading -/

/-- For a grading there is a homomorphism `Kˣ → GL n K` whose value at `t` multiplies degree `k` by
`t ^ k`. -/
theorem IsGradingElement.exists_monoidHom (graded : L.IsGradingElement h) :
    ∃ φ : Kˣ →* GL (Fin n) K,
      ∀ (t : Kˣ) (k : ℤ), ∀ v ∈ L.degreePart h k, (φ t).1 *ᵥ v = t.1 ^ k • v := by
  let A (t : Kˣ) := (L.ad K h).applyFun (Function.extend ((↑) : ℤ → K) (t.1 ^ ·) 1)
  have acts (t k v) (hv : v ∈ L.degreePart h k) : A t *ᵥ v = t.1 ^ k • v := by
    rw [applyFun_mulVec_of_mulVec_eq_smul (mem_degreePart.1 hv), Int.cast_injective.extend_apply]
  -- Both laws of a homomorphism are checked on the vectors of one degree.
  have one : A 1 = 1 := graded.matrix_ext fun k _ v hv ↦ by simp [acts _ k v hv]
  have mul (t t') : A (t * t') = A t * A t' := graded.matrix_ext fun k _ v hv ↦ by
    simp [← mulVec_mulVec, acts _ k v hv, mulVec_smul, mul_zpow, smul_smul, mul_comm]
  exact ⟨MonoidHom.toHomUnits ⟨⟨A, one⟩, mul⟩, acts⟩

variable (L) in
open Classical in
/-- The cocharacter `t ↦ t ^ h` of a grading `h`, where `t ^ h` multiplies the part of degree `k` by
`t ^ k`. Its derivative is `h`. If `h` is not a grading, it is defined to be trivial. -/
def gradingCocharacter (h : Fin n → K) : Kˣ →* GL (Fin n) K :=
  if graded : L.IsGradingElement h then graded.exists_monoidHom.choose else 1

/-- `t ^ h` multiplies a vector of degree `k` by `t ^ k`. -/
theorem gradingCocharacter_mulVec (graded : L.IsGradingElement h S) (hv : v ∈ L.degreePart h k) :
    (L.gradingCocharacter h t).1 *ᵥ v = t.1 ^ k • v := by
  rw [gradingCocharacter, dite_eq_left graded.univ,
    graded.univ.exists_monoidHom.choose_spec t k v hv]

/-- `t ^ h` fixes the centraliser of `h`. -/
theorem gradingCocharacter_mulVec_eq_self (graded : L.IsGradingElement h S)
    (commute : ⁅h, v⁆ = 0) : (L.gradingCocharacter h t).1 *ᵥ v = v := by
  simpa using gradingCocharacter_mulVec graded (mem_degreePart_zero.2 commute)

/-- For a grading `h`, the map `t ^ h` is an automorphism of the Lie algebra. -/
theorem gradingCocharacter_mem_autGroup (graded : L.IsGradingElement h S) :
    L.gradingCocharacter h t ∈ L.autGroup K := by
  -- The identity `g ∘ ad x = ad (g x) ∘ g` is linear in `x`, so let `x` have degree `i`. On a
  -- vector `y` of degree `j` both sides are `t ^ (i + j) [x, y]`, as degrees add.
  let g := (L.gradingCocharacter h t).1
  let left := LinearMap.mulLeft K g ∘ₗ L.ad K
  let right := LinearMap.mulRight K g ∘ₗ L.ad K ∘ₗ g.mulVecLin
  suffices L.degrees h S ≤ left.eqLocus right from fun x ↦ this (graded.ge trivial)
  refine degrees_le.2 fun i _ x hx ↦ graded.matrix_ext fun j _ y hy ↦ ?_
  suffices g *ᵥ ⁅x, y⁆ = ⁅g *ᵥ x, g *ᵥ y⁆ by simpa [left, right, ← mulVec_mulVec]
  have degree : ⁅x, y⁆ ∈ L.degreePart h (i + j) := lie_mem_degrees hx hy
  rw [gradingCocharacter_mulVec graded degree, gradingCocharacter_mulVec graded hx,
    gradingCocharacter_mulVec graded hy, smul_lie, lie_smul, smul_smul, zpow_add₀ t.ne_zero]

/-- A matrix that intertwines `ad h` and `ad h'` intertwines `t ^ h` and `t ^ h'`. -/
theorem mul_gradingCocharacter {h'} (graded : L.IsGradingElement h S)
    (graded' : L.IsGradingElement h' S) (intertwines : A * L.ad K h = L.ad K h' * A) :
    A * L.gradingCocharacter h t = L.gradingCocharacter h' t * A :=
  graded.matrix_ext fun k _ v hv ↦ by
    simp only [← mulVec_mulVec, gradingCocharacter_mulVec graded hv, mulVec_smul,
      gradingCocharacter_mulVec graded' (mulVec_mem_degrees intertwines hv)]

/-- Conjugation by an automorphism `g` carries the cocharacter of `h` to that of `g h`. -/
theorem conj_gradingCocharacter (graded : L.IsGradingElement h S) {g : GL (Fin n) K}
    (hg : g ∈ L.autGroup K) (t : Kˣ) :
    g * L.gradingCocharacter h t * g⁻¹ = L.gradingCocharacter (g.1 *ᵥ h) t :=
  mul_inv_eq_of_eq_mul (Units.ext (mul_gradingCocharacter graded (graded.map hg) (hg h)))

/-- `t ^ (-h) = t⁻¹ ^ h`. -/
theorem gradingCocharacter_neg (graded : L.IsGradingElement h S) :
    L.gradingCocharacter (-h) t = L.gradingCocharacter h t⁻¹ :=
  Units.ext <| graded.matrix_ext fun k _ v hv ↦ by
    rw [gradingCocharacter_mulVec graded hv,
      gradingCocharacter_mulVec (k := -k) graded.univ.neg (mem_degrees_neg hv),
      Units.val_inv_eq_inv_val, _root_.inv_zpow']

/-! ### The decomposition into graded parts -/

/-- A vector is the sum of its components of degrees from `-c` to `c`. -/
theorem IsBoundedGrading.sum_degreeProj_mulVec (grading : L.IsBoundedGrading c h) (v : Fin n → K) :
    ∑ k ∈ Finset.Icc (-c : ℤ) c, L.degreeProj h k *ᵥ v = v := by
  have sum : ∑ k ∈ Finset.Icc (-c : ℤ) c, L.degreeProj h k = 1 := grading.matrix_ext
    fun k hk v hv ↦ by simp [sum_mulVec, degreeProj_mulVec hv, Finset.mem_Icc.2 hk]
  rw [← sum_mulVec, sum, one_mulVec]

namespace IsGradingElement

variable (grading : L.IsGradingElement h U)
include grading

/-- The degree of a nonzero homogeneous vector is one of the degrees of the grading. -/
theorem mem_of_mem_degreePart (ne : v ≠ 0) (degree : v ∈ L.degreePart h j) : j ∈ U :=
  by_contra fun _ ↦ ne (eq_zero_of_mem_degrees degree (grading.ge trivial))

/-- What commutes with `ad h` commutes with `t ^ h`. -/
theorem commute_gradingCocharacter {A} (commute : Commute A (L.ad K h)) :
    Commute A (L.gradingCocharacter h t).1 :=
  mul_gradingCocharacter grading grading commute

/-- A subspace `V` that is stable under `ad h` is spanned by its homogeneous vectors: it lies in
every subspace that contains them. -/
theorem le_of_forall_mem_degreePart (stable : ∀ y ∈ V, ⁅h, y⁆ ∈ V)
    (homogeneous : ∀ j, ∀ y ∈ V, y ∈ L.degreePart h j → y ∈ W) : V ≤ W := fun y hy => by
  rw [← grading.exists_isBoundedGrading.choose_spec.sum_degreeProj_mulVec y]
  exact sum_mem fun j _ => homogeneous j _ (applyFun_mulVec_mem_of_invariant stable _ hy)
    (grading.degreeProj_mulVec_mem j y)

/-- The grading cocharacter commutes with extension of scalars. -/
theorem map_gradingCocharacter [CharZero F] (φ : K →+* F) (t : Kˣ) :
    GeneralLinearGroup.map φ (L.gradingCocharacter h t) =
      L.gradingCocharacter (φ ∘ h) (Units.map φ t) :=
  Units.ext <| grading.map_eq φ (fun _ _ ↦ gradingCocharacter_mulVec grading)
    fun _ _ hv ↦ by simp [gradingCocharacter_mulVec (grading.comp φ) hv]

end IsGradingElement

end LieLattice

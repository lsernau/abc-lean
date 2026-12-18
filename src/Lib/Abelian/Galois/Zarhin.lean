import Lib.LinearAlgebra.Rank.Factorization
import Lib.Theta.Marking.Existence

/-!
# Zarhin's trick

This file attaches a principally polarised torus to any polarised complex torus. Let `X = ℝ^κ / Λ`,
with `Λ = ℤ^κ`, have the complex structure `j` and the Riemann form `E`. Zarhin's trick gives a
principal polarisation on `(X^∨)⁴ × X⁴` (`IsRiemannForm.nonempty_zarhinModel`). This torus, with a
reduced period matrix and a symplectic basis, is the Zarhin model of `X` (`ZarhinModel`); it has `X`
as a factor and is isogenous to `X⁸`. Writing `(det E)² - 1` as a sum of four squares gives a
lattice containing `Λ⁸` on which `E⁸` is unimodular (`IsRiemannForm.exists_unimodular`).

Every similitude of `E` over `ℤ̂` preserves this lattice. So a marking of `σ ∈ Aut ℂ` on `X`
(`IsTorusMarking`), a matrix over `ℤ̂` that describes `σ` on the torsion points, gives one on the
model (`ZarhinModel.exists_isMarking`). Through the model, questions on heights, torsion and
fields of definition of abelian varieties are reduced to the principally polarised case.

Reference: Zarhin, Invent. Math. 79, 1985; Zarhin and Parshin, *Finiteness problems in Diophantine
geometry*, 1986, §3; Milne, *Abelian Varieties*, 2008, I, Theorem 13.12.
-/

open Matrix ProfiniteInt SiegelSpace
open scoped Kronecker

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-! ### The eight factors -/

/-- The block diagonal matrix with four copies of `A` followed by four copies of `B`, as an operator
on `(Λ^∨)⁴ × Λ⁴`. For `A = B` it is written `B⁸`. -/
def zarhinBlocks {R : Type} [CommRing R] (A B : Matrix κ κ R) :
    Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) R :=
  fromBlocks ((1 : Matrix (Fin 4) (Fin 4) R) ⊗ₖ A) 0 0 ((1 : Matrix (Fin 4) (Fin 4) R) ⊗ₖ B)

variable (κ) in
/-- The matrix of the inclusion of the factor `r` among the eight factors of `(Λ^∨)⁴ × Λ⁴`. -/
def zarhinInclusion (r : Fin 4 ⊕ Fin 4) : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) κ ℤ :=
  (1 : Matrix _ _ ℤ).submatrix id (Equiv.sumProdDistrib _ _ κ ⟨r, ·⟩)

/-- The operator `B⁸` restricts to `B` on each factor. For `B = j` this says that the inclusion of a
factor is a homomorphism from `X` to `X⁸`. -/
theorem zarhinBlocks_mul_zarhinInclusion {R : Type} [CommRing R] (B : Matrix κ κ R) (r) :
    zarhinBlocks B B * (zarhinInclusion κ r).map (Int.cast : ℤ → R) =
      (zarhinInclusion κ r).map (Int.cast : ℤ → R) * B := by
  ext (⟨s, x⟩ | ⟨s, x⟩) y <;> cases r <;>
    simp [zarhinBlocks, zarhinInclusion, Matrix.mul_apply, Matrix.one_apply, ite_and]

/-- The projection to a factor is a homomorphism from `Y⁴ × X⁴` to `Y` or `X`, for tori `Y` and `X`
with the complex structures `i` and `j`. -/
theorem isComplexTorusHom_transpose_zarhinInclusion (i j : Matrix κ κ ℝ) (r) :
    IsComplexTorusHom (zarhinBlocks i j) (if r.isLeft then i else j) (zarhinInclusion κ r)ᵀ := by
  ext y (⟨s, x⟩ | ⟨s, x⟩) <;> cases r <;>
    simp [zarhinBlocks, zarhinInclusion, Matrix.mul_apply, Matrix.one_apply, ite_and]

/-! ### The unimodular form -/

/-- For every integer `n ≥ 0` there is an integer `4 × 4` matrix `a` with `aᵀ a = n`. -/
theorem exists_transpose_mul_self_eq {n : ℤ} (nonneg : 0 ≤ n) :
    ∃ a : Matrix (Fin 4) (Fin 4) ℤ, aᵀ * a = n • 1 := by
  -- By Lagrange's theorem `n` is the norm of an integral quaternion; take multiplication by it.
  lift n to ℕ using nonneg
  obtain ⟨p, q, r, s, rfl⟩ := Nat.sum_four_squares n
  use !![p, -q, -r, -s; q, p, -s, r; r, s, p, -q; s, -r, q, p]
  ext i k
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases k <;> simp <;> ring

section Form

variable {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {a : Matrix (Fin 4) (Fin 4) ℤ}

variable (E a) in
/-- The matrix of the inclusion of `Λ⁸`, with finite index, in the unimodular lattice `(Λ^∨)⁴ × Λ⁴`
of Zarhin's trick, by `(x, y) ↦ (E x, y - a x)`. -/
def zarhinSublattice : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) ℤ :=
  fromBlocks (1 ⊗ₖ E) 0 (-a ⊗ₖ 1) 1

theorem det_zarhinSublattice : (zarhinSublattice E a).det = E.det ^ 4 := by
  simp [zarhinSublattice, det_kronecker]

/-- If `A E = E B`, the operator that is `A` on the factors `Λ^∨` and `B` on the factors `Λ`
restricts to `B⁸` on `Λ⁸`. -/
theorem zarhinBlocks_mul_zarhinSublattice {R : Type} [CommRing R] {A B : Matrix κ κ R}
    (comm : A * E.map (↑) = E.map (↑) * B) : zarhinBlocks A B * (zarhinSublattice E a).map (↑) =
      (zarhinSublattice E a).map (↑) * zarhinBlocks B B := by
  simp [zarhinSublattice, zarhinBlocks, fromBlocks_map, Matrix.map_neg, map_kronecker Int.cast_mul,
    fromBlocks_multiply, ← mul_kronecker_mul, comm]

/-- **The unimodular form of Zarhin's trick.** For some matrix `a` the form `E⁸` on `Λ⁸` extends to
a unimodular Riemann form `F` on `(X^∨)⁴ × X⁴`. -/
theorem IsRiemannForm.exists_unimodular (hE : IsRiemannForm j E) :
    ∃ a F, IsRiemannForm (zarhinBlocks (-jᵀ) j) F ∧ IsUnit F ∧
      (zarhinSublattice E a)ᵀ * F * zarhinSublattice E a = zarhinBlocks E E := by
  -- Write `(det E)² - 1` as a sum of four squares. Let `F` be the form `E⁸` on the lattice
  -- `{(x, y) | x ∈ (Λ^∨)⁴, y - a x ∈ Λ⁴}`, in the coordinates `(E x, y - a x)`.
  obtain ⟨a, ha : aᵀ * a = (E.det ^ 2 - 1) • 1⟩ := exists_transpose_mul_self_eq
    (Int.le_sub_one_of_lt (sq_pos_of_ne_zero hE.det_ne_zero))
  let S := zarhinSublattice E a
  let F : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) ℤ :=
    fromBlocks (1 ⊗ₖ (-E.det • E.adjugate)) (-aᵀ ⊗ₖ 1) (a ⊗ₖ 1) (1 ⊗ₖ E)
  have triangular : F * S = fromBlocks (-1) (-aᵀ ⊗ₖ 1) 0 (1 ⊗ₖ E) := by
    simp only [F, S, zarhinSublattice, fromBlocks_multiply, ← mul_kronecker_mul, adjugate_mul,
      ha, neg_mul, mul_neg, kronecker_smul, smul_kronecker, smul_mul_assoc, one_mul, mul_one,
      one_kronecker_one]
    simp [sq, sub_eq_add_neg]
  have pullback : Sᵀ * F * S = zarhinBlocks E E := by
    rw [mul_assoc, triangular]
    simp only [S, zarhinSublattice, fromBlocks_transpose, (hE.one_kronecker _).transpose_eq]
    simp [zarhinBlocks, fromBlocks_multiply, ← kroneckerMap_transpose, ← mul_kronecker_mul]
  -- It is a Riemann form on `Λ⁸`, and the index of `Λ⁸` accounts for the whole determinant.
  have hom : IsComplexTorusHom (zarhinBlocks j j) (zarhinBlocks (-jᵀ) j) S :=
    zarhinBlocks_mul_zarhinSublattice hE.isComplexTorusHom_dual
  have riemann : IsRiemannForm (zarhinBlocks j j) (zarhinBlocks E E) :=
    (hE.one_kronecker _).fromBlocks (hE.one_kronecker _)
  have index : S.det = E.det ^ 4 := det_zarhinSublattice
  have det_one : F.det = 1 := by
    simpa [index, zarhinBlocks, det_kronecker, hE.det_ne_zero] using congr(det $pullback)
  exact ⟨a, F, .of_comap hom (by rwa [pullback]),
    by simp [isUnit_iff_isUnit_det, det_one], pullback⟩

end Form

/-! ### The principally polarised model -/

/-- A Zarhin model of the torus `X` with complex structure `j` and Riemann form `E`: the torus
`(X^∨)⁴ × X⁴` with the principal polarisation of Zarhin's trick, presented by a reduced period
matrix and a symplectic basis. The dual torus `X^∨` has the complex structure `-jᵀ`. -/
structure ZarhinModel (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) where
  isRiemannForm : IsRiemannForm j E
  /-- The matrix `a` of `zarhinSublattice`, which glues the dual lattices to the lattices. -/
  gluingMatrix : Matrix (Fin 4) (Fin 4) ℤ
  /-- The period matrix of the principally polarised torus. -/
  periodMatrix : SiegelSpace (Fin 4 × κ)
  /-- The matrix that takes the coordinates of `(Λ^∨)⁴ × Λ⁴` to those in a symplectic basis. -/
  iso : GL (Fin 4 × κ ⊕ Fin 4 × κ) ℤ
  /-- It identifies `(X^∨)⁴ × X⁴` with the torus of the period matrix. -/
  isComplexTorusHom : IsComplexTorusHom (zarhinBlocks (-jᵀ) j) periodMatrix.complexStructure iso.1
  /-- The standard symplectic form restricts to `E⁸` on `Λ⁸`. -/
  pullback : (iso.1 * zarhinSublattice E gluingMatrix)ᵀ * -J _ ℤ *
    (iso.1 * zarhinSublattice E gluingMatrix) = zarhinBlocks E E
  /-- The period matrix has real part at most `1 / 2` and imaginary part bounded below. -/
  isReduced : periodMatrix.IsReduced

/-- **Zarhin's trick.** Every polarised complex torus `X` has a Zarhin model; in particular
`(X^∨)⁴ × X⁴` has a principal polarisation. -/
theorem IsRiemannForm.nonempty_zarhinModel {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}
    (hE : IsRiemannForm j E) : Nonempty (ZarhinModel j E) := by
  -- The form is unimodular, so the isogeny `Q` of Frobenius' theorem is an isomorphism.
  obtain ⟨a, F, riemann, unit, restrict⟩ := hE.exists_unimodular
  obtain ⟨W, Q, isReduced, hom, rfl : F = Qᵀ * -J _ ℤ * Q⟩ := riemann.exists_eq_pullback_principal
  obtain ⟨Q, rfl⟩ : IsUnit Q := isUnit_of_mul_isUnit_right unit
  exact ⟨{
    isRiemannForm := hE, gluingMatrix := a, periodMatrix := W, iso := Q, isComplexTorusHom := hom,
    pullback := (pullback_mul ..).trans restrict, isReduced }⟩

namespace ZarhinModel

variable {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} (Z : ZarhinModel j E)

/-- The isogeny from `X⁸` to the model, given by the inclusion of `Λ⁸` in its lattice. -/
def isogeny : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) ℤ :=
  Z.iso.1 * zarhinSublattice E Z.gluingMatrix

/-- The inclusion of the first factor `X` of `(X^∨)⁴ × X⁴`, in the symplectic basis of the model. It
is the restriction of the isogeny from `X⁸` to the fifth factor. -/
def incl : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) κ ℤ := Z.isogeny * zarhinInclusion κ (.inr 0)

/-- The projection from the model to its first factor `X`, a left inverse of `incl`. -/
def proj : Matrix κ (Fin 4 × κ ⊕ Fin 4 × κ) ℤ := (zarhinInclusion κ (.inr 0))ᵀ * Z.iso⁻¹.1

/-- The projection is a left inverse of the inclusion, so `X` is a factor of its model. -/
theorem proj_mul_incl : Z.proj * Z.incl = 1 :=
  -- The change of basis cancels, and a diagonal block `1` of `zarhinSublattice` remains.
  let i := zarhinInclusion κ (.inr 0)
  calc _ = iᵀ * (Z.iso⁻¹.1 * (Z.iso.1 * zarhinSublattice E Z.gluingMatrix) * i) := by
        simp only [proj, incl, isogeny, i, Matrix.mul_assoc]
    _ = 1 := by
        ext
        simp [i, zarhinSublattice, zarhinInclusion, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem proj_mulVec_incl_mulVec (x : κ → ℝ) : Z.proj.map (↑) *ᵥ (Z.incl.map (↑) *ᵥ x) = x := by
  simp [mulVec_mulVec, ← Matrix.map_mul_intCast, Z.proj_mul_incl]

/-- The map from `X⁸` to the model has finite kernel. -/
theorem det_isogeny_ne_zero : Z.isogeny.det ≠ 0 := by
  simp [isogeny, det_zarhinSublattice, Z.isRiemannForm.det_ne_zero, Z.iso.det_ne_zero]

/-- The map from `X⁸` to the model is a homomorphism of complex tori. -/
theorem isComplexTorusHom_isogeny :
    IsComplexTorusHom (zarhinBlocks j j) Z.periodMatrix.complexStructure Z.isogeny :=
  Z.isComplexTorusHom.mul (zarhinBlocks_mul_zarhinSublattice Z.isRiemannForm.isComplexTorusHom_dual)

/-- The inclusion of `X` in its model is a homomorphism of complex tori. -/
theorem isComplexTorusHom_incl : IsComplexTorusHom j Z.periodMatrix.complexStructure Z.incl :=
  Z.isComplexTorusHom_isogeny.mul (zarhinBlocks_mul_zarhinInclusion j _)

/-- The projection from the model to `X` is a homomorphism of complex tori. -/
theorem isComplexTorusHom_proj : IsComplexTorusHom Z.periodMatrix.complexStructure j Z.proj :=
  (isComplexTorusHom_transpose_zarhinInclusion _ j (.inr 0)).mul
    (Z.isComplexTorusHom.of_mul_eq_one Z.iso.mul_inv)

/-- The principal polarisation of the Zarhin model restricts to the Riemann form `E` on its factor
`X`. -/
theorem form_eq : Z.inclᵀ * (-J (Fin 4 × κ) ℤ) * Z.incl = E :=
  -- The isogeny pulls the form back to `E⁸`, whose diagonal blocks are `E`.
  let i := zarhinInclusion κ (.inr 0)
  calc _ = iᵀ * (Z.isogenyᵀ * -J _ ℤ * Z.isogeny) * i := pullback_mul ..
    _ = iᵀ * zarhinBlocks E E * i := congr(_ * $Z.pullback * _)
    _ = E := by
        ext
        simp [i, zarhinBlocks, zarhinInclusion, Matrix.mul_apply, Matrix.one_apply]

/-- The torus `W = (X^∨)⁴ × X⁴` is isogenous to `X⁸`. So an integer matrix `y` is zero if `y ψ = 0`
for all homomorphisms `ψ : X → W`. -/
theorem eq_zero_of_forall_mul_eq_zero
    {y : Matrix (Fin 4 × κ ⊕ Fin 4 × κ) (Fin 4 × κ ⊕ Fin 4 × κ) ℤ}
    (kills : ∀ ψ, IsComplexTorusHom j Z.periodMatrix.complexStructure ψ → y * ψ = 0) : y = 0 := by
  -- The composite with the isogeny from `X⁸` vanishes on each of the eight factors.
  have factor (r) : y * Z.isogeny * zarhinInclusion κ r = 0 := (Matrix.mul_assoc ..).trans
    (kills _ (Z.isComplexTorusHom_isogeny.mul (zarhinBlocks_mul_zarhinInclusion j r)))
  have zero : y * Z.isogeny = 0 := by
    ext p q
    obtain ⟨⟨r, l⟩, rfl⟩ := (Equiv.sumProdDistrib _ _ κ).surjective q
    simpa [zarhinInclusion, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ (factor r) p l
  -- A matrix of nonzero determinant can be cancelled, row by row.
  exact funext fun p ↦ eq_zero_of_vecMul_eq_zero Z.det_isogeny_ne_zero (congrFun zero p)

/-! ### Automorphisms of `ℂ` -/

variable {σ : ℂ ≃+* ℂ} {U : Matrix κ κ ProfiniteInt} (hU : IsTorusMarking σ j E j E U)
include hU

/-- **Markings pass to the Zarhin model.** Let the matrix `U` over `ℤ̂` give the action of `σ` on
the torsion points of the polarised torus `X` (`IsTorusMarking`). Then some matrix `u` gives its
action on those of the principally polarised torus `(X^∨)⁴ × X⁴` (`IsMarking`). It restricts to `U`
on the factor `X`, and it is `1` modulo `N` whenever `U` is. -/
theorem exists_isMarking : ∃ u, IsMarking σ Z.periodMatrix Z.periodMatrix u ∧
    u * Z.incl.map ((↑) : ℤ → ProfiniteInt) = Z.incl.map ((↑) : ℤ → ProfiniteInt) * U ∧
    ∀ (N : ℕ) [NeZero N], U.map (reduce N) = 1 → u.map (reduce N) = 1 := by
  -- On the dual lattice `σ` acts by the matrix `A` with `Uᵀ A = c`, the cyclotomic character.
  -- As `Uᵀ E U = c E`, it has `A E = E U`.
  let e : ℤ → ProfiniteInt := (↑)
  have unit : IsUnit Uᵀ := by simpa using hU.isUnit Z.isRiemannForm.det_ne_zero
  obtain ⟨A, dual : cyclotomic σ • 1 = Uᵀ * A⟩ := unit.dvd
  have comm : A * E.map e = E.map e * U :=
    unit.mul_left_cancel <|
      calc Uᵀ * (A * E.map e) = cyclotomic σ • E.map e := by simp [← mul_assoc, ← dual]
        _ = Uᵀ * (E.map e * U) := by rw [← mul_assoc, hU.map_form]
  -- Let `u` act by `A` and `U` on the factors, in the symplectic basis. It restricts to `U⁸` on the
  -- sublattice `Λ⁸`, so it is a marking, and to `U` on the factor `Λ`.
  let Q := GeneralLinearGroup.map (Int.castRingHom ProfiniteInt) Z.iso
  let u := Q.1 * zarhinBlocks A U * Q⁻¹.1
  have isogeny : u * Z.isogeny.map e = Z.isogeny.map e * zarhinBlocks U U := by
    have u_mul : u * Z.iso.1.map e = Z.iso.1.map e * zarhinBlocks A U :=
      Q.inv_mul_cancel_right _
    rw [isogeny, map_mul_intCast, ← mul_assoc, u_mul, mul_assoc,
      zarhinBlocks_mul_zarhinSublattice comm, mul_assoc]
  have hom := Z.isComplexTorusHom_isogeny
  have det_ne := Z.det_isogeny_ne_zero
  have power : IsTorusMarking σ (zarhinBlocks j j) (zarhinBlocks E E) (zarhinBlocks j j)
      (zarhinBlocks E E) (zarhinBlocks U U) := (hU.one_kronecker _).fromBlocks (hU.one_kronecker _)
  rw [← Z.pullback] at power
  refine ⟨u, power.of_comap hom hom det_ne det_ne isogeny, ?_, fun N _ level ↦ ?_⟩
  · rw [incl, map_mul_intCast, ← Matrix.mul_assoc, isogeny, Matrix.mul_assoc,
      zarhinBlocks_mul_zarhinInclusion, Matrix.mul_assoc]
  -- Modulo `N` the multiplier `c` is trivial, unless `X = 0`. So `Uᵀ A = c` reads `A = 1`.
  obtain _ | _ := isEmpty_or_nonempty κ
  · exact Subsingleton.elim ..
  have roots : reduce N (cyclotomic σ) = 1 :=
    hU.reduce_cyclotomic_eq_one Z.isRiemannForm.det_ne_zero level
  have dual_one : A.map (reduce N) = 1 := by
    simpa [transpose_map, map_smul', roots, level] using congr(($dual).map (reduce N)).symm
  have blocks : (zarhinBlocks A U).map (reduce N) = 1 := by
    simp [zarhinBlocks, fromBlocks_map, map_kronecker (map_mul _), dual_one, level]
  calc u.map (reduce N) = (Q.1 * Q⁻¹.1).map (reduce N) := by
        simp only [u, Matrix.map_mul, blocks, mul_one]
    _ = 1 := by simp

end ZarhinModel

end

import Lib.Hermitian.SymmetricSpace.Geodesic
import Lib.Lie.Lattice.Basic
import Lib.LinearAlgebra.BaseChange.ComplexDescent
import Lib.Theta.SiegelSpace.Coordinates
import Lib.Abelian.Torus.Hom
import Lib.Theta.Marking.Existence

/-!
# Siegel space as the hermitian domain of `𝔰𝔭(ℤ)`

This file presents Siegel space of genus `g = |ι|` as the domain of a *datum*, that is, of a Lie
algebra over `ℤ` with a base period point (`Siegel.datum`). A *period point* is a real `y` with
`(ad y)³ = -ad y` for which `1 + 2 (ad y)²` is a Cartan involution, and the *domain* is the
connected component of the base point among these. The Lie algebra `𝔰𝔭_{2g}` has the coordinates
`x ↦ J · S(x)` (`toMatrix`, with the inverse `ofMatrix`), where `J` is the standard symplectic
matrix and `S(x)` the symmetric matrix with entries `x`.

Let `J_τ` be the complex structure of the torus with period matrix `τ`. The map `τ ↦ -J_τ / 2` is a
bijection from Siegel space onto the domain (`isEmbedding_periodPoint`, `range_periodPoint`): Siegel
space is connected, and each point of the domain is conjugate to the base point under `Sp(ℝ)`. The
map is equivariant for `Sp(ℤ)`, which acts on `𝔰𝔭` by conjugation (`conjMatrix_mulVec_periodPoint`).
Through it the results on general hermitian domains apply to principally polarised abelian
varieties.

Reference: Milne, Introduction to Shimura varieties, 2017, Example 1.2 and §6; Milne, Shimura
varieties and moduli, 2011, Example 11.11.
-/

open Matrix

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace Siegel

variable (ι : Type) [Fintype ι] [DecidableEq ι] {R R' : Type} [CommRing R] [CommRing R']

/-- The dimension `g (2 g + 1)` of the symplectic Lie algebra `𝔰𝔭_{2g}`, where `g = |ι|`, counted as
the number of unordered pairs of the `2 g` indices. -/
abbrev spDim : ℕ := Fintype.card (Sym2 (ι ⊕ ι))

variable {ι}

/-- If two linear maps correspond under a ring homomorphism `f`, then so do their matrices. -/
theorem _root_.LinearMap.map_toMatrix' {m n : Type} [Fintype n] [DecidableEq n] (f : R →+* R')
    {φ : (n → R) →ₗ[R] m → R} {ψ : (n → R') →ₗ[R'] m → R'}
    (map_eq : ∀ x, f ∘ φ x = ψ (f ∘ x)) : φ.toMatrix'.map f = ψ.toMatrix' := by
  ext j i
  simpa [Function.comp_def, Pi.apply_single (fun _ => f)] using congrFun (map_eq (Pi.single i 1)) j

/-! ### The Lie algebra `𝔰𝔭` and its coordinates -/

/-- A matrix `A` lies in `𝔰𝔭` if and only if `Aᵀ J = -J A`. -/
theorem mem_sp_iff {A : Matrix (ι ⊕ ι) (ι ⊕ ι) R} :
    A ∈ LieAlgebra.Symplectic.sp ι R ↔ Aᵀ * J ι R = J ι R * -A :=
  mem_skewAdjointMatricesSubmodule _ _

/-- The element of `𝔰𝔭` with coordinates `x`, as a `2g × 2g` matrix: it is `J S`, where `S` is the
symmetric matrix with entries `x`, for a fixed numbering of the unordered pairs of indices. -/
def toMatrix : (Fin (spDim ι) → R) →ₗ[R] Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  .mulLeft R (J ι R) ∘ₗ ofSym2 ∘ₗ .funLeft R R (Fintype.equivFin _)

/-- The coordinates of a matrix `A` of `𝔰𝔭`: the entries of the symmetric matrix `-J A`. This is a
left inverse of `toMatrix`. -/
def ofMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) R →ₗ[R] (Fin (spDim ι) → R) :=
  .pi fun k =>
    let pair : Sym2 (ι ⊕ ι) := (Fintype.equivFin _).symm k
    entryLinearMap R R pair.out.1 pair.out.2 ∘ₗ .mulLeft R (-J ι R)

@[simp] theorem ofMatrix_toMatrix (x : Fin (spDim ι) → R) : ofMatrix (toMatrix x) = x := by
  have mk_out (p : Sym2 (ι ⊕ ι)) : s(p.out.1, p.out.2) = p := p.out_eq
  ext k
  simp [ofMatrix, toMatrix, ← mul_assoc, J_squared, mk_out]

theorem toMatrix_injective : Function.Injective (toMatrix (ι := ι) (R := R)) :=
  Function.LeftInverse.injective ofMatrix_toMatrix

theorem toMatrix_mem_sp (x : Fin (spDim ι) → R) : toMatrix x ∈ LieAlgebra.Symplectic.sp ι R := by
  -- For a symmetric `S` both `(J S)ᵀ J` and `-J (J S)` are `S`.
  simp [mem_sp_iff, toMatrix, (isSymm_ofSym2 _).eq, mul_assoc, ← mul_assoc (J ι R), J_squared]

/-- A matrix of `𝔰𝔭` is the matrix of its coordinates. -/
theorem toMatrix_ofMatrix {A : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (hA : A ∈ LieAlgebra.Symplectic.sp ι R) :
    toMatrix (ofMatrix A) = A := by
  -- The matrix `-J A` is symmetric, so its entries are a function `S` of unordered pairs.
  have symm : (-J ι R * A).IsSymm := by simp [Matrix.IsSymm, mem_sp_iff.1 hA]
  obtain ⟨S, hS⟩ : ∃ S, ofSym2 S = -J ι R * A := ⟨Sym2.lift ⟨_, fun a b => symm.apply b a⟩, rfl⟩
  obtain rfl : toMatrix (S ∘ (Fintype.equivFin _).symm) = A := by
    simp [toMatrix, LinearMap.funLeft, Function.comp_assoc, hS, ← mul_assoc, J_squared]
  rw [ofMatrix_toMatrix]

/-- The map `toMatrix` commutes with ring homomorphisms. -/
theorem toMatrix_map (f : R →+* R') (x : Fin (spDim ι) → R) :
    (toMatrix x).map f = toMatrix (f ∘ x) :=
  Matrix.map_mul.trans (congrArg (· * _) (map_J ι f))

/-- The map `ofMatrix` commutes with ring homomorphisms. -/
theorem ofMatrix_map (f : R →+* R') (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    ofMatrix (A.map f) = f ∘ ofMatrix A := by
  ext i
  simp [ofMatrix, ← map_J ι f, Matrix.mul_apply, -map_J]

/-- The entries of `toMatrix x` are bounded by the sup norm of `x`, since up to sign they are
coordinates of `x`. -/
theorem norm_toMatrix_apply_le {R : Type} [NormedCommRing R] (x : Fin (spDim ι) → R) (a b : ι ⊕ ι) :
    ‖toMatrix x a b‖ ≤ ‖x‖ := by
  cases a <;> simp [toMatrix, J, Matrix.mul_apply, Matrix.one_apply, norm_le_pi_norm]

/-- Each coordinate of `ofMatrix A` is an entry of `A`, up to sign. -/
theorem exists_abs_ofMatrix [Lattice R] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (i : Fin (spDim ι)) :
    ∃ a b, |ofMatrix A i| = |A a b| := by
  have entry (a b) : |(-J ι R * A) a b| = |A a.swap b| := by
    cases a <;> simp [J, Matrix.mul_apply, Matrix.one_apply]
  exact ⟨_, _, entry _ _⟩

/-! ### The Lie lattice -/

/-- The standard basis of `𝔰𝔭(ℤ)`: the matrices with one coordinate `1` and the others `0`. -/
def spBasis (k : Fin (spDim ι)) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := toMatrix (Pi.single k 1)

/-- Over every ring, `toMatrix x` is the combination of the standard basis with coefficients `x`. -/
theorem toMatrix_eq_sum (x : Fin (spDim ι) → R) : toMatrix x = ∑ k, x k • (spBasis k).map (↑) := by
  have basis (k : Fin (spDim ι)) : (spBasis k).map (↑) = toMatrix (Pi.single k (1 : R)) :=
    (toMatrix_map (Int.castRingHom R) _).trans (congrArg _ (funext (by simp [Pi.single_apply])))
  simp only [basis, ← map_smul, ← map_sum, ← pi_eq_sum_univ']

/-- The basis matrices of `𝔰𝔭(ℤ)` have entries `0` or `± 1`. -/
theorem natAbs_spBasis_le (k : Fin (spDim ι)) (a b : ι ⊕ ι) : (spBasis k a b).natAbs ≤ 1 := by
  rw [Int.natAbs_le_iff_abs_cast_le]
  simpa [spBasis, Pi.norm_single, Int.norm_eq_abs] using
    norm_toMatrix_apply_le (Pi.single k (1 : ℤ)) a b

/-- The commutator of two basis matrices lies in `𝔰𝔭(ℤ)`, so it is the combination of the basis with
its coordinates. -/
theorem lie_spBasis_eq_sum_ofMatrix (i j : Fin (spDim ι)) :
    ⁅spBasis i, spBasis j⁆ = ∑ k, ofMatrix ⁅spBasis i, spBasis j⁆ k • spBasis k :=
  (toMatrix_ofMatrix (LieSubalgebra.lie_mem _ (toMatrix_mem_sp _) (toMatrix_mem_sp _))).symm.trans
    (toMatrix_eq_sum _)

variable (ι) in
/-- The Lie algebra `𝔰𝔭(ℤ)`, given by the structure constants of the commutator in the standard
basis. -/
instance lieLattice : LieLattice (spDim ι) :=
  have independent : LinearIndependent ℤ spBasis :=
    (Pi.linearIndependent_single_one _ ℤ).map' toMatrix (LinearMap.ker_eq_bot.2 toMatrix_injective)
  .ofLinearIndependent independent lie_spBasis_eq_sum_ofMatrix

/-- The basis matrices satisfy the commutation relations of the lattice. -/
theorem lie_spBasis (i j) : ⁅spBasis i, spBasis j⁆ = ∑ k, (lieLattice ι).c i k j • spBasis k :=
  lie_spBasis_eq_sum_ofMatrix i j

/-- Over any commutative ring, `toMatrix` carries the bracket of `𝔰𝔭` to the commutator of
matrices. -/
theorem toMatrix_lie (x x' : Fin (spDim ι) → R) :
    toMatrix ⁅x, x'⁆ = ⁅toMatrix x, toMatrix x'⁆ := by
  refine (lieLattice ι).map_lie_of_single (fun i j ↦ ?_) x x'
  -- The relations between the integer basis matrices persist over `R`.
  simpa [toMatrix_eq_sum, Pi.single_apply, Ring.lie_def, -zsmul_eq_mul, -RingHom.mapMatrix_apply]
    using! congrArg (Int.castRingHom R).mapMatrix (lie_spBasis i j)

/-! ### The hermitian domain -/

/-- The period point of `τ`: the element `-J_τ / 2` of `𝔰𝔭(ℝ)` in coordinates, where `J_τ` is the
complex structure of the torus of `τ`. It identifies Siegel space with the hermitian domain of
`𝔰𝔭`. -/
def periodPoint (τ : SiegelSpace ι) : Fin (spDim ι) → ℝ :=
  ofMatrix (-(2⁻¹ : ℝ) • τ.complexStructure)

/-- The matrix of the period point of `τ` is `-J_τ / 2`. -/
theorem toMatrix_periodPoint (τ : SiegelSpace ι) :
    toMatrix (periodPoint τ) = -(2⁻¹ : ℝ) • τ.complexStructure :=
  toMatrix_ofMatrix <| SMulMemClass.smul_mem _ <| by
    simpa [mem_sp_iff] using τ.transpose_complexStructure_mul_J

theorem toMatrix_periodPoint_mul_self (τ : SiegelSpace ι) :
    toMatrix (periodPoint τ) * toMatrix (periodPoint τ) = (-1 / 4 : ℝ) • 1 := by
  norm_num [toMatrix_periodPoint, τ.complexStructure_mul_self, smul_smul]

/-- For the polarisation form of `τ` the adjoint of `A ∈ 𝔰𝔭(ℝ)` is `-θ A`, where `θ` is the Cartan
involution at the period point of `τ`. -/
theorem transpose_toMatrix_mul (τ : SiegelSpace ι) (x) : (toMatrix x)ᵀ * τ.polarizationForm =
    τ.polarizationForm * -toMatrix ((lieLattice ι).cartanInvolution (periodPoint τ) *ᵥ x) := by
  have skew (x) : (toMatrix x)ᵀ * -J ι ℝ = -(-J ι ℝ * toMatrix x) := by
    simp [mem_sp_iff.1 (toMatrix_mem_sp x)]
  simpa [toMatrix_periodPoint, ← smul_neg] using!
    LieLattice.transpose_map_mul toMatrix_lie (toMatrix_periodPoint_mul_self τ) skew x

/-- The complex structure of the base point `i · 1` is `-J`. -/
theorem complexStructure_imDiagonal_one :
    (SiegelSpace.imDiagonal 1).complexStructure = -J ι ℝ := by
  rw [SiegelSpace.complexStructure_eq_fromBlocks (X := 0) (Y := 1)] <;>
    simp [J, fromBlocks_neg, SiegelSpace.imPart, SiegelSpace.imDiagonal]

/-- An element of `𝔰𝔭(ℝ)` that commutes with the period points of all `τ` is zero. -/
theorem eq_zero_of_forall_periodPoint_lie {x : Fin (spDim ι) → ℝ}
    (commute : ∀ τ, ⁅periodPoint τ, x⁆ = 0) : x = 0 := by
  -- Its matrix `A` is skew for the polarisation forms `diag (y, y⁻¹)` of the points `i diag y`.
  set A := toMatrix x
  have skew (y : ι → ℝ) (pos : ∀ i, 0 < y i) (a b) :
      A b a * Sum.elim y y⁻¹ b = -(Sum.elim y y⁻¹ a * A a b) := by
    simpa [LieLattice.cartanInvolution_mulVec_eq, commute, SiegelSpace.polarizationForm_imDiagonal]
      using congrFun₂ (transpose_toMatrix_mul (.imDiagonal y pos) x) a b
  -- For `y = 1` this says that `A` is antisymmetric, so its diagonal is zero.
  refine toMatrix_injective (Matrix.ext fun a b => ?_)
  have antisymm : A b a = -A a b := by simpa using skew 1 (by simp) a b
  obtain rfl | ne := eq_or_ne b a
  · simpa [eq_neg_iff_add_eq_zero] using antisymm
  -- Off the diagonal take a form with different entries at `a` and `b`.
  let y (i) : ℝ := if i = a.elim id id then 2 else 1
  have differ : Sum.elim y y⁻¹ b ≠ Sum.elim y y⁻¹ a := by
    cases a <;> cases b <;> grind [Pi.inv_apply]
  simpa [antisymm, mul_comm, differ] using skew y (by grind) a b

/-- The element `y = -J_τ / 2` of `𝔰𝔭(ℝ)` satisfies `(ad y)³ = -ad y`, and `θ = 1 + 2 (ad y)²` is a
Cartan involution: the form `-B(x, θ z)` is positive definite, where `B` is the Killing form. -/
theorem periodPoint_mem_periodPoints (τ : SiegelSpace ι) :
    periodPoint τ ∈ (lieLattice ι).periodPoints := by
  -- In the standard representation `-tr (A θ(A)) = tr (A A†)` is positive.
  set L := lieLattice ι
  have cube : L.ad ℝ (periodPoint τ) ^ 3 = -L.ad ℝ (periodPoint τ) := by
    -- The matrix `Y` of `y` has `Y² = -1 / 4`, and `(ad Y)³ A = Y³ A - 3 Y² A Y + 3 Y A Y² - A Y³`.
    refine ext_iff_mulVec.2 fun x => toMatrix_injective ?_
    simp only [L, pow_three, ← mulVec_mulVec, neg_mulVec, map_neg, ad_mulVec, toMatrix_lie]
    simp [Ring.lie_def, mul_sub, sub_mul, mul_assoc, toMatrix_periodPoint_mul_self,
      ← mul_assoc (toMatrix (periodPoint τ)) (toMatrix (periodPoint τ))]
    module
  have centre (z) (zero : L.ad ℝ z = 0) : z = 0 :=
    eq_zero_of_forall_periodPoint_lie fun τ => lie_eq_zero_comm.1 (by simp [zero, ← ad_mulVec])
  refine L.mem_periodPoints_of_trace_neg cube centre toMatrix toMatrix_lie fun x ne => ?_
  simpa using τ.posDef_polarizationForm.trace_mul_adjoint_pos
    (transpose_toMatrix_mul τ x) (by simpa using toMatrix_injective.ne ne)

variable (ι) in
/-- The Siegel datum: the Lie algebra `𝔰𝔭(ℤ)` with the period point of `i · 1` as base point. Its
domain is Siegel space (`range_periodPoint`). -/
@[instance_reducible]
def datum : HermitianDatum (spDim ι) where
  toLieLattice := lieLattice ι
  base := periodPoint (SiegelSpace.imDiagonal 1)
  base_mem := periodPoint_mem_periodPoints _

/-- The period points identify Siegel space with a subspace of `𝔰𝔭(ℝ)`. -/
theorem isEmbedding_periodPoint : Topology.IsEmbedding (periodPoint (ι := ι)) := by
  -- The maps `τ ↦ J_τ` and `periodPoint` are linear functions of each other.
  have continuous : Continuous (periodPoint (ι := ι)) :=
    (ofMatrix (ι := ι) (R := ℝ)).continuous_of_finiteDimensional.comp
      (SiegelSpace.continuous_complexStructure.const_smul (-(2⁻¹ : ℝ)))
  refine .of_comp continuous ((-2 : ℝ) • toMatrix).continuous_of_finiteDimensional ?_
  simpa [Function.comp_def, toMatrix_periodPoint] using
    SiegelSpace.isClosedEmbedding_complexStructure.isEmbedding

open NormedSpace in
/-- **Siegel space is the hermitian domain of `𝔰𝔭(ℤ)`**: the points of the domain of the Siegel
datum are exactly the period points `-J_τ / 2` of the period matrices `τ`. -/
theorem range_periodPoint : Set.range (periodPoint (ι := ι)) = (datum ι).domain := by
  -- Siegel space is connected.
  have connected := isPreconnected_range (isEmbedding_periodPoint (ι := ι)).continuous
  refine subset_antisymm (connected.subset_connectedComponentIn
    (Set.mem_range_self _) (Set.range_subset_iff.mpr periodPoint_mem_periodPoints)) fun y hy ↦ ?_
  -- A point of the domain is conjugate to the base point under some `exp X`, which is symplectic.
  obtain ⟨H, -, y_eq⟩ :=
    (HermitianDatum.mem_domain_iff_exists_innerAut HermitianDatum.base_mem_domain).1 hy
  let X := toMatrix H
  have conj : exp X * toMatrix (periodPoint (SiegelSpace.imDiagonal 1)) = toMatrix y * exp X :=
    y_eq ▸ exp_mul_map_eq_map_exp_mulVec_mul toMatrix (toMatrix_lie H) _
  have preserves : J ι ℝ * exp (-X) = exp Xᵀ * J ι ℝ :=
    mul_exp_eq_exp_mul (mem_sp_iff.1 (toMatrix_mem_sp H)).symm
  have symplectic : (exp X)ᵀ * J ι ℝ * exp X = J ι ℝ := by
    simp [← Matrix.exp_transpose, ← preserves, mul_assoc, ← Matrix.exp_add_of_commute]
  let γ : symplecticGroup ι ℝ := ⟨exp X, SymplecticGroup.mem_iff'.2 symplectic⟩
  refine ⟨γ • .imDiagonal 1, toMatrix_injective ((Matrix.isUnit_exp X).mul_right_cancel ?_)⟩
  simpa [← conj, toMatrix_periodPoint] using SiegelSpace.complexStructure_smul_mul _ γ

theorem periodPoint_mem_domain (τ : SiegelSpace ι) : periodPoint τ ∈ (datum ι).domain :=
  range_periodPoint (ι := ι) ▸ Set.mem_range_self τ

/-- If `2 Y` is a complex structure and the form `-J Y` is positive semidefinite, then `Y` is a
point of the domain. -/
theorem ofMatrix_mem_domain {Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (square : ((2 : ℝ) • Y) ^ 2 = -1)
    (nonneg : (-J ι ℝ * Y).PosSemidef) : ofMatrix Y ∈ (datum ι).domain := by
  obtain ⟨τ, hτ⟩ := SiegelSpace.exists_complexStructure_eq (j := -((2 : ℝ) • Y))
    (by simpa using nonneg.smul (zero_le_two (α := ℝ))) (by rwa [neg_mul_neg, ← sq])
  simpa [periodPoint, hτ, smul_smul] using periodPoint_mem_domain τ

/-- The period matrix `τ` that corresponds to a point of the domain of `𝔰𝔭(ℤ)`: the inverse of
`periodPoint`. Outside the domain its value is arbitrary. -/
def periodMatrix : (Fin (spDim ι) → ℝ) → SiegelSpace ι := Function.invFun periodPoint

@[simp] theorem periodMatrix_periodPoint (τ : SiegelSpace ι) : periodMatrix (periodPoint τ) = τ :=
  Function.leftInverse_invFun isEmbedding_periodPoint.injective τ

theorem periodPoint_periodMatrix {y : Fin (spDim ι) → ℝ} (hy : y ∈ (datum ι).domain) :
    periodPoint (periodMatrix y) = y :=
  Function.invFun_eq (range_periodPoint.ge hy)

/-! ### The adjoint action -/

/-- The matrix `Ad v` of the conjugation `A ↦ v A v⁻¹` in the coordinates of `𝔰𝔭`. It has this
meaning if `v` is an invertible symplectic similitude (`toMatrix_conjMatrix_mulVec`). -/
def conjMatrix (v : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Matrix (Fin (spDim ι)) (Fin (spDim ι)) R :=
  (ofMatrix ∘ₗ .mulLeftRight R (v, v⁻¹) ∘ₗ toMatrix).toMatrix'

theorem conjMatrix_mulVec (v : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (x) :
    conjMatrix v *ᵥ x = ofMatrix (v * toMatrix x * v⁻¹) := LinearMap.toMatrix'_mulVec ..

@[simp] theorem conjMatrix_one : conjMatrix (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = 1 :=
  ext_iff_mulVec.2 (by simp [conjMatrix_mulVec])

section Similitude

variable {v : Matrix (ι ⊕ ι) (ι ⊕ ι) R} {k : R} (unit : IsUnit v)
  (similitude : vᵀ * J ι R * v = k • J ι R)
include unit

/-- The matrix of conjugation by an invertible `v` commutes with ring homomorphisms. -/
theorem conjMatrix_map (f : R →+* R') : (conjMatrix v).map f = conjMatrix (v.map f) := by
  have := unit.invertible
  have inverse : (v.map f)⁻¹ = v⁻¹.map f := inv_eq_left_inv (by simp [← Matrix.map_mul])
  exact LinearMap.map_toMatrix' f fun x => by simp [← ofMatrix_map, toMatrix_map, inverse]

/-- If a ring homomorphism sends an invertible `v` to `1`, it also sends its matrix of conjugation
to `1`. -/
theorem conjMatrix_map_eq_one {f : R →+* R'} (one : v.map f = 1) : (conjMatrix v).map f = 1 := by
  rw [conjMatrix_map unit, one, conjMatrix_one]

include similitude

/-- Conjugation by an invertible symplectic similitude preserves `𝔰𝔭`, so `conjMatrix` is its
matrix. -/
theorem toMatrix_conjMatrix_mulVec (x) : toMatrix (conjMatrix v *ᵥ x) = v * toMatrix x * v⁻¹ := by
  -- An element of `𝔰𝔭` is skew for `k J = vᵀ J v`, so its conjugate is skew for `J`.
  have skew : (vᵀ * J ι R * v).IsAdjointPair (vᵀ * J ι R * v) (toMatrix x) (-toMatrix x) := by
    simp [IsAdjointPair, similitude, mem_sp_iff.1 (toMatrix_mem_sp x)]
  rw [conjMatrix_mulVec]
  exact toMatrix_ofMatrix <| mem_sp_iff.2 <| by
    simpa [IsAdjointPair] using (isAdjointPair_equiv _ _ _ v unit).1 skew

/-- The matrix of conjugation is multiplicative if the second factor is a similitude. -/
theorem conjMatrix_mul (w) : conjMatrix (w * v) = conjMatrix w * conjMatrix v :=
  ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, conjMatrix_mulVec w, toMatrix_conjMatrix_mulVec unit similitude]
    simp [conjMatrix_mulVec, Matrix.mul_inv_rev, mul_assoc]

theorem isUnit_conjMatrix : IsUnit (conjMatrix v) :=
  have := unit.invertible
  .of_mul_eq_one_right (conjMatrix v⁻¹) (by simp [← conjMatrix_mul unit similitude])

/-- Conjugation by an invertible symplectic similitude preserves the bracket of `𝔰𝔭`. -/
theorem isEndomorphism_conjMatrix : (lieLattice ι).IsEndomorphism (conjMatrix v) :=
  LieLattice.isHom_iff_mulVec.2 fun x y => toMatrix_injective <| by
    simpa [toMatrix_lie, toMatrix_conjMatrix_mulVec unit similitude] using
      (v.lieConj unit.invertible).map_lie (toMatrix x) (toMatrix y)

end Similitude

theorem _root_.Matrix.symplecticGroup.similitude (γ : symplecticGroup ι R) :
    γ.1ᵀ * J ι R * γ.1 = (1 : R) • J ι R := by
  simpa using SymplecticGroup.mem_iff'.1 γ.2

/-- On `𝔰𝔭(ℝ)` an element `γ` of `Sp(ℤ)` acts by conjugation: if `γ` intertwines the matrix of `x`
with `B`, then it takes `x` to the coordinates of `B`. -/
theorem map_conjMatrix_mulVec {γ : symplecticGroup ι ℤ} {x B}
    (intertwines : γ.1.map (↑) * toMatrix x = B * γ.1.map ((↑) : ℤ → ℝ)) :
    (conjMatrix γ.1).map (↑) *ᵥ x = ofMatrix B := by
  have unit : IsUnit (γ.1.map ((↑) : ℤ → ℝ)) :=
    (SymplecticGroup.isUnit γ).map (Int.castRingHom ℝ).mapMatrix
  have real : (conjMatrix γ.1).map (↑) = conjMatrix (γ.1.map ((↑) : ℤ → ℝ)) :=
    conjMatrix_map (SymplecticGroup.isUnit γ) (Int.castRingHom ℝ)
  have := unit.invertible
  rw [real, conjMatrix_mulVec, intertwines, mul_inv_cancel_right_of_invertible]

/-- **Equivariance.** For `γ ∈ Sp(ℤ)`, the period point of `γ • τ` is the conjugate by `γ` of that
of `τ`. -/
theorem conjMatrix_mulVec_periodPoint (γ : symplecticGroup ι ℤ) (τ : SiegelSpace ι) :
    (conjMatrix γ.1).map (↑) *ᵥ periodPoint τ = periodPoint (γ • τ) :=
  map_conjMatrix_mulVec (by simpa [toMatrix_periodPoint] using! (τ.isComplexTorusHom_smul γ).symm)

/-- The adjoint action of `Sp(ℤ)` by integral automorphisms of the Siegel datum: `γ` acts by the
matrix of conjugation by `γ` in the coordinates of `𝔰𝔭`, which preserves the bracket of `𝔰𝔭(ℤ)` and
the domain. -/
def symplecticAut : symplecticGroup ι ℤ →* (datum ι).aut :=
  let ρ : symplecticGroup ι ℤ →* Matrix (Fin (spDim ι)) (Fin (spDim ι)) ℤ :=
    { toFun γ := conjMatrix γ.1
      map_one' := conjMatrix_one
      map_mul' γ δ := conjMatrix_mul (SymplecticGroup.isUnit δ) (symplecticGroup.similitude δ) γ.1 }
  -- The base point is a point of Siegel space, which `γ` preserves.
  ρ.toHomUnits.codRestrict _ fun γ => HermitianDatum.mem_aut_iff_act_base_mem.2
    ⟨isEndomorphism_conjMatrix (SymplecticGroup.isUnit γ) (symplecticGroup.similitude γ),
      Set.mem_of_eq_of_mem (conjMatrix_mulVec_periodPoint γ _) (periodPoint_mem_domain _)⟩

theorem coe_symplecticAut (γ : symplecticGroup ι ℤ) : (symplecticAut γ).1.1 = conjMatrix γ.1 := rfl

theorem symplecticAut_smul_periodPoint (γ : symplecticGroup ι ℤ) (τ : SiegelSpace ι) :
    symplecticAut γ • periodPoint τ = periodPoint (γ • τ) :=
  conjMatrix_mulVec_periodPoint γ τ

end Siegel


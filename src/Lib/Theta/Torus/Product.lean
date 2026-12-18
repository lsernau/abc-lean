import Lib.Theta.Torus.Point
import Lib.LinearAlgebra.BlockMatrix.DirectSum

/-!
# Products of principally polarised tori

This file defines the product of two tori and computes its basic objects from those of its factors.
For period matrices `τ` and `τ₁` the product `τ.prod τ₁` is block diagonal. Its points in real
coordinates are written `pair x x₁`, and `pairBlocks (a, d)` is the block diagonal matrix that acts
on them by `a` and `d`. The projections to the factors are cases of `Matrix.symplecticComap`.

The complex structure of the product is block diagonal (`complexStructure_prod`), and its theta
functions are products of theta functions of the factors (`unitaryThetaVector_pair`). A marking of
an automorphism `σ` of `ℂ` is the matrix over the profinite integers by which `σ` maps the torsion
points of one torus to those of another. Markings of the factors give a marking of the product
(`IsMarking.prod`). This is used to extend markings to all points, for canonical heights, and to
write theta functions as limits of theta constants.
-/

open Matrix ProfiniteInt

variable {ι ι' : Type} {R : Type}

/-! ### Projections to coordinates -/

variable (ι') in
/-- The integer matrix of `v ↦ v ∘ (f ⊕ f)`, which reads both halves of the real coordinates of a
torus along `f`. For `f = Sum.inl` or `Sum.inr` it is the projection from a product of two tori to
a factor, and for `f = (·, l)` the projection from a power to its `l`-th factor. -/
def Matrix.symplecticComap [DecidableEq ι'] (f : ι → ι') : Matrix (ι ⊕ ι) (ι' ⊕ ι') ℤ :=
  submatrix 1 (Sum.map f f) id

@[simp] theorem Matrix.symplecticComap_mulVec [Ring R] [Fintype ι'] [DecidableEq ι'] (f : ι → ι')
    (v : ι' ⊕ ι' → R) : (symplecticComap ι' f).map (↑) *ᵥ v = v ∘ Sum.map f f :=
  map_intCast_submatrix_one_mulVec ..

namespace SiegelSpace

/-- The adjoint of such a matrix is its transpose, as it commutes with the standard symplectic
matrices. -/
theorem symplecticAdjoint_symplecticComap [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (f : ι → ι') : (symplecticComap ι' f)† = (symplecticComap ι' f)ᵀ :=
  symplecticAdjoint_eq_of_transpose_mul <| by
    ext (_ | _) (_ | _) <;>
      simp [symplecticComap, J, Matrix.mul_apply, Matrix.one_apply, eq_comm, -ite_mul]

/-- The projection from a product of two tori to its first factor. -/
local notation "π" => symplecticComap (ι ⊕ ι') Sum.inl

/-- The projection from a product of two tori to its second factor. -/
local notation "π'" => symplecticComap (ι ⊕ ι') Sum.inr

/-! ### Pairs and block matrices -/

section Blocks

/-- The real coordinates of the point `(x, x')` of a product of two tori. They are ordered so that
the sum of the two symplectic forms is the standard symplectic form. -/
def pair (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) : (ι ⊕ ι') ⊕ (ι ⊕ ι') → R :=
  Sum.elim x x' ∘ Equiv.sumSumSumComm ι ι' ι ι'

@[simp] theorem pair_comp_inl (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    pair x x' ∘ Sum.map .inl .inl = x := by
  ext (i | i) <;> rfl

@[simp] theorem pair_comp_inr (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    pair x x' ∘ Sum.map .inr .inr = x' := by
  ext (i | i) <;> rfl

@[simp] theorem pair_comp_inl_comp_inr (z : (ι ⊕ ι') ⊕ (ι ⊕ ι') → R) :
    pair (z ∘ Sum.map .inl .inl) (z ∘ Sum.map .inr .inr) = z := by
  ext ((i | i) | (i | i)) <;> rfl

/-- Every vector of coordinates on a product is a pair. -/
theorem exists_eq_pair (z : (ι ⊕ ι') ⊕ (ι ⊕ ι') → R) : ∃ x x', z = pair x x' :=
  ⟨_, _, (pair_comp_inl_comp_inr z).symm⟩

theorem comp_pair {S : Type} (f : R → S) (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    f ∘ pair x x' = pair (f ∘ x) (f ∘ x') := by
  ext ((i | i) | (i | i)) <;> rfl

@[simp] theorem pair_add_pair [Add R] (x y : ι ⊕ ι → R) (x' y' : ι' ⊕ ι' → R) :
    pair x x' + pair y y' = pair (x + y) (x' + y') := by
  ext ((i | i) | (i | i)) <;> rfl

theorem pair_zero [Zero R] : pair (0 : ι ⊕ ι → R) (0 : ι' ⊕ ι' → R) = 0 :=
  pair_comp_inl_comp_inr 0

@[simp] theorem smul_pair {S : Type} [SMul S R] (r : S) (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    r • pair x x' = pair (r • x) (r • x') :=
  comp_pair (r • ·) x x'

variable [CommRing R] [Fintype ι] [Fintype ι']

variable [DecidableEq ι] [DecidableEq ι'] (a : Matrix (ι ⊕ ι) (ι ⊕ ι) R)
  (d : Matrix (ι' ⊕ ι') (ι' ⊕ ι') R)

/-- The direct sum of matrices, indexed to act on the real coordinates of a product: the matrix
`pairBlocks (a, d)` sends `pair x x'` to `pair (a x) (d x')`. -/
abbrev pairBlocks := directSum (R := R) (.sumSumSumComm ι ι ι' ι')

/-- The standard symplectic matrix of a product is block diagonal. -/
theorem J_sum_eq_pairBlocks : J (ι ⊕ ι') R = pairBlocks (J ι R, J ι' R) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [directSum_apply, J, Matrix.one_apply]

@[simp] theorem pairBlocks_mulVec (x : ι ⊕ ι → R) (x' : ι' ⊕ ι' → R) :
    pairBlocks (a, d) *ᵥ pair x x' = pair (a *ᵥ x) (d *ᵥ x') := by
  ext ((i | i) | (i | i)) <;> simp [directSum_apply, pair, mulVec, dotProduct]

/-- The symplectic form of a product is the sum of the symplectic forms of the factors. -/
theorem bilinForm_neg_J_pair (x y : ι ⊕ ι → R) (x' y' : ι' ⊕ ι' → R) :
    bilinForm (-J _ ℤ) (pair x x') (pair y y') =
      bilinForm (-J ι ℤ) x y + bilinForm (-J ι' ℤ) x' y' := by
  simp [↓bilinForm_neg_J, pair, dotProduct, add_sub_add_comm]

/-- The projections `π`, `π'` satisfy `π† π + π'† π' = 1`, where `†` is the symplectic adjoint. -/
theorem symplecticAdjoint_proj_mul_proj_add : π† * π + π'† * π' = 1 := by
  simp only [symplecticAdjoint_symplecticComap]
  ext ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) <;>
    simp [symplecticComap, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem mul_symplecticComap_inl :
    a * (π).map ((↑) : ℤ → R) = (π).map ((↑) : ℤ → R) * pairBlocks (a, d) :=
  ext_iff_mulVec.2 fun z => by
    obtain ⟨x, y, rfl⟩ := exists_eq_pair z
    simp [← mulVec_mulVec]

theorem mul_symplecticComap_inr :
    d * (π').map ((↑) : ℤ → R) = (π').map ((↑) : ℤ → R) * pairBlocks (a, d) :=
  ext_iff_mulVec.2 fun z => by
    obtain ⟨x, y, rfl⟩ := exists_eq_pair z
    simp [← mulVec_mulVec]

end Blocks

/-! ### The product and its theta functions -/

variable [Fintype ι] [Fintype ι'] (τ : SiegelSpace ι) (τ₁ : SiegelSpace ι')

/-- The block diagonal period matrix of the product of two tori. -/
noncomputable def prod : SiegelSpace (ι ⊕ ι') where
  val := fromBlocks τ.val 0 0 τ₁.val
  isSymm := τ.isSymm.fromBlocks transpose_zero τ₁.isSymm
  posDef_im := by
    simpa [fromBlocks_map] using τ.posDef_im.fromBlocks_zero τ₁.posDef_im

/-- A theta constant of a product, with any real characteristic, is the product of the corresponding
theta constants of the two factors. -/
theorem theta_pair (x : ι ⊕ ι → ℝ) (x₁ : ι' ⊕ ι' → ℝ) :
    (τ.prod τ₁).theta (pair x x₁) 0 = τ.theta x 0 * τ₁.theta x₁ 0 := by
  -- Multiply the two series. The exponent of a term is the sum of the exponents for the factors.
  rw [theta, theta, theta, ← (Equiv.sumArrowEquivProdArrow ι ι' ℤ).symm.tsum_eq,
    tsum_mul_tsum_of_summable_norm (τ.summable_thetaTerm x 0).norm
      (τ₁.summable_thetaTerm x₁ 0).norm]
  refine tsum_congr fun n => ?_
  simp only [thetaTerm, ← Complex.exp_add]
  congr 1
  simp [prod, pair, dotProduct, mulVec, Equiv.sumSumSumComm, Equiv.sumArrowEquivProdArrow]
  ring

/-- Each theta constant of level `M` of a product is the product of two theta constants of level `M`
of the factors. -/
theorem thetaNull_prod (M : ℕ) (c : ThetaChar (ι ⊕ ι') M) : (τ.prod τ₁).thetaNull M c =
    τ.thetaNull M (c ∘ Sum.map .inl .inl) * τ₁.thetaNull M (c ∘ Sum.map .inr .inr) := by
  rw [thetaNull, ← pair_comp_inl_comp_inr c.toReal, theta_pair]
  rfl

variable [DecidableEq ι] [DecidableEq ι']

/-- The complex coordinates of a pair of points are those of the two points. -/
theorem periodMap_pair (x : ι ⊕ ι → ℝ) (x₁ : ι' ⊕ ι' → ℝ) :
    (τ.prod τ₁).periodMap (pair x x₁) = Sum.elim (τ.periodMap x) (τ₁.periodMap x₁) := by
  ext (i | i) <;> simp [periodMap_apply, prod, pair, mulVec, dotProduct]

/-- The product formula for the theta functions with characteristics `c / M` in the unitary
normalisation, in which their absolute values are periodic. -/
theorem unitaryThetaVector_pair (M : ℕ) (x : ι ⊕ ι → ℝ) (x₁ : ι' ⊕ ι' → ℝ) (c : ThetaChar ι M)
    (c₁ : ThetaChar ι' M) : (τ.prod τ₁).unitaryThetaVector M (pair x x₁) (pair c c₁) =
      τ.unitaryThetaVector M x c * τ₁.unitaryThetaVector M x₁ c₁ := by
  -- A unitary theta function is a symplectic phase times a theta constant, and both factor.
  have real : ThetaChar.toReal (pair c c₁) = pair c.toReal c₁.toReal :=
    comp_pair (fun a : ZMod M => (a.val / M : ℝ)) c c₁
  simp only [unitaryThetaVector, real, unitaryTheta_eq_symplecticPhase_mul_theta, pair_add_pair,
    symplecticPhase, bilinForm_neg_J_pair, Complex.ofReal_add, mul_add, Complex.exp_add,
    theta_pair, mul_mul_mul_comm]

/-- The values of the theta basis at a pair of points are the products of those at the two points,
as in the Segre embedding. -/
theorem thetaBasis_pair (M : ℕ) (x : ι ⊕ ι → ℝ) (x₁ : ι' ⊕ ι' → ℝ) (c c₁) :
    (τ.prod τ₁).thetaBasis M (pair x x₁) (pair c c₁) =
      τ.thetaBasis M x c * τ₁.thetaBasis M x₁ c₁ := by
  simp only [thetaBasis, smul_pair, unitaryThetaVector_pair]

/-- The complex structure of a product is block diagonal, with those of the factors as blocks. -/
theorem complexStructure_prod :
    (τ.prod τ₁).complexStructure = pairBlocks (τ.complexStructure, τ₁.complexStructure) := by
  -- Through the period map both sides are multiplication by `i`.
  refine ext_iff_mulVec.2 fun z => (τ.prod τ₁).periodMap.injective ?_
  obtain ⟨x, x₁, rfl⟩ := exists_eq_pair z
  ext (i | i) <;> simp [periodMap_complexStructure_mulVec, periodMap_pair]

/-- The polarization form `J j` of a product is block diagonal, as `J` and the complex structure `j`
are. -/
theorem polarizationForm_prod : (τ.prod τ₁).polarizationForm =
    pairBlocks (τ.polarizationForm, τ₁.polarizationForm) := by
  simp [polarizationForm, complexStructure_prod, J_sum_eq_pairBlocks, ← map_mul]

variable {τ τ₁} {σ : ℂ ≃+* ℂ} {τ' : SiegelSpace ι} {τ₁' : SiegelSpace ι'}
  {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {u₁ : Matrix (ι' ⊕ ι') (ι' ⊕ ι') ProfiniteInt}

theorem isComplexTorusHom_fst :
    IsComplexTorusHom (τ.prod τ₁).complexStructure τ.complexStructure π := by
  rw [IsComplexTorusHom, complexStructure_prod, mul_symplecticComap_inl]

theorem isComplexTorusHom_snd :
    IsComplexTorusHom (τ.prod τ₁).complexStructure τ₁.complexStructure π' := by
  rw [IsComplexTorusHom, complexStructure_prod, mul_symplecticComap_inr]

/-- **Product of markings.** If `u` and `u₁` are markings of `σ`, their block diagonal matrix is a
marking between the products. -/
theorem IsMarking.prod (hu : IsMarking σ τ τ' u) (hu₁ : IsMarking σ τ₁ τ₁' u₁) :
    IsMarking σ (τ.prod τ₁) (τ'.prod τ₁') (pairBlocks (u, u₁)) := by
  -- The complex structures and the polarisation are block diagonal too.
  simp only [IsMarking, complexStructure_prod, J_sum_eq_pairBlocks, ← map_neg]
  exact (hu.fromBlocks hu₁).submatrix _

end SiegelSpace

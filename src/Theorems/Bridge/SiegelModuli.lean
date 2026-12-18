import Theorems.Bridge.PureShimura
import Lib.Hermitian.Siegel.Reduction

/-!
# Siegel space as a pure Shimura datum

The library presents Siegel space as the domain of the Lie algebra `𝔰𝔭(ℤ)` (`Siegel.datum`). This
file adds what is needed to recognise it in the terms of `Definitions.Shimura.Pure`: the
matrix of a period point, the dimension, the formula `(A τ + B) (C τ + D)⁻¹` for the action of
`(D -C; -B A)` in `Sp(ℤ)`, and that the image of `Sp(ℤ)` is arithmetic. In genus one the domain is
the upper half-plane, and `SL(2, ℤ)` maps onto the group, compatibly with the actions
(`toSymplectic`).
-/

open Matrix Siegel
open scoped MatrixGroups UpperHalfPlane

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Theorems.Bridge

/-! ### Any genus -/

variable (ι : Type) [Fintype ι] [DecidableEq ι]

variable {ι} in
/-- The Lie algebra `𝔰𝔭` is closed under `X ↦ -Xᵀ`. -/
theorem neg_transpose_mem_sp {R : Type} [CommRing R] {X : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (mem : X ∈ LieAlgebra.Symplectic.sp ι R) : -Xᵀ ∈ LieAlgebra.Symplectic.sp ι R := by
  have eq := congr(J ι R * $(mem_sp_iff.1 mem) * J ι R)
  simpa [mem_sp_iff, mul_assoc, J_squared, ← mul_assoc (J ι R) (J ι R), neg_eq_iff_eq_neg,
    eq_comm] using eq

/-- The coordinates on the Lie algebra `𝔰𝔭(ℚ)`. The matrices of the library act on the rows of
`(τ 1)`; here `X` is replaced by `-Xᵀ`, which acts on the columns of `(τ; 1)`. -/
def spEquiv : (Fin (spDim ι) → ℚ) ≃ₗ[ℚ] LieAlgebra.Symplectic.sp ι ℚ where
  toFun x := ⟨-(toMatrix x)ᵀ, neg_transpose_mem_sp (toMatrix_mem_sp x)⟩
  invFun A := ofMatrix (-A.1ᵀ)
  map_add' x y := Subtype.ext (by simp [add_comm])
  map_smul' c x := Subtype.ext (by simp)
  left_inv x := by simp
  right_inv A := Subtype.ext (by simp [toMatrix_ofMatrix (neg_transpose_mem_sp A.2), -map_neg])

theorem coe_spEquiv (x : Fin (spDim ι) → ℚ) : (spEquiv ι x).1 = -(toMatrix x)ᵀ := rfl

/-- The coordinates carry the bracket of the Lie lattice to the commutator of matrices. -/
theorem spEquiv_lie (x y : Fin (spDim ι) → ℚ) :
    spEquiv ι ((datum ι).ad ℚ x *ᵥ y) = ⁅spEquiv ι x, spEquiv ι y⁆ := by
  have bracket : toMatrix ((datum ι).ad ℚ x *ᵥ y) = ⁅toMatrix x, toMatrix y⁆ := toMatrix_lie x y
  ext : 1
  simp [coe_spEquiv, bracket, Ring.lie_def, -LieLattice.ad_mulVec]

variable {ι} in
/-- The matrix of the period point of `τ` acts on the columns of `(τ; 1)` by `i / 2`. -/
theorem spEquiv_periodPoint_mul (τ : SiegelSpace ι) :
    (∑ i, periodPoint τ i • (spEquiv ι (Pi.single i 1)).1.map ((↑) : ℚ → ℂ)) *
      fromRows τ.val (1 : Matrix ι ι ℂ) = (Complex.I / 2) • fromRows τ.val 1 := by
  have matrix : ∑ i, periodPoint τ i • (spEquiv ι (Pi.single i 1)).1.map ((↑) : ℚ → ℂ) =
      -((toMatrix (periodPoint τ)).map Complex.ofReal)ᵀ := by
    ext a b
    simp [coe_spEquiv, toMatrix_eq_sum, Matrix.sum_apply, Pi.single_apply]
  have eigen : (τ.complexStructure.map Complex.ofReal)ᵀ * fromRows τ.val (1 : Matrix ι ι ℂ) =
      Complex.I • fromRows τ.val 1 := by
    simpa [SiegelSpace.bigPeriodMatrix, transpose_fromCols, τ.isSymm.eq] using
      congrArg transpose τ.bigPeriodMatrix_mul_complexStructure
  have half : -((toMatrix (periodPoint τ)).map Complex.ofReal)ᵀ =
      (2⁻¹ : ℂ) • (τ.complexStructure.map Complex.ofReal)ᵀ := by
    ext a b
    simp [toMatrix_periodPoint]
  rw [matrix, half, Matrix.smul_mul, eigen, smul_smul, inv_mul_eq_div]

/-- The matrices `(A B; B -A)` with symmetric blocks. They form the tangent space of the domain at
its base point. -/
def tangentMatrix : (Sym2 ι → ℝ) × (Sym2 ι → ℝ) →ₗ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ where
  toFun p := fromBlocks (ofSym2 p.1) (ofSym2 p.2) (ofSym2 p.2) (-ofSym2 p.1)
  map_add' p q := by ext (i | i) (j | j) <;> simp [add_comm]
  map_smul' c p := by ext (i | i) (j | j) <;> simp

/-- The domain of `𝔰𝔭` in genus `g` has complex dimension `g (g + 1) / 2`. -/
theorem dim_datum : (datum ι).dim = Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  -- The base point is `J / 2`, and the commutators with `J` are the matrices `(A B; B -A)`.
  have bracket (x) : toMatrix ((datum ι).ad ℝ (datum ι).base *ᵥ x) =
      ⁅(2⁻¹ : ℝ) • J ι ℝ, toMatrix x⁆ := by
    refine (toMatrix_lie (periodPoint (.imDiagonal 1)) x).trans ?_
    rw [toMatrix_periodPoint, complexStructure_imDiagonal_one, neg_smul_neg]
  have range : ((datum ι).ad ℝ (datum ι).base).mulVecLin.range.map toMatrix =
      (tangentMatrix ι).range := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      let s := x ∘ Fintype.equivFin _
      refine ⟨(fun p ↦ (s (p.map .inr) - s (p.map .inl)) / 2, Sym2.lift
        ⟨fun i j ↦ -(s s(.inl i, .inr j) + s s(.inl j, .inr i)) / 2, by simp [add_comm]⟩), ?_⟩
      rw [mulVecLin_apply, bracket, show toMatrix x = J ι ℝ * ofSym2 s from rfl]
      ext (i | i) (j | j) <;>
        simp [tangentMatrix, Ring.lie_def, J, Matrix.mul_apply, Matrix.one_apply,
          Sym2.eq_swap (a := Sum.inr _) (b := Sum.inl _)] <;> ring
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      have mem : tangentMatrix ι (b, -a) ∈ LieAlgebra.Symplectic.sp ι ℝ := by
        simp [mem_sp_iff, tangentMatrix, J, fromBlocks_transpose, fromBlocks_multiply,
          fromBlocks_neg, (isSymm_ofSym2 _).eq]
      refine ⟨_, ⟨ofMatrix (tangentMatrix ι (b, -a)), rfl⟩, ?_⟩
      rw [mulVecLin_apply, bracket, toMatrix_ofMatrix mem]
      ext (i | i) (j | j) <;>
        simp [tangentMatrix, Ring.lie_def, J, Matrix.mul_apply, Matrix.one_apply] <;> ring
  have injective : Function.Injective (tangentMatrix ι) := fun p q eq ↦
    have blocks := fromBlocks_inj.1 eq
    Prod.ext (ofSym2_injective blocks.1) (ofSym2_injective blocks.2.1)
  have rank : ((datum ι).ad ℝ (datum ι).base).rank = 2 * Fintype.card (Sym2 ι) := by
    rw [Matrix.rank, (Submodule.equivMapOfInjective _ toMatrix_injective _).finrank_eq, range,
      LinearMap.finrank_range_of_inj injective]
    simp [two_mul]
  simp [HermitianDatum.dim, rank, Sym2.card, Nat.choose_two_right, mul_comm]

/-- Siegel space is homeomorphic to the domain of `𝔰𝔭`. -/
def periodHomeomorph : SiegelSpace ι ≃ₜ (datum ι).domain :=
  isEmbedding_periodPoint.toHomeomorph.trans (.setCongr range_periodPoint)

/-- Siegel space as a subspace of the complex matrices. -/
def siegelHomeomorph :
    {τ : Matrix ι ι ℂ // τ.IsSymm ∧ (τ.map Complex.im).PosDef} ≃ₜ SiegelSpace ι where
  toFun τ := ⟨τ.1, τ.2.1, τ.2.2⟩
  invFun τ := ⟨τ.val, τ.isSymm, τ.posDef_im⟩
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := SiegelSpace.continuous_val.subtype_mk _

/-- The adjoint action of `Sp(ℤ)` on the coordinates of `𝔰𝔭(ℤ)`. -/
def adjointAction : symplecticGroup ι ℤ →* GL (Fin (spDim ι)) ℤ :=
  (datum ι).aut.subtype.comp symplecticAut

theorem range_adjointAction_le : (adjointAction ι).range ≤ (datum ι).aut := by
  rintro _ ⟨γ, rfl⟩
  exact (symplecticAut γ).2

/-- The image of `Sp(ℤ)` has finite index among the integral automorphisms. -/
theorem isArithmetic_range_adjointAction : (datum ι).IsArithmetic (adjointAction ι).range := by
  -- The library bounds the index of the image of a subgroup of `Sp(ℤ)`.
  have : ((thetaNullStabilizer ι 1).map symplecticAut).FiniteIndex :=
    ⟨Nat.ne_of_gt (index_map_thetaNullStabilizer Size.absorbs_id
      (le_self_add.trans Size.𝒮.strictMono.le_apply)
      (le_add_self.trans Size.𝒮.strictMono.le_apply)).1⟩
  have : (symplecticAut (ι := ι)).range.FiniteIndex :=
    Subgroup.finiteIndex_of_le ((thetaNullStabilizer ι 1).map_le_range _)
  refine ⟨range_adjointAction_le ι, ?_⟩
  rwa [Subgroup.isFiniteRelIndex_iff_finiteIndex, adjointAction, MonoidHom.range_comp,
    Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]

variable {ι}

/-- The action of `Sp(ℤ)` on Siegel space, in which `(D -C; -B A)` takes `τ` to
`(A τ + B) (C τ + D)⁻¹`. -/
theorem val_smul {γ : symplecticGroup ι ℤ} {A B C D : Matrix ι ι ℂ}
    (blocks : γ.1.map (↑) = fromBlocks D (-C) (-B) A) (τ : SiegelSpace ι) :
    (γ • τ).val = (A * τ.val + B) * (C * τ.val + D)⁻¹ := by
  -- The period matrices satisfy `(γτ 1) γ = R (τ 1)` for some `R`, which is invertible.
  have periods := τ.bigPeriodMatrix_smul γ
  have cast : (γ.1.map (algebraMap ℤ ℝ)).map Complex.ofReal = fromBlocks D (-C) (-B) A := blocks
  rw [cast] at periods
  simp only [SiegelSpace.bigPeriodMatrix, fromCols_mul_fromBlocks, mul_fromCols, fromCols_ext_iff,
    Matrix.mul_one, Matrix.one_mul] at periods
  have law : (γ • τ).val * (C * τ.val + D) = A * τ.val + B := by
    have eq := periods.1
    rw [← periods.2] at eq
    linear_combination (norm := noncomm_ring) eq
  -- The symplectic relations give `(Aᵀ - Cᵀ γτ) (C τ + D) = 1`.
  have mem : fromBlocks D (-C) (-B) A ∈ symplecticGroup ι ℂ :=
    blocks ▸ SymplecticGroup.map_mem γ.2 (Int.castRingHom ℂ)
  have relations := SymplecticGroup.mem_iff'.1 mem
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj] at relations
  obtain ⟨-, -, lower, diagonal⟩ := relations
  have inverse : (Aᵀ - Cᵀ * (γ • τ).val) * (C * τ.val + D) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, law]
    simp only [transpose_neg] at lower diagonal
    linear_combination (norm := noncomm_ring) lower - diagonal * τ.val
  rw [← law, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_det_of_left_inverse inverse),
    Matrix.mul_one]

/-- The adjoint action takes the period point of `τ` to that of `γ τ`. -/
theorem adjointAction_periodHomeomorph (γ : symplecticGroup ι ℤ) (τ : SiegelSpace ι) :
    adjointAction ι γ • (periodHomeomorph ι τ).1 = periodHomeomorph ι (γ • τ) :=
  symplecticAut_smul_periodPoint γ τ

/-- On period matrices, `(D -C; -B A)` acts on the domain by `τ ↦ (A τ + B) (C τ + D)⁻¹`. -/
theorem adjointAction_eq_iff {γ : symplecticGroup ι ℤ} {A B C D : Matrix ι ι ℂ}
    (blocks : γ.1.map (↑) = fromBlocks D (-C) (-B) A) (τ τ' : SiegelSpace ι) :
    adjointAction ι γ • (periodHomeomorph ι τ).1 = periodHomeomorph ι τ' ↔
      τ'.val = (A * τ.val + B) * (C * τ.val + D)⁻¹ := by
  rw [adjointAction_periodHomeomorph, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq, eq_comm,
    SiegelSpace.ext_iff, val_smul blocks]

/-- Conjugation by `J` takes `(A B; C D)` to `(D -C; -B A)`. -/
theorem map_conj_symJ {γ : symplecticGroup ι ℤ} {A B C D : Matrix ι ι ℂ}
    (blocks : γ.1.map (↑) = fromBlocks A B C D) :
    (MulAut.conj (SymplecticGroup.symJ ι ℤ) γ).1.map (↑) = fromBlocks D (-C) (-B) A := by
  have conj : (MulAut.conj (SymplecticGroup.symJ ι ℤ) γ).1 = J ι ℤ * γ.1 * -J ι ℤ := by
    simp [SymplecticGroup.coe_inv, J_squared]
  have cast : (J ι ℤ).map ((↑) : ℤ → ℂ) = J ι ℂ := map_J ι (Int.castRingHom ℂ)
  rw [conj, Matrix.map_mul_intCast, Matrix.map_mul_intCast, Matrix.map_neg _ Int.cast_neg, cast,
    blocks]
  simp [J, fromBlocks_multiply, fromBlocks_neg]

/-- In the coordinates `spEquiv`, the adjoint action of `J γ J⁻¹` is the conjugation by `γ`. -/
theorem spEquiv_adjointAction (γ : symplecticGroup ι ℤ) (x : Fin (spDim ι) → ℚ) :
    (spEquiv ι ((adjointAction ι (MulAut.conj (SymplecticGroup.symJ ι ℤ) γ)).1.map (↑) *ᵥ x)).1 =
      γ.1.map (↑) * (spEquiv ι x).1 * (γ.1.map ((↑) : ℤ → ℚ))⁻¹ := by
  -- The matrix `δ = J γ J⁻¹` is the inverse of the transpose of `γ`.
  set δ := MulAut.conj (SymplecticGroup.symJ ι ℤ) γ
  have transposed : δ.1ᵀ = γ⁻¹.1 := by simp [δ, SymplecticGroup.coe_inv, J_squared, mul_assoc]
  have inverse : (γ.1.map ((↑) : ℤ → ℚ)) * (δ.1.map (↑))ᵀ = 1 := by
    rw [← transpose_map, transposed, ← Matrix.map_mul_intCast, ← Submonoid.coe_mul]
    simp
  let δ' : symplecticGroup ι ℚ := ⟨δ.1.map (↑), SymplecticGroup.map_mem δ.2 (Int.castRingHom ℚ)⟩
  have cast : (adjointAction ι δ).1.map (↑) = conjMatrix δ'.1 :=
    conjMatrix_map (SymplecticGroup.isUnit δ) (Int.castRingHom ℚ)
  rw [coe_spEquiv, coe_spEquiv, cast, inv_eq_right_inv inverse, ← inv_eq_left_inv inverse,
    toMatrix_conjMatrix_mulVec (SymplecticGroup.isUnit δ') (symplecticGroup.similitude δ')]
  simp [δ', transpose_nonsing_inv, mul_assoc]

/-! ### Genus one -/

/-- The upper half-plane is Siegel space of genus one. -/
def upperHalfPlaneHomeomorph : ℍ ≃ₜ SiegelSpace Unit where
  toFun τ := ⟨diagonal fun _ ↦ τ, isSymm_diagonal _, by simp [τ.im_pos]⟩
  invFun τ := ⟨τ.val () (), τ.posDef_im.diag_pos⟩
  left_inv τ := by simp
  right_inv τ := by ext; simp
  continuous_toFun := continuous_induced_rng.2 <| .matrix_diagonal (by fun_prop)
  continuous_invFun := .upperHalfPlaneMk (SiegelSpace.continuous_val.matrix_elem _ _) _

/-- The homomorphism from `SL(2, ℤ)` onto the symplectic group of genus one. The matrix `(a b; c d)`
goes to `(d -c; -b a)`, which acts by the Möbius map of `(a b; c d)`. -/
def toSymplectic : SL(2, ℤ) →* symplecticGroup Unit ℤ where
  toFun γ := ⟨fromBlocks (diagonal fun _ ↦ γ 1 1) (diagonal fun _ ↦ -γ 1 0)
      (diagonal fun _ ↦ -γ 0 1) (diagonal fun _ ↦ γ 0 0), by
    have det : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := (det_fin_two _).symm.trans γ.2
    rw [SymplecticGroup.mem_iff]
    ext (i | i) (j | j) <;> simp [J, Matrix.mul_apply] <;> linarith⟩
  map_one' := by ext (i | i) (j | j) <;> simp
  map_mul' γ δ := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply] <;> ring

theorem toSymplectic_surjective : Function.Surjective toSymplectic := by
  intro ⟨g, hg⟩
  have det := congrFun₂ (SymplecticGroup.mem_iff.1 hg) (.inr ()) (.inl ())
  refine ⟨⟨!![g (.inr ()) (.inr ()), -g (.inr ()) (.inl ());
    -g (.inl ()) (.inr ()), g (.inl ()) (.inl ())], ?_⟩, ?_⟩
  · simpa [J, Matrix.mul_apply, sub_eq_add_neg] using det
  · ext (i | i) (j | j) <;> simp [toSymplectic]

theorem toSymplectic_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    toSymplectic γ • upperHalfPlaneHomeomorph τ = upperHalfPlaneHomeomorph (γ • τ) := by
  ext : 1
  rw [val_smul (A := diagonal fun _ ↦ γ 0 0) (B := diagonal fun _ ↦ γ 0 1)
    (C := diagonal fun _ ↦ γ 1 0) (D := diagonal fun _ ↦ γ 1 1)]
  · ext
    simp [upperHalfPlaneHomeomorph, UpperHalfPlane.coe_specialLinearGroup_apply, div_eq_mul_inv,
      -ModularGroup.sl_moeb]
  · ext (i | i) (j | j) <;> simp [toSymplectic]

/-- The complex structure of `τ = x + i y` is `(x 1; -|τ|² -x) / y`. -/
theorem complexStructure_upperHalfPlaneHomeomorph (τ : ℍ) :
    (upperHalfPlaneHomeomorph τ).complexStructure = τ.im⁻¹ •
      fromBlocks (diagonal fun _ ↦ τ.re) 1 (diagonal fun _ ↦ -(τ.re ^ 2 + τ.im ^ 2))
        (diagonal fun _ ↦ -τ.re) := by
  rw [SiegelSpace.complexStructure_eq_fromBlocks (X := diagonal fun _ ↦ τ.re)
    (Y := diagonal fun _ ↦ τ.im) _ (by simp [upperHalfPlaneHomeomorph])
    (by simp [upperHalfPlaneHomeomorph, SiegelSpace.imPart])]
  have := τ.im_ne_zero
  ext (i | i) (j | j) <;> simp <;> field

end Theorems.Bridge

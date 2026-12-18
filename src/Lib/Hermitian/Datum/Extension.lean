import Lib.Field.FiniteExtension.TraceDual
import Lib.LinearAlgebra.Aeval
import Lib.NumberField.House.IntegralBasis
import Lib.NumberField.Prime.PrescribedCompletions
import Lib.Lie.Lattice.BaseChange
import Lib.Padic.Ramification.Witt
import Lib.Lie.Root.SplitElement

/-!
# The Weil restriction of a hermitian datum extended to a totally real field

This file constructs the analogue of the Weil restriction `Res_{F/ℚ} G_F` of a Shimura datum. Here
`D` is a hermitian datum, a Lie algebra `𝔤` over `ℤ` of rank `n` with a hermitian symmetric domain
in `𝔤_ℝ`, and `F ⊂ ℂ` is a totally real number field. The Lie algebra
`𝔤 ⊗ F` over `ℚ` is again a datum (`WeilRestriction.datum`), and `x ↦ x ⊗ 1` is a morphism into it
(`isMorphism_diagonal`).

Everything is checked on components: `(𝔤 ⊗ F)_ℂ` is the product of copies of `𝔤_ℂ`, one for each
embedding of `F` (`evalAt_mulVec_sum`, `eq_of_eval_mulVec_eq`), and the Hodge form is the
sum over these copies (`hodgeForm_eq_sum`). The study of Galois images uses the extension to split
a torus over `ℚ_l`.
-/

open Matrix NumberField Module

noncomputable section

/-- The maximal totally real subfield of a number field in `ℂ` is a number field. -/
instance (K : IntermediateField ℚ ℂ) [NumberField K] : NumberField ↥(K ⊓ Complex.totallyReal) :=
  IntermediateField.numberField_of_le inf_le_left

namespace HermitianDatum

variable {n : ℕ}

/-- The choice of a totally real number field `F ⊂ ℂ` for a *Weil restriction* of the datum `D`:
extend the scalars to `F` and view the Lie algebra `𝔤 ⊗ F` over `ℚ`. This is again a datum
(`WeilRestriction.datum`). -/
structure WeilRestriction (D : HermitianDatum n) where
  /-- The field to which the scalars of `𝔤` are extended. -/
  F : IntermediateField ℚ ℂ
  [numberField : NumberField F]
  /-- All conjugates of the numbers of `F` are real. -/
  le_totallyReal : F ≤ Complex.totallyReal

namespace WeilRestriction

attribute [instance] numberField

variable {D : HermitianDatum n} (E : D.WeilRestriction)

variable (φ φ' : E.F →+* ℂ) {K : Type} [Field K] (ψ : E.F →+* K)

/-- Every complex embedding of `F` is real. -/
theorem isReal : ComplexEmbedding.IsReal φ := by
  obtain ⟨σ, rfl⟩ := Complex.surjective_comp (algebraMap E.F ℂ) φ
  exact RingHom.ext fun z ↦ E.le_totallyReal z.2 σ

/-- A chosen `ℤ`-basis of the integers of `F` whose members have small conjugates. It gives the
coordinates on `𝔤 ⊗ F`. -/
def integralBasis : Basis (Fin (finrank ℚ E.F)) ℤ (𝓞 E.F) :=
  (exists_integral_basis_house_le E.F).choose

/-- If `F` has degree at most `σ.dim s` and discriminant at most `σ s`, for a rapidly increasing
sequence `σ` of bounds, then the conjugates of its integral basis are at most `σ (s + 10)`. -/
theorem house_integralBasis_le {σ s} (hF : E.F.IsSmallNumberField σ s) (a) :
    house (E.integralBasis a : E.F) ≤ σ (s + 10) :=
  ((exists_integral_basis_house_le E.F).choose_spec a).trans
    (by small [hF.finrank_le, hF.exp_logDegreeRootDiscr_le])

/-- The dimension `n [F : ℚ]` of `𝔤 ⊗ F` over `ℚ`. -/
abbrev lieDim : ℕ := n * finrank ℚ E.F

/-- The diagonal embedding `x ↦ x ⊗ 1` of `𝔤` in `𝔤 ⊗ F`, as a matrix over a ring `R`. Its column
`i` lists the coordinates of `eᵢ ⊗ 1`, which are integers. -/
def diagonal (R : Type) [CommRing R] : Matrix (Fin E.lieDim) (Fin n) R :=
  of fun p i ↦ (E.integralBasis.piFin n).repr (Pi.single i 1) p

/-- The chosen integral basis, regarded as a basis of `F` over `ℚ`. -/
abbrev ratBasis : Basis (Fin (finrank ℚ E.F)) ℚ E.F :=
  E.integralBasis.localizationLocalization ℚ (nonZeroDivisors ℤ) E.F

/-- The matrix of `x ⊗ a ↦ ψ(a) x`: the projection of `𝔤 ⊗ F` to its component at the embedding `ψ`
of `F`, which is a copy of `𝔤`. -/
def evalAt : Matrix (Fin n) (Fin E.lieDim) K :=
  (of (E.integralBasis.piFin n))ᵀ.map (ψ.comp (algebraMap (𝓞 E.F) E.F))

/-- The inclusion in `(𝔤 ⊗ F)_ℂ` of the copy of `𝔤_ℂ` indexed by the embedding `φ`. Its matrix is
given by the dual basis for the trace form. -/
def inclAt : Matrix (Fin E.lieDim) (Fin n) ℂ := of fun p i ↦ φ (E.ratBasis.traceDual.piFin n p i)

/-- The projection to the component indexed by the restriction to `F` of an automorphism `σ` of
`ℂ`. By default `σ = 1`, which gives the first component, that of the given inclusion `F ⊂ ℂ`. -/
abbrev eval (σ : ℂ ≃+* ℂ := 1) : Matrix (Fin n) (Fin E.lieDim) ℂ :=
  E.evalAt (.comp σ (algebraMap E.F ℂ))

/-- The inclusion of the component indexed by the restriction to `F` of an automorphism `σ` of
`ℂ`. By default `σ = 1`, which gives the first component. -/
abbrev incl (σ : ℂ ≃+* ℂ := 1) : Matrix (Fin E.lieDim) (Fin n) ℂ :=
  E.inclAt (.comp σ (algebraMap E.F ℂ))

/-- The *component* at `σ` of a vector of `(𝔤 ⊗ F)_K`, where `κ` embeds the field `K` in `ℂ`: its
image in the copy of `𝔤_ℂ` indexed by the embedding `σ|F`. It is semilinear along `κ`. -/
def component (κ : K →+* ℂ) (σ : ℂ ≃+* ℂ) : (Fin E.lieDim → K) →ₛₗ[κ] Fin n → ℂ :=
  (E.eval σ).mulVecLin.comp (κ.compLeftₛₗ _)

theorem component_apply (κ : K →+* ℂ) (σ x) :
    E.component κ σ x = E.eval σ *ᵥ κ ∘ x := rfl

/-- The projection to the component of `φ`, as a real matrix; this is possible as `F` is totally
real. -/
abbrev realEvalAt : Matrix (Fin n) (Fin E.lieDim) ℝ := E.evalAt (E.isReal φ).embedding

/-- The image `y ⊗ 1` of a real vector `y` under the diagonal embedding. -/
abbrev diagonalPoint (y : Fin n → ℝ) : Fin E.lieDim → ℝ := E.diagonal ℝ *ᵥ y

/-! ### The components -/

theorem map_realEvalAt : (E.realEvalAt φ).map Complex.ofRealHom = E.evalAt φ := by
  ext
  simp [evalAt]

/-- The projection at `ψ` takes the basis vector `eᵢ ⊗ bₐ` to `ψ(bₐ) eᵢ`. -/
theorem evalAt_apply (i p) :
    E.evalAt ψ i p = if i = p.divNat then ψ (E.integralBasis p.modNat) else 0 := by
  split_ifs <;> simp [evalAt, Basis.piFin_apply, *]

/-- The entry `i` of a component of `x` is read from the coordinates `(i, a)` of `x`. -/
theorem sum_evalAt_mul (x : Fin E.lieDim → K) (i : Fin n) :
    ∑ p, E.evalAt ψ i p * x p = ∑ a, ψ (E.ratBasis a) * x (finProdFinEquiv (i, a)) := by
  simp [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, evalAt_apply]

open Classical in
/-- The inclusion of the component of `φ'` followed by the projection to that of `φ` is the identity
if `φ = φ'`, and zero otherwise. -/
theorem evalAt_mul_inclAt_eq_ite : E.evalAt φ * E.inclAt φ' = if φ = φ' then 1 else 0 := by
  have scalar : E.evalAt φ * E.inclAt φ' =
      (∑ a, φ (E.ratBasis a) * φ' (E.ratBasis.traceDual a)) • 1 := by
    ext i j
    rw [Matrix.mul_apply, sum_evalAt_mul]
    simp [inclAt, Basis.piFin_apply, Matrix.one_apply, apply_ite φ', eq_comm]
  -- A basis and its trace-dual basis have inverse matrices of conjugates.
  rw [scalar, E.ratBasis.sum_apply_mul_apply_traceDual, ite_smul, one_smul, zero_smul]

@[simp] theorem evalAt_mul_inclAt : E.evalAt φ * E.inclAt φ = 1 := by
  simp [evalAt_mul_inclAt_eq_ite]

/-- Every family `A` of vectors of `𝔤_ℂ` is the family of components of a vector of `(𝔤 ⊗ F)_ℂ`. -/
theorem evalAt_mulVec_sum (A : (E.F →+* ℂ) → Fin n → ℂ) :
    E.evalAt φ *ᵥ ∑ φ', E.inclAt φ' *ᵥ A φ' = A φ := by
  classical
  simp [mulVec_sum, evalAt_mul_inclAt_eq_ite, apply_ite mulVec, ite_apply]

/-- A vector of `(𝔤 ⊗ F)_ℂ` is determined by its components. -/
theorem eq_of_eval_mulVec_eq {x z : Fin E.lieDim → ℂ}
    (eq : ∀ σ, E.eval σ *ᵥ x = E.eval σ *ᵥ z) : x = z := by
  -- The map to the product of the components is onto, and the dimensions agree.
  let f := LinearMap.pi fun φ : E.F →+* ℂ ↦ (E.evalAt φ).mulVecLin
  have onto : Function.Surjective f := fun A ↦ ⟨_, funext (E.evalAt_mulVec_sum · A)⟩
  have dim_eq : finrank ℂ (Fin E.lieDim → ℂ) = finrank ℂ ((E.F →+* ℂ) → Fin n → ℂ) := by
    simp [finrank_pi_fintype, Embeddings.card, mul_comm]
  exact (f.injective_iff_surjective_of_finrank_eq_finrank dim_eq).2 onto
    (funext ((Complex.surjective_comp _).forall.2 eq))

/-- Let `κ` embed the field `K` in `ℂ`. A vector of `(𝔤 ⊗ F)_K` is zero if and only if all its
complex components are zero. -/
theorem eq_zero_iff (κ : K →+* ℂ) {x : Fin E.lieDim → K} :
    x = 0 ↔ ∀ σ, E.component κ σ x = 0 :=
  ⟨by simp +contextual,
    fun zero ↦ κ.injective.comp_left (E.eq_of_eval_mulVec_eq (by simpa))⟩

/-- Two linear maps into `(𝔤 ⊗ F)_K` are equal if their projections to all complex components are
equal. -/
theorem ext_eval (κ : K →+* ℂ) {ι : Type} {X Y : Matrix (Fin E.lieDim) ι K}
    (eq : ∀ σ, E.eval σ * X.map κ = E.eval σ * Y.map κ) : X = Y :=
  map_injective κ.injective <|
    ext_col fun k ↦ E.eq_of_eval_mulVec_eq fun σ ↦ congrArg (·.col k) (eq σ)

/-- Every vector of `(𝔤 ⊗ F)_ℂ` is the sum of its components at the embeddings of `F`. -/
theorem sum_inclAt_mul_evalAt : ∑ φ : E.F →+* ℂ, E.inclAt φ * E.evalAt φ = 1 :=
  ext_iff_mulVec.2 fun x ↦ E.eq_of_eval_mulVec_eq fun σ ↦ by
    simp only [sum_mulVec, ← mulVec_mulVec, evalAt_mulVec_sum, one_mulVec]

/-- The trace of a map of `(𝔤 ⊗ F)_ℂ` is the sum of the traces of its diagonal blocks. -/
theorem trace_eq_sum (Θ : Matrix (Fin E.lieDim) (Fin E.lieDim) ℂ) :
    trace Θ = ∑ φ, trace (E.evalAt φ * Θ * E.inclAt φ) := by
  simp only [trace_mul_cycle _ Θ, ← trace_sum, ← Finset.sum_mul, sum_inclAt_mul_evalAt, one_mul]

/-- If the projection to each component `φ` carries `Θ` to `θ φ`, then `Θ` restricts to `θ φ` on
that component. -/
theorem mul_inclAt {Θ : Matrix (Fin E.lieDim) (Fin E.lieDim) ℂ}
    {θ : (E.F →+* ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (acts : ∀ φ, E.evalAt φ * Θ = θ φ * E.evalAt φ) : Θ * E.inclAt φ = E.inclAt φ * θ φ :=
  calc _ = ∑ ψ, E.inclAt ψ * (E.evalAt ψ * Θ) * E.inclAt φ := by
        simp [← Matrix.mul_assoc, ← Matrix.sum_mul, sum_inclAt_mul_evalAt]
    _ = _ := by classical simp [acts, Matrix.mul_assoc, evalAt_mul_inclAt_eq_ite, apply_ite]

/-- A vector `x` with coordinates in `F` defines a rational vector of `𝔤 ⊗ F` whose component at
every embedding `ψ` is `ψ(x)`. -/
theorem exists_evalAt_mulVec_eq (x : Fin n → E.F) : ∃ a : Fin E.lieDim → ℚ,
    ∀ {K : Type} [Field K] [CharZero K] (ψ : E.F →+* K), E.evalAt ψ *ᵥ (↑) ∘ a = ψ ∘ x := by
  refine ⟨(E.ratBasis.piFin n).repr x, fun ψ ↦ funext fun i ↦ ?_⟩
  calc _ = ψ (∑ a, E.ratBasis.repr (x i) a • E.ratBasis a) := by
        simp [mulVec, dotProduct, sum_evalAt_mul, Basis.piFin_repr, Rat.smul_def, mul_comm (ψ _),
          -Basis.sum_repr]
    _ = ψ (x i) := by rw [Basis.sum_repr]

/-- The diagonal embedding commutes with a change `κ` of the ring of coefficients. -/
@[simp] theorem map_diagonal {R S : Type} [CommRing R] [CommRing S] (κ : R →+* S) :
    (E.diagonal R).map κ = E.diagonal S := by
  ext
  simp [diagonal]

@[simp] theorem map_intCast_diagonal : (E.diagonal ℤ).map (↑) = E.diagonal K :=
  E.map_diagonal (Int.castRingHom K)

@[simp] theorem map_ratCast_diagonal [CharZero K] : (E.diagonal ℚ).map (↑) = E.diagonal K :=
  E.map_diagonal (Rat.castHom K)

/-- Every component of the diagonal embedding is the identity. -/
@[simp] theorem evalAt_mul_diagonal : E.evalAt ψ * E.diagonal K = 1 := by
  -- The columns of the diagonal embedding are the coordinates of the standard basis of `𝓞_Fⁿ`. So
  -- the identity holds over `𝓞_F`, and we apply `ψ` to it.
  let B := E.integralBasis.piFin n
  have integral : (of B)ᵀ * E.diagonal (𝓞 E.F) = 1 :=
    ext_col fun j ↦ (B.mulVec_repr (Pi.single j 1)).trans (col_diagonal 1 j).symm
  calc _ = ((of B)ᵀ * E.diagonal (𝓞 E.F)).map (ψ.comp (algebraMap _ E.F)) := by
        rw [Matrix.map_mul, map_diagonal, evalAt]
    _ = 1 := by rw [integral, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Every component of the diagonal image of `x` is `x`, after the scalars are embedded in `ℂ` by
`κ`. -/
theorem component_diagonal_mulVec (κ : K →+* ℂ) (σ) (x : Fin n → K) :
    E.component κ σ (E.diagonal K *ᵥ x) = κ ∘ x := by
  simp [component_apply, RingHom.comp_mulVec]

/-- The diagonal embedding of `𝔤` in `𝔤 ⊗ F` is injective. -/
theorem injective_diagonal : (E.diagonal ℚ).mulVec.Injective :=
  fun _ _ eq ↦ (Rat.castHom ℂ).injective.comp_left <| by
    simpa only [component_diagonal_mulVec] using congr(E.component (Rat.castHom ℂ) 1 $eq)

/-! ### The bracket and the Hodge norm -/

/-- The projection to a component is a Lie homomorphism from `𝔤 ⊗ F` to `𝔤`. -/
theorem isHom_baseChange : (D.baseChange E.integralBasis).IsHom D.toLieLattice (E.evalAt ψ) :=
  (D.isHom_baseChange E.integralBasis).map _

/-- If an integer polynomial `P` vanishes at `ad` of every complex component of `h`, then
`P(ad h) = 0`. -/
theorem aeval_ad_eq_zero (κ : K →+* ℂ) {h : Fin E.lieDim → K} {P : Polynomial ℤ}
    (zero : ∀ σ, P.aeval (D.ad ℂ (E.component κ σ h)) = 0) :
    P.aeval ((D.baseChange E.integralBasis).ad K h) = 0 := by
  -- The projection to the component `σ` intertwines `ad h` with `ad` of the component of `h`, so
  -- it intertwines the values of `P`.
  set A := (D.baseChange E.integralBasis).ad K h
  refine E.ext_eval κ fun σ ↦ ?_
  have intertwines : D.ad ℂ (E.component κ σ h) * E.eval σ = E.eval σ * A.map κ := by
    rw [LieLattice.map_ad, E.isHom_baseChange _ _, component_apply]
  have map_eq : (P.aeval A).map κ = P.aeval (A.map κ) :=
    (P.aeval_algHom_apply κ.toIntAlgHom.mapMatrix A).symm
  simp [map_eq, ← aeval_intertwine intertwines, zero]

/-- Each component is a direct factor of `(𝔤 ⊗ F)_ℂ`. -/
theorem isDirectFactor_evalAt :
    (D.baseChange E.integralBasis).IsDirectFactor D.toLieLattice (E.evalAt φ) (E.inclAt φ) :=
  .of_ad_mul (E.isHom_baseChange φ) (E.evalAt_mul_inclAt φ)
    fun x ↦ by rw [E.mul_inclAt φ (E.isHom_baseChange · x)]

/-- The Killing form of `𝔤 ⊗ F` is the sum of the Killing forms of the components. -/
theorem killing_eq_sum (a b : Fin E.lieDim → ℝ) :
    a ⬝ᵥ (D.baseChange E.integralBasis).killing ℝ *ᵥ b =
      ∑ φ, E.realEvalAt φ *ᵥ a ⬝ᵥ D.killing ℝ *ᵥ E.realEvalAt φ *ᵥ b := by
  -- Over `ℂ` the trace of `ad a ad b` is the sum of the traces of its diagonal blocks.
  set L := D.baseChange E.integralBasis
  have block (φ) (a b : _ → ℂ) : E.evalAt φ * (L.ad ℂ a * L.ad ℂ b) * E.inclAt φ =
      D.ad ℂ (E.evalAt φ *ᵥ a) * D.ad ℂ (E.evalAt φ *ᵥ b) := by
    rw [← Matrix.mul_assoc, E.isHom_baseChange, Matrix.mul_assoc _ (E.evalAt φ), E.isHom_baseChange]
    simp [Matrix.mul_assoc]
  apply Complex.ofRealHom.injective
  simp only [map_sum, LieLattice.map_dotProduct_killing_mulVec, RingHom.comp_mulVec, map_realEvalAt,
    LieLattice.dotProduct_killing_mulVec_eq_trace (R := ℂ), trace_eq_sum, block]

/-- The Hodge form at the diagonal image of `x` is the sum, over the components, of the Hodge form
at `x`. -/
theorem hodgeForm_eq_sum (x : Fin n → ℝ) (a b : Fin E.lieDim → ℝ) :
    a ⬝ᵥ (D.baseChange E.integralBasis).hodgeForm (E.diagonalPoint x) *ᵥ b =
      ∑ φ, E.realEvalAt φ *ᵥ a ⬝ᵥ D.hodgeForm x *ᵥ E.realEvalAt φ *ᵥ b := by
  -- The Hodge form is `-B(a, b + 2 [x, [x, b]])`. The Killing form `B` is a sum over the
  -- components, and on each of them `x ⊗ 1` acts as `x`.
  set L := D.baseChange E.integralBasis
  have bracket (φ v) : E.realEvalAt φ *ᵥ ⁅E.diagonalPoint x, v⁆ = ⁅x, E.realEvalAt φ *ᵥ v⁆ := by
    simp [(E.isHom_baseChange _).mulVec_lie]
  rw [L.dotProduct_hodgeForm_mulVec, killing_eq_sum]
  simp only [D.dotProduct_hodgeForm_mulVec, mulVec_add (E.realEvalAt _),
    mulVec_smul (E.realEvalAt _), bracket, Finset.sum_neg_distrib]

/-- No component of `a` is longer at `x` than `a` is at the diagonal image of `x`. -/
theorem hodgeNormSq_realEvalAt_mulVec_le {x} (hx : x ∈ D.domain) (a : Fin E.lieDim → ℝ) :
    D.hodgeNormSq x (E.realEvalAt φ *ᵥ a) ≤
      (D.baseChange E.integralBasis).hodgeNormSq (E.diagonalPoint x) a :=
  (Finset.single_le_sum (fun ψ _ ↦ hodgeNormSq_nonneg hx (E.realEvalAt ψ *ᵥ a))
    (Finset.mem_univ φ)).trans_eq (E.hodgeForm_eq_sum x a a).symm

/-- The extended datum: the Lie algebra `𝔤 ⊗ F` over `ℚ` with the lattice `𝔤 ⊗ 𝓞 F`, based at the
diagonal image of the base point. It corresponds to the Weil restriction from `F` to `ℚ`. -/
instance datum : HermitianDatum E.lieDim where
  toLieLattice := D.baseChange E.integralBasis
  base := E.diagonalPoint D.base
  base_mem := by
    have cube := E.aeval_ad_eq_zero Complex.ofRealHom (h := E.diagonalPoint D.base)
        (P := .X ^ 3 + .X) fun σ ↦ by
      simp [component_diagonal_mulVec, ← D.map_ad, ← Matrix.map_pow, D.base_mem.1, Matrix.map_neg]
    refine ⟨by simpa [add_eq_zero_iff_eq_neg] using cube,
      .of_dotProduct_mulVec_pos (LieLattice.isSymm_hodgeForm ..) fun a ne ↦ ?_⟩
    -- Some component of `a` is not zero.
    obtain ⟨φ, ne⟩ : ∃ φ, E.realEvalAt φ *ᵥ a ≠ 0 := by
      contrapose! ne
      exact (E.eq_zero_iff Complex.ofRealHom).2 fun σ ↦ by
        simp [component_apply, eval, ← map_realEvalAt, ← RingHom.comp_mulVec, ne]
    exact (D.base_mem.2.dotProduct_mulVec_pos ne).trans_le
      (E.hodgeNormSq_realEvalAt_mulVec_le φ base_mem_domain a)

/-- The projection to a component is a homomorphism of Lie algebras. -/
theorem isHom_evalAt : E.datum.IsHom D.toLieLattice (E.evalAt ψ) := E.isHom_baseChange ψ

/-- A linear map into `𝔤 ⊗ F` is a Lie homomorphism if all its complex components are. -/
theorem isHom_of_evalAt {m : ℕ} {L : LieLattice m} {α : Matrix (Fin E.lieDim) (Fin m) K}
    (κ : K →+* ℂ)
    (hom : ∀ σ, L.IsHom D.toLieLattice (E.eval σ * α.map κ)) : L.IsHom E.datum.toLieLattice α :=
  fun x ↦ E.ext_eval κ fun σ ↦ by
    simp only [Matrix.map_mul, LieLattice.map_ad, ← Matrix.mul_assoc, hom σ _, E.isHom_evalAt _ _,
      RingHom.comp_mulVec, mulVec_mulVec]

variable (K) in
theorem isHom_diagonal [CharZero K] : D.IsHom E.datum.toLieLattice (E.diagonal K) := by
  simpa using (E.isHom_of_evalAt (α := E.diagonal ℚ) (Rat.castHom ℂ)
    (by simp [LieLattice.IsHom])).map (Rat.castHom K)

/-- The diagonal embedding is a morphism of data. -/
theorem isMorphism_diagonal : D.IsMorphism E.datum (E.diagonal ℝ) :=
  (E.isHom_diagonal ℝ).isMorphism base_mem_domain E.datum.base_mem_domain

/-- The diagonal embedding maps the domain of `D` into the extended domain. -/
theorem mapsTo_diagonal : Set.MapsTo (E.diagonal ℝ).mulVec D.domain E.datum.domain :=
  E.isMorphism_diagonal.mapsTo

theorem base_eq_diagonal_mulVec : E.datum.base = E.diagonal ℝ *ᵥ D.base := rfl

/-- The component of a bracket is the bracket of the components. -/
theorem component_lie (κ : K →+* ℂ) (σ) (x z : Fin E.lieDim → K) :
    E.component κ σ ⁅x, z⁆ = ⁅E.component κ σ x, E.component κ σ z⁆ := by
  simp only [component_apply, E.datum.comp_lie, (E.isHom_evalAt _).mulVec_lie]

/-- Two vectors commute if and only if their complex components do. -/
theorem lie_eq_zero_iff (κ : K →+* ℂ) {x z : Fin E.lieDim → K} : ⁅x, z⁆ = 0 ↔
    ∀ σ, ⁅E.component κ σ x, E.component κ σ z⁆ = 0 := by
  simp only [E.eq_zero_iff κ, component_lie]

/-- The centraliser of `𝔤 ⊗ 1` in `𝔤 ⊗ F` is zero. -/
theorem centralizer_range_diagonal_eq_bot :
    (E.diagonal ℚ).mulVecLin.range.centralizer = ⊥ := by
  -- Let `z` commute with `𝔤 ⊗ 1`. Each component of `z` commutes with the basis of `𝔤`, so it is
  -- zero.
  refine eq_bot_iff.2 fun z hz ↦ (E.eq_zero_iff (Rat.castHom ℂ)).2 fun σ ↦
    D.isKilling.ad_injective ℂ (ext_col fun j ↦ ?_)
  have commute : ⁅E.component (Rat.castHom ℂ) σ z, Rat.castHom ℂ ∘ Pi.single j 1⁆ = 0 := by
    rw [← E.component_diagonal_mulVec _ σ]
    exact (E.lie_eq_zero_iff _).1 (hz _ ⟨_, rfl⟩) σ
  simpa [← ad_mulVec, Function.comp_def, Pi.apply_single (fun _ ↦ ((↑) : ℚ → ℂ))] using commute

/-- If `ad` of every complex component of `h` is diagonalisable with integer eigenvalues in `S`,
then so is `ad h`. -/
theorem isGradingElement (κ : K →+* ℂ) {h : Fin E.lieDim → K} {S : Set ℤ}
    (grading : ∀ σ, D.IsGradingElement (E.component κ σ h) S) :
    E.datum.IsGradingElement h S := by
  -- Over `ℂ` a vector is the sum of its components, and their inclusions keep the degrees.
  refine (E.datum.isGradingElement_comp_iff κ).1 (top_unique fun x _ ↦ ?_)
  have sum : x = ∑ φ, E.inclAt φ *ᵥ E.evalAt φ *ᵥ x := by
    simp [← sum_mulVec, sum_inclAt_mul_evalAt]
  rw [sum]
  refine sum_mem fun φ _ ↦ ?_
  obtain ⟨σ, rfl⟩ := Complex.surjective_comp (algebraMap E.F ℂ) φ
  exact LieLattice.mulVec_mem_degrees ((E.isDirectFactor_evalAt _).ad_mul _).symm
    ((grading σ).mem_degrees _)

end WeilRestriction

end HermitianDatum

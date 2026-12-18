import Lib.Automorphic.Holomorphic.Slash
import Lib.Hermitian.Datum.ExtensionAut
import New.Period.JetConditions.HeckeValues

/-!
# Product charts on the domain of a Weil restriction

The auxiliary forms of the period bound live on the domain of a Weil restriction. Classically this
domain is a power of the base domain `𝒳`, as `ℍ ^ d` is for Hilbert modular forms. This file proves
only the form of that fact in coordinates: the domain has a chart whose coordinates are those of
`𝒳`, pulled back along the projections to the factors. `DiagonalJets` builds differential operators
on it from these coordinates.

Let `D` be a datum (`HermitianDatum`: a Lie algebra `𝔤` over `ℤ` with a base point of `𝒳`) and `E`
its Weil restriction from a totally real field `F`: the extension `𝔤 ⊗ F`, viewed over `ℚ`. Over `ℝ`
this is a sum of *copies* of `𝔤`, one for each embedding `i : F →+* ℂ`, all of which are real. The
matrix `evalAt i` (over `ℝ`, `realEvalAt i`) projects to the copy `i`, `inclAt i` includes it, and
`tensorOne _ β` is `β ⊗ 1`. A *chart* (`Chart`) is the Harish-Chandra coordinate at the base point
in a basis of `𝔭⁻`. In weight `w` the slash action is `φ ∣ β = J ^ w · (φ ∘ β)`, with `J` the
Jacobian determinant of `β`.

Main results: the fixed chart of `𝒳`, put on each copy, is a chart of the extended domain
(`nonempty_productChart`). Two facts on products of functions of one copy each follow: `β ⊗ 1` acts
on them as `β` does on each factor, in the same weight (`slashHom_prod_pullbackProj`), and they
determine every differential operator at a point (`dual_apply_eq_zero_of_prod_pullbackProj`).

Reference: Pila, Shankar, Tsimerman, arXiv 2109.08788, §3 (the domain of a restriction of scalars is
a product over real places); rest routine.
-/

open Matrix Size
open scoped Classical

noncomputable section

namespace HermitianDatum.WeilRestriction

variable {n : ℕ} {D : HermitianDatum n} (E : D.WeilRestriction) (i : E.F →+* ℂ)
  {β : Matrix (Fin n) (Fin n) ℝ}

/-! ### Holomorphic functions -/

/-- The projection to a copy takes the base point of the extension to that of `D`. -/
theorem realEvalAt_mulVec_base : E.realEvalAt i *ᵥ E.datum.base = D.base := by
    simp [base_eq_diagonal_mulVec]

/-- The projection to a copy is a morphism from the extended datum to the base datum. -/
theorem isMorphism_realEvalAt : E.datum.IsMorphism D (E.realEvalAt i) :=
  (E.isHom_evalAt _).isMorphism base_mem_domain
    (by simpa [realEvalAt_mulVec_base] using base_mem_domain)

/-- The pull-back of holomorphic functions along the projection from the extended domain to the copy
of the base domain indexed by the embedding `i`. -/
def pullbackProj :
    D.holomorphic →ₐ[ℂ] E.datum.holomorphic := (E.isMorphism_realEvalAt i).pullback

/-- The restriction of holomorphic functions on the extended domain to the diagonal, the image of
the base domain under `x ↦ x ⊗ 1`. -/
def restrictDiagonal :
    E.datum.holomorphic →ₐ[ℂ] D.holomorphic :=
  E.isMorphism_diagonal.pullback

theorem restrictDiagonal_pullbackProj (φ : D.holomorphic) :
    E.restrictDiagonal (E.pullbackProj i φ) = φ := by
  ext y
  exact congrArg φ.1 (Subtype.ext (by simp))

/-- The automorphism `β ⊗ 1` acts as `β` on the functions of one copy. -/
theorem pullback_pullbackProj (hβ : D.IsRealAut β) (φ : D.holomorphic) :
    (E.isRealAut_tensorOne hβ).pullback (E.pullbackProj i φ) =
      E.pullbackProj i (hβ.pullback φ) := by
  ext y
  refine congrArg φ.1 (Subtype.ext ?_)
  simpa only [← mulVec_mulVec] using! congr($(E.evalAt_mul_tensorOne _ β) *ᵥ y.1)

/-! ### Product charts -/

/-- The fixed chart of the base domain. -/
local notation "𝐜" => fixedChart D

/-- A chart of the extended domain, a power of the base domain, that is the fixed chart `𝐜` of the
base domain on each copy. In it a partial derivative acts on one copy only. -/
structure ProductChart extends toExtendedChart : E.datum.Chart where
  /-- The coordinate `index (i, p)` is the coordinate `p` on the copy `i`. -/
  index : (E.F →+* ℂ) × Fin D.dim ≃ Fin E.datum.dim
  /-- The block `i` of the basis is the copy `i` of the basis of `𝐜`. -/
  col_eq : ∀ i p, basis.col (index (i, p)) = E.inclAt i *ᵥ 𝐜.basis.col p

/-- **Product charts exist**: the copies of the basis of `𝐜`, one for each embedding of `E.F`, are
the basis of a chart of the extended domain. -/
theorem nonempty_productChart : Nonempty E.ProductChart := by
  -- The copies of the basis are independent. The projection onto `𝔭⁻` acts on each copy as that
  -- of `D`, so they lie in `𝔭⁻`, and their number is its trace.
  let v (k : (E.F →+* ℂ) × Fin D.dim) := E.inclAt k.1 *ᵥ 𝐜.basis.col k.2
  have components (i k) : E.evalAt i *ᵥ v k = if i = k.1 then 𝐜.basis.col k.2 else 0 := by
    simp [v, evalAt_mul_inclAt_eq_ite, apply_ite mulVec, ite_apply]
  have independent : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.2 fun g zero ⟨i, p⟩ ↦ ?_
    refine Fintype.linearIndependent_iff.1 (mulVec_injective_iff.1 𝐜.injective) (g ⟨i, ·⟩) ?_ p
    simpa [mulVec_sum, mulVec_smul, components, Fintype.sum_prod_type]
      using congr(E.evalAt i *ᵥ $zero)
  -- Each projection `evalAt i` is a homomorphism that maps base point to base point.
  have acts (i : E.F →+* ℂ) :
      E.evalAt i * E.datum.projMinus E.datum.base = D.projMinus D.base * E.evalAt i := by
    refine (E.isHom_evalAt _).mul_hodgeProj ?_
    rw [← map_realEvalAt, ← E.realEvalAt_mulVec_base i]
    exact (LieLattice.hodgeCocharacter_mulVec ..).symm
  have mem (k) : v k ∈ E.datum.pMinus E.datum.base := by
    have fixed : D.projMinus D.base *ᵥ 𝐜.basis.col k.2 = 𝐜.basis.col k.2 :=
      congr(($(𝐜.projMinus_mul)).col k.2)
    rw [(isProj_projMinus E.datum.base_mem_domain).mem_iff_map_id, mulVecLin_apply,
      mulVec_mulVec, E.mul_inclAt _ acts, ← mulVec_mulVec, fixed]
  -- The dimension is the trace of the projection, which is the sum of the traces on the copies.
  have trace_eq {m : ℕ} (D : HermitianDatum m) : (D.projMinus D.base).trace = D.dim := by
    rw [← finrank_pMinus base_mem_domain, ← trace_toLin'_eq]
    exact (isProj_projMinus base_mem_domain).trace
  have card_eq : (Fintype.card ((E.F →+* ℂ) × Fin D.dim) : ℂ) = E.datum.dim := by
    simp [← trace_eq, trace_eq_sum, acts, Matrix.mul_assoc, evalAt_mul_inclAt]
  have index := Fintype.equivFinOfCardEq (Nat.cast_injective card_eq)
  obtain ⟨c', basis_eq⟩ := Chart.exists_basis_eq (of (v ∘ index.symm))ᵀ
    (injective := mulVec_injective_iff.2 (independent.comp _ index.symm.injective))
    (mem := fun _ ↦ mem _)
  have col_eq (k) : c'.basis.col (index k) = v k :=
    basis_eq ▸ congrArg v (index.symm_apply_apply k)
  exact ⟨c', index, fun i p ↦ col_eq (i, p)⟩

namespace ProductChart

variable {E} (C : E.ProductChart) (i j : E.F →+* ℂ)

/-- The block of coordinates of the product chart that belong to the copies indexed by `I`. -/
def block (I : Finset (E.F →+* ℂ)) : Set (Fin E.datum.dim) := {x | (C.index.symm x).1 ∈ I}

/-- The copies in `I` form a direct factor: the projection onto them is an idempotent in the
centroid of the complexified extended Lie algebra, which fixes the basis vectors of these copies and
sends the other basis vectors to zero. This is the hypothesis under which `Rotation` removes the
derivatives along the other copies. -/
theorem exists_mul_basis_eq (I : Finset (E.F →+* ℂ)) :
    ∃ ε ∈ E.datum.centroid ℂ, IsIdempotentElem ε ∧
    ε * C.basis = C.basis * Matrix.diagonal (α := ℂ) ((C.block I).indicator 1) := by
  let ε := ∑ r ∈ I, E.inclAt r * E.evalAt r
  have indicator (i) : ε * E.inclAt i = if i ∈ I then E.inclAt i else 0 := by
    simp [ε, Matrix.sum_mul, Matrix.mul_assoc, evalAt_mul_inclAt_eq_ite, apply_ite (HMul.hMul _)]
  have idem : IsIdempotentElem ε := by
    rw [IsIdempotentElem, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [← Matrix.mul_assoc, indicator, hr]
  have central : ε ∈ E.datum.centroid ℂ :=
    sum_mem fun r _ ↦ (E.isDirectFactor_evalAt r).mem_centroid
  -- The basis vectors lie in single copies.
  refine ⟨ε, central, idem, ext_col (C.index.surjective.forall.2 fun (i, p) ↦ ?_)⟩
  have column : ε *ᵥ C.basis.col (C.index (i, p)) =
      if i ∈ I then C.basis.col (C.index (i, p)) else 0 := by
    simp [C.col_eq, indicator, apply_ite mulVec, ite_apply]
  exact column.trans (by ext; by_cases mem : i ∈ I <;> simp [block, mem])

/-- The coordinate `p` of the chart `𝐜`, pulled back from the copy `i`, is the coordinate
`index (i, p)` of the product chart. -/
theorem pullbackProj_coordinate (p : Fin D.dim) :
    E.pullbackProj i (𝐜.coordinate p) = C.coordinate (C.index (i, p)) := by
  -- The matrix `M` of the projection in the two bases is `1` on the block `i` and `0` on the
  -- others.
  let M : Matrix _ _ ℂ := of fun q x ↦ if C.index (i, q) = x then 1 else 0
  have matrix : (E.realEvalAt i).map Complex.ofRealHom * C.basis = 𝐜.basis * M := by
    refine ext_col (C.index.surjective.forall.2 fun (j, q) ↦ ?_)
    calc _ = (E.realEvalAt i).map Complex.ofRealHom *ᵥ C.basis.col (C.index (j, q)) := rfl
      _ = (E.evalAt i * E.inclAt j) *ᵥ 𝐜.basis.col q := by
        rw [map_realEvalAt, C.col_eq, mulVec_mulVec]
      _ = _ := by
        ext
        by_cases same : i = j <;> simp [evalAt_mul_inclAt_eq_ite, Matrix.mul_apply, M, same]
  simpa [M] using! C.pullback_coordinate _ (E.realEvalAt_mulVec_base i) matrix p

/-- A function `φ` of the copy `j` depends only on the variables of that copy: its `q`-th partial
derivative on the copy `i` is the pull-back of that of `φ` if `i = j`, and zero otherwise. -/
theorem derivation_pullbackProj (q : Fin D.dim) (φ : D.holomorphic) :
    C.derivation (C.index (i, q)) (E.pullbackProj j φ) =
      if i = j then E.pullbackProj j (𝐜.derivation q φ) else 0 := by
  rw [pullbackProj, C.derivation_pullback _ 𝐜, ← pullbackProj]
  by_cases same : i = j <;>
    simp [C.pullbackProj_coordinate, Chart.derivation_coordinate, same, Ne.symm]

end ProductChart

/-! ### Products of functions of one copy each -/

/-- **The automorphism `β ⊗ 1` acts factor by factor** on a product of functions of one copy each,
in the slash action of every weight `w`. -/
theorem slashHom_prod_pullbackProj (hβ : D.IsRealAut β) (w : ℕ) (φ : (E.F →+* ℂ) → D.holomorphic) :
    (E.isRealAut_tensorOne hβ).slashHom w (∏ i, E.pullbackProj i (φ i)) =
      ∏ i, E.pullbackProj i (hβ.slashHom w (φ i)) := by
  -- In a product chart the Jacobian matrix of `β ⊗ 1` is block diagonal, with the Jacobian matrices
  -- of `β` on the copies as blocks.
  obtain ⟨C⟩ := E.nonempty_productChart
  have blocks (i j q q') :
      C.autJacobian (E.isRealAut_tensorOne hβ) (C.index (i, q)) (C.index (j, q')) =
        if i = j then E.pullbackProj i (𝐜.autJacobian hβ q q') else 0 := by
    simp only [Chart.autJacobian, Derivation.jacobian_apply, Function.comp_apply,
      ← C.pullbackProj_coordinate, E.pullback_pullbackProj _ hβ, C.derivation_pullbackProj, eq_comm]
  have det_eq : (C.autJacobian (E.isRealAut_tensorOne hβ)).det =
      ∏ i, E.pullbackProj i (𝐜.autJacobian hβ).det := by
    simp only [AlgHom.map_det]
    rw [← det_blockDiagonal, ← det_submatrix_equiv_self ((Equiv.prodComm _ _).trans C.index)]
    exact congrArg det (Matrix.ext fun x x' ↦ blocks x.2 x'.2 x.1 x'.1)
  simp [C.slashHom_eq, 𝐜.slashHom_eq, det_eq, E.pullback_pullbackProj _ hβ,
    Finset.prod_mul_distrib, Finset.prod_pow]

/-- A functional of order at most `M` at a point `x` is zero if it is zero on the products of
functions of one copy each. -/
theorem dual_apply_eq_zero_of_prod_pullbackProj {x : E.datum.domain} {M : ℕ}
    {Λ : Module.Dual ℂ E.datum.holomorphic}
    (order : ∀ F ∈ E.datum.vanishingIdeal x (M + 1), Λ F = 0)
    (products : ∀ φ : _ → D.holomorphic, Λ (∏ i, E.pullbackProj i (φ i)) = 0) (F) : Λ F = 0 := by
  -- The monomials in a product chart are such products, so `Λ` is zero on the Taylor polynomial.
  obtain ⟨C⟩ := E.nonempty_productChart
  have monomial (α : _ → ℕ) : Λ (∏ p, C.coordinate p ^ α p) = 0 := by
    simpa [← C.index.prod_comp, Fintype.prod_prod_type, C.pullbackProj_coordinate] using
      products fun i => ∏ p, 𝐜.coordinate p ^ α (C.index (i, p))
  obtain ⟨P, -, taylor⟩ := C.exists_taylor_sub_mem_vanishingIdeal x F M
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← Algebra.smul_def, monomial] using
    order _ taylor

end HermitianDatum.WeilRestriction

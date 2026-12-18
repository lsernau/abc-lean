import Lib.Abelian.Reduction.Trace
import Lib.Field.Automorphism.GenericPoint
import Lib.LinearAlgebra.Determinant.Bounds
import Lib.NumberField.Place.Degree
import Lib.Theta.HeightComparison.Quadrics

/-!
# The matrix of an isogeny onto a power of an abelian variety

This file bounds, place by place, the tangent map of an isogeny from the torus `ℂ^g / (τ ℤ^g + ℤ^g)`
onto a power `A^α` of an abelian variety over `K`. The isogeny (`IsogenyToPower`) has integer
matrices `b r` on periods, one for each factor, and the complex matrix `P`. It is defined over a
number field `L` (`IsDefinedOver`): automorphisms of `ℂ` over `L` conjugate it to itself
(`IsConjugate`). Theta ratios are quotients of two theta functions of level `M`, where `4 ∣ M`. The
rows of `W` are directions along which their derivatives are quadratic forms in the
ratios, with coefficients in `L` of size at most one at an absolute value `w`
(`HasBoundedQuadraticDerivs`).

Along conjugate directions these quadratic forms are conjugate. So `P Wᵀ` has entries in `L`
(`exists_lift_of_hasBoundedQuadraticDerivs`), and at a complex place the volumes of conjugate tori
bound its determinant (`apply_det_sq_le_archSqNorm`). At a prime, the field of the theta ratios at a
generic point has an integral model, which bounds its minors, hence its determinant
(`apply_multiplier_pow_mul_det_le_one`).
The file `Lib.Theta.HeightComparison.Theta` adds up these bounds to bound the Faltings height of
`A`.

Reference: Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, 1983, Lemma 5;
Raynaud 1985, Cor. 2.1.4 (both as cited in Pazuki, *Theta height and Faltings height*, 2012, §2).
-/

open AbelianVariety FunctionField IntermediateField Matrix MeasureTheory NumberField ProfiniteInt

/-- Split the rows of a square matrix `ν` into `#α` blocks of equal size. If `t` times each
maximal minor of each block has size at most one at a nonarchimedean absolute value, then so has
`t ^ #α det ν`. -/
theorem IsNonarchimedean.apply_pow_mul_det_le_one_of_minors {K α κ ι : Type} [Field K] [Fintype α]
    [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {w : AbsoluteValue K ℝ}
    (hw : IsNonarchimedean w) (s : α × κ ≃ ι) {ν : Matrix ι ι K} {t : K}
    (minors : ∀ r p, w (t * (ν.submatrix (s ⟨r, ·⟩) p).det) ≤ 1) :
    w (t ^ Fintype.card α * ν.det) ≤ 1 := by
  obtain zero | ne := eq_or_ne ν.det 0
  · simp [zero]
  -- Divide each block `ν' r` by its largest minor `μ r`. This gives an integral matrix `N`.
  classical
  let ν' (r) := ν.submatrix (s ⟨r, ·⟩) id
  choose p det_ne small using fun r ↦ exists_abs_inv_mul_le_one w (A := ν' r)
    ((linearIndependent_rows_of_det_ne_zero ne).comp (s ⟨r, ·⟩) fun _ _ ↦ by simp)
  let μ (r) := (ν' r).submatrix id (p r)
  let e := (Equiv.prodComm ..).trans s
  let N := blockDiagonal (fun r ↦ (μ r)⁻¹) * ν.submatrix e e
  have det_eq : ν.det = (∏ r, (μ r).det) * N.det := by simp [N, μ, Finset.prod_eq_zero_iff, det_ne]
  have integral : w N.det ≤ 1 := by
    refine (hw.apply_det_le_prod fun (l, r) i ↦ ?_).trans_eq Finset.prod_const_one
    simpa [N, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply] using! small r l (e i)
  calc _ = (∏ r, w (t * (μ r).det)) * w N.det := by
        simp [det_eq, Finset.prod_mul_distrib, mul_assoc]
    _ ≤ 1 := by
        grw [integral, mul_one]
        exact Finset.prod_le_one₀ (fun _ _ ↦ w.nonneg _) fun r _ ↦ minors r (p r)

namespace SiegelSpace

variable {K L α ι : Type} [Field K] [Field L] [Fintype α] [Fintype ι] [DecidableEq ι]
  {A : AbelianVariety K} {τ τ' : SiegelSpace ι} {M : ℕ} [NeZero M]
  {W : Matrix ι ι ℂ} {σ : ℂ ≃+* ℂ}

/-! ### Isogenies onto a power -/

variable {i : Algebra K ℂ}

section

omit [Fintype α]

variable (A i) in
/-- The homomorphism from the torus `ℝ^ι / ℤ^ι` to `A(ℂ)^α` whose component `r` has, in real
coordinates, the integer matrix `b r`. -/
noncomputable def _root_.AbelianVariety.mapToPower (b : α → Matrix A.PeriodIndex ι ℤ) :
    (ι → ℝ) ⧸ intVectors ι →+ α → A.points (algebraMap K ℂ) :=
  QuotientAddGroup.lift _
    (.pi fun r ↦ A.expRealCoord.comp ((b r).map (↑)).mulVecLin.toAddMonoidHom)
    fun _ period ↦ AddMonoidHom.mem_ker.2 <| funext fun r ↦
      A.ker_expRealCoord.ge (mulVec_mem_intVectors (b r) period)

/-- Cut a square integer matrix `B` into blocks of rows. The map from the torus to `A^α` given by
the blocks has the kernel of `B`, which has `|det B|` points if `det B ≠ 0`. An infinite kernel is
counted as `0`. -/
theorem _root_.AbelianVariety.card_ker_mapToPower (ε : α × A.PeriodIndex ≃ ι) (B : Matrix ι ι ℤ) :
    Nat.card (A.mapToPower i fun r ↦ B.submatrix (ε ⟨r, ·⟩) id).ker = B.det.natAbs := by
  -- A vector is a period of `A` if and only if its entries are integers.
  have periods {y} : A.expRealCoord y = 0 ↔ ∀ k, ∃ n : ℤ, n = y k := by
    rw [← A.expRealCoord.mem_ker, ker_expRealCoord, mem_intVectors_iff]
  -- So the class of `x` is in the kernel if and only if all entries of `B x` are integers.
  have kernel : (A.mapToPower i fun r ↦ B.submatrix (ε ⟨r, ·⟩) id).ker =
      B.torusKer.map (QuotientAddGroup.mk' (intVectors ι)) := by
    rw [mapToPower, QuotientAddGroup.ker_lift]
    congr with x
    simp [funext_iff, periods, mem_intVectors_iff, ε.surjective.forall, mulVec,
      -AddMonoidHom.mem_range]
  -- The number of these classes is the index of `ℤ^ι` in `B.torusKer`, which is `|det B|`.
  rw [kernel, ← AddSubgroup.relIndex_ker, QuotientAddGroup.ker_mk', relIndex_torusKer]

end

variable (τ α A i) in
/-- An isogeny from the torus of `τ` onto `A^α`: a family of homomorphisms to `A` whose common
kernel is finite, where the torus and `A^α` have the same dimension. Here `i` embeds `K` in `ℂ`. -/
structure IsogenyToPower where
  /-- The integer matrices of the components of the isogeny on periods. -/
  b : α → Matrix A.PeriodIndex (ι ⊕ ι) ℤ
  /-- The kernel is finite: its order is not zero. -/
  finite : Nat.card (A.mapToPower i b).ker ≠ 0
  /-- Each component is a homomorphism from the torus of `τ` to `A`. -/
  isComplexTorusHom (r) : IsComplexTorusHom τ.complexStructure A.periodMap.complexStructure (b r)
  /-- The torus and `A^α` have the same dimension. -/
  dim_eq : Fintype.card α * A.dim = Fintype.card ι

namespace IsogenyToPower

variable (ψ : τ.IsogenyToPower α A i)

/-- The degree of an isogeny is the order of its kernel. -/
noncomputable def degree : ℕ := Nat.card (A.mapToPower i ψ.b).ker

/-- The image in `A^α` of the point of the torus with the real coordinates `y`. -/
noncomputable abbrev image (y : ι ⊕ ι → ℝ) : α → A.points (algebraMap K ℂ) := A.mapToPower i ψ.b y

/-- Only countably many points of `ℝ^{2g}` have the same image in `A^α` as a given point `y`. -/
theorem countable_fibre (y) : {y' | ψ.image y' = ψ.image y}.Countable := by
  -- The class of `y' - y` lies in the kernel, so the degree takes `y' - y` to a period.
  let f := A.mapToPower i ψ.b
  have period {y'} (same : ψ.image y' = ψ.image y) : ψ.degree • (y' - y) ∈ intVectors _ :=
    (QuotientAddGroup.eq_zero_iff _).1 <| congrArg Subtype.val <|
      card_nsmul_eq_zero' (G := f.ker) (x := ⟨_, f.sub_mem_ker_iff.2 same⟩)
  -- There are countably many periods, and the period determines `y'`.
  have injective : Function.Injective fun y' ↦ ψ.degree • (y' - y) :=
    (nsmul_right_injective ψ.finite).comp sub_left_injective
  exact ((Set.countable_range _).preimage injective).mono fun _ ↦ period

/-- A numbering of the complex coordinates of `A^α` by those of the torus. It is chosen from the
equality of the dimensions alone, so all isogenies with these index types share it. -/
noncomputable def numbering : α × Fin A.dim ≃ ι :=
  (Fintype.card_eq.1 (by simpa using ψ.dim_eq)).some

/-- The complex matrix of the tangent map `ℂ^g → Lie (A^α)` of the isogeny (its analytic
representation), with the rows ordered by `numbering`. Its column `j` is the image of the unit
vector `e_j` of `ℂ^g`, the period with the real coordinates `(0, e_j)`. -/
noncomputable def P : Matrix ι ι ℂ := of fun k j ↦
  A.periodMap ((ψ.b (ψ.numbering.symm k).1).map (↑) *ᵥ Pi.single (.inr j) 1)
    (ψ.numbering.symm k).2

/-- The matrices `P` and `b r` give the same map, in complex and in real coordinates. -/
theorem apply_eq (y r l) : (ψ.P *ᵥ τ.periodMap y) (ψ.numbering (r, l)) =
    A.periodMap ((ψ.b r).map (↑) *ᵥ y) l := by
  -- The component `r` is complex linear, and its matrix is the block `r` of `P`.
  simpa only [mulVec, P, dotProduct, of_apply, Equiv.symm_apply_apply] using!
    congrFun (eq_mulVec_periodMap_of_intertwines (ψ.isComplexTorusHom r) y).symm l

open scoped Kronecker in
/-- **Covolumes.** The tangent map `P` of an isogeny `ψ` onto the power `A^α` takes the periods of
`τ`, of covolume `det (Im τ)`, to a lattice whose covolume is the degree of `ψ` times that of the
periods of `A^α`. -/
theorem norm_det : ‖ψ.P.det‖ ^ 2 * τ.imPart.det = ψ.degree * A.covolume ^ Fintype.card α := by
  -- Stack the `b r` to a square matrix `B`, whose determinant is the degree up to sign.
  -- The images `t` of the periods of `τ` are `B` times the periods of `A^α`. In imaginary and
  -- real parts the latter form a block diagonal matrix, with the periods of `A` in each block.
  classical
  let t (k) := ψ.P *ᵥ τ.periodMap (Pi.single k 1)
  let periods := (Complex.imReBasis _).toMatrix (A.periodMap <| Pi.single · 1)
  let rows : α × A.PeriodIndex ≃ ι ⊕ ι :=
    (Equiv.prodSumDistrib ..).trans (ψ.numbering.sumCongr ψ.numbering)
  let B := of fun k ↦ ψ.b (rows.symm k).1 (rows.symm k).2
  have block (r) : B.submatrix (rows ⟨r, ·⟩) id = ψ.b r := Matrix.ext (by simp [B])
  have degree : ψ.degree = B.det.natAbs := by
    simpa only [block] using! A.card_ker_mapToPower rows B
  -- A vector of real coordinates gives the same combination of the periods of `A`.
  have expand (v) : A.periodMap v = ∑ k, v k • A.periodMap (Pi.single k 1) := by
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']
  have image : (Complex.imReBasis ι).toMatrix t =
      (1 ⊗ₖ periods).submatrix rows.symm rows.symm * B.map (↑) := by
    ext k m
    obtain ⟨⟨r, k⟩, rfl⟩ := rows.surjective k
    rw [Matrix.mul_apply, ← rows.sum_comp]
    cases k <;> simp [Module.Basis.toMatrix_apply, Fintype.sum_prod_type, Matrix.one_apply, rows,
      B, periods, t, ψ.apply_eq, expand (((ψ.b r).map Int.cast).col m), mul_comm]
  -- Take determinants.
  have pos : 0 < τ.imPart.det := τ.posDef_im.det_pos
  calc _ = |(Complex.imReBasis ι).det t| := by
        rw [det_mulVec_periodMap, abs_of_nonneg (by positivity)]
    _ = |periods.det| ^ Fintype.card α * ψ.degree := by
        rw [Module.Basis.det_apply, image]
        simp [det_kronecker, degree, Int.cast_det]
    _ = _ := by rw [AbelianVariety.covolume, mul_comm, Module.Basis.det_apply]

/-- The tangent map of an isogeny is invertible. -/
theorem det_ne_zero : ψ.P.det ≠ 0 := fun zero ↦
  ψ.finite (by simpa [zero, A.covolume_pos.ne'] using! ψ.norm_det)

variable (M) in
/-- The automorphism `σ` of `ℂ` conjugates the isogeny `ψ` to `ψ'`. Map the first torus to
projective space by its theta basis `θ` of level `M`, and the second by the family `θ'`. Then `σ`
takes the first image onto the second, and commutes there with the isogenies. -/
structure IsConjugate {i' : Algebra K ℂ} (ψ' : τ'.IsogenyToPower α A i') (σ : ℂ ≃+* ℂ)
    (θ' : (ι ⊕ ι → ℝ) → ThetaChar ι M → ℂ) : Prop where
  /-- The conjugate embedding of `K` is `i' = σ ∘ i`. -/
  comp_eq : (σ : ℂ →+* ℂ).comp i.algebraMap = i'.algebraMap
  /-- Every point of each torus has a conjugate in the other: `σ` takes `θ y` to a multiple of
  `θ' y'`. -/
  total : Relator.BiTotal fun y y' ↦ Proportional (θ' y') (σ ∘ τ.thetaBasis M y)
  /-- Conjugate points have conjugate images in each factor `A`. -/
  image ⦃y y'⦄ : Proportional (θ' y') (σ ∘ τ.thetaBasis M y) →
    ∀ r, A.pointsMap _ comp_eq (ψ.image y r) = ψ'.image y' r

omit [NeZero M] in
/-- Let `σ` take the torus of `τ` to that of `τ'` (`IsMarking`), compatibly with two isogenies. Let
points be conjugate exactly when `σ` takes the theta values of level `M` at the first to a multiple
of the values of a family `θ'` at the second. Then `σ` conjugates the isogenies. -/
theorem isConjugate_of_isMarking {v} (marking : IsMarking σ τ τ' v) {θ' : _ → _ → ℂ}
    (iff : ∀ {y y'}, IsConjugatePoint σ τ τ' v y y' ↔ Proportional (θ' y') (σ ∘ τ.thetaBasis M y))
    {i' : Algebra K ℂ} {ψ' : τ'.IsogenyToPower α A i'} {hσ}
    (images : ∀ r ⦃y y'⦄, IsConjugatePoint σ τ τ' v y y' →
      A.pointsMap (σ : ℂ →+* ℂ) hσ (ψ.image y r) = ψ'.image y' r) : ψ.IsConjugate M ψ' σ θ' where
  comp_eq := hσ
  total := ⟨fun y ↦ (marking.exists_isConjugatePoint y).imp fun _ ↦ iff.1,
    fun y' ↦ (marking.exists_isConjugatePoint_left y').imp fun _ ↦ iff.1⟩
  image _ _ same r := images r (iff.2 same)

/-- **The conjugate of an isogeny is an isogeny of the same degree.** Let `4 ∣ M`, and let the
automorphism `σ` of `ℂ` take the embedding `i` of `K` to `i' = σ ∘ i`. Then it conjugates `ψ` to an
isogeny `ψ'` from a torus `τ'` onto the same power of the conjugate of `A`, and the theta basis to a
family `θ'` of theta functions on `τ'` without common zero. -/
theorem exists_isConjugate (hM : 4 ∣ M) [i' : Algebra K ℂ]
    (hσ : (σ : ℂ →+* ℂ).comp i.algebraMap = algebraMap K ℂ) :
    ∃ (τ' : SiegelSpace ι) (ψ' : τ'.IsogenyToPower α A i'), ψ'.degree = ψ.degree ∧
      ∃ θ', Heisenberg.IsAmpleFamily τ'.complexStructure (M ^ 2 • -J ι ℤ) θ' ∧
        ψ.IsConjugate M ψ' σ θ' := by
  -- Conjugate `τ` to `τ'`, and the components `b r` to `c r`.
  obtain ⟨τ', v, marking⟩ : ∃ τ' v, IsMarking σ τ τ' v := exists_isMarking σ τ
  choose c hc images using fun r ↦ A.exists_isComplexTorusHom_conjugate hσ marking
    (ψ.isComplexTorusHom r)
  -- Conjugation is a bijection `s` of the tori. A point has the image zero if and only if its
  -- conjugate has, so the degrees agree.
  obtain ⟨s, s_eq⟩ := marking.exists_addEquiv
  have kernel (x : ι ⊕ ι → ℝ) :
      ↑x ∈ (A.mapToPower i ψ.b).ker ↔ s x ∈ (A.mapToPower i' c).ker := by
    obtain ⟨x', conj⟩ := marking.exists_isConjugatePoint x
    simp [(s_eq ..).2 conj, mapToPower, funext_iff, ← images _ conj,
      map_eq_zero_iff _ (pointsMap_injective σ.injective hσ)]
  have degree : Nat.card (A.mapToPower i' c).ker = ψ.degree :=
    Nat.card_congr (s.subtypeEquiv (QuotientAddGroup.mk_surjective.forall.2 kernel)).symm
  let ψ' : τ'.IsogenyToPower α A i' := ⟨c, degree.trans_ne ψ.finite, hc, ψ.dim_eq⟩
  -- The conjugate `θ'` of the theta basis detects conjugate points.
  obtain ⟨θ', hθ', -, iff⟩ := marking.exists_isConjugatePoint_iff_proportional hM
  exact ⟨τ', ψ', degree, θ', hθ', ψ.isConjugate_of_isMarking marking (iff _ _) images⟩

end IsogenyToPower

/-- **Generic points turn differentiation on the torus into algebra.** Let `K` be countable and `θ`
a real analytic family of functions. At almost every point `y` each tangent vector `w` has a
derivation `δ w` of `ℂ` over `K` that acts as the derivative along `w`: on the values of `θ`, where
`w` has the real coordinates `τ.periodMap.symm w`, and on the images of `y` in `A`, where the
logarithmic derivative of the component `r` is the block `r` of `P w`. -/
theorem IsogenyToPower.ae_exists_derivations [Countable K]
    (ψ : τ.IsogenyToPower α A i) {θ : _ → ThetaChar ι M → ℂ} (hθ : ∀ y, AnalyticAt ℝ θ y) :
    ∀ᵐ y, ∃ δ : (ι → ℂ) → Derivation K ℂ ℂ,
      (∀ w, δ w ∘ θ y = fderiv ℝ θ y (τ.periodMap.symm w)) ∧
      ∀ r w, A.logDeriv (δ w) (ψ.image y r) = (ψ.P *ᵥ w) ∘ (ψ.numbering ⟨r, ·⟩) := by
  -- The components of the isogeny are real linear maps `π r` onto the cover of `A`.
  let π (r) := LinearMap.toContinuousLinearMap <|
    A.periodMap.toLinearMap ∘ₗ ((ψ.b r).map Int.cast).mulVecLin
  -- The members of `θ` and the pull-backs of the functions on `A` form a countable family `F`. So
  -- at almost every point the derivative along each `u` acts on their values as a derivation of
  -- `ℂ`.
  let F := Sum.elim (fun c ↦ (θ · c)) fun (r, f) ↦ A.valueAtExp f ∘ π r
  have derivations : ∀ᵐ y, ∀ u, ∃ δ : Derivation K ℂ ℂ,
      ∀ i, AnalyticAt ℝ (F i) y → δ (F i y) = fderiv ℝ (F i) y u :=
    ae_exists_derivation_eq_fderiv K F
  filter_upwards [derivations] with y differentiates
  choose δ derivative using differentiates
  -- For a function on `A` use the chain rule.
  have on_point (r u) : A.logDeriv (δ u) (ψ.image y r) = π r u :=
    A.logDeriv_exp fun f analytic ↦ calc
      _ = fderiv ℝ (A.valueAtExp f ∘ π r) y u :=
        derivative u (.inr (r, f)) (analytic.comp (f := π r) ((π r).analyticAt y))
      _ = fderiv ℝ (A.valueAtExp f) (π r y) (π r u) := by
        rw [fderiv_comp y analytic.differentiableAt (π r).differentiableAt, (π r).fderiv]
        rfl
  refine ⟨δ ∘ τ.periodMap.symm, fun w ↦ funext fun c ↦ ?_, fun r w ↦ ?_⟩
  · exact (derivative _ (.inl c) (analyticAt_pi_iff.1 (hθ y) c)).trans
      congr($(fderiv_apply (hθ y).differentiableAt c) _)
  · -- In complex coordinates `π r` is the block `r` of `P`.
    obtain ⟨u, rfl⟩ := τ.periodMap.surjective w
    simpa using! (on_point r u).trans (funext (ψ.apply_eq u r)).symm

/-! ### Conjugation -/

variable [Algebra L ℂ] [Algebra K L] [IsScalarTower K L ℂ]

variable (L M) in
/-- The isogeny `ψ` is defined over `L`, together with the torus of `τ` and its map to projective
space by the theta functions of level `M`. That is, each automorphism of `ℂ` over `L` conjugates
`ψ` to itself. -/
def IsogenyToPower.IsDefinedOver (ψ : τ.IsogenyToPower α A i) : Prop :=
  ∀ ρ : Gal(ℂ/L), ψ.IsConjugate M ψ ρ.toRingEquiv (τ.thetaBasis M)

open MvPolynomial in
/-- Let `M` be even, and let `x` be a vector with `x a = 1`. Let each conjugate of `x` over `L` be a
nonzero multiple of a value of the theta basis of level `M`, on the torus of `τ`, of dimension `g`.
Then any family `I` of more than `g` coordinates of `x` is a root of a nonzero polynomial over `L`
of degree at most `(g + 1)! M ^ (2 g)`. -/
theorem exists_aeval_eq_zero_of_mem_coneOver (even : Even M) {x : _ → ℂ} {a} (one : x a = 1)
    (conj : ∀ ρ : Gal(ℂ/L), ρ ∘ x ∈ coneOver (τ.thetaBasis M) .univ)
    {ν : Type} [Fintype ν] (I : ν → ThetaChar ι M) (many : Fintype.card ι < Fintype.card ν) :
    ∃ P ≠ (0 : MvPolynomial _ L),
      P.totalDegree ≤ thetaRelationDegree ι M ∧ aeval (x ∘ I) P = 0 := by
  -- The cone over the image of the torus has dimension `g + 1`. So some complex form `Q` of the
  -- stated degree in the at least `g + 2` coordinates `J = (a, I)` vanishes on it.
  let J (o : Option ν) := o.elim a I
  obtain ⟨Q, Q_ne, form, vanish⟩ :=
    (τ.projectsToDegree_coneOver even).exists_rename_mem J (by simpa)
  -- Put the coordinate `a` equal to one. Each conjugate of `x` is a root.
  have root (ρ : Gal(ℂ/L)) : aeval (((ρ ∘ x) ∘ J) ∘ some) (dehomogenize Q) = 0 := by
    rw [aeval_dehomogenize (by simp [J, one]), ← aeval_rename, vanish _ (conj ρ)]
  -- So the equation descends to one over `L` with no new monomials.
  obtain ⟨P, subset : P.support ⊆ (dehomogenize Q).support, P_ne, descends⟩ :=
    exists_aeval_ne_zero_forall_conjugate_imp L
      ((aeval_X_left_apply _).trans_ne (form.dehomogenize_eq_zero_iff.ne.2 Q_ne))
  exact ⟨P, fun P_eq ↦ by simp [P_eq] at P_ne,
    (Finset.sup_mono subset).trans form.totalDegree_dehomogenize_le, descends _ root⟩

/-- **A generic point has an integral model.** Let `M` be even, and let the point `y` be
generic: derivations `δ` of `ℂ` act on the theta values at `y` as the derivatives
(`ae_exists_derivations`). Let all conjugates of these values over the number field `L` be theta
values up to a factor. Let the forms `θ_b dθ_c - θ_c dθ_b` along the rows of `W`
be quadratic forms in the theta functions, with coefficients of size at most one at an absolute
value `w`, and so in the valuation ring `O` of `L`. Then the image of `y` in projective space
has coordinates `x_c` that generate a field `F` over `L` and are the generic point of an affine
variety, of dimension `n` say, on which any `n + 1` coordinates have an equation of degree at most
`(g + 1)! M ^ (2 g)` (`IsIntegralModel`). The rows give
derivations `D` of `F` that preserve the polynomials over `O` in the `x_c`. -/
theorem exists_isIntegralModel [NumberField K] [NumberField L] (even : Even M) {y}
    (conj : ∀ ρ : Gal(ℂ/L), ∃ y', Proportional (τ.thetaBasis M y') (ρ ∘ τ.thetaBasis M y))
    {δ : _ → Derivation K ℂ ℂ}
    (derivative : ∀ w, δ w ∘ τ.thetaBasis M y =
      fderiv ℝ (τ.thetaBasis M) y (τ.periodMap.symm w)) {w}
    (quadrics : τ.HasBoundedQuadraticDerivs L M w W)
    {O : ValuationSubring L} (below : ∀ r, w (algebraMap L ℂ r) ≤ 1 → r ∈ O) :
    ∃ (F : IntermediateField L ℂ) (x : ThetaChar ι M → F),
      Proportional (τ.thetaBasis M y) (F.val ∘ x) ∧ IsIntegralModel (thetaRelationDegree ι M) O x ∧
      ∃ D : ι → Derivation L F F, (∀ j f, δ (W j) (F.val f) = F.val (D j f)) ∧
        ∀ j c, D j (x c) ∈ Algebra.adjoin O (.range x) := by
  -- Divide by a theta value `θ_a` that makes all ratios `s` integral at some valuation ring `U` of
  -- `ℂ` above `O`.
  obtain ⟨U, above⟩ := O.exists_liesOver (L := ℂ)
  let θ := τ.thetaBasis M y
  obtain ⟨a, ne, finite⟩ : ∃ a, InChart θ a U :=
    exists_inChart (τ.unitaryThetaVector_ne_zero even _) U
  let s := (θ · / θ a)
  have same : Proportional θ s := .div ne
  have one : s a = 1 := div_self ne
  let F := adjoin L (.range s)
  let x (c) : F := ⟨s c, subset_adjoin _ _ ⟨c, rfl⟩⟩
  -- The derivatives of the ratios `x` are quadratic forms `q` in them, so `δ (W j)` restricts to
  -- `F`.
  let S := Algebra.adjoin O (.range x)
  have quadric (j c) : ∃ q ∈ S, δ (W j) (x c) = F.val q := by
    obtain ⟨r, p, p', small, along⟩ := quadrics j (a, c)
    have mem (c) : x c ∈ S := Algebra.subset_adjoin ⟨c, rfl⟩
    refine ⟨∑ η, r η • (x (p η) * x (p' η)),
      sum_mem fun η _ ↦ S.smul_mem (mul_mem (mem _) (mem _)) ⟨r η, below _ (small η)⟩, ?_⟩
    -- As `x a = 1`, the form `x_a δ x_c - x_c δ x_a` is `δ x_c`.
    have form := same.wedge_derivation_eq_sum (derivative _ ▸ along y)
    simpa [x, Algebra.smul_def, wedge_apply, one] using form
  choose q q_mem q_eq using quadric
  -- Derivations of `ℂ` kill the number field `L`.
  let δ' (j) := (δ (W j)).extendScalars L ((δ _).apply_ringHom_eq_zero _)
  let D (j) := (δ' j).restrictSubalgebra F fun _ ↦ (δ' j).apply_mem_intermediateField_adjoin
    (Set.forall_mem_range.2 fun c ↦ Set.mem_of_eq_of_mem (q_eq j c) (q j c).2)
  -- The torus is immersed, so some `g` of the ratios are independent and the dimension is at least
  -- `g`.
  have forms : LinearIndependent ℂ fun i ↦ wedge θ (δ (Pi.single i 1) ∘ θ) := by
    simpa only [θ, derivative] using linearIndependent_wedge_fderiv_thetaBasis even y
  obtain ⟨I₀, free⟩ := same.exists_algebraicIndependent forms
  have dim : Fintype.card ι ≤ pointDim L x :=
    AlgebraicIndependent.card_le_pointDim (e := I₀) (.of_comp F.val (free.extendScalars L))
  -- The conjugates of the ratios lie on the cone over the torus, which bounds the degrees.
  replace conj (ρ : Gal(ℂ/L)) : ρ ∘ s ∈ coneOver (τ.thetaBasis M) .univ :=
    have ⟨y', values⟩ := conj ρ
    ⟨y', trivial, values.trans (same.map ρ)⟩
  exact ⟨F, x, same, {
    top := adjoin_range_coord_eq_top ..
    related I := by
      obtain ⟨P, P_ne, degree_le, root⟩ :=
        exists_aeval_eq_zero_of_mem_coneOver even one conj I (dim.trans_lt (by simp))
      exact ⟨P, P_ne, degree_le, Subtype.ext ((P.comp_aeval_apply _ F.val).trans root)⟩
    fibre := ⟨U.comap (algebraMap F ℂ), above, Set.range_subset_iff.2 finite⟩ },
    D, fun _ _ ↦ rfl, fun j c ↦ Set.mem_of_eq_of_mem (Subtype.ext (q_eq j c)) (q_mem j c)⟩

variable (ι M) in
/-- The integer `(d ^ N)!`, where the `N = M ^ (2 g)` theta functions of level `M` have relations of
degree `d = (g + 1)! N`. Take tangent vectors of the torus along which the derivatives of the theta
ratios are quadratic forms in them, integral at a prime. Their images under an isogeny are the
logarithmic derivatives of the image points. A power of this integer is one factor in the bound for
the denominator of the determinant of these images; the other factors are a discriminant and a value
of a top form (`apply_multiplier_pow_mul_det_le_one`). -/
def velocityDenominator : ℕ := (thetaRelationDegree ι M ^ Fintype.card (ThetaChar ι M)).factorial

namespace IsogenyToPower

variable (ψ : τ.IsogenyToPower α A i) (hM : 4 ∣ M) (defined : ψ.IsDefinedOver L M)
include defined

variable [NumberField K] [NumberField L]

omit [NeZero M] [NumberField K] in
/-- **Conjugate logarithmic derivatives give conjugate Wronskians.** Let the isogeny be defined
over the number field `L`. Let `φ` embed `ℂ` in `Ω`, let
`δ` be a derivation of `ℂ` and `δ'` a derivation of `Ω`. A point `y` of the torus has an image `Q`
in each factor `A`, and `δ` gives a tangent vector of `A` at `Q`; translated to the origin, this is
the logarithmic derivative of `Q`. Let `φ` take the logarithmic derivative of each `Q` along `δ` to
that of `φ Q` along `δ'`. Then `φ` takes the Wronskians `θ_b δ θ_c - θ_c δ θ_b` in the theta values
at `y` to the same forms for `δ'` in the values `φ θ`. -/
theorem wedge_map_of_logDeriv_eq {Ω : Type} [Field Ω] [Algebra K Ω] {φ : ℂ →+* Ω} {hφ}
    {δ : Derivation K ℂ ℂ} {δ' : Derivation K Ω Ω} {y}
    (moves : ∀ r, A.logDeriv δ' (A.pointsMap φ hφ (ψ.image y r)) =
      φ ∘ A.logDeriv δ (ψ.image y r)) :
    letI θ := τ.thetaBasis M y
    wedge (φ ∘ θ) (δ' ∘ φ ∘ θ) = φ ∘ wedge θ (δ ∘ θ) := by
  -- By the quotient rule it suffices that `δ' (φ z) = φ (δ z)` for the ratios `z = θ_c / θ_b`.
  ext ⟨b, c⟩
  let ratio (y) := τ.thetaBasis M y c / τ.thetaBasis M y b
  suffices same : δ' (φ (ratio y)) = φ (δ (ratio y)) by
    simp [Derivation.wedge_comp, ← same, ratio]
  -- The set `S` on which this holds contains the affine coordinates of the images, where both
  -- sides are given by the invariant vector fields and the logarithmic derivative. So automorphisms
  -- over `L(S)` fix the images.
  let S := {z | δ' (φ z) = φ (δ z)}
  have fixed (ρ : Gal(ℂ/adjoin L S)) (r) : ρ.restrictScalars L • ψ.image y r = ψ.image y r := by
    refine smul_eq_self_iff.2 fun U hU mem f ↦ ρ.commutes ⟨_, subset_adjoin _ _ ?_⟩
    have left := (A.logDeriv_eq_iff hU (mem.pointsMap φ hφ)).1 (moves r) f
    have right := (A.logDeriv_eq_iff hU mem (δ := δ)).1 rfl f
    simp only [pointValue_pointsMap mem] at left
    exact left.trans (by simpa using! congrArg φ right.symm)
  -- The ratio is algebraic over `L(S)`: its conjugates are ratios at points `y'` with the same
  -- images in `A`, and these points are countably many.
  have algebraic : IsAlgebraic (adjoin L S) (ratio y) := by
    refine Complex.isAlgebraic_of_countable_conjugates
      ((ψ.countable_fibre y).image ratio) fun ρ ↦ ?_
    have conj := defined (ρ.restrictScalars L)
    obtain ⟨y', values⟩ := conj.total.1 y
    exact ⟨y', funext fun r ↦ (conj.image values r).symm.trans (fixed ρ r),
      ((map_div₀ ρ ..).trans (values.div_eq c b)).symm⟩
  -- The difference `Δ` of the two sides is a derivation over the number field `L`.
  algebraize [φ, φ.comp (algebraMap L ℂ)]
  let Δ := (δ'.extendScalars L (δ'.apply_ringHom_eq_zero _)).compAlgebraMap ℂ -
    (Algebra.linearMap ℂ Ω).compDer (δ.extendScalars L (δ.apply_ringHom_eq_zero _))
  exact sub_eq_zero.1 <| Δ.apply_eq_zero_of_isAlgebraic (fun _ ↦ sub_eq_zero.2) algebraic

/-- **Conjugate directions have conjugate quadrics.** Let an automorphism `σ` of `ℂ` conjugate one
isogeny onto `A^α`, defined over the number field `L`, to another, and the theta basis `θ` to a
family `θ'` of real analytic functions. Each direction `w` has a conjugate `w'`: `σ` takes the
image of `w` under the tangent map to that of `w'`. If `θ_b dθ_c - θ_c dθ_b` along `w` is a
quadratic form in `θ` over `L`,
then `θ'_b dθ'_c - θ'_c dθ'_b` along `w'` is the conjugate form in `θ'`. -/
theorem exists_isQuadricAlong_of_isConjugate {i' : Algebra K ℂ}
    {ψ' : τ'.IsogenyToPower α A i'} {θ' : _ → ThetaChar ι M → ℂ}
    (analytic : ∀ y, AnalyticAt ℝ θ' y) (conj : ψ.IsConjugate M ψ' σ θ') (w) :
    ∃ w', ψ'.P *ᵥ w' = σ ∘ (ψ.P *ᵥ w) ∧ ∀ ⦃e⦄ ⦃r : _ → L⦄ ⦃p q⦄,
      τ.IsQuadricAlong (τ.thetaBasis M) w e (algebraMap L ℂ <| r ·) p q →
        τ'.IsQuadricAlong θ' w' e (σ <| algebraMap L ℂ <| r ·) p q := by
  -- The tangent map `P'` is invertible, so there is a conjugate direction.
  obtain ⟨w', velocity⟩ : ∃ w', ψ'.P *ᵥ w' = σ ∘ (ψ.P *ᵥ w) :=
    (linearIndependent_rows_of_det_ne_zero ψ'.det_ne_zero).mulVec_surjective _
  refine ⟨w', velocity, fun e r p q quadric ↦ ?_⟩
  -- Both sides are continuous, so it suffices to treat almost all points `y'`.
  suffices ae : ∀ᵐ y', wedge (θ' y') (fderiv ℝ θ' y' (τ'.periodMap.symm w')) e =
      ∑ η, σ (algebraMap L ℂ (r η)) * (θ' y' (p η) * θ' y' (q η)) by
    have : Continuous θ' := continuous_iff_continuousAt.2 (analytic · |>.continuousAt)
    have : Continuous (fderiv ℝ θ') :=
      continuous_iff_continuousAt.2 (analytic · |>.fderiv.continuousAt)
    simp only [wedge_apply] at ae
    exact congrFun ((Continuous.ae_eq_iff_eq volume (by fun_prop) (by fun_prop)).1 ae)
  -- Take generic points `y₀` and `y'`, with their derivations `δ` and `δ'`. For some `ρ` over the
  -- countable field `k = L(P w)`, the map `φ = σ ρ` takes `x = θ y₀` to a multiple of `θ' y'`.
  let k := adjoin L (Set.range (ψ.P *ᵥ w))
  have : Countable k := Algebra.EssFiniteType.countable L _
  have basis := τ.analyticAt_thetaBasis M
  obtain ⟨y₀, ⟨δ, derivative, moves⟩, matching⟩ := ((ψ.ae_exists_derivations basis).and
    (ae_exists_proportional_algEquiv_comp k basis analytic conj.total)).exists
  filter_upwards [ψ'.ae_exists_derivations analytic, matching]
    with y' ⟨δ', derivative', moves'⟩ ⟨y, (rel : Proportional (θ' y') (σ ∘ τ.thetaBasis M y)),
      (ρ : Gal(ℂ/k)), (same : Proportional (τ.thetaBasis M y) (ρ ∘ τ.thetaBasis M y₀))⟩
  let x := τ.thetaBasis M y₀
  let φ := (ρ.toRingEquiv.trans σ).toRingHom
  have conjugate : Proportional (θ' y') (φ ∘ x) := rel.trans (same.map σ)
  -- It takes the images of `y₀` in `A` to those of `y'`, and their logarithmic derivative `P w` to
  -- `P' w'`. Hence the forms `x_b δ x_c - x_c δ x_b` for `δ w` and `δ' w'` are conjugate.
  have fixes {z} (mem : z ∈ k) : φ z = σ z := congrArg σ (ρ.commutes ⟨z, mem⟩)
  have stable : ψ.IsConjugate M ψ _ (τ.thetaBasis M) := defined (ρ.restrictScalars L)
  have hφ : φ.comp i.algebraMap = i'.algebraMap := by
    conv_rhs => rw [← conj.comp_eq, ← stable.comp_eq]
    rfl
  have image (r) : A.pointsMap φ hφ (ψ.image y₀ r) = ψ'.image y' r :=
    calc _ = A.pointsMap _ conj.comp_eq (A.pointsMap _ stable.comp_eq (ψ.image y₀ r)) :=
          (A.pointsMap_pointsMap ..).symm
      _ = A.pointsMap _ conj.comp_eq (ψ.image y r) := by rw [stable.image same]
      _ = ψ'.image y' r := conj.image rel r
  have commutes : wedge (φ ∘ x) (δ' w' ∘ φ ∘ x) = φ ∘ wedge x (δ w ∘ x) := by
    refine ψ.wedge_map_of_logDeriv_eq defined (hφ := hφ) fun r ↦ ?_
    rw [image, moves', moves, velocity]
    exact funext fun _ ↦ (fixes (subset_adjoin _ _ ⟨_, rfl⟩)).symm
  -- So the quadric passes from `x` to `φ x` and to `θ' y'`.
  have at_x : wedge x (δ w ∘ x) e = ∑ η, algebraMap L ℂ (r η) * (x (p η) * x (q η)) :=
    derivative w ▸ quadric y₀
  have at_φx : wedge (φ ∘ x) (δ' w' ∘ φ ∘ x) e =
      ∑ η, σ (algebraMap L ℂ (r η)) * (φ (x (p η)) * φ (x (q η))) := by
    simp only [commutes, Function.comp_apply, at_x, map_mul, map_sum, fixes (k.algebraMap_mem _)]
  exact derivative' w' ▸ conjugate.symm.wedge_derivation_eq_sum at_φx

variable {w : AbsoluteValue ℂ ℝ} (quadrics : τ.HasBoundedQuadraticDerivs L M w W)
include hM quadrics

/-- The isogeny preserves the rationality of tangent vectors over `L`. Let `4 ∣ M`, and let `P` be
the tangent map of an isogeny onto `A^α` that is defined over the number field `L`. Let the rows of
`W` be tangent vectors along which each Wronskian of the theta functions is a quadratic form in
them, with coefficients in `L` of absolute value at most one at `w` (`HasBoundedQuadraticDerivs`).
Then the matrix `P Wᵀ`, whose columns are the images of the rows of `W`, has its entries in `L`. -/
theorem exists_lift_of_hasBoundedQuadraticDerivs : ∃ ν :
    Matrix ι ι L, ν.map (algebraMap L ℂ) = ψ.P * Wᵀ := by
  -- For `σ` over `L` the direction `w'` conjugate to `W j` has the same quadrics, so it is `W j`.
  have fixed (j l) (σ : Gal(ℂ/L)) : σ ((ψ.P *ᵥ W j) l) = (ψ.P *ᵥ W j) l := by
    obtain ⟨w', velocity : ψ.P *ᵥ w' = σ ∘ (ψ.P *ᵥ W j), conjugate⟩ :=
      ψ.exists_isQuadricAlong_of_isConjugate defined (analyticAt_thetaBasis M) (defined σ) (W j)
    have same : M • w' ᵥ* τ.wronskian M (M • 0) = M • W j ᵥ* τ.wronskian M (M • 0) := by
      ext e
      obtain ⟨r, p, q, -, quadric⟩ := quadrics j e
      simp only [← wedge_fderiv_thetaBasis, conjugate quadric 0, quadric 0]
      simp
    -- The Wronskians span the cotangent space, so they determine the direction.
    have even : Even M := .trans_dvd (by decide) hM
    obtain rfl : w' = W j := vecMul_injective_iff.2 (τ.linearIndependent_wronskian even _)
      (nsmul_right_injective (NeZero.ne M) same)
    exact (congrFun velocity l).symm
  choose ν hν using fun l j ↦ IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (fixed j l)
  exact ⟨of ν, ext hν⟩

variable {m : TopFormModel K A.functionField A.dim} {κ : K}
  (value : formPairing A.invariantVectorField (m.formIn K _) = algebraMap K _ κ)
include value

/-- **The bound at a complex place** `w = |σ ·|`. Let `4 ∣ M`. Let an isogeny onto `A^α` be defined
over `L`, with the degree `d` and the tangent map `P`, and let `g` be the dimension of the torus.
Let the rows of the matrix `W` be directions on the torus along which the Wronskians of the theta
functions are sums of `4 ^ g` products of two of them, with coefficients in `L` of size at most one
at `w`. Let the top form `m` on `A` have the value `κ` on the invariant vector fields and the `L²`
norm `‖m‖` at `w`. Then `w (κ ^ #α det (P Wᵀ))² ≤ loss² d ‖m‖ ^ (2 #α)`, where
`loss = g! (M ^ (2 g) 4 ^ g) ^ g` (`archimedeanLoss`). The left side is the squared size of the form
`m ∧ ⋯ ∧ m` of `A^α` on the images of the rows of `W`, so this bounds the norm of `m` from below. -/
theorem apply_det_sq_le_archSqNorm (apply_eq : ∀ t, w t = ‖σ t‖) :
    w (algebraMap K ℂ κ ^ Fintype.card α * (ψ.P * Wᵀ).det) ^ 2 ≤
      archimedeanLoss ι M ^ 2 * ψ.degree *
        (m.archSqNorm (.comp σ (algebraMap K ℂ))).toReal ^ Fintype.card α := by
  -- Conjugate `τ` to `τ'`, and from here on embed `K` in `ℂ` by `χ = σ ∘ i`. The conjugate
  -- isogeny `ψ'` has the tangent map `P'`.
  simp only [apply_eq, map_mul, map_pow, norm_mul, norm_pow]
  set loss : ℝ := ↑(archimedeanLoss ι M)
  set t := ‖σ (algebraMap K ℂ κ)‖
  set χ : K →+* ℂ := .comp σ (algebraMap K ℂ)
  let := χ.toAlgebra
  obtain ⟨τ', ψ', degree : ψ'.degree = ψ.degree, θ', ample, conj⟩ :=
    ψ.exists_isConjugate (σ := σ) hM rfl
  let V := A.covolume
  -- Along the conjugate directions `W'` the conjugate family `θ'` has the conjugate quadrics. So
  -- the volume of the torus of `τ'` bounds `det W'`.
  have even : Even M := by grind
  choose W' (velocity : ∀ j, ψ'.P *ᵥ W' j = σ ∘ (ψ.P *ᵥ W j)) conjugate using fun j ↦
    ψ.exists_isQuadricAlong_of_isConjugate defined (analyticAt_of_mem_thetaSpace even ample.mem)
      conj (W j)
  have det_le : ‖(of W').det‖ ^ 2 ≤ loss ^ 2 * τ'.imPart.det :=
    norm_det_sq_le_of_isQuadricAlong even ample.mem ample.ne_zero fun j e ↦
      have ⟨r, p, p', r_le, quadric⟩ := quadrics j e
      ⟨_, p, p', by simpa only [apply_eq] using r_le, conjugate j quadric⟩
  -- The isogeny `P'` compares this volume with the volume `V` of `A`.
  have det_eq : σ (ψ.P * Wᵀ).det = ψ'.P.det * (of W').det := by
    rw [RingEquiv.map_det, ← det_transpose (of W'), ← det_mul]
    exact congrArg det (ext fun l j ↦ (congrFun (velocity j) l).symm)
  have norm_eq : (m.archSqNorm χ).toReal = t ^ 2 * V := by
    simpa [V, A.covolume_pos.le] using!
      congrArg ENNReal.toReal (A.archSqNorm_eq_mul_covolume value)
  calc (t ^ Fintype.card α * ‖σ (ψ.P * Wᵀ).det‖) ^ 2
    _ ≤ (t ^ Fintype.card α) ^ 2 * (loss ^ 2 * (‖ψ'.P.det‖ ^ 2 * τ'.imPart.det)) := by
        grw [mul_pow, det_eq, norm_mul, mul_pow, det_le, mul_left_comm (loss ^ 2)]
    _ = (t ^ Fintype.card α) ^ 2 * (loss ^ 2 * (ψ.degree * V ^ Fintype.card α)) := by
        rw [ψ'.norm_det, degree]
    _ = loss ^ 2 * ψ.degree * (m.archSqNorm χ).toReal ^ Fintype.card α := by
        rw [norm_eq]
        ring

/-- **The bound at a prime** `w` of `L = K' k`, for the tangent map `P` of an isogeny onto `A^α`.
Let `4 ∣ M`, and let the isogeny be defined over `L`. Let the derivatives of the theta ratios along
the rows of `W` be quadratic forms in the ratios with `w`-integral coefficients in `L`
(`HasBoundedQuadraticDerivs`). Let the top form `m` on `A` have the value `κ` on the invariant
vector fields, and let `x ∈ K'` make `x m` regular at all valuation rings essentially smooth over
`𝓞 K'` (a smooth multiplier). Then `(x κ (n · discr k) ^ dim A) ^ #α det (P Wᵀ)` is `w`-integral,
where the integer `n` depends only on `M` and the dimension of the torus (`velocityDenominator`).
Here `(x κ) ^ #α det (P Wᵀ)` is the value of the form `x m ∧ ⋯ ∧ x m` of `A^α`
on the images of the rows of `W`. -/
theorem apply_multiplier_pow_mul_det_le_one {K' k : Type} [Field K'] [NumberField K']
    [Field k] [NumberField k] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L] [Algebra k L]
    (generates : adjoin K' (Set.range (algebraMap k L)) = ⊤) {v}
    (below : w.LiesOver (Place.finite v : Place L).abs)
    {x} (hx : x ∈ multiplierModule m (algebraMap K K')) :
    w ((algebraMap L ℂ (algebraMap K' L x) *
      algebraMap K ℂ (κ * (discr k * velocityDenominator ι M) ^ A.dim)) ^ Fintype.card α *
        (ψ.P * Wᵀ).det) ≤ 1 := by
  -- The matrix `ν = P Wᵀ` lies over `L`, so the bound is one at the prime `v` of `L`.
  obtain ⟨ν, ν_eq : (algebraMap L ℂ).mapMatrix ν = ψ.P * Wᵀ⟩ :=
    ψ.exists_lift_of_hasBoundedQuadraticDerivs hM defined quadrics
  let t := algebraMap K' L x * algebraMap K L (κ * (discr k * velocityDenominator ι M) ^ A.dim)
  suffices (Place.finite v).abs (t ^ Fintype.card α * ν.det) ≤ 1 by
    simpa [← below.apply, t, RingHom.map_det, ν_eq, ← IsScalarTower.algebraMap_apply] using this
  -- It suffices to bound the maximal minors `μ` of the rows of `ν` that belong to one factor `r`.
  refine (Place.isNonarchimedean_abs_finite v).apply_pow_mul_det_le_one_of_minors ψ.numbering
    fun r l ↦ ?_
  let μ := ν.submatrix (ψ.numbering ⟨r, ·⟩) l
  -- The rows of `W` give derivations `D` of the field `F` of the coordinates `s` of a generic
  -- point. They are integral on a model at `v`.
  obtain ⟨y, δ, derivative, moves⟩ := (ψ.ae_exists_derivations (analyticAt_thetaBasis M)).exists
  obtain ⟨F, s, same : Proportional (τ.thetaBasis M y) (F.val ∘ s), model, D,
      hD : ∀ j f, δ (W j) (F.val f) = F.val (D j f), integral⟩ :=
    exists_isIntegralModel (.trans_dvd (by decide) hM) (fun ρ ↦ (defined ρ).total.1 y) derivative
      quadrics (O := v.realValuation.valuationSubring) fun r ↦ (below.apply r).ge.trans
  -- An automorphism of `ℂ` over `F` fixes the coordinates, so `y` is its own conjugate, and so is
  -- the image of `y` in the factor `r`. Hence this image is a point `Q` over `F`.
  have fixed (ρ : Gal(ℂ/F)) : Proportional (τ.thetaBasis M y) (ρ ∘ τ.thetaBasis M y) :=
    have fixes : ρ ∘ F.val ∘ s = F.val ∘ s := funext (ρ.commutes <| s ·)
    same.trans (fixes ▸ (same.map ρ).symm)
  let ι_F := IsScalarTower.toAlgHom K F ℂ
  obtain ⟨Q, image : A.mapPoints ι_F Q = ψ.image y r⟩ := A.mem_range_mapPoints_iff.2
    fun ρ : Gal(ℂ/F) ↦ (defined (ρ.restrictScalars L)).image (fixed ρ) r
  -- Along `D (l j)` its logarithmic derivative is constant, the column `j` of `μ`.
  have velocity (j) : A.logDeriv ((D (l j)).restrictScalars K) Q = algebraMap L F ∘ μᵀ j :=
    F.val.injective.comp_left <| calc
      _ = A.logDeriv (δ (W (l j))) (A.mapPoints ι_F Q) :=
        (A.logDeriv_mapPoints _ (RingHom.toSemilinearMap _) (hD (l j)) Q).symm
      _ = (ψ.P *ᵥ W (l j)) ∘ (ψ.numbering ⟨r, ·⟩) := by rw [image, moves]
      _ = algebraMap L ℂ ∘ μᵀ j := funext fun _ ↦ (congrFun₂ ν_eq _ _).symm
  -- A logarithmic derivative on an integral model has a bounded denominator: the form `x m` is
  -- integral on it, up to the discriminant and the factor `n`.
  set n := velocityDenominator ι M
  have bound : v.realValuation
      (algebraMap K' L x * (algebraMap K L κ * ((discr k * n) ^ A.dim * μᵀ.det))) ≤ 1 :=
    A.valuation_mul_det_le_one value hx generates model (integral <| l ·) velocity
  simpa only [t, map_mul, map_pow, map_natCast, map_intCast, mul_assoc, det_transpose] using! bound

end IsogenyToPower

end SiegelSpace


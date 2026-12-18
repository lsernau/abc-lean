import Lib.Abelian.Form.MaurerCartan
import Lib.Derivation.Generators

/-!
# Invariant vector fields on the function field

This file extends the invariant vector fields of an abelian variety to its function field, and gives
a criterion for a point to be generic. Let `A` be an abelian variety of dimension `g` over a field
`K`. The étale coordinates at the origin give a basis `V₁, …, V_g` of invariant vector fields.
Differentiating a point `P ∈ A(S)` along a derivation `δ` of the ring `S` gives a tangent vector at
`P`. Its coordinates `θ₁, …, θ_g` in this basis are the logarithmic derivative of `P` (`logDeriv`).

The logarithmic derivative is characterised by `δ (s(P)) = ∑ θₗ (Vₗ s)(P)` for all functions `s` on
an affine neighbourhood (`logDeriv_eq_iff`). Dually it is the value of the invariant 1-forms
`∑ cₗ dxₗ` (`exists_logDeriv_eq_sum`). The `Vₗ` are a basis at each point (`isUnit_jacobian`). So in
characteristic zero a field-valued point with `g` independent logarithmic derivatives is generic,
given by an embedding of the function field (`mem_range_pointOfEmbedding_of_det_ne_zero`).
Conversely, in characteristic zero, a generic point has any given logarithmic derivative along some
derivation (`exists_derivation_extension_logDeriv_eq`). As logarithmic derivatives are additive, in
characteristic zero nonzero multiples of a generic point are generic, and so are its translates by
points over a field over which it is generic. The extended fields are `invariantVectorField`. At a
generic point an invariant top form is the determinant of the logarithmic derivatives, up to its
constant (`mul_jacobian_eq_mul_det`). The file is used for the exponential map, in
`Lib.Abelian.Variety.BasePointFree` and in `Lib.Abelian.LogGroup.Abelian`.
-/

open AlgebraicGeometry FunctionField IsScalarTower Matrix TrivSqZeroExt

noncomputable section

variable {K S F Ω : Type} [Field K] [CommRing S] [Algebra K S] [Field F] [Algebra K F] [Field Ω]
  [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] {A : AbelianVariety K}

namespace AbelianVariety

variable {U : A.toOver.left.Opens} (hU : IsAffineOpen U)
  {P : A.points (algebraMap K S)} {θ : Fin A.dim → S}

/-! ### The invariant vector fields on an affine open set -/

/-- A point `P` of an affine open set `U` has the logarithmic derivative `θ` along `δ` if and only
if `δ (s(P)) = ∑ₗ θₗ (Vₗ s)(P)` for every section `s` over `U`. -/
theorem logDeriv_eq_iff (hP : PointMem P U) {δ : Derivation K S S} : A.logDeriv δ P = θ ↔
    ∀ s, δ (pointValue P U s) = ∑ l, θ l * pointValue P U (A.invariantVectorFieldOn hU l s) := by
  have reduction : (fstHom K S S).comp (δ.toTrivSqZeroExt S) = .id K S := AlgHom.ext (by simp)
  refine (A.tangentCoord_eq_iff hU hP ?_).trans (by simp [pointValue_mapPoints hP, mul_comm])
  rw [A.mapPoints_mapPoints, reduction, A.mapPoints_id]

/-- **The invariant 1-forms.** Let the functions `xₗ` generate the coordinate ring of an affine open
set `U`. Then on `U` the `j`-th invariant form is `∑ cₗ dxₗ` for some sections `cₗ` over `U`: this
formula gives the `j`-th coordinate of the logarithmic derivative of any point `P` of `U` along any
derivation `δ` of its ring of values. -/
theorem exists_logDeriv_eq_sum (hU : IsAffineOpen U) {ι : Type} [Fintype ι]
    {x : ι → Γ(A.toOver.left, U)} (generate : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (j) : ∃ c : ι → Γ(A.toOver.left, U), ∀ (S : Type) [CommRing S] [Algebra K S]
      (δ : Derivation K S S) (P : A.points (algebraMap K S)), PointMem P U →
      A.logDeriv δ P j = ∑ l, pointValue P U (c l) * δ (pointValue P U (x l)) := by
  -- The forms `η` are the logarithmic derivative of the universal point along the universal
  -- derivation `d`.
  let B := Γ(A.toOver.left, U)
  let : Module Bᵐᵒᵖ Ω[B⁄K] := .compHom _ (RingEquiv.toOpposite B).symm.toRingHom
  have : IsCentralScalar B Ω[B⁄K] := ⟨fun _ _ ↦ rfl⟩
  let d := KaehlerDifferential.D K B
  let η := A.logDeriv d (universalPoint hU)
  -- By the chain rule the `dxₗ` generate all forms.
  have span : Submodule.span B (.range fun l ↦ d (x l)) = ⊤ :=
    KaehlerDifferential.eq_top_of_forall_D_mem <| generate.forall.2 fun p ↦ by
      rw [d.map_aeval_eq_sum_pderiv]
      exact sum_mem fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨c, expansion : ∑ l, c l • d (x l) = η j⟩ :=
    (Submodule.mem_span_range_iff_exists_fun B).1 (span.ge trivial)
  refine ⟨c, fun S _ _ δ P mem ↦ ?_⟩
  -- On the values at `P` the derivation `δ` is `f ∘ d` for a linear map `f`, so `f` takes `η` to
  -- the logarithmic derivative of `P`.
  algebraize [(valueAlgHom mem).toRingHom]
  let f := (δ.compAlgebraMap B).liftKaehlerDifferential
  have value (s : B) : algebraMap B S s = pointValue P U s := valueAlgHom_apply mem s
  have natural : A.logDeriv δ P = f ∘ η := by
    rw [← mapPoints_universalPoint hU mem]
    exact A.logDeriv_mapPoints _ { f with map_smul' := by simp [Algebra.smul_def, value, B] }
      (by simp [f, d, value]) _
  calc A.logDeriv δ P j = f (η j) := congrFun natural j
    _ = f (∑ l, c l • d (x l)) := congrArg f expansion.symm
    _ = _ := by simp [f, d, Algebra.smul_def, value, B]

/-- **The invariant vector fields are a basis at each point.** The Jacobian `det (Vₗ xⱼ)` of étale
coordinates `x` on an affine open set is a unit. -/
theorem isUnit_jacobian {x} (etale : Algebra.IsEtaleCoordinates K x) :
    IsUnit (jacobian (A.invariantVectorFieldOn hU) x) := by
  -- The partial derivatives are combinations of the `Vₗ`, with the logarithmic derivatives `μ` of
  -- the universal point as coefficients. Their Jacobian is one.
  let μ := of fun i ↦ A.logDeriv (partials K x i) (universalPoint hU)
  have chain : jacobian (partials K x) x = jacobian (A.invariantVectorFieldOn hU) x * μ.det :=
    jacobian_comp_eq_mul_det (.id K _)
      (fun i ↦ by simpa [μ] using (logDeriv_eq_iff hU (pointMem_universalPoint hU)).1 rfl) x
  refine .of_mul_eq_one μ.det ?_
  rw [← chain, etale.jacobian_eq_det, ← etale.coe_basis, Module.Basis.det_self]

/-- In characteristic zero, let a point over a field have, along `g` derivations of that field,
logarithmic derivatives that are the rows of an invertible matrix. Then the point is
generic: it is given by an embedding of the function field. -/
theorem mem_range_pointOfEmbedding_of_det_ne_zero [CharZero K] {δ : Fin A.dim → Derivation K Ω Ω}
    {P : A.points (algebraMap K Ω)} {μ : Matrix (Fin A.dim) (Fin A.dim) Ω}
    (moves : ∀ i, A.logDeriv (δ i) P = μ.row i) (ne : μ.det ≠ 0) :
    P ∈ Set.range A.pointOfEmbedding := by
  -- By the chain rule the values at `P` of étale coordinates `x` have a nonzero Jacobian for the
  -- `δᵢ`. So they are algebraically independent, and evaluation at `P` is injective.
  obtain ⟨U, hU, hP, x, etale⟩ := nonempty_etaleChart P
  have chain : jacobian δ (valueAlgHom hP ∘ x) =
      valueAlgHom hP (jacobian (A.invariantVectorFieldOn hU) x) * μ.det :=
    jacobian_comp_eq_mul_det _ (fun i ↦ by simpa using (logDeriv_eq_iff hU hP).1 (moves i)) x
  have independent : AlgebraicIndependent K (valueAlgHom hP ∘ x) :=
    Derivation.algebraicIndependent_of_det_ne_zero δ
      (chain.trans_ne (mul_ne_zero ((isUnit_jacobian hU etale).map _).ne_zero ne))
  have := hP.nonempty
  exact (mem_range_pointOfEmbedding_iff hU hP).2
    (etale.isTranscendenceBasis.injective_of_algebraicIndependent_comp independent)

/-! ### The invariant vector fields on the function field -/

variable (A) in
/-- **The invariant vector fields extend to the function field.** Let `V₁, …, V_g` be the basis of
invariant vector fields on `A` given by the étale coordinates at the origin. For each `l` there
is a `K`-derivation `V` of the function field of `A` that extends `Vₗ`. This is expressed by the
logarithmic derivative of the generic point along `V`, that is, its derivative translated to the
tangent space at the origin: it is the `l`-th basis vector. -/
theorem exists_derivation_logDeriv_eq_single (l : Fin A.dim) : ∃ V :
    Derivation K A.functionField A.functionField,
    A.logDeriv V (A.pointOfEmbedding (.id K _)) = Pi.single l 1 := by
  -- The function field is a localisation of the ring `B` of an affine open set, so `Vₗ` extends to
  -- it.
  obtain ⟨U, hU, mem⟩ := (A.pointOfEmbedding (.id K _)).exists_isAffineOpen_pointMem
  have := mem.nonempty
  let B := Γ(A.toOver.left, U)
  have := functionField_isFractionRing_of_isAffineOpen _ _ hU
  have : Algebra.FormallySmooth B A.functionField := .of_isLocalization (nonZeroDivisors B)
  obtain ⟨V, extension :
      ∀ s, V (algebraMap B _ s) = algebraMap B _ (A.invariantVectorFieldOn hU l s)⟩ :=
    Algebra.FormallySmooth.exists_derivation_extension A.functionField
      ((Algebra.linearMap B A.functionField).compDer (A.invariantVectorFieldOn hU l))
  -- The value of a section at the generic point is its image in the function field.
  exact ⟨V, (A.logDeriv_eq_iff hU mem).2 fun s ↦ by
    simpa [pointValue_pointOfEmbedding, Pi.single_apply] using! extension s⟩

variable (A) in
/-- The `l`-th invariant vector field `Vₗ`, as a derivation of the function field. Along it the
logarithmic derivative of the generic point is the `l`-th basis vector. -/
def invariantVectorField (l : Fin A.dim) : Derivation K A.functionField A.functionField :=
  (A.exists_derivation_logDeriv_eq_single l).choose

variable (A) in
theorem logDeriv_invariantVectorField (l : Fin A.dim) :
    A.logDeriv (A.invariantVectorField l) (A.pointOfEmbedding (.id K _)) = Pi.single l 1 :=
  (A.exists_derivation_logDeriv_eq_single l).choose_spec

/-- On the sections over an affine open set, the invariant vector fields of the function field agree
with those of that open set. -/
theorem invariantVectorField_germToFunctionField [Nonempty U] (l : Fin A.dim)
    (s : Γ(A.toOver.left, U)) :
    A.invariantVectorField l (A.toOver.left.germToFunctionField U s) =
      A.toOver.left.germToFunctionField U (A.invariantVectorFieldOn hU l s) := by
  simpa [pointValue_pointOfEmbedding, Pi.single_apply] using!
    (A.logDeriv_eq_iff hU (pointMem_pointOfEmbedding _)).1 (A.logDeriv_invariantVectorField l) s

/-- The point given by an embedding `χ` of the function field has the logarithmic derivative `θ`
along `δ` if and only if `δ (χ f) = ∑ₗ θₗ χ (Vₗ f)` for every rational function `f`. -/
theorem logDeriv_pointOfEmbedding_eq_iff {χ : A.functionField →ₐ[K] Ω} {δ : Derivation K Ω Ω} {θ} :
    A.logDeriv δ (A.pointOfEmbedding χ) = θ ↔
      ∀ f, δ (χ f) = ∑ l, θ l * χ (A.invariantVectorField l f) := by
  -- Read both sides on an affine open set; each function is regular on one.
  refine ⟨fun eq f ↦ ?_, fun eq ↦ ?_⟩
  · obtain ⟨U, hU, _, s, rfl⟩ := A.exists_germToFunctionField_eq f
    simpa [pointValue_pointOfEmbedding, invariantVectorField_germToFunctionField hU] using
      (logDeriv_eq_iff hU (pointMem_pointOfEmbedding χ)).1 eq s
  · obtain ⟨U, hU, mem⟩ := (A.pointOfEmbedding χ).exists_isAffineOpen_pointMem
    have := mem.nonempty
    simp [logDeriv_eq_iff hU mem, pointValue_pointOfEmbedding, eq,
      invariantVectorField_germToFunctionField hU]

/-- **Chain rule.** Let the top form `ψ dx₁ ∧ ⋯ ∧ dx_g` have the constant value `κ` on the invariant
vector fields, and let the logarithmic derivatives of a generic point `χ` along the derivations `δ`
be the rows of `μ`. Then the image of the form under `χ` has the value `κ det μ` on these
derivations. -/
theorem mul_jacobian_eq_mul_det {χ : A.functionField →ₐ[K] Ω} {δ : Fin A.dim → Derivation K Ω Ω}
    {μ : Matrix (Fin A.dim) (Fin A.dim) Ω}
    (moves : ∀ i, A.logDeriv (δ i) (A.pointOfEmbedding χ) = μ.row i) {ψ : A.functionField} {x κ}
    (value : formPairing A.invariantVectorField (ψ • topWedge K x) = algebraMap K _ κ) :
    χ ψ * jacobian δ (χ ∘ x) = algebraMap K Ω κ * μ.det := by
  rw [jacobian_comp_eq_mul_det χ fun i ↦ A.logDeriv_pointOfEmbedding_eq_iff.1 (moves i),
    ← χ.commutes, ← value, map_smul, formPairing_topWedge, smul_eq_mul, map_mul, mul_assoc]
  rfl

/-- Let the point `χ` be generic over a field `F` of characteristic zero: the values at `χ` of `g`
functions `x` are algebraically independent over `F`. Then each derivation `D` of `F` extends to one
along which `χ` has a prescribed logarithmic derivative `θ`. -/
theorem exists_derivation_extension_logDeriv_eq [CharZero K] {χ : A.functionField →ₐ[K] Ω}
    {x : Fin A.dim → A.functionField} (generic : AlgebraicIndependent F (χ ∘ x))
    (D : Derivation K F F) (θ : Fin A.dim → Ω) :
    ∃ δ : Derivation K Ω Ω, δ.Extends D ∧ A.logDeriv δ (A.pointOfEmbedding χ) = θ := by
  -- Take the extension `δ` that agrees on `x` with `V = ∑ θₗ Vₗ`.
  have := Algebra.charZero_of_charZero K F
  algebraize [χ.toRingHom]
  let V := ∑ l, θ l • (Algebra.linearMap _ Ω).compDer (A.invariantVectorField l)
  obtain ⟨δ, extension, value⟩ := D.exists_extends generic fun j ↦ V (x j)
  -- As `x` is a transcendence basis, the two agree on all functions.
  have basis : IsTranscendenceBasis K x := isTranscendenceBasis_of_algebraicIndependent
    ((generic.restrictScalars (algebraMap K F).injective).of_comp χ)
  have agree : δ.compAlgebraMap _ = V := derivation_ext basis value
  exact ⟨δ, extension,
    A.logDeriv_pointOfEmbedding_eq_iff.2 fun f ↦ congr($agree f).trans (by simp [V]; rfl)⟩

/-! ### Translates and multiples of generic points -/

variable [CharZero K]

/-- In characteristic zero, the sum of a point `P` over `F` and a point `χ` that is generic over `F`
is generic, that is, given by an embedding of the function field. Here `χ` is generic over `F` in
the sense that `dim A` functions have values at `χ` that are algebraically independent over `F`. -/
theorem add_mem_range_pointOfEmbedding (P : A.points (algebraMap K F))
    {χ : A.functionField →ₐ[K] Ω} {x : Fin A.dim → A.functionField}
    (generic : AlgebraicIndependent F (χ ∘ x)) :
    A.mapPoints (toAlgHom K F Ω) P + A.pointOfEmbedding χ ∈ Set.range A.pointOfEmbedding := by
  -- Along some derivations `δ` over `F` the logarithmic derivatives of `χ` are the unit vectors,
  -- and those of `P` are zero.
  choose δ constant moves using fun l ↦
    A.exists_derivation_extension_logDeriv_eq generic 0 (Pi.single l 1)
  have rest (l) : A.logDeriv (δ l) (A.mapPoints (toAlgHom K F Ω) P) = 0 :=
    A.logDeriv_mapPoints_eq_zero _ (fun f ↦ by simpa using constant l f) P
  exact A.mem_range_pointOfEmbedding_of_det_ne_zero (δ := δ) (μ := 1)
    (fun l ↦ by simp [rest, moves, ← diagonal_one, row_diagonal]) (by simp)

variable (A) in
/-- In characteristic zero, multiplication by `n ≠ 0` is dominant: `n` times the generic point is
again given by an embedding of the function field. -/
theorem nsmul_mem_range_pointOfEmbedding {n : ℕ} (hn : n ≠ 0) :
    n • A.pointOfEmbedding (.id K A.functionField) ∈ Set.range A.pointOfEmbedding := by
  -- It multiplies logarithmic derivatives by `n`, so they stay independent.
  have : CharZero A.functionField := Algebra.charZero_of_charZero K _
  refine A.mem_range_pointOfEmbedding_of_det_ne_zero (δ := A.invariantVectorField)
    (μ := .diagonal fun _ ↦ n) (fun l ↦ ?_) (by simp [hn])
  rw [map_nsmul, A.logDeriv_invariantVectorField, Matrix.row_diagonal, ← Pi.single_smul,
    nsmul_one]

variable (A) in
/-- The pull-back `[n]^*` of rational functions along multiplication by `n ≠ 0`, in characteristic
zero. -/
def nsmulPullback {n : ℕ} (hn : n ≠ 0) : A.functionField →ₐ[K] A.functionField :=
  (A.nsmul_mem_range_pointOfEmbedding hn).choose

/-- In characteristic zero, the generic point given by `a ∘ [n]^*` is `n` times the one given by
`a`. -/
theorem pointOfEmbedding_comp_nsmulPullback {n : ℕ} (hn : n ≠ 0) (a : _ →ₐ[K] Ω) :
    A.pointOfEmbedding (a.comp (A.nsmulPullback hn)) = n • A.pointOfEmbedding a := by
  rw [← A.mapPoints_pointOfEmbedding, nsmulPullback,
    (A.nsmul_mem_range_pointOfEmbedding hn).choose_spec, map_nsmul, A.mapPoints_pointOfEmbedding,
    a.comp_id]

end AbelianVariety

end

import Lib.Abelian.Form.InvariantField
import Lib.CommAlg.Smooth.Normal
import Lib.Elimination.Root.Family
import Lib.Projective.Cone.Proportional
import Lib.Valuation.Place.SpecializationExtension

/-!
# Morphisms from an abelian variety to projective space

This file proves a weak form of the projectivity of an abelian variety `A` over a field `K` of
characteristic zero: there is a morphism to projective space with finite fibres
(`exists_finiteMorphismToProj`). It is the source of the theta functions on `A(ℂ)`. A morphism is
described as in classical algebraic geometry, by a map on complex points that is given near each
point by regular functions (`FiniteMorphismToProj`).

A point is called generic if it is given by an embedding of the function field `F`. Let `x₁, …, x_g`
be a transcendence basis of `F / K`, and `ξ`, `χ` two independent generic points. For each `j` the
`g + 1` functions `(x_j (ξ + χ), x (χ))` satisfy one equation `Φ j`, with functions of `ξ` as
coefficients. The coefficients of the product of these equations are the coordinates of the
morphism. They have no base point: for a complex point `P` and `χ` generic over `ℂ` the sum `P + χ`
is still generic, so some multiple of the product is defined and nonzero at `ξ = P`, and by
Kronecker's theorem on coefficients so is a scalar multiple. Its roots determine `P + χ`, hence `P`,
up to finitely many choices.

Reference: Edixhoven, van der Geer, Moonen, Abelian Varieties (draft), ch. II, Thm (2.25).
-/

open AlgebraicGeometry FunctionField IsScalarTower MvPolynomial

noncomputable section

/-! ### Divisors of a polynomial over a normal ring -/

section Normal

variable {R F S ι : Type*} [CommRing R] [IsIntegrallyClosed R] [Field F] [Algebra R F]
  [IsFractionRing R F] [CommRing S] [Algebra R S]

/-- Let `R` be integrally closed with fraction field `F`, and let the polynomial `Φ` over `F` divide
the polynomial `Ψ` over `R`. If a homomorphism `ev` does not vanish at `Ψ`, then some scalar
multiple `G` of `Φ` is a polynomial over `R` with `ev G ≠ 0`. -/
theorem MvPolynomial.exists_map_eq_C_mul_and_ne_zero_of_dvd {Φ : MvPolynomial ι F}
    {Ψ : MvPolynomial ι R} (dvd : Φ ∣ Ψ.map (algebraMap R F)) (ev : MvPolynomial ι R →ₐ[R] S)
    (ne : ev Ψ ≠ 0) : ∃ m G, map (algebraMap R F) G = C m * Φ ∧ ev G ≠ 0 := by
  -- By Kronecker's theorem each coefficient of the cofactor `M` gives a multiple `G ν` over `R`.
  obtain ⟨M, eq⟩ := dvd
  have lifts (ν) : C (M.coeff ν) * Φ ∈ Set.range (map (algebraMap R F)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun _ mem ↦ ?_
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 mem
    rw [coeff_C_mul]
    exact IsIntegrallyClosed.isIntegral_iff.1 <| AddMonoidAlgebra.isIntegral_coeff_mul_coeff
      (fun κ ↦ by simpa only [mul_comm M, ← eq, coeff_map] using isIntegral_algebraMap) ν μ
  choose G map_eq using lifts
  have sum_eq : Ψ = ∑ ν ∈ M.support, G ν * monomial ν 1 := by
    refine map_injective _ (IsFractionRing.injective R F) ?_
    simp [eq, map_eq, mul_right_comm _ Φ, C_mul_monomial, ← Finset.sum_mul, mul_comm Φ]
  -- So `ev` cannot vanish at all `G ν`.
  by_contra! zero
  have vanishes (ν) : ev (G ν) = 0 := zero _ _ (map_eq ν)
  simp [sum_eq, vanishes] at ne

end Normal

/-- Only finitely many `K`-embeddings of a finitely generated field `F / K` in a field `E` take
given values on a transcendence basis. -/
theorem IsTranscendenceBasis.finite_setOf_comp_eq {K F E : Type} [Field K] [Field F]
    [Field E] [Algebra K F]
    [Algebra K E] [Algebra.EssFiniteType K F] {g : ℕ} {x : Fin g → F}
    (hx : IsTranscendenceBasis K x)
    (c : Fin g → E) : {χ : F →ₐ[K] E | χ ∘ x = c}.Finite := by
  -- They all agree with one of them, `χ₀`, on `M = K(x)`. So they are embeddings over `M`.
  by_contra infinite
  obtain ⟨χ₀, rfl⟩ := Set.Infinite.nonempty infinite
  let M := IntermediateField.adjoin K (Set.range x)
  have := hx.finiteDimensional_adjoin
  algebraize [(χ₀.comp M.val).toRingHom]
  have agree (χ : F →ₐ[K] E) (eq : χ ∘ x = χ₀ ∘ x) : χ.comp M.val = χ₀.comp M.val :=
    IntermediateField.adjoin_algHom_ext K fun _ ⟨j, mem⟩ ↦ mem ▸ congrFun eq j
  exact infinite <| (Set.finite_range fun χ : F →ₐ[M] E ↦ χ.restrictScalars K).subset
    fun χ eq ↦ ⟨⟨χ, AlgHom.congr_fun (agree χ eq)⟩, rfl⟩

/-- Let `x` be a transcendence basis of `F / K`, and `χ` an embedding of `F` in `L`. If a place of
`L` over `K` takes `χ ∘ x` to an algebraically independent tuple `T`, then it is finite at all
values of `χ`, and so takes `χ` to an embedding `χ'` with `χ' ∘ x = T`. -/
theorem IsTranscendenceBasis.exists_algHom_of_placeOver {K F L E ι : Type} [Field K] [Field F]
    [Field L] [Field E] [Algebra K F] [Algebra K L] [Algebra K E] {x : ι → F} {T : ι → E}
    (hx : IsTranscendenceBasis K x) (hT : AlgebraicIndependent K T) {χ : F →ₐ[K] L}
    (φ : PlaceOver K L E) (value : ∀ j, χ (x j) ∈ φ.ring ∧ φ.toSpecialization (χ (x j)) = T j) :
    ∃ χ' : F →ₐ[K] E, χ' ∘ x = T ∧ ∀ f, χ f ∈ φ.ring ∧ φ.toSpecialization (χ f) = χ' f := by
  -- The values define a homomorphism `ρ` on the ring `O` of the `f` with `χ f` finite. It takes the
  -- basis to `T`, so it is injective. But it would kill the inverse of a pole, so `O = F`.
  let O := φ.isAlgHomOn.subalgebra.comap χ
  let ρ : O →ₐ[K] E :=
    (φ.isAlgHomOn.toAlgHom subset_rfl).comp ((χ.comp O.val).codRestrict _ Subtype.property)
  let t (j) : O := ⟨x j, (value j).1⟩
  have basis : IsTranscendenceBasis K t := .of_comp O.val Subtype.val_injective hx
  have image : ρ ∘ t = T := funext fun j ↦ (value j).2
  have injective : Function.Injective ρ :=
    basis.injective_of_algebraicIndependent_comp (by rwa [image])
  have finite (f) : χ f ∈ φ.ring := by
    by_contra pole
    obtain ⟨mem, zero⟩ : χ f⁻¹ ∈ φ.ring ∧ φ.toSpecialization (χ f⁻¹) = 0 := by
      simpa using φ.inv_mem_and_eq_zero pole
    have inv_eq : (⟨f⁻¹, mem⟩ : O) = 0 := (map_eq_zero_iff ρ injective).1 zero
    obtain rfl : f = 0 := inv_eq_zero.1 congr(($inv_eq).1)
    simp at pole
  exact ⟨ρ.comp ((AlgHom.id K F).codRestrict O finite), image, fun f ↦ ⟨finite f, rfl⟩⟩

/-- Let the tuple `t` be algebraically independent over `F`. The polynomials over `F` that vanish at
`(s, t)` are the multiples of one equation `Φ`, which is zero if there is no relation. -/
theorem AlgebraicIndependent.exists_forall_aeval_eq_zero_iff_dvd {F L : Type} [Field F] [Field L]
    [Algebra F L] {g : ℕ} {t : Fin g → L} (ht : AlgebraicIndependent F t) (s : L) :
    ∃ Φ, ∀ Ψ, aeval (R := F) (Option.elim · s t) Ψ = 0 ↔ Φ ∣ Ψ := by
  by_cases free : AlgebraicIndependent F (Option.elim · s t)
  · exact ⟨0, by simp [map_eq_zero_iff _ free]⟩
  · exact (ht.exists_prime_forall_aeval_eq_zero_iff_dvd free (.refl _)).imp fun _ ↦ And.right

namespace AbelianVariety

variable {K E L : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  {A : AbelianVariety K}

/-! ### Morphisms to projective space -/

variable (A) in
/-- A morphism with finite fibres from `A` to a projective space. It is described by its values at
the complex points, along all embeddings of `K` in `ℂ`. -/
structure FiniteMorphismToProj where
  /-- The indices of the homogeneous coordinates. -/
  ι : Type
  [fintype : Fintype ι]
  /-- Homogeneous coordinates of the image of a complex point. -/
  coord {i : K →+* ℂ} (P : A.points i) : ι → ℂ
  /-- Near each point `P` there are regular functions `r`, not all zero at `P`, whose values are
  homogeneous coordinates of the image wherever they are not all zero. -/
  regular {i : K →+* ℂ} (P : A.points i) : ∃ V, ∃ r : ι → Γ(A.toOver.left, V),
    PointMem P V ∧ pointValue P V ∘ r ≠ 0 ∧ ∀ {i'} {Q : A.points i'},
      PointMem Q V → pointValue Q V ∘ r ≠ 0 → Proportional (coord Q) (pointValue Q V ∘ r)
  /-- Only finitely many points have the same image as a given one. -/
  finite_fibre {i} (P : A.points i) : {Q : A.points i | Proportional (coord P) (coord Q)}.Finite

namespace FiniteMorphismToProj

attribute [instance] fintype

variable (f : A.FiniteMorphismToProj) {i i' : K →+* ℂ}

/-- The image under `f` of the conjugate of `P` by `σ` is the conjugate of the image of `P`, as
points of projective space. -/
theorem proportional_coord_pointsMap {σ : ℂ ≃+* ℂ} (hσ : (σ : ℂ →+* ℂ).comp i = i')
    (P : A.points i) : Proportional (f.coord (A.pointsMap _ hσ P)) (σ ∘ f.coord P) := by
  obtain ⟨V, r, mem, ne, value⟩ := f.regular P
  have conjugate : pointValue (A.pointsMap _ hσ P) V ∘ r = σ ∘ pointValue P V ∘ r :=
    funext fun j ↦ pointValue_pointsMap mem _ hσ (r j)
  have ne' : σ ∘ pointValue P V ∘ r ≠ 0 := by simpa [funext_iff] using ne
  refine (value (mem.pointsMap _ hσ) (conjugate.trans_ne ne')).trans ?_
  rw [conjugate]
  exact ((value mem ne).map σ).symm

end FiniteMorphismToProj

/-! ### Translates by a generic point -/

/-- The generic point `ψ` reduces to the generic point `ψ'` at the place `π` if and only if `π` is
finite at each `ψ f` and has the value `ψ' f` there. -/
theorem reduction_pointOfEmbedding_eq_iff (π : PlaceOver K L E) {ψ : A.functionField →ₐ[K] L}
    {ψ' : A.functionField →ₐ[K] E} :
    A.reduction π (A.pointOfEmbedding ψ) = A.pointOfEmbedding ψ' ↔
      ∀ f, ψ f ∈ π.ring ∧ π.toSpecialization (ψ f) = ψ' f := by
  refine ⟨fun reduces f ↦ ?_, fun values ↦ reduction_mapPoints _ values _⟩
  -- Each function is a section `s` near the generic point `ψ'`.
  obtain ⟨U, -, _, s, rfl⟩ := A.exists_germToFunctionField_eq f
  have mem := pointMem_pointOfEmbedding (U := U) ψ'
  simp only [← pointValue_pointOfEmbedding, ← reduces] at mem ⊢
  exact mem.of_reduction.2 s

section Translate

variable {x : Fin A.dim → A.functionField} (hx : IsTranscendenceBasis K x)
  {ψ : A.functionField →ₐ[K] L} {t : Fin A.dim → L} [Algebra K ℂ] [Algebra ℂ E]
  [IsScalarTower K ℂ E] {T : Fin A.dim → E} {P : A.points (algebraMap K ℂ)}

variable (x T) in
/-- The generic point `ψ` is a translate `P + χ` of the point `P` over `R` by a generic point `χ`
with `x (χ) = T`. We call it a translate of `P` with the coordinates `T`. If `x` is a transcendence
basis, there are only finitely many such `χ`, so `ψ` and `T` determine the image of `P` in `A(E)` up
to finitely many choices. -/
def IsTranslate {R : Type} [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E]
    (P : A.points (algebraMap K R)) (ψ : A.functionField →ₐ[K] E) : Prop :=
  ∃ χ : _ →ₐ[K] E, χ ∘ x = T ∧
    A.pointOfEmbedding ψ = A.mapPoints (toAlgHom K R E) P + A.pointOfEmbedding χ

include hx

/-- Let `x` be a transcendence basis of the function field. Only finitely many complex points have a
translate `ψ` with the given coordinates `T` (`IsTranslate`) whose values `x_j (ψ)` all lie in a
given finite set `Z`. -/
theorem finite_setOf_isTranslate {Z : Set E} (hZ : Z.Finite) :
    {P : A.points (algebraMap K ℂ) | ∃ ψ, IsTranslate x T P ψ ∧ ∀ j, ψ (x j) ∈ Z}.Finite := by
  -- There are finitely many `ψ` and `χ`, and `P = ψ - χ`.
  have sums : {ψ : _ →ₐ[K] E | ∀ j, ψ (x j) ∈ Z}.Finite :=
    (Set.Finite.pi' fun _ ↦ hZ).preimage' (f := fun ψ : _ →ₐ[K] E ↦ ψ ∘ x)
      fun c _ ↦ hx.finite_setOf_comp_eq c
  have differences :=
    sums.image2 (A.pointOfEmbedding · - A.pointOfEmbedding ·) (hx.finite_setOf_comp_eq T)
  refine (differences.preimage (A.mapPoints_injective (toAlgHom K ℂ E)).injOn).subset ?_
  rintro P ⟨ψ, ⟨χ, above, sum⟩, mem⟩
  exact ⟨ψ, mem, χ, above, sub_eq_of_eq_add sum⟩

variable (hT : AlgebraicIndependent ℂ T)
include hT

section Specialization

/- Here `Q` is a point over a ring `R` with the image `P` in `A(ℂ)`, and `ψ` is a translate of `Q`
with the coordinates `t`. -/
variable {R : Type} [CommRing R] [Algebra K R] [Algebra R L] [Algebra R ℂ] [Algebra R E]
  [IsScalarTower K R L] [IsScalarTower K R ℂ] [IsScalarTower K R E] [IsScalarTower R ℂ E]
  {Q : A.points (algebraMap K R)} (translate : IsTranslate x t Q ψ)
  (special : A.mapPoints (toAlgHom K R ℂ) Q = P)
include translate special

/-- Translates specialize to translates. Let `x` be a transcendence basis of the function field, and
let `ψ` be a translate of the point `Q` over `R` with the coordinates `t`. Let `φ` be a place of `L`
over `R` (`PlaceOver`), so that it takes `Q` to the complex point `P`. If it takes `t` to a tuple
`T` that is algebraically independent over `ℂ`, then it takes `ψ` to a translate `ψ'` of `P` with
the coordinates `T`: at each `ψ f` it is finite and has the value `ψ' f`. -/
theorem exists_isTranslate_of_placeOver (φ : PlaceOver R L E)
    (value : ∀ j, t j ∈ φ.ring ∧ φ.toSpecialization (t j) = T j) :
    ∃ ψ', IsTranslate x T P ψ' ∧ ∀ f, ψ f ∈ φ.ring ∧ φ.toSpecialization (ψ f) = ψ' f := by
  -- Let `ψ = Q + χ`. The place, read as a place `π` over `K`, takes `χ` to an embedding `χ'` with
  -- the coordinates `T`. So `ψ` reduces to the translate `ψ' = P + χ'`.
  obtain ⟨χ, rfl, sum⟩ := translate
  have over_K := φ.isAlgHomOn.restrictScalars K
  let π : PlaceOver K L E :=
    { φ with
      algebraMap_mem := over_K.algebraMap_mem
      hom_algebraMap c := (φ.toSpecialization_coe _).symm.trans (over_K.map_algebraMap c) }
  obtain ⟨χ', image, reduced⟩ :=
    hx.exists_algHom_of_placeOver (hT.restrictScalars (algebraMap K ℂ).injective) π value
  obtain ⟨ψ', sum'⟩ := add_mem_range_pointOfEmbedding P (χ := χ') (by rwa [image])
  have reduces : A.reduction π (A.pointOfEmbedding ψ) = A.pointOfEmbedding ψ' := by
    rw [sum, sum', ← special, A.mapPoints_mapPoints, map_add]
    congr 1
    · exact reduction_mapPoints _ (fun a ↦ ⟨φ.algebraMap_mem a,
        (φ.toSpecialization_algebraMap a).trans (algebraMap_apply R ℂ E a)⟩) Q
    · exact (reduction_pointOfEmbedding_eq_iff π).2 reduced
  exact ⟨ψ', ⟨χ', image, sum'⟩, (reduction_pointOfEmbedding_eq_iff π).1 reduces⟩

variable [IsAlgClosed E]

/-- Let `ψ` be a translate of `Q` with the coordinates `t`, and let `T` be algebraically independent
over `ℂ`. Then some polynomial relation over `R` between `x_j (ψ)` and `t` fails at `(0, T)`. -/
theorem exists_relation_aeval_ne_zero (j) : ∃ Ψ : MvPolynomial _ R,
    aeval (Option.elim · (ψ (x j)) t) Ψ = 0 ∧ aeval (Option.elim · 0 T) Ψ ≠ 0 := by
  -- Otherwise a place takes these values to `(0, T)`. It takes `ψ` to an embedding `ψ'` that kills
  -- `x j`.
  by_contra! specializes
  obtain ⟨φ, value⟩ := SpecializesOver.exists_placeOver specializes
  obtain ⟨ψ', -, image⟩ :=
    exists_isTranslate_of_placeOver hx hT translate special φ (value <| some ·)
  have zero : ψ' (x j) = 0 := (image (x j)).2.symm.trans (value none).2
  exact hx.1.ne_zero j ((map_eq_zero ψ').1 zero)

/-- Relations of a generic translate hold at a special one. Let `ψ` be a translate of `Q` with the
coordinates `t`, where `Q` is a point over `R` whose image in `A(ℂ)` is `P`. Let `t` be
algebraically independent over `R`, and let the tuple `T`, in an algebraically closed field `E`, be
so over `ℂ`. Then `P` has one translate `ψ'` over `E` with the coordinates `T` such that, for every
`j`, each polynomial over `R` that vanishes at `(x_j (ψ), t)` also vanishes at `(x_j (ψ'), T)`. -/
theorem exists_isTranslate_specializesOver (free : AlgebraicIndependent R t) :
    ∃ ψ', IsTranslate x T P ψ' ∧ ∀ j,
      SpecializesOver R (Option.elim · (ψ (x j)) t) (Option.elim · (ψ' (x j)) T) := by
  -- Some place takes the independent `t` to `T`. It takes `ψ` to a translate `ψ'`.
  obtain ⟨φ, value⟩ := (free.specializesOver T).exists_placeOver
  obtain ⟨ψ', translate', image⟩ := exists_isTranslate_of_placeOver hx hT translate special φ value
  exact ⟨ψ', translate', fun j ↦
    φ.isAlgHomOn.specializesOver_of_apply_eq (Option.forall.2 ⟨image (x j), value⟩)⟩

end Specialization

/-- **No base point.** Let `ψ` be a translate of the generic point `ξ` whose coordinates `t` are
algebraically independent over the function field. Let the polynomial `Φ j` in `1 + g` variables
generate the relations of `(x_j (ψ), t)` over the function field. Near each complex point `P` some
scalar multiple `G` of `∏ Φ j` has regular coefficients, and its value `p` at `P` is not zero. More
precisely `p (0, T) ≠ 0` for a tuple `T` that is algebraically independent over `ℂ`, and the roots
of `p (·, T)` include the values `x_j (ψ')` at a translate `ψ'` of `P` with the coordinates `T`. -/
theorem exists_regular_multiple_isTranslate_root [IsAlgClosed E] [Algebra A.functionField L]
    [IsScalarTower K A.functionField L]
    (translate : IsTranslate x t (A.pointOfEmbedding (.id K _)) ψ)
    (free : AlgebraicIndependent A.functionField t)
    {Φ : Fin A.dim → MvPolynomial _ A.functionField}
    (dvd_iff : ∀ j Ψ, aeval (Option.elim · (ψ (x j)) t) Ψ = 0 ↔ Φ j ∣ Ψ) :
    ∃ (V : A.toOver.left.Opens) (_ : Nonempty V), PointMem P V ∧ ∃ G m,
      map (algebraMap Γ(A.toOver.left, V) _) G = C m * ∏ j, Φ j ∧ ∃ p : MvPolynomial _ ℂ,
      (∀ μ, p.coeff μ = pointValue P V (G.coeff μ)) ∧ aeval (Option.elim · 0 T) p ≠ 0 ∧
        ∃ ψ', IsTranslate x T P ψ' ∧ ∀ j, aeval (Option.elim · (ψ' (x j)) T) p = 0 := by
  -- We find a relation over the ring `R` of an affine neighbourhood `V` of `P` that does not vanish
  -- at `(0, T)`, reduce it to a multiple `G` of `∏ Φ j`, and specialize `G` from `ξ` to `P`.
  -- The ring `R` is normal and has the fraction field `F`.
  obtain ⟨V, hV, hP⟩ := P.exists_isAffineOpen_pointMem
  have := hP.nonempty
  let F := A.functionField
  let R := Γ(A.toOver.left, V)
  have : Algebra.Smooth K R := (Curve.AffineChart.ofIsAffineOpen _ hV).smooth
  have : IsIntegrallyClosed R := .of_formallySmooth K _
  have := functionField_isFractionRing_of_isAffineOpen _ _ hV
  -- The values at `ξ` and `P` make `L` and `E` algebras over `R`. Both points then come from the
  -- universal point in `A(R)`.
  have generic := pointMem_pointOfEmbedding (U := V) (toAlgHom K F L)
  algebraize [(valueAlgHom generic).toRingHom, (valueAlgHom hP).toRingHom,
    ((toAlgHom K ℂ E).comp (valueAlgHom hP)).toRingHom]
  have : IsScalarTower R F L := .of_algebraMap_eq fun b ↦
    (valueAlgHom_apply ..).trans (pointValue_pointOfEmbedding ..)
  have : IsScalarTower R ℂ E := .of_algebraMap_eq' rfl
  have special : A.mapPoints (toAlgHom K R ℂ) (universalPoint hV) = P :=
    mapPoints_universalPoint hV hP
  replace translate : IsTranslate x t (universalPoint hV) ψ := by
    obtain ⟨χ, above, sum⟩ := translate
    rw [A.mapPoints_pointOfEmbedding, AlgHom.comp_id, ← mapPoints_universalPoint hV generic] at sum
    exact ⟨χ, above, sum⟩
  -- For each `j` some relation `Ψ j` over `R` fails at `(0, T)`. It is a multiple of `Φ j`, and
  -- Kronecker's theorem for the products gives `G`.
  choose Ψ root ne using exists_relation_aeval_ne_zero (R := R) hx hT translate special
  have dvd : ∏ j, Φ j ∣ (∏ j, Ψ j).map (algebraMap R F) := by
    rw [map_prod]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ by rw [← dvd_iff, aeval_map_algebraMap, root]
  obtain ⟨m, G, map_eq, G_ne⟩ :
      ∃ m G, map (algebraMap R F) G = C m * ∏ j, Φ j ∧ aeval (Option.elim · 0 T) G ≠ 0 :=
    exists_map_eq_C_mul_and_ne_zero_of_dvd dvd _ (by simpa [Finset.prod_eq_zero_iff] using ne)
  -- The relation `G` still holds at some translate `ψ'` of `P`.
  have relation (j) : aeval (Option.elim · (ψ (x j)) t) G = 0 := by
    rw [← aeval_map_algebraMap F, map_eq, dvd_iff]
    exact (Finset.dvd_prod_of_mem Φ (Finset.mem_univ j)).mul_left _
  obtain ⟨ψ', translate' : IsTranslate x T P ψ', specializes⟩ :=
    exists_isTranslate_specializesOver hx hT translate special
      (free.restrictScalars (IsFractionRing.injective R F))
  refine ⟨V, inferInstance, hP, G, m, map_eq, G.map (algebraMap R ℂ),
    fun μ ↦ (coeff_map ..).trans (valueAlgHom_apply ..), ?_⟩
  simp only [aeval_map_algebraMap]
  exact ⟨G_ne, ψ', translate', fun j ↦ specializes j G (relation j)⟩

end Translate

/-! ### The morphism -/

variable (A) in
/-- An abelian variety over a field of characteristic zero has a morphism to projective space with
finite fibres, as described on the complex points along all embeddings of the field in `ℂ`. -/
theorem exists_finiteMorphismToProj [CharZero K] : Nonempty A.FiniteMorphismToProj := by
  -- Take coordinates `x`, a point `χ` that is generic over `F`, and values `T` that are general
  -- over `ℂ`.
  let F := A.functionField
  obtain ⟨x, hx⟩ := exists_isTranscendenceBasis_of_trdeg_eq A.trdeg_functionField
  have general (k : Type) [Field k] : ∃ t, AlgebraicIndependent k t :=
    ⟨_, algebraicIndependent_X_algebraicClosure (Fin A.dim) k⟩
  obtain ⟨T, hT⟩ := general ℂ
  obtain ⟨t, ht⟩ := general F
  obtain ⟨χ, rfl⟩ :=
    hx.exists_algHom_comp_eq (ht.restrictScalars (algebraMap K F).injective)
  obtain ⟨ψ, sum⟩ := add_mem_range_pointOfEmbedding (A.pointOfEmbedding (.id K F)) ht
  -- Let `Φ` be the product of the equations of the tuples `(x_j (ψ), x (χ))`, where `ψ = ξ + χ`.
  choose equation dvd_iff using fun j ↦ ht.exists_forall_aeval_eq_zero_iff_dvd (ψ (x j))
  let Φ := ∏ j, equation j
  -- Near each point `P` take a regular multiple `G` of `Φ`. Its value `p` at `P` is not zero, and a
  -- translate of `P` gives roots of `p (·, T)`.
  have near (i : K →+* ℂ) (P : A.points i) : letI := i.toAlgebra
      ∃ (V : A.toOver.left.Opens) (_ : Nonempty V), PointMem P V ∧ ∃ G m,
        map (algebraMap Γ(A.toOver.left, V) F) G = C m * Φ ∧ ∃ p : MvPolynomial _ ℂ,
          (∀ μ, p.coeff μ = pointValue P V (G.coeff μ)) ∧ aeval (Option.elim · 0 T) p ≠ 0 ∧
            ∃ ψ', IsTranslate x T P ψ' ∧ ∀ j, aeval (Option.elim · (ψ' (x j)) T) p = 0 :=
    letI := i.toAlgebra
    exists_regular_multiple_isTranslate_root (P := P) hx hT ⟨χ, rfl, sum⟩ ht dvd_iff
  choose V _ mem G m map_eq p coeff_p ne roots using near
  -- The coefficients of `p i P` at the monomials of `Φ` are the coordinates of the image of `P`.
  let coord {i} (P : A.points i) (μ : Φ.support) := (p i P).coeff μ
  have multiple (i P μ) : algebraMap _ F ((G i P).coeff μ) = m i P * Φ.coeff μ := by
    rw [← coeff_map, map_eq, coeff_C_mul]
  have outside {i} (P : A.points i) {μ} (notMem : μ ∉ Φ.support) : (p i P).coeff μ = 0 := by
    have zero : (G i P).coeff μ = 0 := by simpa [notMem_support_iff.1 notMem] using multiple i P μ
    let := i.toAlgebra
    rw [coeff_p, zero, ← valueAlgHom_apply (mem i P), map_zero]
  -- So the coordinates determine `p i P`, and they are not all zero.
  have p_eq {i} {P Q : A.points i} {a : ℂ} (eq : coord Q = a • coord P) : p i Q = a • p i P := by
    ext μ
    by_cases mem : μ ∈ Φ.support
    · simpa [coord] using congrFun eq ⟨μ, mem⟩
    · simp [outside _ mem]
  have coord_ne {i} (P : A.points i) : coord P ≠ 0 := fun zero ↦ ne i P <| by
    rw [p_eq (P := P) (a := 0) (by simp [zero]), zero_smul, map_zero]
  refine ⟨{ ι := Φ.support, coord, regular := fun {i} P ↦ ?_, finite_fibre := fun {i} P ↦ ?_ }⟩
  · -- The minors of two multiples of `Φ` vanish in the function field, so at each point `Q`.
    have coord_eq {i} (P : A.points i) :
        coord P = pointValue P _ ∘ fun μ : Φ.support ↦ (G i P).coeff μ :=
      funext fun μ ↦ coeff_p i P μ
    refine ⟨V i P, _, mem i P, coord_eq P ▸ coord_ne P, fun {i' Q} hQ ne ↦ ?_⟩
    refine (proportional_iff_forall_mul_eq (coord_ne Q)).2 ⟨ne, fun μ ν ↦ ?_⟩
    rw [coord_eq]
    exact pointValue_mul_eq_of_algebraMap_mul_eq (by simp only [F, multiple]; ring) (mem i' Q) hQ
  · -- If `Q` has the same image as `P`, then `p i Q` is a multiple of `p i P`. So `Q` has a
    -- translate whose coordinates are among the finitely many roots of `p i P (·, T)`.
    let := i.toAlgebra
    have finite : {z | aeval (Option.elim · z T) (p i P) = 0}.Finite := by
      have at_zero := ne i P
      simp only [aeval_optionElim] at at_zero ⊢
      exact Polynomial.finite_setOfPred_isRoot fun eq ↦ at_zero (by rw [eq, Polynomial.eval_zero])
    refine (finite_setOf_isTranslate (T := T) hx finite).subset fun Q ⟨a, a_ne, eq⟩ ↦ ?_
    simpa [p_eq eq, a_ne] using roots i Q

end AbelianVariety

end

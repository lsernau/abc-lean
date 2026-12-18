import Definitions.AbelianVariety.Basic
import Lib.Scheme.Value
import Lib.CommAlg.Etale.Coordinates
import Lib.Field.PointSpecialization
import Lib.Scheme.FunctionValue
import Lib.Scheme.LimitPoint
import Lib.Scheme.Variety

/-!
# Points of an abelian variety with values in a ring

This file lets one work with the points of an abelian variety `A` over a field `K` through ring
homomorphisms. For a `K`-algebra `R` and an open set `U` of `A`, `PointMem P U` says that the point
`P ∈ A(R)` factors through `U`, and `pointValue P U s ∈ R` is then the value at `P` of a regular
function `s` on `U`.

If `U` is affine, its `R`-points correspond to the homomorphisms `Γ(U) → R`: a point gives the
evaluation map `valueAlgHom`, and is the image under it of the point `universalPoint` given by the
identity of `Γ(U)` (`mapPoints_universalPoint`). So a point is defined over any subfield that
contains its values (`mem_range_mapPoints`). An embedding of the function field in `R` gives a
point, called generic (`pointOfEmbedding`); over a field these are the points at which evaluation is
injective. The file ends with the reduction of points at a place (`reduction`), which exists as `A`
is proper, and with étale coordinates near each point (`EtaleChart`), fixed once at the origin
(`originChart`). It underlies the files of `Lib.Abelian` on invariant forms, theta functions and
reduction.
-/

open CategoryTheory AlgebraicGeometry

noncomputable section

variable {K R S T Ω E : Type} [Field K] [CommRing R] [CommRing S] [CommRing T] [Field Ω] [Field E]
  {A : AbelianVariety K} {i : K →+* R} {i' : K →+* S} {U V : A.toOver.left.Opens} {P Q : A.points i}

namespace AbelianVariety

/-! ### Change of the ring -/

/-- Changing the ring of values along `ψ` and then along `ψ'` is changing it along the composite. -/
theorem pointsMap_pointsMap {i'' : K →+* T} (ψ : R →+* S) (h : ψ.comp i = i')
    (ψ' : S →+* T) (h' : ψ'.comp i' = i'') (P : A.points i) :
    A.pointsMap ψ' h' (A.pointsMap ψ h P) =
      A.pointsMap (ψ'.comp ψ) (by rw [RingHom.comp_assoc, h, h']) P :=
  Over.OverMorphism.ext
    (Spec.map_comp_assoc (CommRingCat.ofHom ψ) (CommRingCat.ofHom ψ') (Additive.toMul P).left).symm

/-- The map `A(R) → A(S)` induced by an embedding of rings is injective, as `A` is separated. -/
theorem pointsMap_injective {ψ : R →+* S} (hψ : Function.Injective ψ) (h : ψ.comp i = i') :
    Function.Injective (A.pointsMap ψ h) := fun _ _ same ↦
  have := A.toOver.hom.isSeparated_source
  Over.OverMorphism.ext (eq_of_specMap_comp_eq hψ congr(($same).toMul.left))

open MonObj in
/-- The multiple `n P` of a point is its image under the endomorphism `[n]`. -/
theorem toMul_nsmul (n : ℕ) (P : A.points i) :
    (n • P).toMul = P.toMul ≫ 𝟙 A.toOver ^ n := by
  rw [comp_pow, Category.comp_id]
  rfl

theorem mapPoints_mapPoints [Algebra K R] [Algebra K S] [Algebra K T] (f : R →ₐ[K] S)
    (f' : S →ₐ[K] T) (P : A.points (algebraMap K R)) :
    A.mapPoints f' (A.mapPoints f P) = A.mapPoints (f'.comp f) P :=
  pointsMap_pointsMap _ _ _ _ P

theorem mapPoints_id [Algebra K R] (P : A.points (algebraMap K R)) :
    A.mapPoints (AlgHom.id K R) P = P :=
  Over.OverMorphism.ext <|
    (Spec.map_id (.of R) =≫ (Additive.toMul P).left).trans (Category.id_comp _)

/-- The map `A(Ω) → A(E)` induced by an embedding of fields is injective. -/
theorem mapPoints_injective [Algebra K Ω] [Algebra K E] (f : Ω →ₐ[K] E) :
    Function.Injective (A.mapPoints f) :=
  pointsMap_injective f.injective _

/-- The automorphisms of `R` over a ring `k` that contains `K` act on the group `A(R)`. -/
instance {k : Type} [CommRing k] [Algebra K k] [Algebra k R] [Algebra K R] [IsScalarTower K k R] :
    DistribMulAction (R ≃ₐ[k] R) (A.points (algebraMap K R)) where
  smul σ := A.mapPoints (σ.restrictScalars K)
  one_smul := A.mapPoints_id
  mul_smul _ _ P := .symm <| (A.mapPoints_mapPoints ..).trans (congrArg (A.mapPoints · P) rfl)
  smul_zero _ := map_zero _
  smul_add _ := map_add _

/-! ### Lying in an open set -/

/-- An open set that contains a point with values in a nonzero ring is nonempty. -/
theorem PointMem.nonempty [Nontrivial R] (h : PointMem P U) : Nonempty U := by
  obtain ⟨x⟩ : Nonempty (Spec (.of R)) := inferInstance
  exact ⟨⟨(Additive.toMul P).left x, h (Set.mem_univ x)⟩⟩

theorem PointMem.mono (h : PointMem P U) (le : U ≤ V) : PointMem P V :=
  le_trans h ((Additive.toMul P).left.preimage_mono le)

theorem pointMem_inf : PointMem P (U ⊓ V) ↔ PointMem P U ∧ PointMem P V := by
  simp only [PointMem, Scheme.Hom.preimage_inf, le_inf_iff]

theorem PointMem.pointsMap (hP : PointMem P U) (ψ : R →+* S) (h : ψ.comp i = i') :
    PointMem (A.pointsMap ψ h P) U :=
  le_preimage_specMap_comp (P := (Additive.toMul P).left) hP ψ

/-- A point with values in a local ring lies in an open set if and only if the image of the closed
point does. -/
theorem pointMem_iff_closedPoint_mem [IsLocalRing R] :
    PointMem P U ↔ (Additive.toMul P).left (IsLocalRing.closedPoint R) ∈ U :=
  le_preimage_iff_closedPoint_mem (R := R)

/-- A point with values in a local ring lies in some member of every open cover. -/
theorem exists_pointMem_of_iSup_eq_top [IsLocalRing R] {α : Type} {U : α → A.toOver.left.Opens}
    (hU : ⨆ j, U j = ⊤) (P : A.points i) : ∃ j, PointMem P (U j) := by
  simp only [pointMem_iff_closedPoint_mem]
  exact TopologicalSpace.Opens.mem_iSup.mp (hU.ge (Set.mem_univ _))

/-- A point with values in a local ring lies in some affine open set. -/
theorem points.exists_isAffineOpen_pointMem [IsLocalRing R] (P : A.points i) :
    ∃ U, IsAffineOpen U ∧ PointMem P U :=
  let ⟨U, mem⟩ := exists_pointMem_of_iSup_eq_top (iSup_affineOpens_eq_top _) P
  ⟨U, U.2, mem⟩

/-- The image of a point under a local homomorphism of local rings lies in an open set if and only
if the point does. -/
theorem pointMem_pointsMap_iff_of_isLocalHom [IsLocalRing R] [IsLocalRing S] (ψ : R →+* S)
    [IsLocalHom ψ] (h : ψ.comp i = i') : PointMem (A.pointsMap ψ h P) U ↔ PointMem P U := by
  rw [pointMem_iff_closedPoint_mem, pointMem_iff_closedPoint_mem,
    ← specMap_comp_apply_closedPoint _ ψ]
  rfl

/-! ### Values of sections -/

/-- The regular functions on an open set of a scheme over `K` form a `K`-algebra. -/
instance {X : Over (Spec (.of K))} (U : X.left.Opens) : Algebra K Γ(X.left, U) :=
  (X.hom.constSection U).toAlgebra

instance [Nonempty U] : IsScalarTower K Γ(A.toOver.left, U) A.functionField :=
  .of_algebraMap_eq fun _ =>
    (A.toOver.left.presheaf.germ_res_apply (homOfLE (le_top (a := U))) _ _ _).symm

/-- Evaluation of the regular functions on `U` at an `R`-point of `U`, as a homomorphism of
`K`-algebras. -/
def valueAlgHom [Algebra K R] {P : A.points (algebraMap K R)} (h : PointMem P U) :
    Γ(A.toOver.left, U) →ₐ[K] R :=
  ⟨sectionValueHom (R := R) (P := P.toMul.left) h, fun c =>
    (sectionValueHom_apply h _).trans (sectionValue_constSection (Over.w P.toMul) h c)⟩

@[simp] theorem valueAlgHom_apply [Algebra K R] {P : A.points (algebraMap K R)} (h : PointMem P U)
    (s : Γ(A.toOver.left, U)) : valueAlgHom h s = pointValue P U s :=
  sectionValueHom_apply (P := P.toMul.left) h s

theorem PointMem.pointValue_one (h : PointMem P U) : pointValue P U 1 = 1 :=
  (sectionValueHom_apply (P := P.toMul.left) h 1).symm.trans (map_one _)

/-- The value of a function at the image of a point under `ψ` is the image of its value at the
point. -/
theorem pointValue_pointsMap (hP : PointMem P U) (ψ : R →+* S) (h : ψ.comp i = i')
    (s : Γ(A.toOver.left, U)) : pointValue (A.pointsMap ψ h P) U s = ψ (pointValue P U s) :=
  sectionValue_specMap_comp (P := (Additive.toMul P).left) hP ψ s

/-- Evaluation of functions commutes with homomorphisms of `K`-algebras. -/
theorem pointValue_mapPoints [Algebra K R] [Algebra K S] {P : A.points (algebraMap K R)}
    (hP : PointMem P U) (f : R →ₐ[K] S) (s : Γ(A.toOver.left, U)) :
    pointValue (A.mapPoints f P) U s = f (pointValue P U s) :=
  pointValue_pointsMap hP _ _ s

/-- A point with values in a field lies in the basic open set of `s` if and only if the value of `s`
at the point is not zero. -/
theorem pointMem_basicOpen {i : K →+* Ω} {P : A.points i} (s : Γ(A.toOver.left, U)) :
    PointMem P (A.toOver.left.basicOpen s) ↔ pointValue P U s ≠ 0 :=
  pointMem_iff_closedPoint_mem.trans (sectionValue_ne_zero_iff (K := Ω) _ s).symm

/-- Let `P` be a point over a ring `R` whose image under a homomorphism `f` to a field lies in the
open set `U`, and let `s` be a regular function on `U`. There are `a`, `d` in `R` with `f d ≠ 0`
such that, for every homomorphism `φ` on `R` that makes `d` a unit, the image of `P` lies in `U` and
`s` has the value `φ a / φ d` there. -/
theorem PointMem.exists_pointValue_mul_eq [Algebra K R] [Algebra K Ω]
    {P : A.points (algebraMap K R)} {f : R →ₐ[K] Ω} (mem : PointMem (A.mapPoints f P) U)
    (s : Γ(A.toOver.left, U)) :
    ∃ a d, f d ≠ 0 ∧ ∀ {S : Type} [CommRing S] [Algebra K S] (φ : R →ₐ[K] S), IsUnit (φ d) →
      PointMem (A.mapPoints φ P) U ∧ pointValue (A.mapPoints φ P) U s * φ d = φ a := by
  obtain ⟨a, d, ne, fraction⟩ :=
    exists_sectionValue_mul_eq_of_isUnit (f := f.toRingHom) P.toMul.left (mem trivial) s
  exact ⟨a, d, ne, fun φ => fraction φ.toRingHom⟩

/-! ### The points of an affine open set -/

/-- The coordinate ring of an affine open set is a finitely generated `K`-algebra. -/
theorem finiteType_sections (hU : IsAffineOpen U) : Algebra.FiniteType K Γ(A.toOver.left, U) :=
  (Curve.AffineChart.ofIsAffineOpen _ hU).finiteType

/-- Two points of an affine open set are equal if every regular function on it has the same value at
both. -/
theorem points_ext (hU : IsAffineOpen U) (hP : PointMem P U) (hQ : PointMem Q U)
    (h : ∀ s, pointValue P U s = pointValue Q U s) : P = Q :=
  Over.OverMorphism.ext (f := Additive.toMul P) (g := Additive.toMul Q)
    (eq_of_sectionValue_eq (R := R) hU hP hQ h)

/-- The universal point of an affine open set `U`: the point with values in `Γ(U)` given by the
identity homomorphism. The value of a function at it is the function itself. -/
def universalPoint (hU : IsAffineOpen U) : A.points (algebraMap K Γ(A.toOver.left, U)) :=
  Additive.ofMul (Over.homMk hU.fromSpec (hU.fromSpec_comp_eq_specMap_constSection _))

theorem pointMem_universalPoint (hU : IsAffineOpen U) : PointMem (universalPoint hU) U :=
  hU.fromSpec_preimage_self.ge

@[simp] theorem pointValue_universalPoint (hU : IsAffineOpen U) (s : Γ(A.toOver.left, U)) :
    pointValue (universalPoint hU) U s = s :=
  sectionValue_fromSpec hU s

/-- A homomorphism `f` on `Γ(U)` gives a point of `U`, at which the values of the functions are
their images under `f`. -/
@[simp] theorem pointValue_mapPoints_universalPoint [Algebra K R] (hU : IsAffineOpen U)
    (f : Γ(A.toOver.left, U) →ₐ[K] R) (s) :
    pointValue (A.mapPoints f (universalPoint hU)) U s = f s := by
  rw [pointValue_mapPoints (pointMem_universalPoint hU), pointValue_universalPoint]

/-- A point of an affine open set is the image of the universal point under evaluation at that
point. -/
theorem mapPoints_universalPoint [Algebra K R] (hU : IsAffineOpen U)
    {P : A.points (algebraMap K R)} (h : PointMem P U) :
    A.mapPoints (valueAlgHom h) (universalPoint hU) = P :=
  Over.OverMorphism.ext (specMap_sectionValueHom_comp_fromSpec (R := R) hU h)

/-- A point is defined over a subfield if the regular functions on its affine neighbourhoods take
their values at the point in that subfield. -/
theorem mem_range_mapPoints [Algebra K Ω] [Algebra K E] (f : Ω →ₐ[K] E)
    {P : A.points (algebraMap K E)}
    (mem : ∀ U, IsAffineOpen U → PointMem P U → ∀ s, pointValue P U s ∈ f.range) :
    P ∈ (A.mapPoints f).range := by
  obtain ⟨U, hU, hP⟩ := P.exists_isAffineOpen_pointMem
  obtain ⟨v, values⟩ := f.exists_comp_eq_of_forall_mem_range f.injective (valueAlgHom hP)
    (by simpa using mem U hU hP)
  have factor : f.comp v = valueAlgHom hP := AlgHom.ext values
  exact ⟨A.mapPoints v _, by rw [mapPoints_mapPoints, factor, mapPoints_universalPoint hU]⟩

/-! ### The function field and generic points -/

variable (A)

/-- An abelian variety is a model of its function field (`IsModel`): its generic point is a
schematically dense point over `K` with values in that field. -/
theorem isModel_functionField : IsModel (K := A.functionField) A.toOver.hom
    (A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) :=
  isModel_fromSpecStalk rfl

instance : Algebra.EssFiniteType K A.functionField := A.isModel_functionField.essFiniteType

/-- The function field has transcendence degree `dim A`. -/
theorem trdeg_functionField : Algebra.trdeg K A.functionField = A.dim := by
  obtain ⟨n, trdeg_eq⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 K A.functionField)
  -- By definition `dim A` is the Krull dimension of the space, read as a natural number.
  have dim_eq : A.dim = n :=
    congr(($(A.isModel_functionField.topologicalKrullDim_eq trdeg_eq).unbotD 0).toNat)
  rw [dim_eq, trdeg_eq]

/-- Every rational function is regular on some nonempty affine open set. -/
theorem exists_germToFunctionField_eq (f : A.functionField) :
    ∃ U, IsAffineOpen U ∧ ∃ (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
      A.toOver.left.germToFunctionField U s = f := by
  obtain ⟨U, mem, hU, s, rfl⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis
    A.toOver.left.isBasis_affineOpens A.toOver.left.presheaf _ f
  exact ⟨U, hU, ⟨⟨_, mem⟩⟩, s, rfl⟩

/-- The point of `A(R)` given by an embedding of the function field: the image of the generic
point. -/
def pointOfEmbedding [Algebra K R] (χ : A.functionField →ₐ[K] R) : A.points (algebraMap K R) :=
  A.mapPoints χ <| Additive.ofMul <|
    Over.homMk (A.toOver.left.fromSpecStalk (genericPoint A.toOver.left))
      A.isModel_functionField.comp_eq

variable {A}

/-- A transcendence basis of the function field has `dim A` members. -/
theorem dim_eq_of_isTranscendenceBasis {g : ℕ} {x : Fin g → A.functionField}
    (hx : IsTranscendenceBasis K x) : A.dim = g := by
  simpa [trdeg_functionField] using hx.cardinalMk_eq_trdeg.symm

/-- Any `dim A` algebraically independent functions on `A` are a transcendence basis. -/
theorem isTranscendenceBasis_of_algebraicIndependent {x : Fin A.dim → A.functionField}
    (hx : AlgebraicIndependent K x) : IsTranscendenceBasis K x :=
  hx.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [A.trdeg_functionField])

/-- A homomorphism `f` maps the point of the embedding `χ` to the point of the embedding `f ∘ χ`. -/
theorem mapPoints_pointOfEmbedding [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (χ : A.functionField →ₐ[K] R) :
    A.mapPoints f (A.pointOfEmbedding χ) = A.pointOfEmbedding (f.comp χ) :=
  mapPoints_mapPoints ..

/-- The point of an embedding of the function field lies in every nonempty open set. -/
theorem pointMem_pointOfEmbedding [Algebra K R] [Nonempty U] (χ : A.functionField →ₐ[K] R) :
    PointMem (A.pointOfEmbedding χ) U :=
  le_preimage_specMap_comp
    (le_preimage_fromSpecStalk (genericPoint_mem (Classical.arbitrary U).2)) χ.toRingHom

/-- The value of a function at the point of an embedding `χ` is its image under `χ`. -/
theorem pointValue_pointOfEmbedding [Algebra K R] [Nonempty U] (χ : A.functionField →ₐ[K] R)
    (s : Γ(A.toOver.left, U)) :
    pointValue (A.pointOfEmbedding χ) U s = χ (A.toOver.left.germToFunctionField U s) :=
  have mem : genericPoint _ ∈ U := genericPoint_mem (Classical.arbitrary U).2
  (sectionValue_specMap_comp (le_preimage_fromSpecStalk mem) χ.toRingHom s).trans
    (congrArg χ (sectionValue_fromSpecStalk mem s))

/-- An embedding of the function field is determined by its point. -/
theorem pointOfEmbedding_injective [Algebra K R] :
    Function.Injective (A.pointOfEmbedding (R := R)) := by
  refine fun χ χ' same => AlgHom.ext fun f => ?_
  obtain ⟨U, -, _, s, rfl⟩ := A.exists_germToFunctionField_eq f
  rw [← pointValue_pointOfEmbedding, same, pointValue_pointOfEmbedding]

/-- A point of an affine open set, with values in a field, is generic if and only if evaluation at
it is injective. -/
theorem mem_range_pointOfEmbedding_iff [Algebra K Ω] {P : A.points (algebraMap K Ω)}
    (hU : IsAffineOpen U) (hP : PointMem P U) :
    P ∈ Set.range A.pointOfEmbedding ↔ Function.Injective (valueAlgHom hP) := by
  -- The function field is the field of fractions of the ring of `U`.
  have := hP.nonempty
  have := functionField_isFractionRing_of_isAffineOpen _ U hU
  constructor
  · rintro ⟨χ, rfl⟩ s t eq
    simp only [valueAlgHom_apply, pointValue_pointOfEmbedding] at eq
    exact A.toOver.left.germToFunctionField_injective U (χ.injective eq)
  · refine fun injective ↦ ⟨IsFractionRing.liftAlgHom injective,
      points_ext hU (pointMem_pointOfEmbedding _) hP fun s ↦ ?_⟩
    rw [pointValue_pointOfEmbedding, ← valueAlgHom_apply hP]
    exact IsFractionRing.lift_algebraMap injective s

/-- Let `s`, `r` be regular on `U` and `p`, `q` on `V`. If `s q = r p` in the function field, the
same relation holds between their values at every point of `U ∩ V` over a field. -/
theorem pointValue_mul_eq_of_algebraMap_mul_eq [Nonempty U] [Nonempty V] {i : K →+* Ω}
    {P : A.points i} {s r : Γ(A.toOver.left, U)} {p q : Γ(A.toOver.left, V)}
    (h : algebraMap _ A.functionField s * algebraMap _ _ q = algebraMap _ _ r * algebraMap _ _ p)
    (hU : PointMem P U) (hV : PointMem P V) :
    pointValue P U s * pointValue P V q = pointValue P U r * pointValue P V p := by
  -- Evaluation is multiplicative on the rational functions that are regular at `P`.
  rw [pointMem_iff_closedPoint_mem] at hU hV
  have value (s q) : evalAt (L := Ω) P.toMul.left
      (algebraMap _ A.functionField s * algebraMap _ _ q) = pointValue P U s * pointValue P V q :=
    ((isRingHomOn_evalAt _).map_mul (germ_mem_localRing hU s) (germ_mem_localRing hV q)).trans
      congr($(evalAt_germ hU s) * $(evalAt_germ hV q))
  rw [← value, h, value]

/-! ### Reduction at a place -/

section Reduction

open ValuationSubring

variable [Algebra K Ω] [Algebra K E] (φ : FunctionField.PlaceOver K Ω E)

/-- **Valuative criterion of properness.** A point with values in a field `Ω` comes from exactly one
point with values in a given valuation ring of `Ω` over `K`. -/
theorem bijective_mapPoints_val {O : ValuationSubring Ω} (hO : O.IsOver K) :
    Function.Bijective (A.mapPoints hO.toSubalgebra.val) := by
  refine ⟨pointsMap_injective Subtype.val_injective _, fun P ↦ ?_⟩
  -- It exists: the map from `K` to `Ω` factors through the ring, and `A` is universally closed.
  have factors := Spec.algebraMap_comp K hO.toSubalgebra Ω
  obtain ⟨Q, extends_P, w⟩ :=
    exists_lift_of_universallyClosed (W := O) _ (P.toMul.w.trans factors.symm)
  exact ⟨.ofMul (Over.homMk Q w), Over.OverMorphism.ext extends_P⟩

variable (A) in
/-- **Reduction at a place** `φ` of `Ω` over `K` with values in `E`, a homomorphism
`A(Ω) → A(E)`: a point has values in the valuation ring of `φ`, and `φ` is applied to them. -/
def reduction : A.points (algebraMap K Ω) →+ A.points (algebraMap K E) :=
  (A.mapPoints (φ.isAlgHomOn.toAlgHom subset_rfl)).comp
    (AddEquiv.ofBijective _ (bijective_mapPoints_val φ.algebraMap_mem)).symm.toAddMonoidHom

/-- If the place takes the values of `f : R → Ω` to those of `f' : R → E`, then the image under `f`
of a point over `R` reduces to its image under `f'`. -/
theorem reduction_mapPoints [Algebra K R] {f : R →ₐ[K] Ω} {f' : R →ₐ[K] E}
    (value : ∀ a, f a ∈ φ.ring ∧ φ.toSpecialization (f a) = f' a) (P) :
    A.reduction φ (A.mapPoints f P) = A.mapPoints f' P := by
  -- Both maps factor through the valuation ring `O`, by one map `f₀`.
  let O := IsOver.toSubalgebra φ.algebraMap_mem
  let f₀ := f.codRestrict O (value · |>.1)
  have left : f = O.val.comp f₀ := rfl
  have right : f' = (φ.isAlgHomOn.toAlgHom subset_rfl).comp f₀ := AlgHom.ext (value · |>.2.symm)
  rw [left, right, ← A.mapPoints_mapPoints, ← A.mapPoints_mapPoints, reduction,
    AddMonoidHom.comp_apply]
  exact congrArg _ ((AddEquiv.symm_apply_eq _).2 rfl)

variable {φ} in
/-- A point whose reduction lies in `U` lies in `U`, and the place takes the values of the sections
over `U` at the point to their values at the reduction. -/
theorem PointMem.of_reduction {P} (mem : PointMem (A.reduction φ P) U) :
    PointMem P U ∧ ∀ s, pointValue P U s ∈ φ.ring ∧
      φ.toSpecialization (pointValue P U s) = pointValue (A.reduction φ P) U s := by
  -- The point comes from a point `X` over the valuation ring `O`, on which the place is a local
  -- homomorphism `z`. So `X` lies in `U`.
  obtain ⟨X, rfl⟩ := (bijective_mapPoints_val φ.algebraMap_mem).2 P
  let O := IsOver.toSubalgebra φ.algebraMap_mem
  let z : O →ₐ[K] E := φ.isAlgHomOn.toAlgHom subset_rfl
  have reduces : A.reduction φ (A.mapPoints O.val X) = A.mapPoints z X :=
    reduction_mapPoints φ (fun a ↦ ⟨a.2, rfl⟩) X
  rw [reduces] at mem ⊢
  have : IsLocalRing O := φ.ring.isLocalRing
  have : IsLocalHom z.toRingHom :=
    ⟨fun a unit ↦ φ.isLocalHom.map_nonunit a (φ.toSpecialization_coe a ▸ unit)⟩
  have X_mem : PointMem X U := (pointMem_pointsMap_iff_of_isLocalHom z.toRingHom _).1 mem
  -- Both values are images of the value at `X`.
  refine ⟨X_mem.pointsMap .., fun s ↦ ?_⟩
  simp only [pointValue_mapPoints X_mem]
  exact ⟨(pointValue X U s).2, rfl⟩

end Reduction

/-! ### Étale coordinates at the origin -/

/-- An abelian variety is smooth, as a geometrically reduced group scheme of finite type over a
field. -/
instance : Smooth A.toOver.hom :=
  have : GrpObj (Over.mk A.toOver.hom) := A.grp
  smooth_of_grpObj A.toOver.hom

variable (P) in
/-- An étale chart at the point `P`: an affine open set that contains `P`, with an étale map to the
affine space of dimension `dim A`. -/
structure EtaleChart where
  /-- The neighbourhood. -/
  U : A.toOver.left.Opens
  isAffineOpen : IsAffineOpen U
  /-- The point lies in `U`. -/
  mem : PointMem P U
  /-- The coordinates. -/
  coord : Fin A.dim → Γ(A.toOver.left, U)
  /-- The coordinate ring of `U` is étale over the polynomial ring in the coordinates. -/
  etale : Algebra.IsEtaleCoordinates K coord

variable (P) in
/-- A point with values in a local ring lies in an affine open set that is étale over the affine
space of dimension `dim A`. -/
theorem nonempty_etaleChart [IsLocalRing R] : Nonempty (EtaleChart P) := by
  -- Some affine neighbourhood `U` of the point is standard smooth over `K`.
  obtain ⟨W, -, U, hU, mem, le, standard⟩ := Smooth.exists_isStandardSmooth A.toOver.hom
    ((Additive.toMul P).left (IsLocalRing.closedPoint R))
  have smooth : (algebraMap K Γ(A.toOver.left, U)).IsStandardSmooth :=
    A.toOver.hom.constSection_of_appLE RingHom.isStandardSmooth_respectsIso mem standard
  -- So it is étale over an affine space, whose dimension `n` is the transcendence degree.
  obtain ⟨n, φ, comp_C, etale⟩ := smooth.exists_etale_mvPolynomial
  let ψ : MvPolynomial (Fin n) K →ₐ[K] Γ(A.toOver.left, U) := ⟨φ, RingHom.congr_fun comp_C⟩
  replace etale : Algebra.IsEtaleCoordinates K (ψ ∘ .X) := Algebra.isEtaleCoordinates_X.map etale
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen _ _ hU
  obtain rfl : A.dim = n := Nat.cast_injective (A.trdeg_functionField.symm.trans (etale.trdeg_eq _))
  exact ⟨{
    U, etale
    isAffineOpen := hU
    mem := pointMem_iff_closedPoint_mem.2 mem
    coord := ψ ∘ .X }⟩

variable (A) in
/-- A chart at the origin, fixed once and for all. Its coordinates identify the tangent space at the
origin with `K^g`, and so choose a basis of the invariant vector fields. -/
def originChart : EtaleChart (0 : A.points (.id K)) := (nonempty_etaleChart 0).some

variable (A i) in
/-- The chart at the origin contains the origin as a point over any ring. -/
theorem zero_mem_originChart : PointMem (0 : A.points i) A.originChart.U := by
  simpa using A.originChart.mem.pointsMap i i.comp_id

end AbelianVariety

end

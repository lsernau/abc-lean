import Lib.Curve.Pointed.Punctured
import Lib.Valuation.Gauss.Family
import Lib.Valuation.Place.Composite
import Lib.Scheme.FunctionValue
import Lib.Scheme.Variety

/-!
# Dictionary between a smooth proper curve and its function field

This file translates between a curve as a scheme and the places of its function field. Here `C` is a
smooth proper geometrically integral curve over a field `F`. It is a model with its local rings in
the function field `F(C)` (`C.field`, `isModel`). This field is separably generated of transcendence
degree one, and `F` is algebraically closed in it. The centre of a valuation ring `W ⊇ F` of `F(C)`
is the image in `C` of the closed point of `Spec W`; it exists as `C` is proper. As `C` is smooth,
the local ring at the centre is `W` itself (`localRing_eq_of_isCentre`). So the closed points of `C`
correspond to the places of `F(C)` (`point`, `isClosed_singleton_iff`), the rational points give
places of degree one (`Point.place`), all places if `F` is algebraically closed
(`place_surjective`), and `C` and `F(C)` have the same genus (`genus_eq_genus_field`). `C` is the
only proper model of `F(C)` on which each valuation ring is the local ring at its centre
(`exists_isIso_of_isModel`; classically, the only normal one), so an isomorphism of function fields
gives one of curves (`exists_isIso_of_algEquiv`).

This is how results on function fields pass to schemes, as in `Lib.Curve.Scheme.BaseChange`,
`Lib.Curve.Scheme.OfFunctionField` and `Theorems.mordell`.

Reference: Hartshorne, Algebraic Geometry, 1977, I.6.
-/

open CategoryTheory AlgebraicGeometry FunctionField
open AlgebraicGeometry.Scheme (localRing VanishesAt)
open IsLocalRing (closedPoint)

noncomputable section

namespace SmoothCurve

open Curve

variable {F : Type} [Field F] (C : SmoothCurve F)

/-! ### The generic point and the function field -/

instance : C.X.IsSeparated := C.hom.isSeparated_source

instance : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom

/-- The generic point `Spec F(C) ⟶ C`. -/
abbrev generic : Spec (.of C.field) ⟶ C.X := C.X.fromSpecStalk (genericPoint C.X)

/-- A curve is a model in its own function field: the generic point `Spec F(C) ⟶ C` is a
schematically dense morphism over `F`. -/
theorem isModel : IsModel (K := C.field) C.hom C.generic := isModel_fromSpecStalk rfl

theorem generic_hom : C.generic ≫ C.hom = Spec.algebraMap F C.field :=
  C.isModel.comp_eq

/-- `F(C)` is a separably generated function field of one variable over `F`. -/
instance isFunctionField : IsFunctionField F C.field := by
  -- The smooth local ring `A` at the generic point has one coordinate. Its differential generates
  -- those of the fraction field.
  let A := C.isModel.stalk (genericPoint C.X)
  have := C.isModel.essFiniteType
  obtain ⟨z, independent, _, span⟩ :=
    exists_isLocalCoordinates_of_formallySmooth (k := F) (ι := Fin 1)
    A (by simp [C.isModel.trdeg_eq_of_smoothOfRelativeDimension 1])
  have generates := span_eq_top_of_isLocalizedModule C.field (nonZeroDivisors A)
    (KaehlerDifferential.map F F A C.field) span
  exact ⟨z 0, .of_span_eq_top (independent.transcendental 0)
    (by simpa [Set.range_unique] using generates)⟩

/-- `F` is algebraically closed in `F(C)`, because `C` is geometrically integral. -/
instance isIntegrallyClosedIn : IsIntegrallyClosedIn F C.field :=
  C.isModel.isIntegrallyClosedIn

/-! ### Points and places -/

/-- **The local rings are valuation rings.** If a valuation ring `W` of `F(C)` has centre `x` on
`C`, then the local ring of `C` at `x` is `W`, as it is smooth and `W` dominates it. -/
theorem localRing_eq_of_isCentre {W : ValuationSubring C.field} {x : C.X}
    (centre : IsCentre C.generic W x) : localRing x = W.toSubring :=
  SetLike.ext fun f ↦ (mem_stalk_fromSpecStalk_iff C.isModel).symm.trans
    (Set.ext_iff.1 (C.isModel.dominates_stalk centre).coe_eq_of_formallySmooth f)

section Models

variable {Y : Scheme.{0}} {s : Y ⟶ Spec (.of F)} [IsProper s] {ξ : Spec (.of C.field) ⟶ Y}

/-- An `F(C)`-valued point of a proper `F`-scheme `Y` extends to an `F`-morphism `C ⟶ Y`. -/
theorem exists_generic_comp_eq (hξ : ξ ≫ s = Spec.algebraMap F C.field) :
    ∃ j : C.X ⟶ Y, C.generic ≫ j = ξ ∧ j ≫ s = C.hom :=
  C.isModel.exists_comp_eq_of_isProper hξ fun _ _ ↦ (·.coe_eq_of_formallySmooth.ge)

/-- **Uniqueness of the proper model whose local rings are valuation rings.** Let `Y` be proper over
`F`, with a schematically dense `F(C)`-point `ξ`. If each local ring contains the valuation rings
that dominate it (classically, if `Y` is normal with function field `F(C)`), then `ξ` extends to an
isomorphism `C ⟶ Y` over `F`. -/
theorem exists_isIso_of_isModel (hY : IsModel s ξ)
    (valuative : ∀ W y, Dominates W (hY.stalk y) → (W : Set C.field) ⊆ hY.stalk y) :
    ∃ j : C.X ⟶ Y, IsIso j ∧ C.generic ≫ j = ξ ∧ j ≫ s = C.hom := by
  -- There are maps `k : Y ⟶ C` and `j : C ⟶ Y`. They fix the generic point, so they are inverse.
  obtain ⟨k, hk, -⟩ := hY.exists_comp_eq_of_isProper C.generic_hom valuative
  obtain ⟨j, rfl, j_hom⟩ := C.exists_generic_comp_eq hY.comp_eq
  have := s.isSeparated_source
  exact ⟨j, ⟨k, C.isModel.hom_ext_of_isSeparated (by simpa using hk),
    hY.hom_ext_of_isSeparated (by simp [reassoc_of% hk])⟩, rfl, j_hom⟩

/-- **A proper fibre with function field `F(C)` whose local rings are valuation rings is `C`.** In
the situation of `exists_isIso_of_isModel`, let `p` make `Y` the fibre of `π : X ⟶ T` over an
`F`-point `t`. Then some `i : C ⟶ X` makes `C` this fibre, and takes the generic point to the image
of `ξ`. -/
theorem exists_isPullback_of_isModel {X T : Scheme.{0}} {π : X ⟶ T} {p t}
    (fibre : IsPullback p s π t) (hY : IsModel s ξ)
    (valuative : ∀ W y, Dominates W (hY.stalk y) → (W : Set C.field) ⊆ hY.stalk y) :
    ∃ i : C.X ⟶ X, IsPullback i C.hom π t ∧ C.generic ≫ i = ξ ≫ p := by
  obtain ⟨j, _, rfl, j_hom⟩ := C.exists_isIso_of_isModel hY valuative
  exact ⟨j ≫ p, by simpa [j_hom] using fibre.isIso_comp j, by simp⟩

end Models

/-- **The functions of the total space generate the function field of a fibre.** Let `C` be the
fibre of `π : X ⟶ T` over an `F`-point. If the image in `X` of the generic point of `C` comes from
an `A`-point `j` by `φ : A → F(C)`, then the image of `φ` generates `F(C)` over `F`. -/
theorem adjoin_range_eq_top {X T : Scheme.{0}} [T.IsSeparated] {π : X ⟶ T} {i : C.X ⟶ X} {t}
    (hi : IsPullback i C.hom π t) {A : Type} [CommRing A] {φ : A →+* C.field} {j : Spec (.of A) ⟶ X}
    (hj : Spec.map (CommRingCat.ofHom φ) ≫ j = C.generic ≫ i) :
    IntermediateField.adjoin F (Set.range φ) = ⊤ := by
  -- The point `j` gives a point `p` with values in the field `M` that this image generates. It lies
  -- over `t`, as can be checked over the function field.
  set M := IntermediateField.adjoin F (Set.range φ)
  obtain ⟨p, hp : Spec.algebraMap M C.field ≫ p = C.generic ≫ i⟩ :=
    exists_specMap_comp_eq hj (algebraMap M C.field).injective
      fun a ↦ ⟨⟨_, IntermediateField.subset_adjoin F _ ⟨a, rfl⟩⟩, rfl⟩
  have over_base : p ≫ π = Spec.algebraMap F M ≫ t :=
    eq_of_specMap_comp_eq (algebraMap M C.field).injective <| by
      rw [reassoc_of% hp, hi.w, reassoc_of% C.generic_hom, Spec.algebraMap_comp_assoc]
  -- So it comes from an `M`-point `r` of the fibre. This is the generic point: the two have the
  -- same projections to `X` and to `Spec F`.
  obtain ⟨r, r_comp, r_hom⟩ := hi.exists_lift p _ over_base
  have generic : Spec.algebraMap M C.field ≫ r = C.generic :=
    hi.hom_ext (by simp [r_comp, hp]) (by simp [r_hom, generic_hom, Spec.algebraMap_comp])
  -- Hence every rational function is a quotient of elements of `M`.
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨a, b, rfl⟩ := exists_eq_div_of_surjectiveOnStalks generic f
  exact div_mem a.2 b.2

/-- The closed point of `C` at a place of `F(C)`: the centre of its valuation ring. -/
def point (P : Place F C.field) : C.X :=
  (exists_isCentre C.hom C.generic_hom P.algebraMap_mem_ring).choose

theorem isCentre_point (P : Place F C.field) : IsCentre C.generic P.ring (C.point P) :=
  (exists_isCentre C.hom C.generic_hom P.algebraMap_mem_ring).choose_spec

/-- The local ring at the closed point of a place is the valuation ring of the place. -/
@[simp]
theorem localRing_point (P : Place F C.field) : localRing (C.point P) = P.ring.toSubring :=
  C.localRing_eq_of_isCentre (C.isCentre_point P)

variable {C}

/-- A function is regular at the closed point of `P` if and only if it has no pole at `P`. -/
theorem mem_localRing_point {P : Place F C.field} {f : C.field} :
    f ∈ localRing (C.point P) ↔ P.1 f ≤ 1 :=
  C.localRing_point P ▸ P.mem_ring_iff

/-- Let `p : C' ⟶ C` induce the embedding `φ` of the function fields. If `x` is the centre on `C'`
of a valuation ring `W`, then `p x` is the centre on `C` of `φ⁻¹ W`. -/
theorem isCentre_comap {E : Type} [Field E] {C' : SmoothCurve E} {p : C'.X ⟶ C.X} {φ W x}
    (hp : C'.generic ≫ p = Spec.map (CommRingCat.ofHom φ) ≫ C.generic)
    (centre : IsCentre C'.generic W x) : IsCentre C.generic (W.comap φ) (p x) :=
  C.isModel.isCentre_of_dominates (C.isModel.dominates_comap_stalk (hp ▸ centre.comp p))

/-- If the point of the place `P` specialises to the point of the place `Q`, then `Q = P`. -/
theorem eq_of_point_specializes {P Q : Place F C.field} (h : C.point P ⤳ C.point Q) : Q = P :=
  Place.eq_of_ring_le <| show Q.ring.toSubring ≤ P.ring.toSubring by
    simpa only [localRing_point] using localRing_le_of_specializes h

theorem point_injective : Function.Injective C.point := fun _ _ eq ↦
  eq_of_point_specializes (specializes_of_eq eq.symm)

/-- Every point other than the generic point is the point of a place. -/
theorem eq_genericPoint_or_exists_point_eq (x : C.X) :
    x = genericPoint C.X ∨ ∃ P, C.point P = x := by
  obtain ⟨W, centre⟩ := C.isModel.exists_isCentre x
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq W (C.isModel.isOver_of_isCentre centre)
  · -- The whole field dominates itself, so the generic point is its centre too.
    exact .inl <| centre.unique <| C.isModel.isCentre_of_dominates
      ⟨fun _ _ ↦ trivial, by simp [mem_stalk_fromSpecStalk_iff, localRing_genericPoint]⟩
  · exact .inr ⟨P, (C.isCentre_point P).unique centre⟩

/-- Every point specialises to the point of some place. -/
theorem exists_specializes_point (x : C.X) : ∃ P, x ⤳ C.point P := by
  obtain rfl | ⟨P, rfl⟩ := eq_genericPoint_or_exists_point_eq x
  · exact ⟨Classical.arbitrary _, genericPoint_specializes _⟩
  · exact ⟨P, specializes_rfl⟩

/-- A point of `C` is closed if and only if it is the point of a place of `F(C)`. -/
theorem isClosed_singleton_iff {x : C.X} : IsClosed {x} ↔ x ∈ Set.range C.point := by
  refine ⟨fun closed ↦ (exists_specializes_point x).imp fun _ h ↦ h.mem_closed closed rfl, ?_⟩
  -- A point `y` in the closure of the point of `P` specialises to the point of some `Q`. So
  -- `Q = P`.
  rintro ⟨P, rfl⟩
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have specializes : C.point P ⤳ y := specializes_iff_mem_closure.2 hy
  obtain ⟨Q, back⟩ := exists_specializes_point y
  obtain rfl : Q = P := eq_of_point_specializes (specializes.trans back)
  exact (back.antisymm specializes).eq

variable (C) in
/-- The genus of the scheme `C`, the dimension of the differentials that are regular at all its
points, is the genus of its function field, defined in the same way by places. -/
theorem genus_eq_genus_field : C.genus = Curve.genus F C.field := by
  -- The ring of each place is a local ring of `C`, and each local ring contains one of these.
  have mono {A B : Set C.field} (le : A ⊆ B) : formsOn F A ≤ formsOn F B :=
    Submodule.span_mono fun _ ⟨c, hc, u, hu, eq⟩ ↦ ⟨c, le hc, u, le hu, eq⟩
  have forms_eq : C.forms = regularForms F C.field := by
    refine le_antisymm (le_iInf fun P ↦ iInf_le_of_le (C.point P) (mono (C.localRing_point P).le))
      (le_iInf fun x ↦ ?_)
    obtain ⟨P, specializes⟩ := exists_specializes_point x
    exact iInf_le_of_le P
      (mono ((C.localRing_point P).ge.trans (localRing_le_of_specializes specializes)))
  rw [genus, forms_eq, Curve.genus]

/-! ### Points with values in a field -/

variable {L : Type} [Field L]

variable (C L) in
/-- The morphism `q` is a point of `C` over the extension `L` of `F`, a member of `C(L)`: it
commutes with the two maps to `Spec F`. -/
abbrev IsPointOver [Algebra F L] (q : Spec (.of L) ⟶ C.X) : Prop :=
  q ≫ C.hom = Spec.algebraMap F L

/-- Evaluation at an `L`-valued point over `F` is a homomorphism of `F`-algebras on the functions
regular at the point. -/
theorem isAlgHomOn_evalAt [Algebra F L] {p} (hp : C.IsPointOver L p) :
    IsAlgHomOn F (evalAt p) (localRing (p (closedPoint L))) :=
  ⟨isRingHomOn_evalAt p, constants_mem_localRing C.hom _, evalAt_constants hp⟩

/-- The residue field of a point of `C` is an extension of `F`. -/
instance (c : C.X) : Algebra F (C.X.residueField c) :=
  .compHom _ ((C.X.Γevaluation c).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop).hom)

/-- A point of `C` is a point over `F` with values in its residue field. -/
theorem isPointOver_fromSpecResidueField (c : C.X) :
    C.IsPointOver (C.X.residueField c) (C.X.fromSpecResidueField c) := by
  simp only [IsPointOver, Scheme.fromSpecResidueField, Category.assoc, C.hom.fromSpecStalk_comp,
    ← Spec.map_comp]
  rfl

/-- The residue field of a closed point is of finite type over `F`, hence finite. -/
theorem finite_residueField {c : C.X} (hc : IsClosed {c}) :
    Module.Finite F (C.X.residueField c) := by
  have := isClosed_singleton_iff_isClosedImmersion.1 hc
  have finite : IsFinite (C.X.fromSpecResidueField c ≫ C.hom) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance
  rwa [isPointOver_fromSpecResidueField c, IsFinite.SpecMap_iff] at finite

/-! ### Rational points -/

theorem Point.isPointOver (x : C.Point) : C.IsPointOver F x.1 := by
  simpa [IsPointOver, Spec.algebraMap] using x.2

/-- If `i` makes `C` the fibre of `π : X ⟶ T` over the `F`-point `t`, then it identifies the
rational points of `C` with the `F`-points of `X` above `t`. This is the universal property of the
fibre product. -/
theorem _root_.CategoryTheory.IsPullback.bijOn_comp {X T : Scheme.{0}} {π : X ⟶ T} {i : C.X ⟶ X} {t}
    (hi : IsPullback i C.hom π t) :
    Set.BijOn (fun y : C.Point ↦ y.1 ≫ i) Set.univ {r | r ≫ π = t} := by
  refine ⟨fun y _ ↦ ?_, fun y _ z _ eq ↦ Subtype.ext (hi.hom_ext eq (y.2.trans z.2.symm)),
    fun r above ↦ ?_⟩
  · simp [hi.w, reassoc_of% y.2]
  · obtain ⟨q, rfl, isSection⟩ := hi.exists_lift r (𝟙 _) (by simpa using above)
    exact ⟨⟨q, isSection⟩, trivial, rfl⟩

theorem Point.range_eq_singleton_centre (x : C.Point) : Set.range x.1 = {x.centre} :=
  Set.range_eq_singleton fun _ ↦ congrArg x.1 (Subsingleton.elim _ _)

/-- A rational point is a section of a separated morphism, hence a closed immersion. -/
instance (x : C.Point) : IsClosedImmersion x.1 := isClosedImmersion_of_comp_eq_id C.hom x.1 x.2

/-- The point of the scheme underlying a rational point `x`, written `x.centre`, is closed. -/
theorem Point.isClosed_centre (x : C.Point) : IsClosed {x.centre} :=
  x.range_eq_singleton_centre ▸ x.1.isClosedEmbedding.isClosed_range

/-- The place of `F(C)` whose closed point is the given rational point. -/
def Point.place (x : C.Point) : Place F C.field :=
  (isClosed_singleton_iff.1 x.isClosed_centre).choose

theorem Point.point_place (x : C.Point) : C.point x.place = x.centre :=
  (isClosed_singleton_iff.1 x.isClosed_centre).choose_spec

/-- A rational point is the centre of its place. -/
theorem Point.isCentre_place (x : C.Point) : IsCentre C.generic x.place.ring x.centre :=
  x.point_place ▸ C.isCentre_point x.place

/-- **Curves with isomorphic function fields are isomorphic.** An `F`-isomorphism `e` from `F(C')`
to `F(C)` gives an isomorphism `f : C ⟶ C'` over `F` that agrees with it on rational points: if `e`
takes the place of `x'` to the place of `x`, then `f` takes `x` to `x'`. -/
theorem exists_isIso_of_algEquiv {C' : SmoothCurve F} (e : C'.field ≃ₐ[F] C.field) :
    ∃ f : C.X ⟶ C'.X, IsIso f ∧ f ≫ C'.hom = C.hom ∧
      ∀ (x : C.Point) (x' : C'.Point), (∀ a, x.place.1 (e a) = x'.place.1 a) →
        f x.centre = x'.centre := by
  -- Through `e` the curve `C'` is a smooth proper model of `F(C)`.
  let ξ := Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ C'.generic
  have := C'.isModel.isSchemeTheoreticallyDominant
  have model : IsModel C'.hom ξ :=
    ⟨inferInstance, by simpa [ξ, C'.generic_hom] using! Spec.map_comp_algebraMap e.toAlgHom⟩
  obtain ⟨f, iso, hf, f_hom⟩ :=
    C.exists_isIso_of_isModel model fun _ _ ↦ (·.coe_eq_of_formallySmooth.ge)
  refine ⟨f, iso, f_hom, fun x x' same ↦ ?_⟩
  -- Both points are the centre on `C'` of the ring of `x'`, which is the pull-back of that of `x`.
  have comap_eq : x.place.ring.comap e.toRingEquiv = x'.place.ring :=
    SetLike.ext fun a ↦ iff_of_eq congr($(same a) ≤ 1)
  exact (comap_eq ▸ isCentre_comap hf x.isCentre_place).unique x'.isCentre_place

/-- A function is regular at a rational point if and only if it has no pole at its place. -/
theorem Point.mem_localRing_centre (x : C.Point) {f} : f ∈ localRing x.centre ↔ x.place.1 f ≤ 1 :=
  x.point_place ▸ mem_localRing_point

/-- A function vanishes at a rational point if and only if it has a zero at its place. -/
theorem Point.vanishesAt_centre (x : C.Point) {f} : VanishesAt x.centre f ↔ x.place.1 f < 1 := by
  rw [vanishesAt_iff_not_isUnitIn, ← x.point_place, localRing_point, lt_iff_le_and_ne]
  exact and_congr x.place.mem_ring_iff x.place.isUnitIn_ring_iff.not

/-- The point of a place `Q` is one of the rational points `y i` iff `Q` is one of their places. -/
theorem point_mem_range_centre_iff {ι : Type*} {y : ι → C.Point} {Q : Place F C.field} :
    C.point Q ∈ Set.range (fun i ↦ (y i).centre) ↔ Q ∈ Set.range fun i ↦ (y i).place := by
  simp only [← Point.point_place, Set.mem_range, point_injective.eq_iff]

/-- If `f` is regular at a rational point `x`, then `f` has the value `f(x)` at the place of `x`. -/
theorem Point.mem_fibre_evalAt (x : C.Point) {f} (regular : f ∈ localRing x.centre) :
    x.place ∈ fibre F f (evalAt x.1 f) := by
  let a := evalAt x.1 f
  have hom := isAlgHomOn_evalAt x.isPointOver
  have zero : evalAt x.1 (f - algebraMap F C.field a) = 0 := by
    simp [hom.map_sub regular (hom.algebraMap_mem a), hom.map_algebraMap, a]
  exact x.vanishesAt_centre.1
    ((evalAt_eq_zero_iff (sub_mem regular (hom.algebraMap_mem a))).1 zero)

section Pullback

variable (x : C.Point) {X : Scheme.{0}} {i : C.X ⟶ X}

/-- Let `i` map the curve to a scheme `X`, and let `a` be a section near the image of `x`. Its
pull-back, its value at the generic point, has at the place of `x` the value of `a` at that
image. -/
theorem Point.mem_fibre_sectionValue {U : X.Opens} (hx : i x.centre ∈ U) (a) :
    x.place ∈ fibre F (sectionValue (C.generic ≫ i) U a) (sectionValue (x.1 ≫ i) U a) := by
  -- The pull-back is the germ of the section `i.app U a`, which is regular at `x`.
  have value := x.mem_fibre_evalAt (germ_mem_localRing (U := i ⁻¹ᵁ U) hx (i.app U a))
  rwa [evalAt_germ hx, ← sectionValue_fromSpecStalk_comp] at value

/-- The same for a rational function `f` on `X` that is regular at the image of `x`. -/
theorem Point.mem_fibre_pullback [IsIntegral X] {f} (hf : f ∈ localRing (i x.centre)) :
    x.place ∈ fibre F (evalAt (C.generic ≫ i) f) (evalAt (x.1 ≫ i) f) := by
  obtain ⟨U, -, hx, a, rfl⟩ := mem_localRing_iff.1 hf
  have generic : (C.generic ≫ i) (closedPoint _) ∈ U :=
    C.isModel.top_le_preimage_of_mem (U := i ⁻¹ᵁ U) hx trivial
  rw [evalAt_germ generic, evalAt_germ hx]
  exact x.mem_fibre_sectionValue hx a

/-- The same as an equation for `Place.value`. -/
theorem Point.value_evalAt [IsIntegral X] {f} (hf : f ∈ localRing (i x.centre)) :
    x.place.value (evalAt (C.generic ≫ i) f) = evalAt (x.1 ≫ i) f :=
  fibre.value_eq (x.mem_fibre_pullback hf)

end Pullback

/-- The place of a rational point has degree one. -/
theorem Point.deg_place (x : C.Point) : x.place.deg = 1 :=
  x.place.deg_eq_one_iff.2 fun _ regular ↦
    ⟨_, x.mem_fibre_evalAt (x.mem_localRing_centre.2 regular)⟩

/-- If an `L`-valued point `q` of `C` over `F` has the same image as a rational point `x`, then `q`
is `x` regarded as an `L`-valued point. -/
theorem Point.algebraMap_comp_eq [Algebra F L] {q} (hq : C.IsPointOver L q) (x : C.Point)
    (eq : x.centre = q (closedPoint L)) : Spec.algebraMap F L ≫ x.1 = q := by
  obtain ⟨p, rfl : p ≫ x.1 = q⟩ := exists_comp_eq_of_mem_range x.1 ⟨_, eq⟩
  simp [← hq, x.2]

theorem Point.centre_injective : Function.Injective (Point.centre : C.Point → C.X) :=
  fun x y eq ↦ Subtype.ext <| by
    simpa [Spec.algebraMap] using x.algebraMap_comp_eq y.isPointOver eq

theorem Point.place_injective : Function.Injective (Point.place : C.Point → Place F C.field) :=
  fun x y hxy ↦ Point.centre_injective (by rw [← x.point_place, hxy, y.point_place])

variable [IsAlgClosed F]

/-- Over an algebraically closed field the closed points are the rational points. -/
theorem range_centre : Set.range Point.centre = closedPoints C.X :=
  subset_antisymm (Set.range_subset_iff.2 Point.isClosed_centre) fun x closed ↦
    ⟨⟨_, pointOfClosedPoint_comp C.hom x closed⟩, pointOfClosedPoint_apply ..⟩

/-- Over an algebraically closed field each place is the place of a rational point. -/
theorem place_surjective : Function.Surjective (Point.place : C.Point → _) := fun P ↦
  have ⟨x, eq⟩ := range_centre.ge (isClosed_singleton_iff.2 ⟨P, rfl⟩)
  ⟨x, point_injective (x.point_place.trans eq)⟩

/-- Over an algebraically closed field, a closed set `Z` consists of the closed points below
finitely many given rational points `y i` if and only if the `y i` are exactly the rational points
on `Z`. -/
theorem eq_range_centre_iff {Z : Set C.X} (closed : IsClosed Z) {n} {y : Fin n → C.Point} :
    Z = Set.range (fun i ↦ (y i).centre) ↔ {x | x.centre ∈ Z} = Set.range y := by
  refine ⟨fun eq ↦ by simp [eq, Set.ext_iff, Point.centre_injective.eq_iff], fun eq ↦ ?_⟩
  -- On a scheme of finite type over a field a closed set is the closure of its closed points.
  have := LocallyOfFiniteType.jacobsonSpace C.hom
  have points : Z ∩ closedPoints C.X = Set.range fun i ↦ (y i).centre := by
    rw [← range_centre, ← Set.image_preimage_eq_inter_range, Set.preimage, eq, ← Set.range_comp']
  rw [← closure_inter_closedPoints closed, points, ← Set.iUnion_singleton_eq_range]
  exact (isClosed_iUnion_of_finite fun i ↦ (y i).isClosed_centre).closure_eq

/-- Over an algebraically closed field `F`, an `L`-valued point of a curve is either a rational
point regarded as an `L`-valued point, or it is given by an `F`-embedding of the function field in
`L`. -/
theorem exists_point_or_exists_algHom [Algebra F L] {q} (hq : C.IsPointOver L q) :
    (∃ x : C.Point, Spec.algebraMap F L ≫ x.1 = q) ∨
      ∃ ι : C.field →ₐ[F] L, Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ C.generic = q := by
  obtain generic | ⟨P, eq⟩ := eq_genericPoint_or_exists_point_eq (q (closedPoint L))
  · -- The point `q` factors through the generic point, and both lie over `F`.
    exact .inr <| exists_algHom_comp_eq C.generic_hom hq <| exists_comp_eq_of_mem_range _
      ⟨_, Scheme.fromSpecStalk_closedPoint.trans generic.symm⟩
  · obtain ⟨x, rfl⟩ := place_surjective P
    exact .inl ⟨x, x.algebraMap_comp_eq hq (x.point_place.symm.trans eq)⟩

end SmoothCurve


import Lib.Curve.Extension.BaseChange
import Lib.Curve.Scheme.Dictionary

/-!
# Base change of smooth curves

This file compares the base change of a curve, as a scheme, with the constant field extension of its
function field. Here `C` is a smooth proper geometrically integral curve over a field `F`, `E` is an
extension of `F`, and `p : C' ⟶ C` exhibits the curve `C'` over `E` as `C ×_F E` (`IsBaseChange p`).
Pull-back of functions is a map `F(C) → E(C')` (`IsBaseChange.fieldMap`). In characteristic zero it
makes `E(C')` the constant field extension, the fraction field of `E ⊗ F(C)`
(`IsBaseChange.isConstantExtension`), so the two curves have the same genus
(`IsBaseChange.genus_eq`). The reason is that the generic point of `C'` is defined over the
compositum.

Used in `Lib.Curve.Scheme.Descent` and `Lib.Curve.Pointed.Splitting`.
-/

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme (localRing)

noncomputable section

namespace SmoothCurve

open Curve

variable {F E : Type} [Field F] [Field E] [Algebra F E] {C : SmoothCurve F} {C' : SmoothCurve E}
  {p : C'.X ⟶ C.X}

variable (C E) in
/-- The base change `C ×_F E` is a smooth proper geometrically integral curve over `E`. -/
theorem exists_isBaseChange : ∃ (C' : SmoothCurve E) (p : C'.X ⟶ C.X), IsBaseChange p :=
  ⟨⟨_, pullback.snd _ _⟩, _, IsPullback.of_hasPullback _ _⟩

namespace IsBaseChange

variable (hp : IsBaseChange p)
include hp

/-- A rational point of `C'` above the rational point `x` projects to `x`, regarded as an
`E`-valued point. -/
theorem comp_eq_algebraMap_comp {x : C.Point} {x' : C'.Point} (above : p x'.centre = x.centre) :
    x'.1 ≫ p = Spec.algebraMap F E ≫ x.1 :=
  (x.algebraMap_comp_eq (hp.bijOn_comp.mapsTo trivial) above.symm).symm

/-- The projection is surjective, because `Spec E ⟶ Spec F` is. -/
theorem surjective : Function.Surjective p :=
  (MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.flip hp) inferInstance).surj

/-! ### The map of function fields -/

/-- The constants from `F` act on `E(C')` through `E`. -/
local instance (priority := low) : Algebra F C'.field := .compHom _ (algebraMap F E)

local instance : IsScalarTower F E C'.field := .of_algebraMap_eq' rfl

/-- The generic point of `C'` is a schematically dense point of `C`, so `C` is a model with its
functions in `E(C')`. -/
theorem isModel : IsModel (K := C'.field) C.hom (C'.generic ≫ p) :=
  C'.isModel.of_isPullback hp

/-- The embedding `F(C) → E(C')` of function fields given by pull-back along `p`. -/
def fieldMap : C.field →+* C'.field := hp.isModel.stalkMap (genericPoint C.X)

/-- On the generic points, `p` is the morphism `Spec E(C') ⟶ Spec F(C)` induced by `fieldMap`. -/
theorem generic_comp : C'.generic ≫ p = Spec.map (CommRingCat.ofHom hp.fieldMap) ≫ C.generic :=
  (hp.isModel.specMap_stalkMap_fromSpecStalk _).symm

/-- Pulling a function back is evaluating it at the generic point of `C'`. -/
theorem fieldMap_eq_evalAt (f : C.field) : hp.fieldMap f = evalAt (C'.generic ≫ p) f := by
  obtain ⟨U, hU, a, rfl⟩ := C.X.presheaf.exists_germ_eq f
  exact (hp.isModel.stalkMap_germ hU a).trans
    (evalAt_germ (U := U) (hp.isModel.top_le_preimage_of_mem hU trivial) a).symm

/-- On the constants, pull-back of functions is the inclusion `F → E`. -/
theorem fieldMap_algebraMap (a : F) :
    hp.fieldMap (algebraMap F C.field a) = algebraMap E C'.field (algebraMap F E a) :=
  hp.isModel.stalkMap_constants a

/-- The pull-back of `f` is regular at `x` if and only if `f` is regular at `p x`. -/
theorem fieldMap_mem_localRing_iff (x : C'.X) (f : C.field) :
    hp.fieldMap f ∈ localRing x ↔ f ∈ localRing (p x) := by
  obtain ⟨W, centre⟩ := C'.isModel.exists_isCentre x
  rw [C'.localRing_eq_of_isCentre centre,
    C.localRing_eq_of_isCentre (isCentre_comap hp.generic_comp centre)]
  rfl

/-- Let `y` be an `E`-rational point of `C'`, and `f` a function on `C` that is regular at its
image. The value of the pull-back of `f` at the place of `y` is the value of `f` at the image of
`y`. -/
theorem value_fieldMap (y : C'.Point) {f} (regular : f ∈ localRing (p y.centre)) :
    y.place.value (hp.fieldMap f) = evalAt (y.1 ≫ p) f := by
  rw [hp.fieldMap_eq_evalAt, y.value_evalAt regular]

/-! ### The constant field extension -/

/-- **The function field of the base change.** In characteristic zero, pull-back of functions makes
`E(C')` the constant field extension of `F(C)` to `E`, the fraction field of `E ⊗ F(C)`. -/
theorem isConstantExtension [CharZero F] :
    IsConstantExtension F C.field E C'.field hp.fieldMap := by
  -- `C.field` acts on `C'.field` by pull-back of functions.
  algebraize [hp.fieldMap]
  have : IsScalarTower F C.field C'.field :=
    .of_algebraMap_eq fun a ↦ (hp.fieldMap_algebraMap a).symm
  -- The image in `C` of the generic point of `C'` is defined over `F(C)`. So `E` and `F(C)`
  -- generate the function field.
  have top := C'.adjoin_range_eq_top hp hp.generic_comp.symm
  -- Both fields have transcendence degree one, and `F` is algebraically closed in `F(C)`.
  have free : FunctionField.IsFieldBaseChange E (IsScalarTower.toAlgHom F C.field C'.field) :=
    .of_trdeg_le top (by simp [IsFunctionField.trdeg_eq])
  exact free.isDisjointCompositum

/-! ### Genus and rational points -/

/-- In characteristic zero, the function field of `C'` has the same genus as `C`. -/
theorem genus_eq [CharZero F] : Curve.genus E C'.field = C.genus := by
  rw [C.genus_eq_genus_field, hp.isConstantExtension.genus_eq]

/-- **Rational points lift.** Above each `F`-rational point `x` of `C` lies an `E`-rational point
`up x` of `C'`, and no other point. So `up` is injective, and the preimage of a list of rational
points is the list of their lifts. -/
theorem exists_point_above : ∃ up : C.Point → C'.Point, (∀ x, p (up x).centre = x.centre) ∧
    up.Injective ∧ ∀ {n} (y : Fin n → C.Point),
      p ⁻¹' Set.range (fun i ↦ (y i).centre) = Set.range fun i ↦ (up (y i)).centre := by
  have (x : C.Point) : ∃ x' : C'.Point, p ⁻¹' {x.centre} = {x'.centre} := by
    obtain ⟨x', -, above⟩ :=
      hp.bijOn_comp.surjOn (show (Spec.algebraMap F E ≫ x.1) ≫ C.hom = _ by simp [x.2])
    use x'
    rw [← x.range_eq_singleton_centre, ← x'.range_eq_singleton_centre]
    exact IsPullback.preimage_range_section hp x'.2 x.2 above
  choose up fibre using this
  have above (x) : p (up x).centre = x.centre := (fibre x).ge rfl
  refine ⟨up, above, fun _ _ eq ↦ Point.centre_injective ?_, fun y ↦ ?_⟩
  · rw [← above, eq, above]
  · simp only [← Set.iUnion_singleton_eq_range, Set.preimage_iUnion, fibre]

end IsBaseChange

/-! ### Two successive base changes -/

variable {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]
  {C'' : SmoothCurve Ω} {q : C''.X ⟶ C'.X}

/-- A base change from `F` to `E` followed by one from `E` to `Ω` is a base change from `F` to
`Ω`. -/
theorem IsBaseChange.comp (hq : IsBaseChange q) (hp : IsBaseChange p) : IsBaseChange (q ≫ p) := by
  simpa [Spec.algebraMap_comp] using! hq.paste_horiz hp

/-- Pull-back of functions along two successive base changes is pull-back along the composite. -/
theorem IsBaseChange.fieldMap_comp (hq : IsBaseChange q) (hp : IsBaseChange p) (f) :
    (hq.comp hp).fieldMap f = hq.fieldMap (hp.fieldMap f) := by
  rw [hp.fieldMap_eq_evalAt, fieldMap_eq_evalAt, reassoc_of% hq.generic_comp, evalAt_specMap_comp]

end SmoothCurve

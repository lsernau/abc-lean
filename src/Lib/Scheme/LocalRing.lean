import Definitions.Curve.Basic
import Lib.CommAlg.Localization.UnitIn
import Lib.Scheme.Value

/-!
# Local rings of an integral scheme inside its function field

This file treats the local rings of an integral scheme `X` as subrings of its function field, so
that regularity and vanishing are properties of a rational function `f`. The subring `localRing x`
is the image of the stalk at `x`, and its elements are called *regular* at `x`. The predicate
`VanishesAt x f` says that `f` lies in its maximal ideal, and `IsUnitIn (localRing x) f` that `f` is
one of its units. For `t : X ⟶ Spec R`, `constants t r` is the rational function given by `r ∈ R`.

A function is regular at `x` iff it comes from a section over an affine neighbourhood of `x`
(`mem_localRing_iff`). Hence it is regular on an open set of points, and the local rings grow under
generisation (`localRing_le_of_specializes`). The values of rational functions in
`Lib.Scheme.FunctionValue` are built on these facts.
-/

open CategoryTheory
open scoped Topology

noncomputable section

namespace AlgebraicGeometry

variable {X : Scheme.{0}} [IsIntegral X] {x y : X} {U : X.Opens} {f : X.functionField}

open Scheme (localRing VanishesAt constants)

/-! ### Regular functions -/

/-- An open set that contains a point contains the generic point. -/
theorem genericPoint_mem (hx : x ∈ U) : genericPoint X ∈ U :=
  (genericPoint_specializes x).mem_open U.isOpen hx

/-- A section and its germ at any point are the same rational function. -/
theorem algebraMap_germ (hx : x ∈ U) (a : Γ(X, U)) :
    algebraMap _ X.functionField (X.presheaf.germ U x hx a) =
      X.presheaf.germ U _ (genericPoint_mem hx) a :=
  X.presheaf.germ_stalkSpecializes_apply hx _ a

/-- A section over `U` is regular at each point of `U`. -/
theorem germ_mem_localRing (hx : x ∈ U) (a : Γ(X, U)) :
    (X.presheaf.germ U _ (genericPoint_mem hx) a : X.functionField) ∈ localRing x :=
  ⟨_, algebraMap_germ hx a⟩

/-- A rational function is regular at `x` iff it comes from a section over an affine
neighbourhood of `x`. -/
theorem mem_localRing_iff : f ∈ localRing x ↔
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hx : x ∈ U) (a : Γ(X, U)),
      X.presheaf.germ U _ (genericPoint_mem hx) a = f := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hx, hU, a, rfl⟩ :=
      X.presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens x s
    exact ⟨U, hU, hx, a, (algebraMap_germ hx a).symm⟩
  · rintro ⟨U, -, hx, a, rfl⟩
    exact germ_mem_localRing hx a

/-- The local ring at the generic point is the whole function field. -/
theorem localRing_genericPoint : localRing (genericPoint X) = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ ⟨f, ?_⟩
  simp [RingHom.algebraMap_toAlgebra]

/-- The points at which a rational function is regular form an open set. -/
theorem isOpen_setOf_mem_localRing (f : X.functionField) : IsOpen {x : X | f ∈ localRing x} := by
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨U, -, hxU, a, rfl⟩ := mem_localRing_iff.1 hx
  exact ⟨U, fun y hy ↦ germ_mem_localRing hy a, U.isOpen, hxU⟩

/-- A function regular at a point is regular at its generisations. -/
theorem localRing_le_of_specializes (h : x ⤳ y) : localRing y ≤ localRing x :=
  fun f hf ↦ h.mem_open (isOpen_setOf_mem_localRing f) hf

/-! ### Units and zeros -/

/-- The stalk at `x` is isomorphic to its image in the function field. -/
def stalkEquivLocalRing (x : X) : X.presheaf.stalk x ≃+* localRing x :=
  (algebraMap _ _).equivOfRangeEq (IsFractionRing.injective _ _) rfl

/-- An element of the stalk at `x` is a unit iff the rational function it defines is a unit of the
subring `localRing x`. -/
theorem isUnitIn_algebraMap_iff {a : X.presheaf.stalk x} :
    IsUnitIn (localRing x) (algebraMap _ X.functionField a) ↔ IsUnit a :=
  (isUnitIn_iff_isUnit (a := stalkEquivLocalRing x a)).trans (MulEquiv.isUnit_map _)

/-- A section over `U` is a unit of the local ring at `x ∈ U` iff `x` lies in its basic open set. -/
theorem isUnitIn_germ_iff (hx : x ∈ U) (a : Γ(X, U)) :
    IsUnitIn (localRing x) (X.presheaf.germ U _ (genericPoint_mem hx) a) ↔ x ∈ X.basicOpen a := by
  rw [← algebraMap_germ hx, isUnitIn_algebraMap_iff, X.mem_basicOpen a x hx]

/-- The points at which a rational function is a unit of the local ring form an open set. -/
theorem isOpen_setOf_isUnitIn (f : X.functionField) :
    IsOpen {x : X | IsUnitIn (localRing x) f} :=
  isOpen_const.and ((isOpen_setOf_mem_localRing f).and (isOpen_setOf_mem_localRing f⁻¹))

/-- A rational function vanishes at `x` iff it is regular at `x` and is not a unit there. -/
theorem vanishesAt_iff_not_isUnitIn :
    VanishesAt x f ↔ f ∈ localRing x ∧ ¬IsUnitIn (localRing x) f := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, isUnitIn_algebraMap_iff.not.2 ha⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, isUnitIn_algebraMap_iff.not.1 ha, rfl⟩

/-! ### Constants -/

variable {R : Type} [CommRing R] (t : X ⟶ Spec (.of R))

/-- The constant `r`, as a global section, defines the rational function `constants t r`. -/
theorem germ_constSection (r : R) :
    X.presheaf.germ ⊤ _ (TopologicalSpace.Opens.mem_top _) (t.constSection ⊤ r) = constants t r :=
  X.presheaf.germ_res_apply (homOfLE le_top) _ trivial _

/-- The constants are regular at every point. -/
theorem constants_mem_localRing (x : X) (r : R) : constants t r ∈ localRing x :=
  germ_mem_localRing (U := ⊤) trivial _

end AlgebraicGeometry

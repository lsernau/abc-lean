import Lib.CommAlg.Localization.HomOn
import Lib.Scheme.LocalRing

/-!
# Values of rational functions at points with values in a field

This file defines the value of a rational function on an integral scheme `X` at a point
`p : Spec L ⟶ X` with values in a field `L`. If `f` is regular at the image of `p`, that is, lies in
the local ring there, then `evalAt p f` is its image under the map from this ring to `L` that `p`
induces. For other `f` it is zero, so that `evalAt p` is defined on the whole function field. Near
the point a regular function is a section, and the two have the same value (`evalAt_germ`).

Evaluation is a ring homomorphism on the functions regular at the point (`isRingHomOn_evalAt`), is
nonzero exactly on their units (`evalAt_ne_zero_iff`), and commutes with changes of `L`
(`evalAt_specMap_comp`). The relation `HasValue p f z` holds iff `f` is regular at the point and has
the value `z` (`value_iff_mem_localRing_and_evalAt_eq`). These values are used for centres of
valuation rings (`Lib.Scheme.Centre`) and for the points of curves and of abelian varieties.
-/

open CategoryTheory
open IsLocalRing (closedPoint)

noncomputable section

namespace AlgebraicGeometry

open Scheme (localRing constants HasValue VanishesAt)

variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X}
  {f : X.functionField} {z : L} {R : Type} [CommRing R] {t : X ⟶ Spec (.of R)}
  {σ : R →+* L}

/-- The value `f(p) ∈ L` of a rational function `f` at the `L`-point `p` if `f` is regular at the
image of `p`, and zero otherwise. -/
def evalAt (p : Spec (.of L) ⟶ X) : X.functionField → L :=
  Function.extend (algebraMap (X.presheaf.stalk (p (closedPoint L))) X.functionField)
    (Scheme.stalkClosedPointTo p) 0

/-- On the stalk, which embeds in the function field, `evalAt p` is the ring map induced by `p`. -/
theorem evalAt_algebraMap (a : X.presheaf.stalk (p (closedPoint L))) :
    evalAt p (algebraMap _ X.functionField a) = Scheme.stalkClosedPointTo p a :=
  (IsFractionRing.injective _ X.functionField).extend_apply _ _ a

/-- A function that is not regular at the image of `p` has the value zero. -/
theorem evalAt_of_notMem (hf : f ∉ localRing (p (closedPoint L))) : evalAt p f = 0 :=
  Function.extend_apply' _ _ _ hf

/-- If `p` lies in `U`, a section over `U` has the same value at `p` as the rational function it
defines. -/
theorem evalAt_germ {U : X.Opens} (h : p (closedPoint L) ∈ U) (a : Γ(X, U)) :
    evalAt p (X.presheaf.germ U _ (genericPoint_mem h) a) = sectionValue p U a := by
  rw [← algebraMap_germ h, evalAt_algebraMap, stalkClosedPointTo_germ]

/-- The relation `HasValue p f z` says that `f` comes from a germ that `p` sends to `z`. It holds
iff `f` is regular at the image of `p` and `evalAt p f = z`. -/
theorem value_iff_mem_localRing_and_evalAt_eq :
    HasValue p f z ↔ f ∈ localRing (p (closedPoint L)) ∧ evalAt p f = z := by
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨⟨a, rfl⟩, evalAt_algebraMap a⟩
  · rintro ⟨⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl, (evalAt_algebraMap a).symm⟩

variable (p) in
/-- Evaluation is a ring homomorphism on the functions regular at the point. -/
theorem isRingHomOn_evalAt : IsRingHomOn (evalAt p) (localRing (p (closedPoint L))) := by
  -- These functions form a copy of the stalk, on which evaluation is the map induced by `p`.
  let e := stalkEquivLocalRing (p (closedPoint L))
  refine .of_ringHom ((Scheme.stalkClosedPointTo p).hom.comp e.symm) (e.surjective.forall.2 ?_)
  simpa using! evalAt_algebraMap

/-- A function has a nonzero value at `p` iff it is a unit of the local ring at the image of `p`. -/
theorem evalAt_ne_zero_iff : evalAt p f ≠ 0 ↔ IsUnitIn (localRing (p (closedPoint L))) f := by
  by_cases hf : f ∈ localRing (p (closedPoint L))
  · obtain ⟨a, rfl⟩ := hf
    rw [evalAt_algebraMap, isUnitIn_algebraMap_iff, ← isUnit_iff_ne_zero]
    exact isUnit_map_iff (Scheme.stalkClosedPointTo p).hom a
  · exact iff_of_false (not_not.2 (evalAt_of_notMem hf)) (mt IsUnitIn.mem hf)

/-- A function regular at the image of `p` has the value zero at `p` iff it vanishes there. -/
theorem evalAt_eq_zero_iff (hf : f ∈ localRing (p (closedPoint L))) :
    evalAt p f = 0 ↔ VanishesAt (p (closedPoint L)) f := by
  rw [vanishesAt_iff_not_isUnitIn, and_iff_right hf, ← evalAt_ne_zero_iff, not_not]

/-- At a point over `σ : R → L` the constant `r` has the value `σ r`. -/
theorem evalAt_constants (hp : p ≫ t = Spec.map (CommRingCat.ofHom σ)) (r : R) :
    evalAt p (constants t r) = σ r := by
  rw [← germ_constSection, evalAt_germ (U := ⊤) trivial, sectionValue_constSection hp le_top]

/-- Values commute with a change of the field: along `φ : L → M` the point `p` gives an `M`-point,
at which `f` has the value `φ (f(p))`. -/
theorem evalAt_specMap_comp {M : Type} [Field M] (φ : L →+* M) :
    evalAt (Spec.map (CommRingCat.ofHom φ) ≫ p) f = φ (evalAt p f) := by
  have same := specMap_comp_apply_closedPoint p φ
  by_cases hf : f ∈ localRing (p (closedPoint L))
  · -- Near the point `f` is a section, and values of sections commute with `φ`.
    obtain ⟨U, -, mem, a, rfl⟩ := mem_localRing_iff.1 hf
    rw [evalAt_germ mem, evalAt_germ (by rwa [same]),
      sectionValue_specMap_comp (le_preimage_iff_closedPoint_mem.2 mem)]
  · rw [evalAt_of_notMem hf, evalAt_of_notMem (by rwa [same]), map_zero]

/-- If `f` has the value `z` at `p`, it has the value `φ z` at the `M`-point given by
`φ : L → M`. -/
theorem value_specMap_comp {M : Type} [Field M] (φ : L →+* M) (h : HasValue p f z) :
    HasValue (Spec.map (CommRingCat.ofHom φ) ≫ p) f (φ z) := by
  rw [value_iff_mem_localRing_and_evalAt_eq] at h ⊢
  rw [specMap_comp_apply_closedPoint, evalAt_specMap_comp]
  exact h.imp_right (congrArg φ)

end AlgebraicGeometry

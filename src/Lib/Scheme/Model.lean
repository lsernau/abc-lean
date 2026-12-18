import Lib.Scheme.AffineChart
import Lib.Scheme.Centre
import Lib.Valuation.LocalAt

/-!
# Models: integral schemes whose functions lie in a given field

This file describes an integral scheme by subrings of one field, so that geometric questions become
questions about subrings and valuation rings. Let `R` be a ring and `K` a field over `R`. A *model*
(`IsModel t η`) is a scheme `t : X ⟶ Spec R` with a schematically dense point `η : Spec K ⟶ X` over
`R`. Its function field embeds in `K`, and its local rings `h.stalk y` are subalgebras of `K`. An
*affine chart* (`IsAffineChart`) is a non-empty affine open set whose ring is a given subalgebra
of `K`.

A valuation ring `W` of `K` has the *centre* `y` if `η` extends to `Spec W` with the closed point
going to `y`. This holds iff `W` dominates the local ring at `y` (`dominates_stalk`,
`isCentre_of_dominates`), and that ring is then the localisation of any affine chart around `y` at
the prime cut out by `W` (`IsAffineChart.stalk_eq_localAt`). So the ring of a chart is the
intersection of its local rings (`IsAffineChart.mem_iff_forall_mem_stalk`). A `K`-point of a
separated `R`-scheme locally of finite type extends to a morphism on `X` if it is defined over each
local ring of `X` (`exists_extension_of_forall_mem_stalk`).
Varieties (`Lib.Scheme.Variety`), projective closures and the models of curves in stable reduction
are all treated as models in this sense.
-/

open CategoryTheory CommRingCat FunctionField
open IsLocalRing (closedPoint)

noncomputable section

namespace AlgebraicGeometry

open Scheme (localRing constants)

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{0}}
  {t : X ⟶ Spec (.of R)} {η : Spec (.of K) ⟶ X} {U V : X.Opens} {y z : X} {f : K}
  {W : ValuationSubring K}

variable (t η) in
/-- The `R`-scheme `X` is a *model* with generic point `η`: the `K`-point `η` lies over `R` and is
schematically dense. Then `X` is integral and its function field embeds in `K`, possibly as a proper
subfield. An example is `Spec A` for an `R`-subalgebra `A` of `K`. -/
structure IsModel : Prop where
  /-- The scheme-theoretic image of `η` is the whole of `X`. -/
  isSchemeTheoreticallyDominant : IsSchemeTheoreticallyDominant η
  /-- The point `η` is a morphism over `R`. -/
  comp_eq : η ≫ t = Spec.algebraMap R K

/-- An integral `R`-scheme with its generic point is a model, for `K` its function field with the
`R`-algebra structure that `t` gives. -/
theorem isModel_fromSpecStalk [IsIntegral X] [Algebra R X.functionField]
    (ht : algebraMap R X.functionField = constants t) :
    IsModel (K := X.functionField) t (X.fromSpecStalk (genericPoint X)) where
  isSchemeTheoreticallyDominant := .of_isDominant _
  comp_eq := by
    rw [Spec.algebraMap, ht]
    exact t.fromSpecStalk_comp _

/-- Let `F` be a field that contains `R`. A flat `R`-scheme is a model if its base change `Y` to `F`
is a model over `F`. The main case is the generic fibre, for `F` the fraction field of `R`. -/
theorem IsModel.of_isPullback {F : Type} [Field F] [Algebra R F] [FaithfulSMul R F]
    [Algebra F K] [IsScalarTower R F K] {Y : Scheme.{0}} {s : Y ⟶ Spec (.of F)}
    {ξ : Spec (.of K) ⟶ Y} (h : IsModel s ξ) [Flat t] {i : Y ⟶ X}
    (square : IsPullback i s t (Spec.algebraMap R F)) : IsModel t (ξ ≫ i) where
  isSchemeTheoreticallyDominant := by
    -- `Spec F` is schematically dense in `Spec R`, so by flat base change `Y` is so in `X`.
    have : IsSchemeTheoreticallyDominant i := .of_isPullback square.flip
    have : IsSchemeTheoreticallyDominant ξ := h.isSchemeTheoreticallyDominant
    exact inferInstanceAs (IsSchemeTheoreticallyDominant (ξ ≫ i))
  comp_eq := by
    rw [Category.assoc, square.w, reassoc_of% h.comp_eq, Spec.algebraMap_comp]

omit [Algebra R K] in
/-- Let `Y` be the generic fibre of the `R`-scheme `X`. A point of `Y` that is surjective on stalks
is so as a point of `X`. For the generic point this says that `X` has the function field of `Y`. -/
theorem surjectiveOnStalks_comp_of_isPullback {F : Type} [Field F] [Algebra R F]
    [IsFractionRing R F] {Y : Scheme.{0}} {s : Y ⟶ Spec (.of F)} {ξ : Spec (.of K) ⟶ Y}
    [SurjectiveOnStalks ξ] {i : Y ⟶ X} (square : IsPullback i s t (Spec.algebraMap R F)) :
    SurjectiveOnStalks (ξ ≫ i) :=
  have : IsPreimmersion i := MorphismProperty.of_isPullback square.flip inferInstance
  inferInstance

/-- If `η` is surjective on stalks and comes from an `A`-point by `φ : A → K`, then each element of
`K` is a quotient of two elements of the image of `φ`. -/
theorem exists_eq_div_of_surjectiveOnStalks {A : Type} [CommRing A] {φ : A →+* K}
    {j : Spec (.of A) ⟶ X} [SurjectiveOnStalks η] (h : Spec.map (ofHom φ) ≫ j = η) (f : K) :
    ∃ a b, f = φ a / φ b := by
  subst h
  have surjective : φ.SurjectiveOnStalks :=
    SurjectiveOnStalks.Spec_iff.1 (.of_comp (Spec.map (ofHom φ)) j)
  obtain ⟨a, b, c, hc, hb, eq⟩ :=
    RingHom.surjectiveOnStalks_iff_forall_ideal.1 surjective ⊥ bot_ne_top f
  exact ⟨a, b, eq_div_of_mul_eq hb (mul_left_cancel₀ hc (by linear_combination eq))⟩

namespace IsModel

variable (h : IsModel t η)
include h

/-- A model is an integral scheme. -/
theorem isIntegral : IsIntegral X :=
  have := h.isSchemeTheoreticallyDominant
  .of_isSchemeTheoreticallyDominant η

/-- The point `η` lies in every non-empty open set. -/
theorem top_le_preimage_of_mem (hy : y ∈ U) : ⊤ ≤ η ⁻¹ᵁ U := by
  have := h.isSchemeTheoreticallyDominant
  obtain ⟨p, hp⟩ : ∃ p, η p ∈ U := η.denseRange.exists_mem_open U.isOpen ⟨y, hy⟩
  exact fun q _ ↦ Subsingleton.elim p q ▸ hp

/-- The image of `η` specialises to every point. -/
theorem apply_closedPoint_specializes (y : X) : η (closedPoint K) ⤳ y :=
  specializes_iff_forall_open.2 fun U hU hy ↦ h.top_le_preimage_of_mem (U := ⟨U, hU⟩) hy trivial

/-- The point `η` is flat: its image is the generic point, where the local ring is a field. -/
theorem flat : Flat η :=
  have := h.isIntegral
  .of_forall_eq_genericPoint fun p ↦ Subsingleton.elim (closedPoint K) p ▸
    ((h.apply_closedPoint_specializes _).antisymm (genericPoint_specializes _)).eq

/-! ### Local rings -/

/-- The homomorphism from the stalk at `y` to `K` that sends a germ to its value at `η`. At the
generic point it is the embedding of the function field in `K`. -/
def stalkMap (y : X) : X.presheaf.stalk y →+* K :=
  (X.presheaf.stalkSpecializes
    (h.apply_closedPoint_specializes y) ≫ Scheme.stalkClosedPointTo η).hom

/-- The point `η` factors through the spectrum of the stalk at any point `y`, by `stalkMap y`. -/
@[reassoc]
theorem specMap_stalkMap_fromSpecStalk (y : X) :
    Spec.map (ofHom (h.stalkMap y)) ≫ X.fromSpecStalk y = η := by
  simpa [stalkMap] using Scheme.Spec_stalkClosedPointTo_fromSpecStalk η

/-- The germ at `y` of a section is sent to the value of the section at `η`. -/
theorem stalkMap_germ (hy : y ∈ U) (a : Γ(X, U)) :
    h.stalkMap y (X.presheaf.germ U y hy a) = sectionValue η U a := by
  rw [stalkMap, hom_comp, RingHom.comp_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
    stalkClosedPointTo_germ]

/-- The homomorphisms from the stalks to `K` are compatible with specialisation. For the generic
point `z`, the map `stalkSpecializes` is the inclusion `algebraMap` of a stalk in the function
field. -/
theorem stalkMap_stalkSpecializes (hz : z ⤳ y) (a : X.presheaf.stalk y) :
    h.stalkMap z (X.presheaf.stalkSpecializes hz a) = h.stalkMap y a := by
  simp [stalkMap]

/-- Each stalk of a model embeds in `K`, as it embeds in the function field. -/
theorem stalkMap_injective (y : X) : Function.Injective (h.stalkMap y) :=
  have := h.isIntegral
  funext (h.stalkMap_stalkSpecializes (genericPoint_specializes y)) ▸
    (h.stalkMap (genericPoint X)).injective.comp (IsFractionRing.injective _ X.functionField)

/-- A section is determined by its value at `η`. -/
theorem sectionValue_injective (hU : ⊤ ≤ η ⁻¹ᵁ U) : Function.Injective (sectionValue η U) :=
  have := h.isIntegral
  have mem : η (closedPoint K) ∈ U := hU trivial
  funext (h.stalkMap_germ mem) ▸
    (h.stalkMap_injective _).comp (germ_injective_of_isIntegral X _ mem)

/-- The local ring of a model at `y` as an `R`-subalgebra of `K`: the values at `η` of the germs at
`y`. -/
def stalk (y : X) : Subalgebra R K where
  toSubsemiring := (h.stalkMap y).rangeS
  algebraMap_mem' r := ⟨_, (h.stalkMap_germ (U := ⊤) trivial _).trans
    (sectionValue_constSection h.comp_eq le_top r)⟩

/-- An element of `K` lies in the local ring at `y` iff it is the value at `η` of a section over a
neighbourhood of `y`. -/
theorem mem_stalk : f ∈ h.stalk y ↔ ∃ U : X.Opens, y ∈ U ∧ ∃ a, sectionValue η U a = f := by
  refine ⟨?_, fun ⟨U, hy, a, eq⟩ ↦ ⟨_, (h.stalkMap_germ hy a).trans eq⟩⟩
  rintro ⟨s, rfl⟩
  obtain ⟨U, hy, a, rfl⟩ := X.presheaf.exists_germ_eq s
  exact ⟨U, hy, a, (h.stalkMap_germ hy a).symm⟩

/-- If `z` specialises to `y`, the local ring at `z` contains the local ring at `y`. -/
theorem stalk_le_of_specializes (hz : z ⤳ y) : h.stalk y ≤ h.stalk z :=
  fun _ ⟨a, value⟩ ↦ ⟨_, (h.stalkMap_stalkSpecializes hz a).trans value⟩

/-- The image of the stalk at `y` in `K` is a local ring, as it is isomorphic to the stalk. -/
instance (y : X) : IsLocalRing (h.stalk y) :=
  ((h.stalkMap y).equivOfRangeEq (h.stalkMap_injective y) rfl).isLocalRing

/-! ### Comparison with the local rings in the function field -/

section FunctionField

variable [IsIntegral X] {g : X.functionField}

/-- The embedding of the function field in `K` respects the constants from `R`. -/
theorem stalkMap_constants (r : R) :
    h.stalkMap (genericPoint X) (constants t r) = algebraMap R K r := by
  rw [← germ_constSection, stalkMap_germ, sectionValue_constSection h.comp_eq le_top]

/-- A rational function is regular at `y` iff its image in `K` lies in the local ring at `y`. -/
theorem stalkMap_mem_stalk_iff : h.stalkMap (genericPoint X) g ∈ h.stalk y ↔ g ∈ localRing y :=
  exists_congr fun a ↦ by
    rw [← h.stalkMap_stalkSpecializes (genericPoint_specializes y)]
    exact (h.stalkMap_injective _).eq_iff

end FunctionField

/-! ### Units of the local rings -/

/-- A germ is a unit iff its value at `η` is a unit of the local ring inside `K`. -/
theorem isUnitIn_stalkMap_iff_isUnit {a : X.presheaf.stalk y} :
    IsUnitIn (h.stalk y) (h.stalkMap y a) ↔ IsUnit a :=
  let e : _ ≃+* h.stalk y := (h.stalkMap y).equivOfRangeEq (h.stalkMap_injective y) rfl
  (isUnitIn_iff_isUnit (a := e a)).trans (MulEquiv.isUnit_map e)

/-- A section over a neighbourhood of `y` is nonzero at `y` iff its value at `η` is a unit of the
local ring at `y`. -/
theorem mem_basicOpen_iff (hy : y ∈ U) (a : Γ(X, U)) :
    y ∈ X.basicOpen a ↔ IsUnitIn (h.stalk y) (sectionValue η U a) := by
  rw [X.mem_basicOpen a y hy, ← h.stalkMap_germ hy, isUnitIn_stalkMap_iff_isUnit]

/-- An element of `R` lies in the prime below `y` iff its image in `K` is not a unit of the local
ring at `y`. -/
theorem mem_asIdeal_iff {r : R} :
    r ∈ (t y).asIdeal ↔ ¬IsUnitIn (h.stalk y) (algebraMap R K r) := by
  -- Both sides say that the constant section `r` vanishes at `y`.
  have basicOpen_eq : X.basicOpen (t.constSection ⊤ r) = t ⁻¹ᵁ PrimeSpectrum.basicOpen r := by
    rw [← basicOpen_eq_of_affine (R := .of R)]
    exact (Scheme.basicOpen_appLE t ⊤ ⊤ le_top _).trans (top_inf_eq _)
  calc r ∈ (t y).asIdeal
    _ ↔ y ∉ X.basicOpen (t.constSection ⊤ r) := by
      rw [basicOpen_eq]
      exact not_not.symm
    _ ↔ ¬IsUnitIn (h.stalk y) (algebraMap R K r) := by
      rw [h.mem_basicOpen_iff trivial, sectionValue_constSection h.comp_eq le_top]

/-! ### Centres -/

/-- On a model that is universally closed over `R`, each valuation ring of `K` that contains the
image of `R` has a centre. -/
theorem exists_isCentre_of_isOver [UniversallyClosed t] (hW : W.IsOver R) : ∃ y, IsCentre η W y :=
  AlgebraicGeometry.exists_isCentre t h.comp_eq hW

/-- Let `i : K → L` be a field extension, and `W` a valuation ring of `L` with centre `y` for `η`
regarded as an `L`-point. Then `W ∩ K` dominates the local ring at `y`. -/
theorem dominates_comap_stalk {L : Type} [Field L] {i : K →+* L} {W : ValuationSubring L}
    (centre : IsCentre (Spec.map (ofHom i) ≫ η) W y) : Dominates (W.comap i) (h.stalk y) := by
  -- A germ is the value of a section `a` near `y`. It is a unit if `a` does not vanish at `y`.
  refine ⟨fun f hf ↦ ?_, fun f hf unit ↦ ?_⟩
  all_goals
    obtain ⟨U, hy, a, rfl⟩ := h.mem_stalk.1 hf
    have value : sectionValue (Spec.map (ofHom i) ≫ η) U a = i (sectionValue η U a) :=
      sectionValue_specMap_comp (h.top_le_preimage_of_mem hy) i a
  · exact W.mem_comap.2 (value ▸ centre.sectionValue_mem hy a)
  · have nonvanishing : y ∈ X.basicOpen a := by
      rw [centre.mem_basicOpen_iff hy, value]
      exact (W.valuation_comap_eq_one_iff i).1 unit
    exact ((h.mem_basicOpen_iff hy a).1 nonvanishing).inv_mem

/-- A valuation ring of `K` dominates the local ring at its centre. -/
theorem dominates_stalk (centre : IsCentre η W y) : Dominates W (h.stalk y) :=
  h.dominates_comap_stalk (i := .id K) (by simpa)

/-- A valuation ring of `K` that dominates the local ring at `y` has the centre `y`. -/
theorem isCentre_of_dominates (hW : Dominates W (h.stalk y)) : IsCentre η W y :=
  isCentre_of_specMap_comp_eq (h.specMap_stalkMap_fromSpecStalk y)
    Scheme.fromSpecStalk_closedPoint (fun a ↦ hW.subset ⟨a, rfl⟩) fun a ↦
      (hW.valuation_lt_one_iff_not_isUnitIn ⟨a, rfl⟩).trans h.isUnitIn_stalkMap_iff_isUnit.not

/-- Every point of a model is a centre of some valuation ring of `K`. -/
theorem exists_isCentre (y : X) : ∃ W, IsCentre η W y := by
  -- By Chevalley's theorem some valuation ring cuts out the maximal ideal of the stalk at `y`.
  obtain ⟨W, chevalley⟩ := (IsLocalRing.maximalIdeal _).exists_valuationSubring_lt_one_iff
    (h.stalkMap y) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  exact ⟨W, isCentre_of_specMap_comp_eq (h.specMap_stalkMap_fromSpecStalk y)
    Scheme.fromSpecStalk_closedPoint (chevalley · |>.1) (chevalley · |>.2)⟩

/-- A valuation ring that has a centre on a model contains the image of `R`. -/
theorem isOver_of_isCentre (centre : IsCentre η W y) : W.IsOver R :=
  .of_subalgebra_subset (h.dominates_stalk centre).subset

/-! ### Affine charts with a given ring -/

omit h in
/-- The open set `U` is an *affine chart* with ring `A`: it is non-empty and affine, and the
subalgebra `A` of `K` consists of the values at `η` of the sections over `U`. This identifies `U`
with `Spec A` (`fromSpec`). -/
structure IsAffineChart (h : IsModel t η) (U : X.Opens) (A : Subalgebra R K) : Prop where
  isAffineOpen : IsAffineOpen U
  /-- The point `η` lies in `U`; equivalently, `U` is non-empty. -/
  le_preimage : ⊤ ≤ η ⁻¹ᵁ U
  range_sectionValue : Set.range (sectionValue η U) = A

/-- A non-empty affine open set is an affine chart. -/
theorem exists_isAffineChart_of_isAffineOpen (hU : IsAffineOpen U) (hy : y ∈ U) :
    ∃ A, h.IsAffineChart U A :=
  have inside := h.top_le_preimage_of_mem hy
  ⟨{ (sectionValueHom inside).rangeS with
      algebraMap_mem' r := ⟨_, sectionValue_constSection h.comp_eq inside r⟩ }, hU, inside, rfl⟩

/-- Each point of a model lies in an affine chart. -/
theorem exists_isAffineChart (y : X) : ∃ U A, y ∈ U ∧ h.IsAffineChart U A := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  obtain ⟨A, chart⟩ := h.exists_isAffineChart_of_isAffineOpen hU hy
  exact ⟨U, A, hy, chart⟩

namespace IsAffineChart

omit h
variable {h : IsModel t η} {A : Subalgebra R K} (hU : h.IsAffineChart U A)
include hU

/-- The ring of a chart lies in the local ring of each of its points. -/
theorem le_stalk (hy : y ∈ U) : A ≤ h.stalk y :=
  fun _ ha ↦ h.mem_stalk.2 ⟨U, hy, hU.range_sectionValue.ge ha⟩

/-- A valuation ring with its centre in a chart contains the ring of the chart. -/
theorem isOver_of_isCentre (centre : IsCentre η W y) (hy : y ∈ U) : W.IsOver A :=
  fun a ↦ (h.dominates_stalk centre).subset (hU.le_stalk hy a.2)

/-- An affine chart contains the generic point, as it is non-empty. -/
theorem genericPoint_mem [IsIntegral X] : genericPoint X ∈ U :=
  AlgebraicGeometry.genericPoint_mem (x := η (closedPoint K)) (hU.le_preimage trivial)

/-- The isomorphism from the sections over an affine chart to its ring `A`: evaluation at `η` embeds
the sections in `K`, with the image `A`. -/
def equiv : Γ(X, U) ≃+* A :=
  (sectionValueHom hU.le_preimage).equivOfRangeEq (h.sectionValue_injective hU.le_preimage)
    hU.range_sectionValue

/-- The element of `A` that corresponds to a section is the value of the section at `η`. -/
@[simp]
theorem coe_equiv (s : Γ(X, U)) : (hU.equiv s : K) = sectionValue η U s := rfl

/-- The section that corresponds to an element of `A` has this element as its value at `η`. -/
theorem sectionValue_equiv_symm (a : A) : sectionValue η U (hU.equiv.symm a) = a := by
  rw [← hU.coe_equiv, RingEquiv.apply_symm_apply]

/-- If `W` has its centre `y` in the chart, then the local ring at `y` consists of the fractions
`a / b` with `a`, `b` in `A` and `b` a unit of `W` (`localAt`). -/
theorem stalk_eq_localAt (centre : IsCentre η W y) (hy : y ∈ U) : h.stalk y = localAt A W := by
  refine le_antisymm ?_ ((h.dominates_stalk centre).localAt_le (hU.le_stalk hy))
  -- The stalk at `y` is a localisation of `Γ(X, U)`, so a germ is `a / b` with `b` nonzero at `y`.
  rintro _ ⟨s, rfl⟩
  let := X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := hU.isAffineOpen.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨a, b⟩, fraction⟩ :=
    IsLocalization.surj (hU.isAffineOpen.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl s
  have nonvanishing : y ∈ X.basicOpen b.1 :=
    (X.mem_basicOpen _ y hy).2 (IsLocalization.map_units _ b)
  have cleared : sectionValue η U b * h.stalkMap y s = sectionValue η U a := by
    simpa only [← h.stalkMap_germ hy, map_mul, mul_comm] using! congrArg (h.stalkMap y) fraction
  exact mem_localAt.2 ⟨_, (hU.equiv b).2, (centre.mem_basicOpen_iff hy b).1 nonvanishing,
    Set.mem_of_eq_of_mem cleared (hU.equiv a).2⟩

/-- The ring of a chart maps to the sections over each smaller non-empty affine open set by an étale
homomorphism, the restriction of functions. -/
theorem exists_etale {V : X.Opens} (hV : IsAffineOpen V) (le : V ≤ U) (mem : ⊤ ≤ η ⁻¹ᵁ V) :
    ∃ φ : A →+* Γ(X, V), φ.Etale ∧ ∀ a, sectionValue η V (φ a) = a := by
  have restrict := Scheme.Hom.etale_appLE (𝟙 X) hU.isAffineOpen hV le
  refine ⟨_, RingHom.Etale.respectsIso.2 _ hU.equiv.symm restrict, fun a ↦ ?_⟩
  exact (sectionValue_appLE mem (𝟙 X) le _).trans (hU.sectionValue_equiv_symm a)

/-- The chart as an open immersion `Spec A ⟶ X`. -/
def fromSpec : Spec (.of A) ⟶ X := Spec.map hU.equiv.toCommRingCatIso.hom ≫ hU.isAffineOpen.fromSpec

instance : IsOpenImmersion hU.fromSpec := by
  rw [fromSpec]
  infer_instance

/-- The image of the open immersion `Spec A ⟶ X` is the chart. -/
theorem range_fromSpec : Set.range hU.fromSpec = U := by
  rw [fromSpec, Scheme.Hom.comp_base, TopCat.coe_comp,
    (Scheme.Hom.surjective _).range_comp, hU.isAffineOpen.range_fromSpec]

/-- At the point of the chart given by `φ : A → B`, the value of a section is the image under `φ` of
the corresponding element of `A`. -/
theorem sectionValue_comp_fromSpec {B : Type} [CommRing B] (φ : A →+* B) (s : Γ(X, U)) :
    sectionValue (Spec.map (ofHom φ) ≫ hU.fromSpec) U s = φ (hU.equiv s) := by
  rw [fromSpec, ← Spec.map_comp_assoc, ← ofHom_hom (_ ≫ _),
    sectionValue_specMap_comp hU.isAffineOpen.fromSpec_preimage_self.ge, sectionValue_fromSpec]
  rfl

/-- The point `η` factors through the chart `Spec A`, by the inclusion of `A` in `K`. -/
theorem specMap_algebraMap_fromSpec : Spec.algebraMap A K ≫ hU.fromSpec = η := by
  -- The composite of `equiv` and the inclusion is evaluation at `η`.
  rw [fromSpec, ← Spec.map_comp_assoc]
  exact specMap_sectionValueHom_comp_fromSpec hU.isAffineOpen hU.le_preimage

/-- A valuation ring that contains the ring of a chart has a centre in the chart. -/
theorem exists_isCentre (hW : W.IsOver A) : ∃ y ∈ U, IsCentre η W y := by
  simpa only [hU.range_fromSpec] using!
    exists_isCentre_mem_range hU.specMap_algebraMap_fromSpec hW

/-- The ring of a chart consists of the elements of `K` that lie in the local ring of each point of
the chart. -/
theorem mem_iff_forall_mem_stalk : f ∈ A ↔ ∀ y ∈ U, f ∈ h.stalk y := by
  -- The ring `A` is the intersection of its local rings at the valuation rings `W ⊇ A`, and each
  -- such `W` has a centre in the chart.
  refine ⟨fun hf y hy ↦ hU.le_stalk hy hf, fun regular ↦ mem_of_forall_mem_localAt fun W hW ↦ ?_⟩
  obtain ⟨y, hy, centre⟩ := hU.exists_isCentre (hW ·.2)
  exact hU.stalk_eq_localAt centre hy ▸ regular y hy

/-- For a field extension `L` of `K`, the point of the chart `Spec A` given by `A → K → L` is `η`
regarded as an `L`-point. -/
theorem algebraMap_comp_fromSpec (L : Type) [Field L] [Algebra K L] :
    Spec.algebraMap A L ≫ hU.fromSpec = Spec.algebraMap K L ≫ η := by
  rw [← Spec.algebraMap_comp A K L, Category.assoc, hU.specMap_algebraMap_fromSpec]

/-- On a separated model, the centre of `W` lies in a chart iff `W` contains the ring of the
chart. -/
theorem mem_iff_of_isCentre [IsSeparated t] (centre : IsCentre η W y) :
    y ∈ U ↔ W.IsOver A :=
  have := t.isSeparated_source
  ⟨hU.isOver_of_isCentre centre, fun hW ↦
    centre.mem_of_sectionValue_mem hU.isAffineOpen hU.le_preimage (hW <| hU.equiv ·)⟩

omit hU in
/-- On a separated model, the centre of `W` lies in a chart if `W` contains generators of its
ring. -/
theorem mem_of_subset [IsSeparated t] {G : Set K} (hU : h.IsAffineChart U (Algebra.adjoin R G))
    (centre : IsCentre η W y) (subset : G ⊆ W) : y ∈ U :=
  (hU.mem_iff_of_isCentre centre).2
    fun a ↦ (adjoin_subset_iff (h.isOver_of_isCentre centre)).2 subset a.2

/-- A point of a separated model lies in a chart iff its local ring contains the ring of the
chart. -/
theorem mem_iff_le_stalk [IsSeparated t] : y ∈ U ↔ A ≤ h.stalk y := by
  obtain ⟨W, centre⟩ := h.exists_isCentre y
  exact ⟨hU.le_stalk,
    fun le ↦ (hU.mem_iff_of_isCentre centre).2 fun a ↦ (h.dominates_stalk centre).subset (le a.2)⟩

/-- If `η` is surjective on stalks, `K` is the fraction field of the ring of each chart. -/
theorem isFractionRing [SurjectiveOnStalks η] : IsFractionRing A K :=
  .of_field _ _ (exists_eq_div_of_surjectiveOnStalks hU.specMap_algebraMap_fromSpec)

/-- If `K` is the fraction field of the ring `A` of an affine chart, then `K` is isomorphic over `R`
to the function field of `X`. Here `R` acts on that field by the constant functions (`ht`). -/
theorem nonempty_algEquiv_functionField [IsIntegral X] [IsFractionRing A K]
    [Algebra R X.functionField] (ht : algebraMap R X.functionField = constants t) :
    Nonempty (K ≃ₐ[R] X.functionField) := by
  -- The embedding `i` of the function field is onto, as its image contains `A`, and it respects
  -- the constants.
  let i : X.functionField →+* K := h.stalkMap (genericPoint X)
  have mem (a : A) : a.1 ∈ i.fieldRange := hU.le_stalk hU.genericPoint_mem a.2
  have onto : Function.Surjective i := fun f ↦
    have ⟨a, b, _, eq⟩ := IsFractionRing.div_surjective A f
    eq ▸ div_mem (mem a) (mem b)
  have linear (r) : i (algebraMap R _ r) = algebraMap R K r := ht ▸ h.stalkMap_constants r
  exact ⟨.symm (.ofBijective ⟨i, linear⟩ ⟨i.injective, onto⟩)⟩

/-- The isomorphism from the sections over a chart to its ring respects the constants from `R`. -/
theorem equiv_constSection (r : R) : hU.equiv (t.constSection U r) = algebraMap R A r :=
  Subtype.ext (sectionValue_constSection h.comp_eq hU.le_preimage r)

/-- The open immersion `Spec A ⟶ X` of a chart is a morphism over `R`. -/
theorem fromSpec_comp : hU.fromSpec ≫ t = Spec.algebraMap R A :=
  eq_of_specMap_comp_eq (φ := algebraMap A K) Subtype.val_injective <| by
    rw [reassoc_of% hU.specMap_algebraMap_fromSpec, h.comp_eq, Spec.algebraMap_comp]

/-- The ring `A` with the open immersion `Spec A ⟶ X` over `R`, as one object. If `X` is smooth,
of finite type or the like over `R`, then so is `A`, by the lemmas on `Curve.AffineChart`. -/
abbrev toAffineChart : Curve.AffineChart t where
  Ring := A
  ι := hU.fromSpec
  ι_comp := hU.fromSpec_comp

end IsAffineChart

/-- If the centre `z` of `W` specialises to `y`, then the local ring at `z` is obtained from the
local ring at `y` by inverting the elements that are units of `W`. -/
theorem stalk_eq_localAt_stalk (centre : IsCentre η W z) (hz : z ⤳ y) :
    h.stalk z = localAt (h.stalk y) W := by
  obtain ⟨U, A, hy, chart⟩ := h.exists_isAffineChart y
  refine le_antisymm ?_ ((h.dominates_stalk centre).localAt_le (h.stalk_le_of_specializes hz))
  rw [chart.stalk_eq_localAt centre (hz.mem_open U.isOpen hy)]
  exact localAt_mono (chart.le_stalk hy) W

/-- Let `c : X ⟶ P` be a closed immersion and `V` an affine open set of `P` that contains the image
`g` of `η`. Then the preimage of `V` is an affine chart of `X`, whose ring consists of the values at
`g` of the sections over `V`. -/
theorem isAffineChart_preimage {P : Scheme.{0}} {c : X ⟶ P} [IsClosedImmersion c]
    {g : Spec (.of K) ⟶ P} (hg : η ≫ c = g) {V : P.Opens} (affine : IsAffineOpen V)
    (inside : ⊤ ≤ g ⁻¹ᵁ V) {A : Subalgebra R K} (range_eq : Set.range (sectionValue g V) = A) :
    h.IsAffineChart (c ⁻¹ᵁ V) A := by
  -- The sections over the preimage are the restrictions of the sections over `V`.
  subst hg
  refine ⟨affine.preimage c, inside, ?_⟩
  rw [← range_eq, ← (c.app_surjective V affine).range_comp]
  exact congrArg Set.range (funext (sectionValue_app c))

/-! ### The local rings inherit the properties of the charts -/

/-- Each local ring of a model is the localisation of the ring of an affine chart at the centre of a
valuation ring. -/
theorem exists_stalk_eq_localAt (y : X) :
    ∃ U A W, h.IsAffineChart U A ∧ h.stalk y = localAt A W :=
  have ⟨W, centre⟩ := h.exists_isCentre y
  have ⟨U, A, hy, chart⟩ := h.exists_isAffineChart y
  ⟨U, A, W, chart, chart.stalk_eq_localAt centre hy⟩

/-- If `η` is surjective on stalks, `K` is the fraction field of each local ring. -/
instance isFractionRing_stalk [SurjectiveOnStalks η] (y : X) : IsFractionRing (h.stalk y) K := by
  obtain ⟨U, A, W, chart, eq⟩ := h.exists_stalk_eq_localAt y
  have := chart.isFractionRing
  exact eq ▸ inferInstance

/-- If `X` is locally of finite type over `R`, its local rings are essentially of finite type over
`R`. -/
instance essFiniteType_stalk [LocallyOfFiniteType t] (y : X) :
    Algebra.EssFiniteType R (h.stalk y) := by
  obtain ⟨U, A, W, chart, eq⟩ := h.exists_stalk_eq_localAt y
  have := chart.toAffineChart.finiteType
  exact eq ▸ inferInstance

/-- If `X` is smooth over `R`, its local rings are formally smooth over `R`. -/
instance formallySmooth_stalk [Smooth t] (y : X) : Algebra.FormallySmooth R (h.stalk y) := by
  obtain ⟨U, A, W, chart, eq⟩ := h.exists_stalk_eq_localAt y
  have := chart.toAffineChart.smooth
  exact eq ▸ inferInstance

/-! ### Morphisms -/

section Morphism

variable {R' K' : Type} [CommRing R'] [Field K'] [Algebra R' K'] {X' : Scheme.{0}}
  {t' : X' ⟶ Spec (.of R')} {η' : Spec (.of K') ⟶ X'} (h' : IsModel t' η') {π : X' ⟶ X}
  {i : K →+* K'} (hπ : η' ≫ π = Spec.map (ofHom i) ≫ η)
include hπ

/-- If a morphism `π : X' ⟶ X` of models sends `η'` to `η` along the field extension `i : K → K'`,
then the maps it induces on the local rings are restrictions of `i`. -/
theorem stalkMap_stalkMap (y' : X') (a : X.presheaf.stalk (π y')) :
    h'.stalkMap y' (π.stalkMap y' a) = i (h.stalkMap (π y') a) := by
  -- Both sides are the value at `η' ≫ π` of a section `s` with the germ `a`.
  obtain ⟨U, hy, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have hy' : y' ∈ π ⁻¹ᵁ U := hy
  rw [π.germ_stalkMap_apply, h'.stalkMap_germ hy', stalkMap_germ, sectionValue_app, hπ,
    sectionValue_specMap_comp (h.top_le_preimage_of_mem hy)]

/-- **Regular functions pull back.** In the same situation, `i` maps the local ring at `π y'` into
the local ring at `y'`. -/
theorem map_mem_stalk {y' : X'} (hf : f ∈ h.stalk (π y')) : i f ∈ h'.stalk y' := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨_, h.stalkMap_stalkMap h' hπ y' a⟩

end Morphism

/-! ### Extending a point to a morphism -/

section Extension

variable {Z : Scheme.{0}} {s : Z ⟶ Spec (.of R)} {ξ : Spec (.of K) ⟶ Z}

/-- Two morphisms from a model to a separated scheme are equal if they agree at `η`. -/
theorem hom_ext_of_isSeparated [Z.IsSeparated] {f g : X ⟶ Z} (eq : η ≫ f = η ≫ g) : f = g :=
  have := h.isSchemeTheoreticallyDominant
  ext_of_isSchemeTheoreticallyDominant η eq

/-- **Extension of morphisms.** Let `Z` be separated and locally of finite type over `R`, and `ξ` a
`K`-point of `Z` over `R`. If for each `y ∈ X` the point `ξ` comes from a point with values in a
ring that maps into the local ring at `y`, then some `R`-morphism `X ⟶ Z` sends `η` to `ξ`. -/
theorem exists_extension_of_forall_mem_stalk [IsSeparated s] [LocallyOfFiniteType s]
    (hξ : ξ ≫ s = Spec.algebraMap R K)
    (defined : ∀ y, ∃ (A : CommRingCat) (φ : A ⟶ .of K) (l : Spec A ⟶ Z),
      Spec.map φ ≫ l = ξ ∧ ∀ a, φ a ∈ h.stalk y) : ∃ f : X ⟶ Z, η ≫ f = ξ ∧ f ≫ s = t := by
  -- The point comes from points `p y` with values in the stalks.
  have := h.isIntegral
  have := s.isSeparated_source
  have lifts (y) : ∃ p, Spec.map (ofHom (h.stalkMap y)) ≫ p = ξ :=
    have ⟨_, _, _, factors, mem⟩ := defined y
    exists_specMap_comp_eq factors (h.stalkMap_injective y) mem
  choose p hp using lifts
  -- These lie over `R` and agree over the function field, as they do over `K`. So they glue.
  have over_base (y) : p y ≫ s = X.fromSpecStalk y ≫ t :=
    eq_of_specMap_comp_eq (h.stalkMap_injective y) <| by
      rw [reassoc_of% hp, h.specMap_stalkMap_fromSpecStalk_assoc, hξ, h.comp_eq]
  have same (y) : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫ p y = p _ :=
    eq_of_specMap_comp_eq (h.stalkMap_injective _) <| by
      rw [hp, ← hp y, ← Spec.map_comp_assoc]
      simp [stalkMap]
  obtain ⟨f, over_R, germ⟩ := exists_fromSpecStalk_comp_eq over_base same
  exact ⟨f, by rw [← h.specMap_stalkMap_fromSpecStalk_assoc (genericPoint X), germ, hp], over_R⟩

/-- Suppose that each local ring of `X` contains the valuation rings of `K` that dominate it; this
means that all local rings of `X` are valuation rings of `K`. Then each `K`-point over
`R` of a proper `R`-scheme `Z` is the image of `η` under an `R`-morphism `X ⟶ Z`. -/
theorem exists_comp_eq_of_isProper [IsProper s] (hξ : ξ ≫ s = Spec.algebraMap R K)
    (valuative : ∀ W y, Dominates W (h.stalk y) → (W : Set K) ⊆ h.stalk y) :
    ∃ f : X ⟶ Z, η ≫ f = ξ ∧ f ≫ s = t :=
  h.exists_extension_of_forall_mem_stalk hξ fun y ↦ by
    -- A valuation ring `W` with the centre `y` lies in the local ring, and `ξ` extends to `Spec W`.
    obtain ⟨W, centre⟩ := h.exists_isCentre y
    have subset : (W : Set K) ⊆ h.stalk y := valuative W y (h.dominates_stalk centre)
    obtain ⟨-, l, extension, -⟩ :=
      AlgebraicGeometry.exists_isCentre s hξ (h.isOver_of_isCentre centre)
    exact ⟨_, _, l, extension, fun a ↦ subset a.2⟩

end Extension

end IsModel

/-! ### Models in their function field -/

section FunctionField

variable [IsIntegral X] [Algebra R X.functionField]
  (h : IsModel (K := X.functionField) t (X.fromSpecStalk (genericPoint X)))

/-- If `K` is the function field and `η` the generic point, the local ring `h.stalk y` has the same
elements as `localRing y`. -/
theorem mem_stalk_fromSpecStalk_iff {g : X.functionField} : g ∈ h.stalk y ↔ g ∈ localRing y :=
  -- The value at `η` of the germ of a section is the rational function that the section defines.
  exists_congr fun a ↦ by
    obtain ⟨U, hy, a, rfl⟩ := X.presheaf.exists_germ_eq a
    rw [h.stalkMap_germ, algebraMap_germ, ← sectionValue_fromSpecStalk]
    rfl

end FunctionField

end AlgebraicGeometry

import Definitions.AbelianVariety.Basic

/-!
# Values of sections at the points of a scheme

This file lets the sections of the structure sheaf of a scheme be evaluated at points with values in
a ring, like polynomial functions.

A point of a scheme `Y` with values in a ring `R` is a morphism `P : Spec R ⟶ Y`; it lies in the
open set `U` if it factors through `U`, written `⊤ ≤ P ⁻¹ᵁ U`. A section over `U` then pulls back to
an element of `R`, its value (`sectionValue`). Values commute with morphisms of schemes and with
changes of the ring, and a point of an affine open set is determined by its values
(`eq_of_sectionValue_eq`). On a scheme over a ring `A` the elements of `A` give constant
sections (`Scheme.Hom.constSection`), whose values at a point over `A → R` are their images in `R`
(`sectionValue_constSection`). This is used for the local rings of integral schemes
(`Lib.Scheme.LocalRing`) and for the points of abelian varieties (`Lib.Abelian.Points`). The file
opens with the fact that morphisms to a separated scheme are determined on a schematically dense
part (`ext_of_isSchemeTheoreticallyDominant`). Points of a separated scheme locally of finite type
over a base, with values in the local rings of an integral scheme over that base, glue to a morphism
if they agree over the function field (`exists_fromSpecStalk_comp_eq`).
-/

open CategoryTheory
open IsLocalRing (closedPoint)

universe u

noncomputable section

namespace AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S] {Y Y' : Scheme.{u}} {P : Spec (.of R) ⟶ Y}
  {U V : Y.Opens}

/-! ### Schematically dense morphisms -/

/-- A morphism that is injective on the sections over the members of an affine cover is
schematically dense. -/
theorem IsSchemeTheoreticallyDominant.of_app_injective {f : Y' ⟶ Y} {ι : Type*}
    {V : ι → Y.affineOpens} (cover : ⨆ i, (V i).1 = ⊤)
    (injective : ∀ i, Function.Injective (f.app (V i))) : IsSchemeTheoreticallyDominant f := by
  -- On each member the kernel of `f` lies in the kernel of the map on sections.
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top V cover fun i ↦ le_bot_iff.1 ?_⟩
  exact (f.ideal_ker_le _).trans_eq ((RingHom.injective_iff_ker_eq_bot _).1 (injective i))

/-- An injective ring homomorphism induces a schematically dense morphism of spectra. -/
theorem isSchemeTheoreticallyDominant_specMap {ψ : R →+* S} (hψ : Function.Injective ψ) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom ψ)) :=
  -- The map on global sections is `ψ` up to isomorphisms.
  .of_app_injective (V := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top _⟩) iSup_const fun _ ↦
    (RingHom.injective_respectsIso.arrow_mk_iso_iff
      (arrowIsoΓSpecOfIsAffine (CommRingCat.ofHom ψ))).1 hψ

/-- If `R` is a subring of `S`, then `Spec S` is schematically dense in `Spec R`. -/
instance [Algebra R S] [FaithfulSMul R S] : IsSchemeTheoreticallyDominant (Spec.algebraMap R S) :=
  isSchemeTheoreticallyDominant_specMap (FaithfulSMul.algebraMap_injective R S)

/-- The morphism to an integral scheme from the spectrum of its function field, the local ring at
the generic point, is dominant. -/
instance [IsIntegral Y] : IsDominant (Y.fromSpecStalk (genericPoint Y)) :=
  have dense : Dense {genericPoint Y} := dense_iff_closure_eq.2 (genericPoint_spec Y)
  ⟨dense.mono (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)⟩

/-- A morphism to an integral scheme is flat if it maps each point to the generic point, where the
local ring is a field. -/
theorem Flat.of_forall_eq_genericPoint [IsIntegral Y] {f : Y' ⟶ Y}
    (image : ∀ x, f x = genericPoint Y) : Flat f :=
  .of_stalkMap _ fun x ↦ .of_isField ((image x).symm ▸ Field.toIsField Y.functionField) _

/-- If a schematically dense morphism `c` factors through `e`, then `e` is schematically dense. -/
theorem IsSchemeTheoreticallyDominant.of_comp_eq {Z : Scheme.{u}} {c : Y' ⟶ Y} {a : Y' ⟶ Z}
    {e : Z ⟶ Y} (dense : IsSchemeTheoreticallyDominant c) (eq : a ≫ e = c) :
    IsSchemeTheoreticallyDominant e :=
  ⟨le_bot_iff.1 ((Scheme.Hom.le_ker_comp a e).trans_eq (eq ▸ dense.ker_eq_bot))⟩

open Limits in
/-- Two morphisms to a separated scheme are equal if they agree on a schematically dense
subscheme. -/
theorem ext_of_isSchemeTheoreticallyDominant {Z : Scheme.{u}} [Z.IsSeparated] (c : Y' ⟶ Y)
    [IsSchemeTheoreticallyDominant c] {f g : Y ⟶ Z} (eq : c ≫ f = c ≫ g) : f = g := by
  -- They agree on a closed subscheme `e`, through which `c` factors. So it is all of `Y`.
  let e := equalizer.ι f g
  have : IsSchemeTheoreticallyDominant e := .of_comp_eq ‹_› (equalizer.lift_ι c eq)
  have : IsIso e := IsClosedImmersion.isIso_iff_ker_eq_bot.2 e.ker_eq_bot
  exact eq_of_epi_equalizer

/-! ### Lying in an open set -/

/-- A point of `U` still lies in `U` after a change of the ring. -/
theorem le_preimage_specMap_comp (h : ⊤ ≤ P ⁻¹ᵁ U) (ψ : R →+* S) :
    ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ) ≫ P) ⁻¹ᵁ U :=
  fun x _ ↦ h (Set.mem_univ (Spec.map (CommRingCat.ofHom ψ) x))

/-- A point with values in a local ring lies in an open set iff its closed point does. -/
theorem le_preimage_iff_closedPoint_mem [IsLocalRing R] : ⊤ ≤ P ⁻¹ᵁ U ↔ P (closedPoint R) ∈ U :=
  ⟨fun h ↦ h trivial, fun h ↦ (Scheme.preimage_eq_top_of_closedPoint_mem P h).ge⟩

variable (P) in
/-- The image of the closed point is the same after a change of the ring by a local homomorphism,
such as an embedding of fields. -/
theorem specMap_comp_apply_closedPoint [IsLocalRing R] [IsLocalRing S] (ψ : R →+* S)
    [IsLocalHom ψ] : (Spec.map (CommRingCat.ofHom ψ) ≫ P) (closedPoint S) = P (closedPoint R) :=
  congrArg P (IsLocalRing.comap_closedPoint ψ)

/-- The spectrum of the local ring at a point of `U` maps into `U`. -/
theorem le_preimage_fromSpecStalk {y : Y} (hy : y ∈ U) : ⊤ ≤ Y.fromSpecStalk y ⁻¹ᵁ U :=
  (Scheme.preimage_eq_top_of_closedPoint_mem _ (by rwa [Scheme.fromSpecStalk_closedPoint])).ge

/-! ### Values -/

theorem sectionValue_eq (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    sectionValue P U s = (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) :=
  dite_eq_left h

/-- Evaluation at a point of `U` as a ring homomorphism. -/
def sectionValueHom (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom.copy (sectionValue P U)
    (funext (sectionValue_eq h))

theorem sectionValueHom_apply (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    sectionValueHom h s = sectionValue P U s :=
  rfl

/-- The value of a pulled-back section is the value of the section at the image point. -/
theorem sectionValue_appLE (h : ⊤ ≤ P ⁻¹ᵁ V) (f : Y ⟶ Y') {W : Y'.Opens} (hW : V ≤ f ⁻¹ᵁ W)
    (s : Γ(Y', W)) : sectionValue P V (f.appLE W V hW s) = sectionValue (P ≫ f) W s := by
  rw [sectionValue_eq h, sectionValue_eq (P := P ≫ f) (h.trans (P.preimage_mono hW)),
    ← Scheme.Hom.appLE_comp_appLE P f W V ⊤ hW h, CommRingCat.comp_apply]

/-- The same over the whole preimage of `W`, where no condition on `P` is needed. -/
theorem sectionValue_app (f : Y ⟶ Y') {W : Y'.Opens} (s : Γ(Y', W)) :
    sectionValue P (f ⁻¹ᵁ W) (f.app W s) = sectionValue (P ≫ f) W s :=
  rfl

/-- At the point of `Spec R` given by `ψ : R →+* S`, the value of an element of `R` is its image
under `ψ`. -/
theorem sectionValue_specMap (ψ : R →+* S) (s : Γ(Spec (.of R), ⊤)) :
    sectionValue (Spec.map (CommRingCat.ofHom ψ)) ⊤ s = ψ ((Scheme.ΓSpecIso (.of R)).hom s) :=
  (sectionValue_eq le_top s).trans congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ)) s)

/-- Values commute with a change of the ring. -/
theorem sectionValue_specMap_comp (h : ⊤ ≤ P ⁻¹ᵁ U) (ψ : R →+* S) (s : Γ(Y, U)) :
    sectionValue (Spec.map (CommRingCat.ofHom ψ) ≫ P) U s = ψ (sectionValue P U s) := by
  rw [← sectionValue_appLE (V := ⊤) le_top P h, sectionValue_specMap, sectionValue_eq h]

/-! ### The points of an affine open set -/

/-- A point of an affine open set is `Spec` of the evaluation at it. -/
theorem specMap_sectionValueHom_comp_fromSpec (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    Spec.map (CommRingCat.ofHom (sectionValueHom h)) ≫ hU.fromSpec = P := by
  rw [sectionValueHom, RingHom.copy_eq, CommRingCat.ofHom_hom, Spec.map_comp_assoc,
    hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc]
  simp

/-- A point of an affine open set is determined by the values of the sections. -/
theorem eq_of_sectionValue_eq (hU : IsAffineOpen U) {Q : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U)
    (hQ : ⊤ ≤ Q ⁻¹ᵁ U) (h : ∀ s, sectionValue P U s = sectionValue Q U s) : P = Q := by
  have hom_eq : sectionValueHom hP = sectionValueHom hQ := RingHom.ext h
  rw [← specMap_sectionValueHom_comp_fromSpec hU hP, hom_eq, specMap_sectionValueHom_comp_fromSpec]

/-- At the tautological point `Spec Γ(Y, U) ⟶ Y` of an affine open set, each section is its own
value. -/
theorem sectionValue_fromSpec (hU : IsAffineOpen U) (s : Γ(Y, U)) :
    sectionValue (R := Γ(Y, U)) hU.fromSpec U s = s := by
  -- Evaluation there is the identity, since both give the same point.
  have same := specMap_sectionValueHom_comp_fromSpec (R := Γ(Y, U)) hU hU.fromSpec_preimage_self.ge
  have identity := Spec.map_eq_id.1 ((cancel_mono_id hU.fromSpec).1 same)
  exact congr($identity s)

/-! ### Points with values in a local ring or a field -/

/-- The value of a section depends only on its germ at the image of the closed point. -/
theorem stalkClosedPointTo_germ [IsLocalRing R] (h : P (closedPoint R) ∈ U) (s : Γ(Y, U)) :
    Scheme.stalkClosedPointTo P (Y.presheaf.germ U _ h s) = sectionValue P U s := by
  rw [sectionValue_eq (le_preimage_iff_closedPoint_mem.2 h)]
  exact congr($(Scheme.germ_stalkClosedPointTo P U h).hom s)

/-- The closed point of `Spec R` maps into the basic open set of a section iff the value of the
section is a unit. -/
theorem closedPoint_mem_basicOpen_iff [IsLocalRing R] (s : Γ(Y, U)) :
    P (closedPoint R) ∈ Y.basicOpen s ↔ IsUnit (sectionValue P U s) := by
  by_cases h : P (closedPoint R) ∈ U
  · -- The value is the image of the germ under a local homomorphism.
    rw [Y.mem_basicOpen s _ h, ← stalkClosedPointTo_germ h]
    exact (isUnit_map_iff (Scheme.stalkClosedPointTo P).hom _).symm
  · rw [sectionValue, dite_eq_right (mt le_preimage_iff_closedPoint_mem.1 h)]
    exact iff_of_false (fun hs ↦ h (Y.basicOpen_le s hs)) not_isUnit_zero

/-- The value of a section at the canonical point `Spec 𝒪_{Y,y} ⟶ Y` is its germ at `y`. -/
theorem sectionValue_fromSpecStalk {y : Y} (hy : y ∈ U) (s : Γ(Y, U)) :
    sectionValue (R := Y.presheaf.stalk y) (Y.fromSpecStalk y) U s = Y.presheaf.germ U y hy s := by
  have evaluation : (Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk hy) ≫
      (Scheme.ΓSpecIso _).hom = Y.presheaf.germ U y hy := by
    simp [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hy, ← Functor.map_comp_assoc, ← op_comp]
  exact (sectionValue_eq (R := Y.presheaf.stalk y) _ s).trans congr($evaluation s)

/-- The value of a section at the image under `f` of the canonical point at `y` is the germ at `y`
of its pull-back. -/
theorem sectionValue_fromSpecStalk_comp (f : Y ⟶ Y') {y : Y} {W : Y'.Opens} (hy : y ∈ f ⁻¹ᵁ W)
    (s : Γ(Y', W)) : sectionValue (R := Y.presheaf.stalk y) (Y.fromSpecStalk y ≫ f) W s =
      Y.presheaf.germ _ y hy (f.app W s) :=
  (sectionValue_app (R := Y.presheaf.stalk y) f s).symm.trans (sectionValue_fromSpecStalk hy _)

/-- A homomorphism of `R`-algebras gives a morphism of their spectra over `R`. -/
theorem Spec.map_comp_algebraMap {T : Type u} [CommRing T] [Algebra R S] [Algebra R T]
    (ρ : S →ₐ[R] T) :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Spec.algebraMap R S = Spec.algebraMap R T := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ρ.toRingHom_eq_coe, ρ.comp_algebraMap]

variable (R S) in
/-- For a tower of algebras `R → S → T`, the morphisms `Spec T ⟶ Spec S ⟶ Spec R` compose to the
structure morphism of `T` over `R`. -/
@[reassoc]
theorem Spec.algebraMap_comp (T : Type u) [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] : Spec.algebraMap S T ≫ Spec.algebraMap R S = Spec.algebraMap R T :=
  Spec.map_comp_algebraMap (IsScalarTower.toAlgHom R S T)

/-- The spectrum of the ring of fractions of `R` embeds in `Spec R`, by a map onto on stalks. -/
instance [Algebra R S] [IsFractionRing R S] : IsPreimmersion (Spec.algebraMap R S) :=
  .of_isLocalization (nonZeroDivisors R)

/-- The ring of fractions of `R` is flat over `R`. -/
instance [Algebra R S] [IsFractionRing R S] : Flat (Spec.algebraMap R S) :=
  Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat S (nonZeroDivisors R)))

/-- A finite algebra gives a finite morphism of spectra. -/
instance [Algebra R S] [Module.Finite R S] : IsFinite (Spec.algebraMap R S) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 ‹_›)

section Field

variable {K L : Type u} [Field K] [Field L] (q : Spec (.of K) ⟶ Y)

/-- A point with values in a field lies in the basic open set of a section exactly if the section
does not vanish at it. -/
theorem sectionValue_ne_zero_iff (s : Γ(Y, U)) :
    sectionValue q U s ≠ 0 ↔ q (closedPoint K) ∈ Y.basicOpen s := by
  rw [closedPoint_mem_basicOpen_iff, isUnit_iff_ne_zero]

variable {q} in
open Limits in
/-- Two points with values in fields that have the same image become equal over a common extension
of the two fields. -/
theorem exists_algebraMap_comp_eq {r : Spec (.of L) ⟶ Y}
    (h : q (closedPoint K) = r (closedPoint L)) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra L Ω),
      Spec.algebraMap K Ω ≫ q = Spec.algebraMap L Ω ≫ r := by
  -- Take the residue field of a point of the fibre product.
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ h
  let p := (pullback q r).fromSpecResidueField z
  algebraize [(Spec.preimage (p ≫ pullback.fst q r)).hom,
    (Spec.preimage (p ≫ pullback.snd q r)).hom]
  refine ⟨(pullback q r).residueField z, _, ‹_›, ‹_›, ?_⟩
  simp [Spec.algebraMap, RingHom.algebraMap_toAlgebra, pullback.condition]

end Field

/-! ### Schemes over a base -/

/-- A fibre product stays one if its vertex is replaced by an isomorphic scheme. -/
theorem _root_.CategoryTheory.IsPullback.isIso_comp {X' X S T : Scheme.{u}} {i : X ⟶ Y} {s : X ⟶ S}
    {π : Y ⟶ T} {t : S ⟶ T} (fibre : IsPullback i s π t) (j : X' ⟶ X) [IsIso j] :
    IsPullback (j ≫ i) (j ≫ s) π t := by
  simpa using (IsPullback.of_horiz_isIso (fst := j) (g := 𝟙 S) ⟨by simp⟩).paste_horiz fibre

/-- A scheme has at most one morphism to `Spec ℚ`. -/
theorem hom_ext_spec_rat {X : Scheme.{0}} (f g : X ⟶ Spec (.of ℚ)) : f = g :=
  ext_to_Spec (CommRingCat.hom_ext (RingHom.ext_rat ..))

/-- A scheme that is separated over a separated scheme is separated. -/
theorem Scheme.Hom.isSeparated_source (t : Y ⟶ Y') [AlgebraicGeometry.IsSeparated t]
    [Y'.IsSeparated] : Y.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from t]
  infer_instance

/-- A scheme of finite type over a Noetherian scheme is Noetherian. -/
theorem Scheme.Hom.isNoetherian_source (t : Y ⟶ Y') [LocallyOfFiniteType t] [QuasiCompact t]
    [IsNoetherian Y'] : IsNoetherian Y :=
  { LocallyOfFiniteType.isLocallyNoetherian t, QuasiCompact.compactSpace_of_compactSpace t with }

/-- Let `X` be the base change of `t : Y ⟶ S` to `T`, with projection `i : X ⟶ Y`. Let `z` be a
section of `t` and `x` the induced section of `X ⟶ T`. Then the preimage under `i` of the image of
`z` is the image of `x`. -/
theorem _root_.CategoryTheory.IsPullback.preimage_range_section {X S T : Scheme.{u}} {i : X ⟶ Y}
    {f : X ⟶ T} {t : Y ⟶ S} {s : T ⟶ S} (h : IsPullback i f t s) {x : T ⟶ X} {z : S ⟶ Y}
    (hx : x ≫ f = 𝟙 _) (hz : z ≫ t = 𝟙 _) (comm : x ≫ i = s ≫ z) :
    i ⁻¹' Set.range z = Set.range x := by
  have fibre : IsPullback x s i z :=
    .of_right (by simpa only [hx, hz] using .id_horiz s) comm h.flip
  simpa using (Scheme.image_preimage_eq_of_isPullback fibre.flip .univ).symm

open Scheme Limits in
/-- **Gluing of germs of morphisms.** Let `X` be an integral `S`-scheme and `Z` a separated scheme
locally of finite type over `S`. For each `y ∈ X` let `p y` be a point of `Z` over `S` with values
in the local ring at `y`. If all `p y` give the same point `ξ` over the function field, they are the
germs of one `S`-morphism `X ⟶ Z`. -/
theorem exists_fromSpecStalk_comp_eq {X S Z : Scheme.{u}} [IsIntegral X] [Z.IsSeparated]
    {b : X ⟶ S} {s : Z ⟶ S} [LocallyOfFiniteType s] {p : ∀ y, Spec (X.presheaf.stalk y) ⟶ Z}
    (over_base : ∀ y, p y ≫ s = X.fromSpecStalk y ≫ b) {ξ : Spec X.functionField ⟶ Z}
    (same : ∀ y, Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫ p y = ξ) :
    ∃ f : X ⟶ Z, f ≫ s = b ∧ ∀ y, X.fromSpecStalk y ≫ f = p y := by
  -- Each `p y` spreads out to a morphism `g y` on a neighbourhood `U y` of `y`.
  choose U mem g germ over_g using fun y ↦ spread_out_of_isGermInjective' b s (p y) (over_base y)
  let 𝒰 : X.OpenCover := .mkOfCovers X _ (fun y ↦ (U y).ι) fun y ↦ ⟨y, ⟨y, mem y⟩, rfl⟩
  -- Two of them agree on the overlap `j`, since they agree at its generic point `c`.
  have agree (y z) : pullback.fst (U y).ι (U z).ι ≫ g y = pullback.snd _ _ ≫ g z := by
    let η (y) := Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫
      (U y).fromSpecStalkOfMem y (mem y)
    let c : _ ⟶ pullback (U y).ι (U z).ι := pullback.lift (η y) (η z) (by simp [η])
    let j := pullback.fst (U y).ι (U z).ι ≫ (U y).ι
    have generic : X.fromSpecStalk (genericPoint X) = c ≫ j := by simp [c, j, η]
    have : IsDominant (c ≫ j) := generic ▸ inferInstance
    have : IsDominant c := .of_comp_of_isOpenImmersion c j
    have := isReduced_of_isOpenImmersion j
    exact ext_of_isDominant c (by simp [c, η, ← germ, same])
  let f := 𝒰.glueMorphisms g agree
  have restrict (y) : (U y).ι ≫ f = g y := 𝒰.ι_glueMorphisms g agree y
  exact ⟨f, hom_ext_of_forall _ _ fun y ↦ ⟨U y, mem y, by rw [reassoc_of% restrict, over_g]⟩,
    fun y ↦ by simp [germ, ← restrict]⟩

variable {A : Type u} [CommRing A] {t : Y ⟶ Spec (.of A)} {e : A →+* R}

/-- For a scheme `t : Y ⟶ Spec A`, the homomorphism that regards an element of `A` as a constant
function on the open set `U`. -/
def Scheme.Hom.constSection (t : Y ⟶ Spec (.of A)) (U : Y.Opens) : A →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ t.appLE ⊤ U le_top).hom

/-- At a point over `e : A → R` the constant `a` has the value `e a`. -/
theorem sectionValue_constSection (hP : P ≫ t = Spec.map (CommRingCat.ofHom e))
    (h : ⊤ ≤ P ⁻¹ᵁ U) (a : A) : sectionValue P U (t.constSection U a) = e a :=
  calc sectionValue P U (t.constSection U a)
      = sectionValue (P ≫ t) ⊤ ((Scheme.ΓSpecIso (.of A)).inv a) := sectionValue_appLE h t le_top _
    _ = e a := by rw [hP, sectionValue_specMap, Iso.inv_hom_id_apply]

variable (t)

/-- The inclusion `Spec Γ(Y, U) ⟶ Y` of an affine open set lies over `A`. -/
theorem IsAffineOpen.fromSpec_comp_eq_specMap_constSection (hU : IsAffineOpen U) :
    hU.fromSpec ≫ t = Spec.map (CommRingCat.ofHom (t.constSection U)) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

/-- The spectrum of the stalk at `y` lies over `A` by the map that takes a constant to its germ. -/
theorem Scheme.Hom.fromSpecStalk_comp (y : Y) : Y.fromSpecStalk y ≫ t =
    Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ t.appTop ≫ Y.presheaf.germ ⊤ y trivial) := by
  simp [← Scheme.fromSpecStalk_toSpecΓ, ← Scheme.toSpecΓ_naturality_assoc]

/-- Let `Q` be a property of ring homomorphisms that respects isomorphisms, and `t` a scheme over a
field `k`. If `Q` holds for the map of sections from an open set of `Spec k` to a nonempty open set
`U` above it, then it holds for the map from `k` to the ring of `U`. -/
theorem Scheme.Hom.constSection_of_appLE {k : Type u} [Field k] (t : Y ⟶ Spec (.of k))
    {Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop} (hQ : RingHom.RespectsIso Q)
    {B : (Spec (.of k)).Opens} {le : U ≤ t ⁻¹ᵁ B} {y : Y} (hy : y ∈ U)
    (h : Q (t.appLE B U le).hom) : Q (t.constSection U) := by
  -- The spectrum of a field is a point.
  obtain rfl : B = ⊤ := top_unique fun p _ ↦ Subsingleton.elim (t y) p ▸ le hy
  exact (hQ.cancel_left_isIso (Scheme.ΓSpecIso (.of k)).inv _).2 h

end AlgebraicGeometry

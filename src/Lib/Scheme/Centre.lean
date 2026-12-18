import Lib.Field.Adjoin
import Lib.Scheme.FunctionValue
import Lib.Valuation.Extension.Basic

/-!
# Centres of valuation rings on a scheme

This file relates the points of a scheme `Y` to the valuation rings of a field `L`. Fix a point
`p : Spec L ⟶ Y`. A valuation ring `W` of `L` has the *centre* `y ∈ Y` (`IsCentre p W y`) if `p`
extends to `Spec W` and the extension sends the closed point to `y`. For the generic point of an
integral scheme this is the usual centre of a valuation of the function field.

By the valuative criteria a centre exists if `Y` is proper over a ring whose image in `L` lies in
`W` (`exists_isCentre`), because centres lift along universally closed morphisms
(`IsCentre.exists_lift`). It is unique if `Y` is separated (`IsCentre.unique`). If a rational
function is regular at the centre, its value at `p` lies in `W` (`IsCentre.evalAt_mem`). In
`Lib.Scheme.Model` centres are used to describe local rings and affine open sets by means of
valuation rings.
-/

open CategoryTheory
open IsLocalRing (closedPoint)

noncomputable section

namespace AlgebraicGeometry

open Scheme (localRing constants)

variable {Y : Scheme.{0}} {R K L : Type} [CommRing R] [Field K] [Field L] {p : Spec (.of L) ⟶ Y}
  {W W' : ValuationSubring L} {y y' : Y} {U : Y.Opens}

open Limits in
/-- Let `z : Z ⟶ Y` be a preimmersion, for instance the inclusion of a subscheme. A point of `Y`
with values in a field factors through `z` if its image lies in the image of `z`. -/
theorem exists_comp_eq_of_mem_range {Z : Scheme.{0}} (z : Z ⟶ Y) [IsPreimmersion z]
    {q : Spec (.of L) ⟶ Y} (mem : q (closedPoint L) ∈ Set.range z) : ∃ p, p ≫ z = q := by
  have : IsClosedImmersion (pullback.snd z q) := .of_isPreimmersion _ (isClosed_discrete _)
  have : Surjective (pullback.snd z q) := ⟨fun p ↦
    (Scheme.Pullback.range_snd ..).ge (by rwa [Subsingleton.elim p (closedPoint _)])⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd z q)
  exact ⟨inv (pullback.snd z q) ≫ pullback.fst z q, by simp [pullback.condition]⟩

/-- The point `y` is a centre of the valuation ring `W` for the `L`-point `p`: the point `p` extends
to `Spec W`, and the extension sends the closed point to `y`. One may think of `y` as the reduction
of `p` modulo the maximal ideal of `W`. -/
def IsCentre (p : Spec (.of L) ⟶ Y) (W : ValuationSubring L) (y : Y) : Prop :=
  ∃ l : Spec (.of W) ⟶ Y, Spec.map (CommRingCat.ofHom W.subtype) ≫ l = p ∧ l (closedPoint W) = y

/-! ### Points that factor through the spectrum of a ring -/

section Factor

variable {A : CommRingCat.{0}} {l : Spec A ⟶ Y} {φ : A ⟶ .of L} (factors : Spec.map φ ≫ l = p)
include factors

/-- Let the `L`-point `p` come from `l : Spec A ⟶ Y` by `φ : A → L`. Then `p` is defined over each
subring `B` of `L` that contains the image of `φ`. -/
theorem exists_specMap_comp_eq {B : Type} [CommRing B] {i : B →+* L} (hi : Function.Injective i)
    (mem : ∀ a, φ a ∈ i.range) : ∃ q, Spec.map (CommRingCat.ofHom i) ≫ q = p := by
  obtain ⟨ψ, hψ⟩ := RingHom.exists_comp_eq_of_forall_mem_range hi φ.hom mem
  use Spec.map (CommRingCat.ofHom ψ) ≫ l
  rwa [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, RingHom.ext (f := i.comp ψ) hψ]

/-- Let the `L`-point `p` come from `l : Spec A ⟶ Y` by `φ : A → L`. If `W` contains the image of
`φ`, then `W` has a centre in the image of `l`. -/
theorem exists_isCentre_mem_range (mem : ∀ a, φ a ∈ W) : ∃ y ∈ Set.range l, IsCentre p W y :=
  let ψ : A ⟶ .of W := CommRingCat.ofHom (φ.hom.codRestrict W mem)
  ⟨_, ⟨_, rfl⟩, Spec.map ψ ≫ l, (Spec.map_comp_assoc ..).symm.trans factors, rfl⟩

/-- Let the `L`-point `p` come from `l : Spec A ⟶ Y` by `φ : A → L`. If `W` contains the image of
`φ` and its maximal ideal pulls back to the prime `𝔭`, then `l 𝔭` is a centre of `W`. -/
theorem isCentre_of_specMap_comp_eq {𝔭 : Spec A} (hy : l 𝔭 = y) (mem : ∀ a, φ a ∈ W)
    (centre : ∀ a, W.valuation (φ a) < 1 ↔ a ∈ 𝔭.asIdeal) : IsCentre p W y := by
  let ψ : A ⟶ .of W := CommRingCat.ofHom (φ.hom.codRestrict W mem)
  have closed : Spec.map ψ (closedPoint W) = 𝔭 :=
    PrimeSpectrum.ext (Ideal.ext fun a ↦ (W.valuation_lt_one_iff (ψ a)).trans (centre a))
  exact ⟨Spec.map ψ ≫ l, (Spec.map_comp_assoc ..).symm.trans factors, (congrArg l closed).trans hy⟩

end Factor

/-! ### The valuative criteria -/

/-- Two `R`-points of a separated scheme are equal if they become equal over a ring `B` that
contains `R`. -/
theorem eq_of_specMap_comp_eq [Y.IsSeparated] {B : Type} [CommRing B] {φ : R →+* B}
    (hφ : Function.Injective φ) {l l' : Spec (.of R) ⟶ Y}
    (eq : Spec.map (CommRingCat.ofHom φ) ≫ l = Spec.map (CommRingCat.ofHom φ) ≫ l') : l = l' :=
  have := isSchemeTheoreticallyDominant_specMap hφ
  ext_of_isSchemeTheoreticallyDominant _ eq

/-- On a separated scheme the centre is unique. -/
theorem IsCentre.unique [Y.IsSeparated] (h : IsCentre p W y) (h' : IsCentre p W y') : y = y' := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  rw [eq_of_specMap_comp_eq W.subtype_injective (hl.trans hl'.symm)]

/-- The valuative criterion: if `t : Y ⟶ S` is universally closed and the image in `S` of the
`L`-point `p` extends to a `W`-point `b`, then `p` extends to a `W`-point over `b`. -/
theorem exists_lift_of_universallyClosed {S : Scheme.{0}} (t : Y ⟶ S) [UniversallyClosed t]
    {b : Spec (.of W) ⟶ S} (hp : p ≫ t = Spec.map (CommRingCat.ofHom W.subtype) ≫ b) :
    ∃ l, Spec.map (CommRingCat.ofHom W.subtype) ≫ l = p ∧ l ≫ t = b := by
  have criterion : ValuativeCriterion.Existence t :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ t ‹_›).1
  obtain ⟨⟨lift⟩⟩ := criterion { R := W, K := L, commSq := ⟨hp⟩, .. }
  exact ⟨lift.l, lift.fac_left, lift.fac_right⟩

/-- **The valuative criterion for centres.** Let `t : Y ⟶ S` be universally closed. A centre `s` of
`W` for the image of `p` in `S` lifts to a centre of `W` for `p`. -/
theorem IsCentre.exists_lift {S : Scheme.{0}} {t : Y ⟶ S} [UniversallyClosed t] {s : S}
    (h : IsCentre (p ≫ t) W s) : ∃ y, IsCentre p W y ∧ t y = s := by
  obtain ⟨b, extension, rfl⟩ := h
  obtain ⟨l, lift, rfl⟩ := exists_lift_of_universallyClosed t extension.symm
  exact ⟨_, ⟨l, lift, rfl⟩, rfl⟩

/-- If `Y` is universally closed over `R` and `p` lies over `φ : R → L`, then each valuation ring of
`L` that contains the image of `φ` has a centre. -/
theorem exists_isCentre (t : Y ⟶ Spec (.of R)) [UniversallyClosed t] {φ : R →+* L}
    (hp : p ≫ t = Spec.map (CommRingCat.ofHom φ)) (hW : ∀ r, φ r ∈ W) : ∃ y, IsCentre p W y :=
  have ⟨_, _, below⟩ := exists_isCentre_mem_range ((Category.comp_id _).trans hp.symm) hW
  below.exists_lift.imp fun _ ↦ And.left

/-- On a scheme that is universally closed over `ℚ`, each valuation ring that contains `ℚ` has a
centre. -/
theorem exists_isCentre_of_ratCast_mem (t : Y ⟶ Spec (.of ℚ)) [UniversallyClosed t]
    (p : Spec (.of L) ⟶ Y) (hW : ∀ a : ℚ, (a : L) ∈ W) : ∃ y, IsCentre p W y := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (p ≫ t)
  exact exists_isCentre t (φ := φ.hom) hφ.symm fun a ↦ eq_ratCast φ.hom a ▸ hW a

namespace IsCentre

/-! ### Changing the scheme, the valuation ring and the field -/

/-- A centre is a specialisation of the image of `p`. -/
theorem specializes (h : IsCentre p W y) : p (closedPoint L) ⤳ y := by
  obtain ⟨l, rfl, rfl⟩ := h
  exact (IsLocalRing.specializes_closedPoint _).map l.continuous

/-- A morphism of schemes sends a centre of `W` to a centre of `W`. -/
theorem comp {Y' : Scheme.{0}} (h : IsCentre p W y) (φ : Y ⟶ Y') : IsCentre (p ≫ φ) W (φ y) := by
  obtain ⟨l, rfl, rfl⟩ := h
  exact ⟨l ≫ φ, (Category.assoc _ _ _).symm, rfl⟩

/-- Let `t : Y ⟶ S` be universally closed, and let `p` lie over a point `q` with values in a
subfield `K` of `L`. If a valuation ring `V` of `K` has the centre `s` for `q`, then each valuation
ring `W` of `L` that contains `V` has a centre for `p` whose image specialises to `s`. -/
theorem exists_specializes_of_le [Algebra K L] {S : Scheme.{0}} {t : Y ⟶ S} [UniversallyClosed t]
    {q : Spec (.of K) ⟶ S} {V s} (h : IsCentre q V s) (hp : p ≫ t = Spec.algebraMap K L ≫ q)
    (hV : V ≤ W.comap (algebraMap K L)) : ∃ y, IsCentre p W y ∧ t y ⤳ s := by
  -- Let `q` extend to the `V`-point `b`. Then `W` has a centre `b x` on `S`, which lifts to `Y`.
  obtain ⟨b, rfl, rfl⟩ := h
  obtain ⟨x, below⟩ : ∃ x, IsCentre (p ≫ t) W (b x) :=
    Set.exists_range_iff.1 <| exists_isCentre_mem_range
      ((Spec.map_comp_assoc ..).trans hp.symm) fun a ↦ hV a.2
  obtain ⟨y, centre, above : t y = b x⟩ := below.exists_lift
  have specializes : b x ⤳ b (closedPoint V) :=
    (IsLocalRing.specializes_closedPoint x).map b.continuous
  rw [← above] at specializes
  exact ⟨y, centre, specializes⟩

/-! ### Values of sections near the centre -/

/-- The value at `p` of a section over a neighbourhood of the centre of `W` lies in `W`. -/
theorem sectionValue_mem (h : IsCentre p W y) (hy : y ∈ U) (a : Γ(Y, U)) :
    sectionValue p U a ∈ W := by
  obtain ⟨l, rfl, rfl⟩ := h
  rw [sectionValue_specMap_comp (le_preimage_iff_closedPoint_mem.2 hy)]
  exact Subtype.property _

/-- Let `p` lie in an affine open set `U` of a separated scheme. If the values at `p` of all
sections over `U` lie in `W`, then the centre of `W` lies in `U`. -/
theorem mem_of_sectionValue_mem [Y.IsSeparated] (h : IsCentre p W y) (hU : IsAffineOpen U)
    (hp : ⊤ ≤ p ⁻¹ᵁ U) (mem : ∀ a, sectionValue p U a ∈ W) : y ∈ U := by
  -- There is a centre in `U`, and centres are unique.
  obtain ⟨z, hz, centre⟩ :=
    exists_isCentre_mem_range (specMap_sectionValueHom_comp_fromSpec hU hp) mem
  exact h.unique centre ▸ hU.range_fromSpec.le hz

/-- A section over a neighbourhood of the centre of `W` is nonzero at the centre iff its value at
`p` is a unit of `W`. -/
theorem mem_basicOpen_iff (h : IsCentre p W y) (hy : y ∈ U) (a : Γ(Y, U)) :
    y ∈ Y.basicOpen a ↔ W.valuation (sectionValue p U a) = 1 := by
  obtain ⟨l, rfl, rfl⟩ := h
  rw [sectionValue_specMap_comp (le_preimage_iff_closedPoint_mem.2 hy),
    closedPoint_mem_basicOpen_iff]
  exact W.valuation_eq_one_iff _

end IsCentre

/-! ### Values of rational functions regular at the centre -/

variable [IsIntegral Y] {f : Y.functionField}

/-- If a rational function is regular at the centre of `W`, its value at `p` lies in `W`. -/
theorem IsCentre.evalAt_mem (h : IsCentre p W y) (hf : f ∈ localRing y) : evalAt p f ∈ W := by
  obtain ⟨U, -, hy, a, rfl⟩ := mem_localRing_iff.1 hf
  exact evalAt_germ (h.specializes.mem_open U.isOpen hy) a ▸ h.sectionValue_mem hy a

/-- Let `f` be regular at the centre `y` of `W`. Its value at `p` is a unit of `W` iff `f` is a unit
of the local ring at `y`. -/
theorem IsCentre.valuation_evalAt_eq_one_iff (h : IsCentre p W y) (hf : f ∈ localRing y) :
    W.valuation (evalAt p f) = 1 ↔ IsUnitIn (localRing y) f := by
  obtain ⟨U, -, hy, a, rfl⟩ := mem_localRing_iff.1 hf
  rw [evalAt_germ (h.specializes.mem_open U.isOpen hy), isUnitIn_germ_iff hy,
    h.mem_basicOpen_iff hy]

end AlgebraicGeometry

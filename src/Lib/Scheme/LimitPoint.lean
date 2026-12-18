import Lib.CommAlg.Generators
import Lib.Scheme.AffineChart
import Lib.Scheme.Centre
import Lib.Valuation.Place.Chevalley
import Lib.Valuation.ZariskiRiemann.Ultraproduct

/-!
# Limits of points along an ultrafilter

This file proves Łoś's theorem for the points of a Noetherian scheme `X`. Along an ultrafilter `𝒰`,
points `p i` with values in fields `R i` have a limit with values in the ultraproduct
(`limitPoint`). The `p i` are the components of one point with values in the product of the `R i`,
and the limit is its class.

The limit lies in an open or a closed set if and only if almost all terms do (`limitPoint_mem_iff`).
The value of a function at the limit is the class of its values (`evalAt_limitPoint`), since near a
prime of a ring `R` the pull-back of a regular function along an `R`-point is one fraction `a / d`
(`exists_sectionValue_mul_eq_of_isUnit`). If `X` is separated and of finite type over `ℚ`, two
limits are equal if and only if almost all terms are (`limitPoint_eq_iff`), and each point over an
ultrapower is a limit (`exists_limitPoint_eq`). These results are used in compactness arguments for
families of curves, Weil functions and the complex points of abelian varieties.
-/

open CategoryTheory CommRingCat Limits Topology IsLocalRing

noncomputable section

namespace AlgebraicGeometry

open Scheme (localRing)

variable {Y : Scheme.{0}} {V : Y.Opens}

/-- Let `r` be an `R`-point whose image under a homomorphism `f` to a field lies in `V`, and let `s`
be a section over `V`. There are `a, d ∈ R` with `f d ≠ 0` such that, for each homomorphism
`χ : R → T` with `χ d` a unit, the `T`-point obtained from `r` lies in `V` and `s` has the value
`χ a / χ d` there. -/
theorem exists_sectionValue_mul_eq_of_isUnit {R Ω : Type} [CommRing R] [Field Ω]
    (r : Spec (.of R) ⟶ Y) {f : R →+* Ω} (hf : (Spec.map (ofHom f) ≫ r) (closedPoint Ω) ∈ V)
    (s : Γ(Y, V)) :
    ∃ a d, f d ≠ 0 ∧ ∀ {T : Type} [CommRing T] (χ : R →+* T), IsUnit (χ d) →
      ⊤ ≤ (Spec.map (ofHom χ) ≫ r) ⁻¹ᵁ V ∧ sectionValue (Spec.map (ofHom χ) ≫ r) V s * χ d =
        χ a := by
  -- The preimage of `V` contains a basic neighbourhood `D(d)` of the kernel of `f`.
  obtain ⟨_, ⟨d, rfl⟩, hd, subset⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hf (r ⁻¹ᵁ V).isOpen
  let P := Spec.algebraMap R (Localization.Away d) ≫ r
  have mem : ⊤ ≤ P ⁻¹ᵁ V := fun y _ ↦
    subset ((PrimeSpectrum.localization_away_comap_range _ d).subset ⟨y, rfl⟩)
  -- Over `R[1/d]` the value of `s` is a fraction `a / dⁿ`, and every `χ` factors through `R[1/d]`.
  obtain ⟨n, a, fraction⟩ := IsLocalization.Away.surj d (sectionValue P V s)
  have ne : f d ≠ 0 := (notMem_maximalIdeal.1 hd).ne_zero
  refine ⟨a * d, d ^ (n + 1), by simpa using ne, fun {T} _ χ unit ↦ ?_⟩
  let χ' : Localization.Away d →+* T := IsLocalization.Away.lift d (g := χ) (by simpa using unit)
  have factors : Spec.map (ofHom χ) ≫ r = Spec.map (ofHom χ') ≫ P := by
    rw [← Spec.map_comp_assoc, ← ofHom_comp, IsLocalization.Away.lift_comp]
  rw [factors, sectionValue_specMap_comp mem]
  have value : χ' (sectionValue P V s) * χ d ^ n = χ a := by simpa [χ'] using congrArg χ' fraction
  exact ⟨le_preimage_specMap_comp mem χ', by rw [map_pow, pow_succ, ← mul_assoc, value, map_mul]⟩

/-! ### Limits of points -/

section Limit

open Filter TopologicalSpace Ultrafilter.Ultraproduct

variable {ι : Type} (𝒰 : Ultrafilter ι) {R S : ι → Type} [∀ i, Field (R i)] [∀ i, Field (S i)]
  {X : Scheme.{0}} [IsNoetherian X] [IsNoetherian Y] (p p' : ∀ i, Spec (.of (R i)) ⟶ X)

/-- Points `p i` with values in fields `R i` are the components of one point with values in the
product of the `R i`. -/
theorem exists_evalRingHom_comp_eq :
    ∃ P, (fun i ↦ Spec.map (ofHom (Pi.evalRingHom R i)) ≫ P) = p :=
  pointsPi_surjective (fun i ↦ .of (R i)) X p

/-- The limit along `𝒰` of points `p i` with values in fields `R i`, a point with values in the
ultraproduct: the class of the point with values in the product whose components are the `p i`. In
an affine chart its coordinates are the classes of the coordinates. -/
def limitPoint : Spec (.of (𝒰.Product R)) ⟶ X :=
  Spec.map (ofHom 𝒰.classOf) ≫ (exists_evalRingHom_comp_eq p).choose

variable {𝒰 p p'}

/-- If the terms come from one `A`-point `P` by homomorphisms `φ i : A → R i`, then the limit comes
from `P` by the class of the `φ i`. -/
theorem limitPoint_specMap_comp {A : Type} [CommRing A] (φ : ∀ i, A →+* R i)
    (P : Spec (.of A) ⟶ X) : limitPoint 𝒰 (fun i ↦ Spec.map (ofHom (φ i)) ≫ P) =
      Spec.map (ofHom (𝒰.classOf.comp (.pi φ))) ≫ P := by
  -- A point with values in the product is determined by its components.
  rw [ofHom_comp, Spec.map_comp_assoc]
  refine congrArg _ (pointsPi_injective (fun i ↦ .of (R i)) X ?_)
  exact (exists_evalRingHom_comp_eq _).choose_spec.trans
    (funext fun i ↦ Spec.map_comp_assoc (ofHom (.pi φ)) (ofHom (Pi.evalRingHom R i)) P)

/-- Limits commute with morphisms of schemes. -/
theorem limitPoint_comp (f : X ⟶ Y) : limitPoint 𝒰 (p · ≫ f) = limitPoint 𝒰 p ≫ f := by
  obtain ⟨P, rfl⟩ := exists_evalRingHom_comp_eq p
  simp only [Category.assoc, limitPoint_specMap_comp]

/-- Limits commute with embeddings `ψ i : R i → S i` of the fields of values. -/
theorem limitPoint_map (ψ : ∀ i, R i →+* S i) :
    limitPoint 𝒰 (fun i ↦ Spec.map (ofHom (ψ i)) ≫ p i) =
      Spec.map (ofHom (map 𝒰 ψ)) ≫ limitPoint 𝒰 p := by
  obtain ⟨P, rfl⟩ := exists_evalRingHom_comp_eq p
  simp only [← Spec.map_comp_assoc, ← ofHom_comp, limitPoint_specMap_comp]
  rfl

/-- **Łoś's theorem for points.** The limit lies in an open set if and only if almost all terms
do. -/
theorem limitPoint_mem_iff {V : X.Opens} :
    limitPoint 𝒰 p (closedPoint _) ∈ V ↔ ∀ᶠ i in 𝒰, p i (closedPoint _) ∈ V := by
  -- The preimage of `V` in the spectrum of the product is compact, so it is the set where one of
  -- finitely many families `d` does not vanish.
  obtain ⟨P, rfl⟩ := exists_evalRingHom_comp_eq p
  have compact : IsCompact (P ⁻¹' V) :=
    QuasiCompact.isCompact_preimage _ V.isOpen (NoetherianSpace.isCompact _)
  obtain ⟨s, hs⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 ⟨compact, (P ⁻¹ᵁ V).isOpen⟩
  have mem_iff {E : Type} [Field E] (χ : (∀ i, R i) →+* E) :
      (Spec.map (ofHom χ) ≫ P) (closedPoint E) ∈ V ↔ ∃ d ∈ s, χ d ≠ 0 :=
    (Set.ext_iff.1 hs (.comap χ (closedPoint E))).symm.trans
      (by simp [Set.not_subset, closedPoint])
  simp only [limitPoint_specMap_comp, mem_iff, RingHom.comp_apply, classOf_ne_zero_iff]
  exact (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).symm

/-- The limit lies in a closed set if and only if almost all terms do. -/
theorem limitPoint_mem_iff_of_isClosed {Z : Set X} (closed : IsClosed Z) :
    limitPoint 𝒰 p (closedPoint _) ∈ Z ↔ ∀ᶠ i in 𝒰, p i (closedPoint _) ∈ Z := by
  rw [← not_iff_not, ← Ultrafilter.eventually_not]
  exact limitPoint_mem_iff (V := ⟨Zᶜ, closed.isOpen_compl⟩)

/-- If the limit of the points `p i` lies in the open set `V`, then the value there of a section
over `V` is the class of its values at the `p i`. -/
theorem sectionValue_limitPoint {V : X.Opens} (mem : limitPoint 𝒰 p (closedPoint _) ∈ V)
    (s : Γ(X, V)) :
    sectionValue (limitPoint 𝒰 p) V s = 𝒰.classOf fun i ↦ sectionValue (p i) V s := by
  -- The value is a fraction `a / d`, at the limit and at the terms where `d` is not zero.
  obtain ⟨P, rfl⟩ := exists_evalRingHom_comp_eq p
  rw [limitPoint_specMap_comp] at mem ⊢
  obtain ⟨a, d, ne, fraction⟩ := exists_sectionValue_mul_eq_of_isUnit P mem s
  let v i : R i := sectionValue (Spec.map (ofHom (Pi.evalRingHom R i)) ≫ P) V s
  have terms : ∀ᶠ i in 𝒰, v i * d i = a i :=
    (classOf_ne_zero_iff.1 ne).mono fun i ne ↦ (fraction (Pi.evalRingHom R i) ne.isUnit).2
  have classes : 𝒰.classOf v * 𝒰.classOf d = 𝒰.classOf a := classOf_eq_iff.2 terms
  exact mul_right_cancel₀ ne ((fraction _ ne.isUnit).2.trans classes.symm)

/-- **Łoś's theorem for values.** The value of a rational function at the limit of the points `p i`
is the class in the ultraproduct of its values at the `p i`. -/
theorem evalAt_limitPoint [IsIntegral X] (f) :
    evalAt (limitPoint 𝒰 p) f = 𝒰.classOf fun i ↦ evalAt (p i) f := by
  by_cases hf : f ∈ localRing (limitPoint 𝒰 p (closedPoint _))
  · -- Near the limit `f` is a section `s`, whose value there is the class of its values.
    obtain ⟨V, -, mem, s, rfl⟩ := mem_localRing_iff.1 hf
    rw [evalAt_germ mem, sectionValue_limitPoint mem, classOf_eq_iff]
    exact (limitPoint_mem_iff.1 mem).mono fun i inside ↦ (evalAt_germ inside s).symm
  · -- Otherwise almost all terms lie outside the open set where `f` is regular, and these values
    -- are zero.
    have irregular : ∀ᶠ i in 𝒰, f ∉ localRing (p i (closedPoint _)) :=
      (limitPoint_mem_iff_of_isClosed (isOpen_setOf_mem_localRing f).isClosed_compl).1 hf
    rw [evalAt_of_notMem hf, eq_comm, classOf_eq_zero_iff]
    exact irregular.mono fun _ ↦ evalAt_of_notMem

variable (t : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType t]
include t

/-- Two families of points of a separated scheme of finite type over `ℚ` have the same limit if and
only if almost all their terms agree. -/
theorem limitPoint_eq_iff [IsSeparated t] :
    limitPoint 𝒰 p = limitPoint 𝒰 p' ↔ ∀ᶠ i in 𝒰, p i = p' i := by
  -- Two points are equal if and only if their pair lies on the diagonal, which is a closed set.
  have : IsNoetherian (pullback t t) := {}
  let pair {E : Type} [Field E] (r r' : Spec (.of E) ⟶ X) : Spec (.of E) ⟶ pullback t t :=
    pullback.lift r r' (hom_ext_spec_rat ..)
  have eq_iff {E : Type} [Field E] (r r' : Spec (.of E) ⟶ X) :
      r = r' ↔ pair r r' (closedPoint E) ∈ Set.range (pullback.diagonal t) := by
    have factors : r = r' ↔ ∃ q, q ≫ pullback.diagonal t = pair r r' := by
      simp [pullback.hom_ext_iff, pair]
    exact factors.trans ⟨fun ⟨q, hq⟩ ↦ ⟨q _, congr($hq _)⟩, exists_comp_eq_of_mem_range _⟩
  have limit : pair (limitPoint 𝒰 p) (limitPoint 𝒰 p') =
      limitPoint 𝒰 fun i ↦ pair (p i) (p' i) := by
    ext1 <;> simp [pair, ← limitPoint_comp]
  simp only [eq_iff, limit]
  exact limitPoint_mem_iff_of_isClosed (pullback.diagonal t).isClosedEmbedding.isClosed_range

/-- On a scheme of finite type over `ℚ`, each point with values in an ultrapower of a field of
characteristic zero is a limit. -/
theorem exists_limitPoint_eq {k : Type} [Field k] [CharZero k]
    (q : Spec (.of (𝒰.Product fun _ ↦ k)) ⟶ X) : ∃ p, limitPoint 𝒰 p = q := by
  -- The point lies in a chart. Its ring is finitely generated, so its map to the ultrapower lifts
  -- to the power.
  obtain ⟨c, mem⟩ := Curve.exists_affineChart t (q (closedPoint _))
  obtain ⟨φ, rfl⟩ := exists_eq_specMap_comp c.ι q mem
  obtain ⟨ρ, rfl⟩ := exists_classOf_comp_eq φ
  exact ⟨_, limitPoint_specMap_comp ρ c.ι⟩

end Limit

end AlgebraicGeometry

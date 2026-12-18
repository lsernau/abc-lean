import Lib.Elimination.Root.Family
import Lib.Elimination.Root.Splitting
import Lib.Field.Embedding
import Lib.Field.Transcendence.Basis
import Lib.Valuation.Basic
import Lib.Valuation.Place.SpecializationExtension

/-!
# Specializations and points that are generic up to a given size

This file gives a form with bounds of Weil's generic points and specializations. A polynomial has
*size* `g` over a set `B` if it arises from an integer polynomial of degree at most `g` and sum of
absolute coefficients at most `2 ^ g` by substituting elements of `B`; its roots, if it is nonzero,
are *roots of size* `g`. *Small* means of size bounded by a term of a fast growing sequence `σ`.

A specialization from a field `K` to a field `F` is *generic up to size* `g` on `B` if it is defined
on the roots of size `g` over `B` (`IsGenericUpTo`). These include the inverses of the small nonzero
elements, so it creates no small relation in `B`, and it sends small roots to small roots.
Conversely, a place that is finite and nonzero on the nonzero elements of size `g` is generic up to
this size, as the leading coefficient of an equation stays nonzero (`PlaceOver.isGenericUpTo`).
Roots lift along it if `K` is algebraically closed (`IsGenericUpTo.exists_point_comp_eq`). So, if
`K` and `F` are algebraically closed extensions of one field, `K` of infinite transcendence degree,
every point over `F` is the value of the generic point of a small variety at a place that is generic
up to a much larger size (`exists_placeOver_isGenericUpTo`). The effective algebraic geometry of
`Lib.Elimination`, `Lib.Definable` and `New` uses this to pass to generic points.

Reference: Weil, Foundations of Algebraic Geometry, 1946 (places, specializations, generic points).
-/

open MvPolynomial Set Size

/-- The inverse of an element `a ≠ 0` of size `g` is a root of size `g + 1`, namely of `a X - 1`. -/
theorem Size.inv_mem_smallPolyRoots_succ {K : Type*} [Field K] {S : Set K} {g : ℕ} {a : K}
    (ha : a ∈ smallPolyValues g S) (ne : a ≠ 0) : a⁻¹ ∈ smallPolyRoots (g + 1) S :=
  mem_smallPolyRoots_of_mul_pow_mem 1 ha ne (by simpa [ne] using one_mem_smallPolyValues) le_rfl

/-- In a subring that contains the roots of size `σ (s + 1)` over `S`, the nonzero elements of size
`σ s` over `S` are units. -/
theorem Subring.isUnit_of_smallPolyRoots_subset {K : Type*} [Field K] {A : Subring K}
    {σ : GrowthScale}
    {s : ℕ} {S : Set A} (h : smallPolyRoots (σ (s + 1)) ((↑) '' S) ⊆ (A : Set K)) :
    ∀ a ∈ smallPolyValues (σ s) S, a ≠ 0 → IsUnit a := fun a ha ne ↦
  have inverse := inv_mem_smallPolyRoots_succ
    (map_mem_smallPolyValues A.subtype (mapsTo_image ..) ha) (by simpa)
  .of_mul_eq_one ⟨_, h (smallPolyRoots_mono (by small) le_rfl inverse)⟩ (Subtype.ext (by simp [ne]))

namespace FunctionField.Specialization

variable {K F ι : Type*} [Field K] [Field F]
  {z : Specialization K F} {σ : GrowthScale} {s g g' : ℕ} {B Y : Set K} {a : K}

/-- A specialization defined on `Y` maps the values at `Y` of the integer polynomials of size `g`
onto their values at the image of `Y`. -/
theorem image_smallPolyValues (hY : Y ⊆ z.domain) :
    z '' smallPolyValues g Y = smallPolyValues g (z '' Y) := by
  lift Y to Set z.domain using hY
  rw [← Subring.coe_subtype, ← Size.image_smallPolyValues, image_image, image_image]
  exact Size.image_smallPolyValues z.toRingHom

/-- A specialization defined on `Y` maps an element of size `g` over `Y` to an element of size `g`
over the image of `Y`. -/
theorem map_mem_smallPolyValues (hY : Y ⊆ z.domain) (ha : a ∈ smallPolyValues g Y) :
    z a ∈ smallPolyValues g (z '' Y) :=
  (image_smallPolyValues hY).le (mem_image_of_mem _ ha)

/-- **A specialization takes roots to roots.** Let `z` be defined on `B` and at `a`, and let `a` be
a root of a polynomial of size `g` over `B` whose leading coefficient has a nonzero value. Then
`z a` is a root of size `g` over the values of `B`. -/
theorem map_mem_smallPolyRoots (hB : B ⊆ z.domain) (ha : a ∈ z.domain) {P : Polynomial K}
    (small : P ∈ smallUnivariatePolys g B) (leading : z P.leadingCoeff ≠ 0) (root : P.IsRoot a) :
    z a ∈ smallPolyRoots g (z '' B) := by
  -- The polynomial comes from the domain of `z`. Apply `z` to the equation.
  lift B to Set z.domain using hB
  lift a to z.domain using ha
  obtain ⟨P, hP, rfl⟩ := (image_polynomialMap_smallPolyValues z.domain.subtype).ge small
  have ne : P.map z.toRingHom ≠ 0 := fun zero ↦ leading <| by
    simpa [P.leadingCoeff_map_of_injective z.domain.subtype_injective]
      using congr(($zero).coeff P.natDegree)
  have zero : P.IsRoot a := .of_map root Subtype.val_injective
  rw [image_image]
  exact ⟨_, (image_polynomialMap_smallPolyValues z.toRingHom).le ⟨P, hP, rfl⟩, ne,
    zero.map z.toRingHom⟩

/-! ### Genericity up to a given size -/

/-- The specialization `z` is defined on all roots of size `g` over the parameters `B`. Then it
creates no relation of a smaller size among them (`eq_zero_of_map_eq_zero`), so up to that size it
behaves like a field embedding. An example is the place `t ↦ n` of `ℚ(t)`, with `B = {t}`, for an
integer `n > 2 ^ g`. -/
def IsGenericUpTo (z : Specialization K F) (g : ℕ) (B : Set K) : Prop :=
  smallPolyRoots g B ⊆ z.domain

namespace IsGenericUpTo

theorem mono (h : z.IsGenericUpTo g' B) (hg : g ≤ g') (hY : Y ⊆ B) : z.IsGenericUpTo g Y :=
  (smallPolyRoots_mono hg hY).trans h

theorem subset (h : z.IsGenericUpTo (σ s) B) : B ⊆ z.domain :=
  fun _ ha ↦ h (mem_smallPolyRoots_of_mem ha)

/-- If `z` is generic on `B` up to a size above `g`, an element of size `g` over `B` with value zero
is zero. -/
theorem eq_zero_of_map_eq_zero (h : z.IsGenericUpTo g' B) (ha : a ∈ smallPolyValues g B)
    (zero : z a = 0) (le : g + 1 ≤ g' := by small) : a = 0 := by
  -- Otherwise `a` is a unit of the domain, which contains `a` and `1 / a`.
  by_contra ne
  exact z.map_ne_zero (h.mono le le_rfl (mem_smallPolyRoots_succ_of_mem_smallPolyValues ha))
    (h.mono le le_rfl (inv_mem_smallPolyRoots_succ ha ne)) ne zero

/-- **Small equations of the values hold for the functions.** Let `z` be a homomorphism of
`R`-algebras on its domain, generic up to a size above `g` on constants `S ⊆ R` and a tuple `u`. A
polynomial of size `g` over `S` that vanishes at the values of `u` vanishes at `u`. -/
theorem aeval_eq_zero {R : Type*} [CommRing R] [Algebra R K] [Algebra R F]
    (hom : IsAlgHomOn R z z.domain) {S : Set R} {u : ι → K}
    (h : z.IsGenericUpTo g' (algebraMap R K '' S ∪ range u)) {P : MvPolynomial ι R}
    (hP : P ∈ smallPolysOver g S ι) (zero : aeval (z ∘ u) P = 0) (le : g + 1 ≤ g' := by small) :
    aeval u P = 0 :=
  -- The element `P(u)` is small and has the value zero.
  have defined (i) : u i ∈ z.domain := h (mem_smallPolyRoots_self (by omega) (.inr ⟨i, rfl⟩))
  h.eq_zero_of_map_eq_zero (mem_smallPolyValues_iff_exists_aeval.2 ⟨P, hP, rfl⟩)
    ((hom.map_aeval defined P).trans zero) le

/-- If `z` is generic on `B` up to a size above `g`, the members of `B` and their values satisfy the
same integer equations of size `g`. -/
theorem sameSmallRelations (h : z.IsGenericUpTo g' B) (le : g + 1 ≤ g' := by small) :
    SameSmallRelations g (graphOn z B) := by
  lift B to Set z.domain using fun _ hb ↦ h (mem_smallPolyRoots_self (by omega) hb)
  rw [graphOn, image_image]
  refine (sameSmallRelations_image_iff_map_eq_zero z.domain.subtype z.toRingHom).2 fun a ha ↦ ?_
  -- An element `a` of size `g` is zero if and only if its value is.
  have small : ↑a ∈ smallPolyValues g ((↑) '' B : Set K) :=
    Size.map_mem_smallPolyValues z.domain.subtype (mapsTo_image ..) ha
  exact ⟨by simp +contextual [z.map_zero], fun zero ↦ h.eq_zero_of_map_eq_zero small zero le⟩

/-- If `u` is algebraically independent and `z` is generic on `u` up to a size above `g`, the
values of `u` have no relation of size `g`: it would pass to `u`. -/
theorem not_hasSmallRelation {k : Type*} [CommRing k] [Algebra k K] {u : ι → K}
    (h : z.IsGenericUpTo g' (range u)) (free : AlgebraicIndependent k u)
    (le : g + 1 ≤ g' := by small) : ¬ HasSmallRelation g ∅ (z ∘ u) := fun related ↦
  have lifted : HasSmallRelation g ∅ u :=
    (h.sameSmallRelations le).swap.hasSmallRelation (by simp [pairs, range_subset_iff]) (by simp)
      related
  lifted.not_algebraicIndependent (empty_subset _) free

variable {t : ℕ} (h : z.IsGenericUpTo (σ t) B)
include h

/-- If `z` is generic up to size `σ t` on `B` and `s < t`, a point `w` with coordinates in `B` and
its value `z ∘ w` satisfy the same integer equations of size `σ s`. -/
theorem sameSmallRelations_pairs {w : ι → K} (subset : range w ⊆ B) (lt : s < t := by omega) :
    SameSmallRelations (σ s) (pairs w (z ∘ w)) :=
  (h.sameSmallRelations (σ.strictMono lt)).mono le_rfl
    (range_subset_iff.2 fun i ↦ ⟨w i, subset ⟨i, rfl⟩, rfl⟩)

/-- Let `z` be defined on the roots of size (degree and logarithmic height of the equation) `σ t`
over `B`. For `s < t` it kills no coefficient of size `σ s`, so it maps roots of size `σ s` over `B`
to roots of size `σ s` over `z '' B`. -/
theorem val_mem_smallPolyRoots (ha : a ∈ smallPolyRoots (σ s) B) (lt : s < t := by omega) :
    z a ∈ smallPolyRoots (σ s) (z '' B) := by
  obtain ⟨P, small, ne, root⟩ := id ha
  have leading : z P.leadingCoeff ≠ 0 := fun zero ↦ Polynomial.leadingCoeff_ne_zero.2 ne <|
    h.eq_zero_of_map_eq_zero (polynomial_coeff_mem_smallPolyValues small _) zero (σ.strictMono lt)
  exact map_mem_smallPolyRoots h.subset (h (by small)) small leading root

/-- Let `z` be generic up to size `σ t` on a set that contains `a` and `Y`, and let `s < t`. If
`z a` is a root of size `σ s` over `z '' Y`, then `a` is a root of size `σ s` over `Y`. -/
theorem mem_smallPolyRoots_of_map_mem_smallPolyRoots (sub : insert a Y ⊆ B)
    (ha : z a ∈ smallPolyRoots (σ s) (z '' Y))
    (lt : s < t := by omega) : a ∈ smallPolyRoots (σ s) Y :=
  (h.sameSmallRelations (σ.strictMono lt)).swap.mem_smallPolyRoots (by simpa using sub (.inl rfl))
    (forall_mem_image.2 fun b hb ↦ ⟨b, hb, by simpa using sub (.inr hb)⟩) ha

/-- A specialization that is generic up to size `σ (s + 10)` on `B` is generic up to size `σ s` on
`B` together with at most `σ.dim s` roots of size `σ s` over `B`. -/
theorem union (finite : Y.Finite) (card : Y.ncard ≤ σ.dim s) (small : Y ⊆ smallPolyRoots (σ s) B)
    (le : s + 10 ≤ t := by omega) : z.IsGenericUpTo (σ s) (B ∪ Y) :=
  fun _ ha ↦ h (mem_smallPolyRoots_of_le (mem_smallPolyRoots_trans finite card ha small) le)

/-- If `z` is generic up to size `σ (s + 10)` on `B`, it is injective on the roots of size `σ s`
over `B`. -/
theorem injOn (le : s + 10 ≤ t := by omega) : InjOn z (smallPolyRoots (σ s) B) := by
  -- It is generic on `B` together with two roots `a` and `b`, so these are alike to their values.
  intro a ha b hb
  have pair : z.IsGenericUpTo (σ s) (B ∪ {a, b}) :=
    h.union (toFinite _) (σ.ncard_pair_le_dim s a b) (pair_subset ha hb)
  exact ((pair.sameSmallRelations (σ.two_le s)).eq_iff_eq (by simp) (by simp) le_rfl).2

/-- A specialization that is generic up to size `σ t` on `B` is generic up to size `σ s` on every
set of roots of size `σ r` over `B`, if `σ` absorbs exponentials (`hσ`) and `t` is at least `r + 10`
and `s + 14`. -/
theorem of_subset_smallPolyRoots (hσ : σ.Absorbs id) {r : ℕ} (hY : Y ⊆ smallPolyRoots (σ r) B)
    (le : r + 10 ≤ t ∧ s + 14 ≤ t := by omega) : z.IsGenericUpTo (σ s) Y :=
  fun _ ha ↦ h (mem_smallPolyRoots_of_subset_smallPolyRoots hσ ha hY le)

omit h

/-- **Roots lift.** Let a specialization of an algebraically closed field be generic up to size
`σ s` on `B`. Then every root of this size over the values of `B` is the value of such a root over
`B`. -/
theorem exists_apply_eq [IsAlgClosed K] (tame : z.IsGenericUpTo (σ s) B)
    {x : F} (hx : x ∈ smallPolyRoots (σ s) (z '' B)) : ∃ a ∈ smallPolyRoots (σ s) B, z a = x := by
  -- The small polynomials split over the domain of `z`.
  lift B to Set z.domain using tame.subset
  have splits : ContainsSmallPolyRoots (σ s) B :=
    .of_subset_range z.domain.subtype (by simpa using! tame) Subtype.val_injective
  obtain ⟨a, ha, rfl⟩ := splits.smallPolyRoots_image_subset z.toRingHom (by rwa [image_image] at hx)
  exact ⟨a, Size.map_mem_smallPolyRoots z.domain.subtype_injective subset_rfl ha, rfl⟩

/-- **Points lift.** *Size* bounds the degree and logarithmic height of integer equations. Let a
specialization of an algebraically closed field be defined on the solutions of equations of size
`σ (s + 10)` over `B`. Let it map members `u` of `B` to some coordinates `x ∘ T` of a point `x`. If
each coordinate of `x` solves an equation of size `σ s` over the values of `B`, then `x` is the
value of a point `w` with `w ∘ T = u` whose coordinates solve such equations over `B`. -/
theorem exists_point_comp_eq [IsAlgClosed K] {t : ℕ} (tame : z.IsGenericUpTo (σ t) B) {u : ι → K}
    (hu : range u ⊆ B) {κ : Type*} {T : ι → κ} {x : κ → F} (value : z ∘ u = x ∘ T)
    (root : ∀ i, x i ∈ smallPolyRoots (σ s) (z '' B)) (le : s + 10 ≤ t := by omega) :
    ∃ w, w ∘ T = u ∧ z ∘ w = x ∧ ∀ i, w i ∈ smallPolyRoots (σ s) B := by
  choose w small eq using fun i ↦ (tame.mono (σ.mono (by omega)) le_rfl).exists_apply_eq (root i)
  -- Lifts are unique, so those of the coordinates `T` are the `u`.
  have parameters (j) : w (T j) = u j := tame.injOn le (small _)
    (mem_smallPolyRoots_of_mem (hu ⟨j, rfl⟩)) ((eq _).trans (congrFun value j).symm)
  exact ⟨w, funext parameters, funext eq, small⟩

end IsGenericUpTo

end FunctionField.Specialization

/-! ### Places -/

/-- **A criterion for places.** *Size* bounds the degree and logarithmic height of integer
equations. If no nonzero element of size `g` over `B` has value zero at a place (a pole has value
zero), then the place is finite on the roots of size `g` over `B` (`IsGenericUpTo`). -/
theorem FunctionField.PlaceOver.isGenericUpTo {k K F : Type*} [CommRing k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] (π : PlaceOver k K F) {g : ℕ} {B : Set K}
    (h : ∀ a ∈ smallPolyValues g B, π.toSpecialization a = 0 → a = 0) :
    π.toSpecialization.IsGenericUpTo g B :=
  smallPolyRoots_subset_valuationSubring fun a ha ne ↦
    π.valuation_eq_one_iff_toSpecialization_ne_zero.2 (mt (h a ha) ne)

/-! ### Generic points -/

namespace Size

open FunctionField IntermediateField Cardinal

variable {k K F κ ι : Type*} [Field k] [Field K] [Field F] [Algebra k K]
  [Algebra k F] {σ : GrowthScale} {s g : ℕ} {S : Set k}
  {T : κ → ι} {W : ι → K} {x : ι → F}

/-- An algebraically independent family `u` is a transcendence basis if the field is generated by a
set `Y` of roots of size `g` over `u` and constants. -/
theorem isTranscendenceBasis_of_mem_smallPolyRoots {u : κ → K} (free : AlgebraicIndependent k u)
    {Y : Set K} (top : adjoin k Y = ⊤)
    (roots : Y ⊆ smallPolyRoots g (algebraMap k K '' S ∪ range u)) :
    IsTranscendenceBasis k u :=
  free.isTranscendenceBasis_iff_isAlgebraic.2 <| Subalgebra.isAlgebraic_of_adjoin_eq_top _ top
    fun _ mem ↦ isAlgebraic_adjoin_of_mem_smallPolyRoots_union (roots mem)

/-- **A place that induces a given specialization.** Let `W` specialize over a ring `R` to a point
`x` over an algebraically closed field, and let the coordinates `x ∘ T` satisfy no nonzero equation
of size (degree and logarithmic height) `g` over the constants `S`. Let no nonzero element of size
`g` over `S` vanish in `F`, as is clear if `R` is a field. Then some place maps `W` to `x` and is
finite on the roots of size `g` over `S` and `W ∘ T` (`IsGenericUpTo`). -/
theorem _root_.SpecializesOver.exists_isGenericUpTo [IsAlgClosed F] {R : Type*} [CommRing R]
    [Algebra R K] [Algebra R F] {S : Set R} (h : SpecializesOver R W x)
    (free : ¬ HasSmallRelation g (algebraMap R F '' S) (x ∘ T))
    (constants : ∀ a ∈ smallPolyValues g S, algebraMap R F a = 0 → a = 0 := by simp) :
    ∃ π : PlaceOver R K F, π.toSpecialization ∘ W = x ∧
      π.toSpecialization.IsGenericUpTo g (algebraMap R K '' S ∪ range (W ∘ T)) := by
  obtain ⟨π, hπ⟩ := h.exists_placeOver
  obtain rfl : π.toSpecialization ∘ W = x := funext (hπ · |>.2)
  -- If an element `P(W ∘ T) ≠ 0` had the value zero, then `P` would be a relation of `x ∘ T`.
  refine ⟨π, rfl, π.isGenericUpTo fun a ha zero ↦ by_contra fun ne ↦ free ?_⟩
  obtain ⟨P, hP, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 ha
  rw [π.toSpecialization_aeval (x := W ∘ T) fun _ ↦ (hπ _).1] at zero
  exact (hasSmallRelation_image_iff constants).2 ⟨P, hP, ne_zero_of_map ne, zero⟩

variable (k K) in
/-- **Every point imitates the generic point of a variety of bounded size.** *Size* bounds the
degree and logarithmic height of integer equations, by terms of a fast growing sequence `σ`. Let `K`
and `F` be algebraically closed extensions of a field `k`, `K` of infinite transcendence degree over
`k`, and let `x` have `n` coordinates in `F`. For any `c ≥ 10` and some `t ≤ s + c * n`, a place
over `k` maps a point `W` to `x`. The coordinates of `W` solve equations of size `σ t` over at most
`n` of them, `W ∘ T`, that are algebraically independent over `k`, and the place is finite on the
solutions of equations of size `σ (t + c)` over these. -/
theorem exists_placeOver_isGenericUpTo [IsAlgClosed K] [IsAlgClosed F]
    (large : ℵ₀ ≤ Algebra.trdeg k K) [Fintype ι] (x : ι → F) (c : ℕ) (le : 10 ≤ c := by omega) :
    ∃ t ∈ Icc s (s + c * Fintype.card ι), ∃ (π : PlaceOver k K F) (W : ι → K),
      ∃ d ≤ Fintype.card ι, ∃ T : Fin d → ι, π.toSpecialization ∘ W = x ∧
        AlgebraicIndependent k (W ∘ T) ∧ (∀ i, W i ∈ smallPolyRoots (σ t) (range (W ∘ T))) ∧
          π.toSpecialization.IsGenericUpTo (σ (t + c)) (range (W ∘ T)) := by
  -- Choose coordinates `T` over which the others are roots of size `σ t`, and which have no
  -- relation of size `σ (t + c)`. Finding this gap costs `c` levels per coordinate.
  obtain ⟨t, level : t ∈ Icc s (s + c * Fintype.card ι), d, T, d_le,
      root : ∀ i, x i ∈ smallPolyRoots (σ t) (∅ ∪ range (x ∘ T)),
      free : ¬ HasSmallRelation (σ (t + c)) ∅ (x ∘ T)⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ ∅) x c (Fintype.card ι)
  -- A place sends indeterminates `u` to these coordinates, and is finite on the roots of that size.
  obtain ⟨u, hu : AlgebraicIndependent k u⟩ :=
    Algebra.exists_algebraicIndependent_of_le_trdeg (n := d) (natCast_le_aleph0.trans large)
  obtain ⟨π, value : π.toSpecialization ∘ u = x ∘ T,
      generic : π.toSpecialization.IsGenericUpTo (σ (t + c)) (_ ∪ range u)⟩ :=
    (hu.specializesOver (x ∘ T)).exists_isGenericUpTo (S := ∅) (T := id) (by simpa using free)
  rw [image_empty, empty_union] at generic
  -- The other coordinates lift to roots over `u`.
  obtain ⟨W, rfl : W ∘ T = u, point : π.toSpecialization ∘ W = x, lifted⟩ :=
    generic.exists_point_comp_eq (s := t) le_rfl value (by simpa [← range_comp, value] using root)
  exact ⟨t, level, π, W, d, d_le, T, point, hu, lifted, generic⟩

end Size

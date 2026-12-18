import Lib.Elimination.Ideal.Relation
import Lib.Elimination.Specialization.GenericUpTo
import Lib.Valuation.Place.SpecializationExtension
import Lib.Elimination.Variety.Component

/-!
# Extending specializations with bounds

This file extends a specialization to indeterminates with given values, with control of the degrees
and heights of equations.

A *specialization* `z` of a field `K` in a field `F` is a ring homomorphism from a subring of `K` to
`F`, such as evaluation at a point. A polynomial has *size* `g` over a set `B` if it is an integer
polynomial in its variables and members of `B`, of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`.
If it is nonzero, its roots are *roots of size* `g`, and it is a *relation* of each tuple at which
it vanishes. Sizes are terms of a rapidly increasing sequence `σ`.

Suppose that, up to a large size, a tuple `c` in an algebraically closed extension of `F` has no
relation over `z(B)` and `z` behaves on `B`
like an embedding (`IsGenericUpTo`). Then some extension of `z` sends indeterminates `u` to `c`
and behaves in the same way on `B` and `u` (`exists_liesOver_of_not_hasSmallRelation`). This
is the first step of spreading out in `Lib.Elimination.Coordinates.GenericAtLevel`.

Reference: Weil, Foundations of Algebraic Geometry, 1946.
-/

open MvPolynomial Set Size

namespace FunctionField

variable {K F ι : Type*} [Field K] [Field F] {g : ℕ}

/-- A root of size `g` over `S` stays one in an extension field, over `S` and any further set
`U`. -/
theorem _root_.Size.image_smallPolyRoots_subset [Algebra K F] {S : Set K} {U : Set F} :
    algebraMap K F '' smallPolyRoots g S ⊆ smallPolyRoots g (algebraMap K F '' S ∪ U) :=
  image_subset_iff.2 fun _ ↦ map_mem_smallPolyRoots (algebraMap K F).injective subset_union_left

/-- If the constants `S` are roots of size `σ s` over `S'`, then in an extension field the members
of `S` and of a further set `U` are roots of this size over `S'` and `U`. -/
theorem _root_.Size.image_union_subset_smallPolyRoots [Algebra K F] {σ : GrowthScale} {s : ℕ}
    {S S' : Set K} (hS : S ⊆ smallPolyRoots (σ s) S') {U : Set F} :
    algebraMap K F '' S ∪ U ⊆ smallPolyRoots (σ s) (algebraMap K F '' S' ∪ U) :=
  union_subset ((image_mono hS).trans image_smallPolyRoots_subset) fun _ ha ↦
    mem_smallPolyRoots_of_mem (.inr ha)

namespace Specialization

variable {L E κ : Type*} [Field L] [Field E] {z : Specialization K F} {σ : GrowthScale} {s t : ℕ}
    {B Y : Set K} {a : K}

/-- An embedding of fields, as a specialization that is defined everywhere. -/
abbrev ofRingHom (φ : K →+* F) : Specialization K F :=
  ⟨⟨⊤, φ⟩, φ.map_one, fun _ _ ↦ φ.map_add .., fun _ _ ↦ φ.map_mul ..⟩

/-- **Restriction of the field of values.** Let `φ` embed `E` in the field of values of `z`. Some
specialization with values in `E` agrees with `z`, and is defined wherever `z` has a value in
`E`. -/
theorem exists_map_eq (z : Specialization K F) (φ : E →+* F) : ∃ z' : Specialization K E,
    (∀ a ∈ z'.domain, φ (z' a) = z a) ∧ ∀ a ∈ z.domain, z a ∈ range φ → a ∈ z'.domain := by
  -- Follow `z` by the inverse of `φ`, which is defined on the range of `φ`.
  let inverse : Specialization F E := ⟨⟨φ.range, Function.invFun φ⟩,
    .of_ringHom (RingEquiv.ofLeftInverse (Function.leftInverse_invFun φ.injective)).symm.toRingHom
      fun _ ↦ rfl⟩
  exact ⟨inverse.comp z, fun _ ha ↦ Function.invFun_eq ha.2, fun _ ↦ And.intro⟩

/-- An embedding of fields is generic up to every size on every set. -/
theorem isGenericUpTo_ofRingHom (φ : K →+* F) : (ofRingHom φ).IsGenericUpTo g B := subset_univ _

/-- If `z` is generic up to size `σ (s + 1)` on `B` and `π` up to size `σ s` on `z(B)`, then their
composite is generic up to size `σ s` on `B`. -/
theorem IsGenericUpTo.comp (h : z.IsGenericUpTo (σ (s + 1)) B) {π : Specialization F E}
    (hπ : π.IsGenericUpTo (σ s) (z '' B)) : (π.comp z).IsGenericUpTo (σ s) B :=
  fun _ ha ↦ ⟨h (by small), hπ (h.val_mem_smallPolyRoots ha)⟩

/-- Let `f` be a homomorphism on a subring `R` of `K` that contains the roots of size `σ (s + 1)`
over `B`. Then the values of the quotients of size `σ s` over `B` are the quotients of that size
over `f(B)`. -/
theorem _root_.IsRingHomOn.image_smallFractions {A : Type*} [CommRing A] [Nontrivial A]
    {R : Subring K} {f : K → A} (hf : IsRingHomOn f R) (roots : smallPolyRoots (σ (s + 1)) B ⊆ R) :
    f '' smallFractions (σ s) B = smallFractions (σ s) (f '' B) := by
  -- In `R` the small elements are zero or units, so the quotients can be taken there.
  lift B to Set R using fun _ hb ↦ roots (mem_smallPolyRoots_of_mem hb)
  have unit := Subring.isUnit_of_smallPolyRoots_subset roots
  rw [← Subring.coe_subtype, ← Size.image_smallFractions _ unit, image_image, image_image]
  exact Size.image_smallFractions hf.toRingHom unit

/-- Let `z` be defined on the roots of size `σ (s + 1)` over `B`. Then the value of a quotient of
two polynomials of size `σ s` in `B` lies in every subfield that contains `z(B)`. -/
theorem IsGenericUpTo.map_mem_subfield (h : z.IsGenericUpTo (σ (s + 1)) B) {M : Subfield F}
    (values : z '' B ⊆ M) (ha : a ∈ smallFractions (σ s) B) : z a ∈ M := by
  -- The value is a quotient `p / q` of small polynomials in `z(B)`.
  obtain ⟨p, hp, q, hq, quotient : p / q = z a⟩ :=
    smallFractions_eq_div.le ((z.image_smallFractions h).le ⟨a, ha, rfl⟩)
  exact quotient ▸
    div_mem (smallPolyValues_subset_subring values hp) (smallPolyValues_subset_subring values hq)

/-- Let the specialization `z` be defined on the roots of size `σ (s + 1)` over a family `u`, and
let `χ` embed `K` in a field. The quotients of size `σ s` over the pairs `(z (u i), χ (u i))` are
the pairs `(z a, χ a)`, for the quotients `a` of that size over `u`. -/
theorem IsGenericUpTo.smallFractions_pairs {u : ι → K}
    (h : z.IsGenericUpTo (σ (s + 1)) (range u)) (χ : K →+* L) :
    smallFractions (σ s) (pairs (z ∘ u) (χ ∘ u)) =
      (fun a ↦ (z a, χ a)) '' smallFractions (σ s) (range u) := by
  have hom : IsRingHomOn (fun a ↦ (z a, χ a)) z.domain :=
    .of_ringHom (z.toRingHom.prod (χ.comp z.domain.subtype)) fun _ ↦ rfl
  rw [hom.image_smallFractions h, ← range_comp]
  rfl

/-- **Integrality comes back from the values.** Let `σ` grow fast (`hσ`), and let `z` be generic up
to size `σ (s + 1)` on a
finite family `u`. If the quotients of size `σ s` over `u` with a value in `U` lie in `O`, then the
values of `u` and `u` preserve integrality (`PreservesIntegrality`). -/
theorem IsGenericUpTo.preservesIntegrality [Finite ι] {u : ι → K}
    (h : z.IsGenericUpTo (σ (s + 1)) (range u)) (hσ : σ.Absorbs id)
    {U : ValuationSubring F} {O : ValuationSubring K}
    (mem : ∀ a ∈ smallFractions (σ s) (range u), z a ∈ U → a ∈ O) :
    PreservesIntegrality σ s U O (pairs (z ∘ u) u) :=
  ⟨⟨hσ, finite_range _, by simpa [graphOn, ← range_comp'] using! h.sameSmallRelations.swap⟩,
    fun _ he ↦ by
      obtain ⟨a, ha, rfl⟩ := (h.smallFractions_pairs (.id K)).le he
      exact mem a ha⟩

variable [Algebra K L] [Algebra F E]

/-- The specialization `z'` of an extension field extends `z`: it is defined wherever `z` is, and
has the same values. -/
def LiesOver (z' : Specialization L E) (z : Specialization K F) : Prop :=
  ∀ a ∈ z.domain, algebraMap K L a ∈ z'.domain ∧ z' (algebraMap K L a) = algebraMap F E (z a)

theorem LiesOver.image {z' : Specialization L E} (h : z'.LiesOver z) (hY : Y ⊆ z.domain) :
    z' '' (algebraMap K L '' Y) = algebraMap F E '' (z '' Y) := by
  simpa only [image_image] using image_congr fun a ha ↦ (h a (hY ha)).2

/-- A specialization extends the identity of `K` if and only if it is a homomorphism of
`K`-algebras. -/
theorem liesOver_id_iff [Algebra K E] {z' : Specialization L E} :
    z'.LiesOver (ofRingHom (.id K)) ↔ IsAlgHomOn K z' z'.domain :=
  ⟨fun h ↦ ⟨z'.toIsRingHomOn, (h · trivial |>.1), (h · trivial |>.2)⟩,
    fun hom a _ ↦ ⟨hom.algebraMap_mem a, hom.map_algebraMap a⟩⟩

/-- An extension of a homomorphism of `R`-algebras is one too. -/
theorem LiesOver.isAlgHomOn {R : Type*} [CommRing R] [Algebra R K] [Algebra R F]
    [Algebra R L] [Algebra R E]
    [IsScalarTower R K L] [IsScalarTower R F E] {z' : Specialization L E} (h : z'.LiesOver z)
    (hom : IsAlgHomOn R z z.domain) : IsAlgHomOn R z' z'.domain :=
  have constant (c) : algebraMap R L c ∈ z'.domain ∧ z' (algebraMap R L c) = algebraMap R E c := by
    simpa only [hom.map_algebraMap, ← IsScalarTower.algebraMap_apply] using
      h _ (hom.algebraMap_mem c)
  ⟨z'.toIsRingHomOn, (constant · |>.1), (constant · |>.2)⟩

open IntermediateField in
/-- **Rational dependence passes to the values.** *Size* bounds the degree and logarithmic height of
integer equations, by terms of a fast growing sequence `σ` (`σ.Absorbs id`).
In characteristic zero, let `a` and the members of `Y` be boundedly many roots of
size `σ s` over constants `B ⊆ K` and independent parameters (`IsSmallFamily`). Let the
specialization `z` from `K` to `F` be defined on the roots of size `σ (s + 100)` over `B`, and its
extension `π` on those over `B` and `Y`. If `a ∈ K(Y)`, then `π a ∈ F(π Y)`. The `100` steps pay for
writing `a` as a quotient of bounded size. -/
theorem LiesOver.map_mem_adjoin [CharZero K] {π : Specialization L E} (above : π.LiesOver z)
    (hσ : σ.Absorbs id) {Y : Set L} {a : L} (family : IsSmallFamily σ s B (insert a Y))
    (tame : z.IsGenericUpTo (σ (s + 100)) B)
    (generic : π.IsGenericUpTo (σ (s + 100)) (algebraMap K L '' B ∪ Y)) (ha : a ∈ adjoin K Y) :
    π a ∈ adjoin F (π '' Y) := by
  -- It is a small quotient in the set `G` of the small constants and `Y`. As `π` kills no
  -- denominator of such a quotient, `π a` is a quotient in the values of `G`.
  let G := algebraMap K L '' smallPolyRoots (σ (s + 90)) B ∪ Y
  have on_G : π.IsGenericUpTo (σ (s + 63)) G :=
    generic.of_subset_smallPolyRoots hσ (image_union_subset_smallPolyRoots subset_rfl)
  have values : π '' G ⊆ adjoin F (π '' Y) := by
    rintro _ ⟨_, ⟨b, hb, rfl⟩ | mem, rfl⟩
    · simp [(above b (tame (by small))).2]
    · exact subset_adjoin _ _ ⟨_, mem, rfl⟩
  exact on_G.map_mem_subfield (M := (adjoin F _).toSubfield) values
    (family.mem_smallFractions hσ ha)

/-- **Equations lift from the values.** *Size* bounds the degree and logarithmic height of integer
equations, by terms of a fast growing sequence `σ` (`σ.Absorbs id`). Let `K` have characteristic
zero, and let the at most `σ.dim (s + 70)` functions `u`, at most `σ.dim s` of them distinct, have
equations of size `σ s` over
independent parameters and constants `S ⊆ K` (`IsSmallFamily`). Let the specializations `f` and `g`
to one field extend a specialization `z` of `K`, with `f` defined at `u`. Let `z` be defined on the
roots of size `σ (s + 122)` over `S`, which are the coefficients of the equations that cut out the
locus of `u`, and `g` on the roots of size `σ (s + 150)` over `S` and a second tuple `w`. If the
value of `w` satisfies all equations of the value of `u`, then `w` satisfies all equations of `u`
over `K`. -/
theorem _root_.Size.IsSmallFamily.specializesOver_of_liesOver {L' : Type*} [CharZero K] [Field L']
    [Algebra K L'] {S : Set K} {u : ι → L} (h : IsSmallFamily σ s S (range u)) (hσ : σ.Absorbs id)
    [Fintype ι] (card : Fintype.card ι ≤ σ.dim (s + 70)) {w : ι → L'}
    {f : Specialization L E} {g : Specialization L' E}
    (base : z.IsGenericUpTo (σ (s + 122)) S) (hf : f.LiesOver z) (hg : g.LiesOver z)
    (defined : ∀ i, u i ∈ f.domain)
    (tame : g.IsGenericUpTo (σ (s + 150)) (algebraMap K L' '' S ∪ range w))
    (values : SpecializesOver F (f ∘ u) (g ∘ w)) : SpecializesOver K u w := by
  -- All fields are algebras over the domain `R` of `z`, and `f` and `g` are homomorphisms over `R`.
  -- So `u` specializes to `g ∘ w` over `R`.
  let R := z.domain
  algebraize [z.toRingHom, (algebraMap F E).comp z.toRingHom]
  have hom : IsAlgHomOn R z z.domain := ⟨z.toIsRingHomOn, Subtype.prop, fun _ ↦ rfl⟩
  have over_R : SpecializesOver R u (g ∘ w) :=
    ((hf.isAlgHomOn hom).specializesOver defined).trans (values.restrictScalars R)
  -- The small roots over `S` form a subset `A` of `R`. As the members of `A` and `w` are small
  -- roots over `S` and `w`, the specialization `g` is generic on them.
  obtain ⟨A, hA⟩ : ∃ A : Set R, algebraMap R K '' A = smallPolyRoots (σ (s + 122)) S :=
    subset_range_iff_exists_image_eq.1 fun a ha ↦ ⟨⟨a, base ha⟩, rfl⟩
  have generic : g.IsGenericUpTo (σ (s + 111)) (algebraMap R L' '' A ∪ range w) := by
    simpa only [image_image] using!
      tame.of_subset_smallPolyRoots hσ (image_union_subset_smallPolyRoots hA.le)
  -- It suffices to test the small equations `Q` of `u` over `A`. They hold at the value of `w`, so
  -- at `w`.
  refine h.specializesOver hσ card le_rfl fun P small zero ↦ ?_
  rw [← hA, ← image_map_smallPolysOver] at small
  obtain ⟨Q, hQ, rfl⟩ := small
  rw [aeval_map_algebraMap] at zero ⊢
  exact generic.aeval_eq_zero (hg.isAlgHomOn hom) hQ (over_R Q zero)

/-- **Giving values to indeterminates.** Let `z` be defined on the roots of size `σ t` over `B`, and
let `s < t`. Let `u` be algebraically independent over `K`, and let `c` be a tuple in an
algebraically closed extension of `F` with no relation of size `σ s` over `z(B)`. Then some
extension of `z` sends `u` to `c` and is defined on the roots of size `σ s` over `B` and `u`
(`IsGenericUpTo`). -/
theorem IsGenericUpTo.exists_liesOver_of_not_hasSmallRelation [IsAlgClosed E]
    (tame : z.IsGenericUpTo (σ t) B) {u : ι → L} (hu : AlgebraicIndependent K u) {c : ι → E}
    (free : ¬ HasSmallRelation (σ s) (algebraMap F E '' (z '' B)) c) (lt : s < t := by omega) :
    ∃ π : Specialization L E, π.LiesOver z ∧ π ∘ u = c ∧
      π.IsGenericUpTo (σ s) (algebraMap K L '' B ∪ range u) := by
  -- Over the domain `R` of `z`, which `z` maps to `E`, the indeterminates specialize to `c`.
  let R := z.domain
  let := ((algebraMap F E).comp z.toRingHom).toAlgebra
  lift B to Set R using tame.subset
  have special : SpecializesOver R u c := (hu.restrictScalars R.subtype_injective).specializesOver c
  -- As `z` is generic on `B`, it kills no small element over `B` but zero.
  have constants (a) (ha : a ∈ smallPolyValues (σ s) B) (zero : algebraMap F E (z a) = 0) : a = 0 :=
    Subtype.ext <| tame.eq_zero_of_map_eq_zero
      (Size.map_mem_smallPolyValues R.subtype (mapsTo_image ..) ha) (by simpa using zero)
      (σ.strictMono lt)
  -- So a generic place `π` over `R` sends `u` to `c`. It extends `z`, as it fixes `R`.
  rw [image_image, image_image] at free
  obtain ⟨π, value, generic⟩ := special.exists_isGenericUpTo (T := id) free constants
  exact ⟨π.toSpecialization,
    fun a ha ↦ ⟨π.algebraMap_mem ⟨a, ha⟩, π.toSpecialization_algebraMap ⟨a, ha⟩⟩, value,
    by rwa [image_image]⟩

variable (L E) in
/-- **Extension to a larger field.** If `z` is generic up to size `σ t` on `B` and `s < t`, it has
an extension to `L`, with values in an algebraically closed field, that is generic up to size `σ s`
on `B`. This is the case of no indeterminates. -/
theorem IsGenericUpTo.exists_liesOver [IsAlgClosed E] (tame : z.IsGenericUpTo (σ t) B)
    (lt : s < t := by omega) :
    ∃ π : Specialization L E, π.LiesOver z ∧ π.IsGenericUpTo (σ s) (algebraMap K L '' B) :=
  have ⟨π, above, _, generic⟩ := tame.exists_liesOver_of_not_hasSmallRelation (u := ![])
    algebraicIndependent_empty_type (not_hasSmallRelation_of_isEmpty ![]) lt
  ⟨π, above, generic.mono le_rfl subset_union_left⟩

end Specialization

end FunctionField

import Lib.Definable.SmallSet
import Lib.Elimination.Root.FieldOfDefinition
import Lib.Optimal.Special
import Lib.Elimination.Size

/-!
# Bounds for the equations of subvarieties

This file shows that bounds on the degrees and heights of equations pass to cones, unions and
irreducible components, and compares dimensions with numbers of parameters. Here `P` is a model,
that is, a set with homogeneous coordinates whose image is locally closed in complex projective
space. Bounds are terms of a fast-growing sequence `σ` (`GrowthScale`); most results ask for
`σ.Absorbs id`, which gives `σ s ^ σ s ≤ σ (s + 2)`. A number is *small* if it is
at most `σ (s + c)` for an absolute constant `c`, and a set is small if it has equations of small
degree whose coefficients are algebraic numbers of small degree and height (`HasEquationsOfSize`).

If the number of coordinates is small, the small sets are few
(`familySizeLE_setOf_hasEquationsOfSize`), and a union of few small sets is small
(`FamilySizeLE.sUnion`); so optimal subvarieties that are few and small stay so in a quotient
(`FamilySizeLE.of_isOpenQuotient`). Let the model be small
over constants `T` (`SizeLE`), and allow them in all equations. The ideal of a component of a small
set is a minimal prime over small equations of this set. So the components are small, and few by
Bézout (`IsCutOut.familySizeLE_isComponent`), and a vector over a small subvariety of
dimension `n` is a small root over few constants and `n + 1` numbers
(`IsCutOut.exists_parameters_card_le_dim`). Conversely at most `σ.dim s` small roots over a finite
set `D` of numbers have a small relation if their number exceeds the transcendence degree by more
than the number of relations in `D` (`Finset.corank`, `hasSmallRelation_of_corank_add_pointDim_lt`),
by Perron's theorem. These bounds are used in the Pila–Zannier argument, in
`Lib.Optimal.UniformBounds` and for the projective models of Shimura varieties.

Reference: Heintz, Definability and fast quantifier elimination in algebraically closed fields,
1983; Philippon, Sur des hauteurs alternatives III, 1995; Krick et al., Sharp estimates for the
arithmetic Nullstellensatz, 2001.
-/

open MvPolynomial Set Size

variable {κ : Type} {σ : GrowthScale} {s g : ℕ} {T : Set ℂ}

/-- A polynomial of size `σ s` over the roots of size `σ s` over `T` has degree at most
`σ (s + 20)`, and its coefficients are roots of size `σ (s + 20)` over `T`. -/
theorem Size.algebraicSizeLE_of_mem_smallPolysOver (hσ : σ.Absorbs id) {F : MvPolynomial κ ℂ}
    (small : F ∈ smallPolysOver (σ s) (smallPolyRoots (σ s) T) κ) :
    F.AlgebraicSizeLE (σ (s + 20)) T :=
  (degreeLEOver_smallPolyValues small).mono (smallPolyValues_subset_smallPolyRoots hσ subset_rfl)
    (by small)

/-- The vector `x` depends on at most `m` *parameters*: its entries are roots of size `g` over `T`
and at most `m` further numbers. This is an effective form of a bound `m` for the transcendence
degree over `T`. -/
def Size.HasParametersLE (m g : ℕ) (T : Set ℂ) (x : κ → ℂ) : Prop :=
  ∃ D : Finset ℂ, D.card ≤ m ∧ ∀ i, x i ∈ smallPolyRoots g (T ∪ D)

/-- **Relations bound the parameters.** If any more than `m` entries of a vector have a relation of
size `σ s` over `T`, the vector depends on at most `m` parameters. -/
theorem Size.hasParametersLE_of_hasSmallRelation [Finite κ] {x : κ → ℂ} {m}
    (related : ∀ d > m, ∀ J : Fin d ↪ κ, HasSmallRelation (σ s) T (x ∘ J)) :
    HasParametersLE m (σ s) T x := by
  -- Take a maximal set `J` of entries without such a relation.
  classical
  obtain ⟨d, J, unrelated, root⟩ := exists_not_hasSmallRelation_forall_mem_smallPolyRoots σ s T x
  have few : d ≤ m := not_lt.1 fun many => unrelated (related d many J)
  exact ⟨Finset.univ.image (x ∘ J), Finset.card_image_le.trans (by simpa), by simpa using! root⟩

/-- Two points have the same cone if and only if their coordinate vectors are proportional. -/
theorem coneOver_singleton_eq_iff {A : Type} {φ : A → κ → ℂ} {p q : A} :
    coneOver φ {p} = coneOver φ {q} ↔ Proportional (φ p) (φ q) := by
  simp only [coneOver, mem_singleton_iff, exists_eq_left, Set.ext_iff, mem_ofPred_eq]
  exact ⟨fun same => (same _).2 .rfl,
    fun proportional x => ⟨proportional.symm.trans, proportional.trans⟩⟩

namespace Size.IsConstructibleOfSize

/-- **Fibres of constructible sets are constructible.** Let `A` be constructible of size `σ s` over
`T`, and let `v` have its entries in `T`. Then the vectors `y` for which the Segre product `v ⊗ y`,
in any choice `c` of coordinates, lies in `A` form a constructible set of size `σ (s + 3)` over
`T`. -/
theorem preimage_segreProduct {ι τ : Type} {A : Set (τ → ℂ)} (hA : IsConstructibleOfSize (σ s) T A)
    {v : ι → ℂ} (hv : range v ⊆ T) (c : τ → ι × κ) :
    IsConstructibleOfSize (σ (s + 3)) T {y | segreProduct v y ∘ c ∈ A} := by
  -- A small polynomial in `T` and the products `v i * y j` is a small polynomial in `T` and `y`.
  intro y y' alike
  set G := graphOn id T ∪ pairs y y'
  have first (i) : (v i, v i) ∈ G := .inl ⟨_, hv ⟨i, rfl⟩, rfl⟩
  have second (j) : (y j, y' j) ∈ G := .inr ⟨j, rfl⟩
  refine hA _ _ (alike.smallPolyValues.mono (σ.mono s.le_succ) ?_)
  rintro _ (constant | ⟨j, rfl⟩)
  · exact mem_smallPolyValues_of_mem (.inl constant)
  · exact mul_mem_smallPolyValues (mem_smallPolyValues_of_mem (first (c j).1))
      (mem_smallPolyValues_of_mem (second (c j).2))

/-- **A countable constructible set of projective points has bounded degree and height.** Bounds are
terms of a fast-growing sequence `σ`, and an equation of *size* `g` over the finite set `T` is an
integer polynomial of degree and logarithmic height at most `g` in the variables and the members of
`T`. Let the cone over countably many vectors `φ a`, `a ∈ D`, with at most `σ.dim s` coordinates be
constructible of size `σ s` over `T`. Then each ratio of coordinates of a vector of the cone solves
a nontrivial equation of size `σ (s + 9)` over `T`. -/
theorem hasRatiosIn_smallPolyRoots_of_countable [Fintype κ] {B : Type} {φ : B → κ → ℂ} {D : Set B}
    (cone : IsConstructibleOfSize (σ s) T (coneOver φ D)) (hT : T.Finite)
    (card : Fintype.card κ ≤ σ.dim s) (hD : D.Countable) {x} (hx : x ∈ coneOver φ D) :
    HasRatiosIn (smallPolyRoots (σ (s + 9)) T) x := by
  intro j i
  obtain zero | ne := eq_or_ne (x i) 0
  · simpa [zero] using zero_mem_smallPolyRoots
  -- The vectors `z` of the cone with `z i = 1` form a constructible set `A`.
  let A := {z ∈ coneOver φ D | z i = 1}
  have constructible : IsConstructibleOfSize (σ (s + 1)) T A := fun z z' alike ⟨hz, one⟩ ↦
    ⟨cone.mono (σ.mono s.le_succ) subset_rfl z z' alike hz,
      (alike.eq_one_iff (.inr ⟨i, rfl⟩)).1 one⟩
  -- It has at most one point on each line, so it is countable. It contains `x / x i`.
  have few : A ⊆ (fun a ↦ (φ a · / φ a i)) '' D := by
    rintro z ⟨⟨a, ha, above : Proportional (φ a) z⟩, one⟩
    exact ⟨a, ha, by simp [← above.div_eq, one]⟩
  exact constructible.mem_smallPolyRoots_of_countable hT (by small) ((hD.image _).mono few)
    ⟨(Proportional.div ne).mem_coneOver hx, div_self ne⟩ j

end Size.IsConstructibleOfSize

namespace QuasiProjectiveModel

variable {A : Type} {P : QuasiProjectiveModel A} {V W : Set A}

theorem HasEquationsOfSize.of_le {g' : ℕ} {T' : Set ℂ} (hV : P.HasEquationsOfSize g V T)
    (le : g ≤ g') (subset : T ⊆ T' := by rfl) : P.HasEquationsOfSize g' V T' :=
  IsCutOut.mono hV (smallPolyRoots_mono le subset) le

namespace FamilySizeLE

variable {𝒱 𝒲 : Set (Set A)} (bound : P.FamilySizeLE g 𝒲 T)
include bound

theorem mono {g' : ℕ} (subset : 𝒱 ⊆ 𝒲) (le : g ≤ g') : P.FamilySizeLE g' 𝒱 T :=
  ⟨(encard_le_encard subset).trans (bound.encard_le.trans (Nat.cast_le.2 le)),
    fun W hW => (bound.small W (subset hW)).of_le le⟩

theorem finite : 𝒲.Finite := finite_of_encard_le_coe bound.encard_le

theorem ncard_le : 𝒲.ncard ≤ g := (encard_le_coe_iff_finite_ncard_le.1 bound.encard_le).2

end FamilySizeLE

/-! ### Small models -/

theorem SizeLE.mono {g' : ℕ} {T' : Set ℂ} (size : P.SizeLE g T V) (le : g ≤ g')
    (subset : T ⊆ T' := by rfl) : P.SizeLE g' T' V :=
  have ⟨𝓔, 𝓧, small, eq⟩ := size.locallyClosed
  ⟨size.card_le.trans le, 𝓔, 𝓧, fun F hF => (small F hF).mono
    (smallPolyRoots_mono le subset) le, eq⟩

/-- **A criterion for the size of a model**, for use when monomials cut out the boundary. Let the
term `σ s` of a fast-growing sequence bound the number of coordinates. Call an equation of the model
small if `σ s` bounds its degree, and the degree and logarithmic height of its coefficients over `T`
(`smallPolyRoots`). Suppose that a zero `y` of the small equations lies on the cone as soon as its
coordinates are nonzero where those of some vector `x` of the cone are. Then the model has size
`σ s` (`SizeLE`). -/
theorem sizeLE_of_forall_ne_zero (card : Fintype.card P.κ ≤ σ s)
    (mem_cone : ∀ x ∈ P.cone P.carrier, ∀ y, (∀ i, x i ≠ 0 → y i ≠ 0) →
      (∀ F ∈ P.equations (smallPolyRoots (σ s) T) (σ s) P.carrier, eval y F = 0) →
        y ∈ P.cone P.carrier) :
    P.SizeLE (σ s) T := by
  -- Let `h x` be the product of the coordinates that are not zero at `x`.
  classical
  let h (x : P.κ → ℂ) : MvPolynomial P.κ ℂ := ∏ i with x i ≠ 0, X i
  have ne_iff (x y) : eval y (h x) ≠ 0 ↔ ∀ i, x i ≠ 0 → y i ≠ 0 := by
    simp [h, Finset.prod_ne_zero_iff]
  -- It is a monomial, so its coefficients are `0` and `1`.
  have small (x) : (h x).AlgebraicSizeLE (σ s) T := by
    have monic : h x = monomial (∑ i with x i ≠ 0, .single i 1) 1 := (monomial_sum_one ..).symm
    exact ⟨(totalDegree_finsetProd ..).trans (by simpa using (Finset.card_le_univ _).trans card),
      by grind [mem_coeffs_iff, coeff_monomial, one_mem_smallPolyRoots]⟩
  -- Take all small equations, and the inequations `h x ≠ 0` for `x` on the cone.
  refine ⟨card, P.equations (smallPolyRoots (σ s) T) (σ s) P.carrier,
    h '' P.cone P.carrier, ?_, ext fun y => ⟨fun hy => ?_, ?_⟩⟩
  · exact forall_mem_union.2 ⟨fun _ => And.right, forall_mem_image.2 fun x _ => small x⟩
  · exact ⟨fun F hF => hF.1 y hy, h y, mem_image_of_mem h hy, (ne_iff y y).2 fun _ => id⟩
  · rintro ⟨zero, _, ⟨x, hx, rfl⟩, off⟩
    exact mem_cone x hx y ((ne_iff x y).1 off) zero

/-- **A small set in a small model is small.** Let `g` bound the degrees of the equations of `V` and
of the equations and inequations of the cone over `P`, and the degrees and logarithmic heights of
their coefficients over `T`. Then the cone over `V` has such equations and inequations too
(`SizeLE`). -/
theorem IsCutOut.sizeLE (hV : P.HasEquationsOfSize g V T) (size : P.SizeLE g T) :
    P.SizeLE g T V := by
  -- Add the small equations `𝒢` of `V` to those of the model.
  obtain ⟨𝓔, 𝓧, small, cone_eq⟩ := size.locallyClosed
  let 𝒢 := P.equations (smallPolyRoots g T) g V
  refine ⟨size.card_le, 𝒢 ∪ 𝓔, 𝓧, ?_, ?_⟩
  · rw [union_assoc, forall_mem_union]
    exact ⟨fun _ => And.right, small⟩
  · calc P.cone V = {x ∈ P.cone P.carrier | ∀ F ∈ 𝒢, eval x F = 0} := hV.cone_eq
      _ = _ := by simp only [cone_eq, mem_ofPred_eq, forall_mem_union, and_assoc, and_comm]

/-- Let `σ s` bound the degrees and logarithmic heights of the equations and inequations of a cone.
Whether a vector lies on it depends only on which polynomials with algebraic coefficients, of degree
and logarithmic height at most `σ (s + 2)`, vanish at the vector (`IsSmallConstructible`). -/
theorem SizeLE.isSmallConstructible (size : P.SizeLE (σ s) ∅ V) :
    IsSmallConstructible (σ (s + 2)) (P.cone V) := by
  -- Vectors with the same small relations satisfy the same equations and inequations.
  intro x y alike
  obtain ⟨𝓔, 𝓧, small, eq⟩ := size.locallyClosed
  have same (F) (hF : F ∈ 𝓔 ∪ 𝓧) : eval x F = 0 ↔ eval y F = 0 :=
    sameSmallRelations_graph_id_union_pairs_iff.1 alike F
      (smallPolysOver_mono le_rfl (by small) ((small F hF).mem_smallPolysOver size.card_le))
  rw [eq]
  exact fun ⟨zero, F, hF, ne⟩ =>
    ⟨fun E hE => (same E (.inl hE)).1 (zero E hE), F, hF, (same F (.inr hF)).not.1 ne⟩

/-- Let the model have at most `σ s` coordinates, and let `V` be cut out in degree `σ s` over `T`.
If the cone of the model is constructible of size `σ (s + 2)` over `T`, so is the cone over `V`. -/
theorem IsCutOut.isConstructibleOfSize_cone (hV : P.IsCutOut T (σ s) V)
    (card : Fintype.card P.κ ≤ σ s)
    (cone : IsConstructibleOfSize (σ (s + 2)) T (P.cone P.carrier)) :
    IsConstructibleOfSize (σ (s + 2)) T (P.cone V) := by
  -- A vector `y` with the same small relations as a vector `x` of the cone over `V` lies on the
  -- cone of the model, and it satisfies the small equations of `V`.
  rw [hV.cone_eq]
  intro x y alike ⟨hx, zero⟩
  have same {F} (small : DegreeLEOver T (σ s) F) : eval x F = 0 ↔ eval y F = 0 :=
    sameSmallRelations_graph_id_union_pairs_iff.1 alike F (small.mem_smallPolysOver card)
  exact ⟨cone x y alike hx, fun F hF => (same hF.2).1 (zero F hF)⟩

/-- Let the model `P` have size `σ s` (`SizeLE`, which also bounds the number of coordinates), let
the countable set `V` have equations of size `σ s`, and let `σ` absorb `id`. Then each coordinate
ratio of a point of `V` is a root of a nonzero integer polynomial of degree and logarithmic height
at most `σ (s + 50)`. -/
theorem IsCutOut.hasRatiosIn_smallPolyRoots_of_countable (hV : P.HasEquationsOfSize (σ s) V)
    (size : P.SizeLE (σ s)) (hσ : σ.Absorbs id) (countable : V.Countable) {x} (hx : x ∈ P.cone V) :
    HasRatiosIn (smallPolyRoots (σ (s + 50)) ∅) x := by
  -- The cone is constructible over small numbers.
  have cone : IsSmallConstructible (σ (s + 2)) (P.cone V) := (hV.sizeLE size).isSmallConstructible
  have roots : HasRatiosIn (smallPolyRoots (σ (s + 11)) (smallPolyRoots (σ (s + 2)) ∅)) x :=
    cone.hasRatiosIn_smallPolyRoots_of_countable (finite_smallPolyRoots finite_empty)
      (by small [size.card_le]) countable hx
  exact roots.mono fun _ root => mem_smallPolyRoots_of_subset_smallPolyRoots hσ root subset_rfl

/-! ### Unions

Here `P` has at most `σ s` homogeneous coordinates, and by `hσ` the bounds grow so fast that
`σ s ^ σ s ≤ σ (s + 2)`. The *size* of equations bounds their degree, and the degree and logarithmic
height of their coefficients over a set `T` of constants, empty by default
(`HasEquationsOfSize`). -/

section Unions

variable (hσ : σ.Absorbs id) (card : Fintype.card P.κ ≤ σ s)
include hσ card

/-- A union of at most `σ s` sets with equations of size `σ s` has equations of size
`σ (s + 23)`. -/
theorem FamilySizeLE.sUnion {𝒲} (family : P.FamilySizeLE (σ s) 𝒲 T) :
    P.HasEquationsOfSize (σ (s + 23)) (⋃₀ 𝒲) T := by
  -- It is the zero set of the products of one equation `F W` of each member.
  obtain ⟨𝒲, rfl⟩ := family.finite.exists_finset_coe
  choose! 𝒢 bound eq using family.small
  rw [sUnion_eq_biUnion]
  refine ⟨_, fun _ mem => ?_, (iUnion₂_congr eq).trans (zeroSet_prod 𝒲 𝒢).symm⟩
  obtain ⟨F, hF, rfl⟩ := (mem_finsetProd ..).1 mem
  have few : 𝒲.card ≤ σ s := by simpa using family.ncard_le
  have small : ∏ W ∈ 𝒲, F W ∈ smallPolysOver (σ (s + 3)) (smallPolyRoots (σ (s + 3)) T) P.κ :=
    prod_mem_smallPolyValues (by small) fun W hW =>
      smallPolysOver_mono le_rfl (by small) ((bound W hW _ (hF hW)).mem_smallPolysOver card)
  exact algebraicSizeLE_of_mem_smallPolysOver hσ small

/-- **A Northcott property.** At most `σ (s + 17)` sets are cut out by equations of size `σ s`, that
is, of degree at most `σ s` with algebraic coefficients of degree and logarithmic height at most
`σ s`. -/
theorem familySizeLE_setOf_hasEquationsOfSize :
    P.FamilySizeLE (σ (s + 17)) {Y | P.HasEquationsOfSize (σ s) Y} := by
  -- The equations come from a set `I` of few polynomials.
  refine ⟨?_, fun _ hY => hY.of_le (by small)⟩
  let I := smallPolysOver (σ (s + 2)) (smallPolyRoots (σ s) (∅ : Set ℂ)) P.κ
  obtain ⟨roots, count⟩ :=
    ncard_le_of_subset_smallPolyRoots (R := ℂ) (s := s) hσ finite_empty (by simp) subset_rfl
  have finite : I.Finite := finite_smallPolysOver roots
  have few : I.ncard ≤ σ (s + 15) := (ncard_smallPolysOver_le roots le_rfl).trans (by small)
  -- Each set is the zero set of a subset of `I`.
  have subset : {Y | P.HasEquationsOfSize (σ s) Y} ⊆ P.zeroSet '' 𝒫 I :=
    fun _ ⟨𝒢, bound, eq⟩ => ⟨𝒢, fun F hF => (bound F hF).mem_smallPolysOver card, eq.symm⟩
  grw [subset, encard_image_le, ← finite.powerset.cast_ncard_eq, ncard_powerset I finite]
  exact_mod_cast by small

/-- **Bounds for optimal subvarieties pass to an open quotient.** Consider a quotient of `P` with
fibres `F p`, whose closed and special sets are `C'` and `Special'` (`IsOpenQuotient`), and let `V`
be closed in it. Let the term `σ s` of a fast-growing sequence bound the number of the optimal
subvarieties of `V` in `P`, and the degree and height of their equations over the constants `T`
(`FamilySizeLE`). Those in the quotient are not more, and are unions of the former. So the later
term `σ (s + 23)` bounds their number and their equations. -/
theorem FamilySizeLE.of_isOpenQuotient {Special C' Special' F r}
    (quotient : Zariski.IsOpenQuotient P.carrier P.IsClosed Special C' Special' F r) (closed : C' V)
    (bound : P.FamilySizeLE (σ s) {W | P.IsOptimal Special V W} T) :
    P.FamilySizeLE (σ (s + 23)) {Z | Zariski.IsOptimal C' Special' V Z} T := by
  refine ⟨(quotient.encard_isOptimal_le closed).trans (bound.mono le_rfl (by small)).encard_le,
    fun Z hZ => ?_⟩
  -- An optimal `Z` is the union of its components. These are optimal in `P`, so few and small.
  have components : P.FamilySizeLE (σ s) {W | P.IsComponent W Z} T :=
    bound.mono (fun _ => quotient.isOptimal_of_isComponent closed hZ) le_rfl
  rw [← quotient.sUnion_isComponent (quotient.isClosed_of_quotient hZ.isSubvariety.isClosed)]
  exact components.sUnion hσ card

end Unions

/-! ### Components and parameters

A *root of size* `g` over a set `T` (`smallPolyRoots`) is a root of a nonzero polynomial that comes
from an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` in the variable and
elements of `T`. In this section the model and the equations of `V` have size `σ s` over `T`
(`SizeLE`, `HasEquationsOfSize`): the model has at most `σ s` coordinates, the degrees are at most
`σ s`, and the coefficients are such roots. Except in `IsCutOut.exists_ideal_mem_minimalPrimes`, the
sequence `σ` also absorbs `id` (`hσ`), as in the section on unions.
-/

variable {Y : Set A} {p : A}

/-- Let the integer polynomials of degree and logarithmic height at most `σ s` in the coordinates
and the roots of size `σ s` over `T` cut out the ideal of a closed set `W`, and let `σ` absorb `id`.
Then `W` has equations of size `σ (s + 20)` over `T`. -/
theorem IsClosed.hasEquationsOfSize (closed : P.IsClosed W) (hσ : σ.Absorbs id)
    (cut : (P.ideal W).IsCutOutBy (smallPolysOver (σ s) (smallPolyRoots (σ s) T) P.κ)) :
    P.HasEquationsOfSize (σ (s + 20)) W T := by
  -- Let the equations of `W` of size `σ (s + 20)` vanish at `p`. They include those that cut out
  -- the ideal of `W`, so the whole ideal vanishes at `p`, and `p` lies in the closed set `W`.
  refine isCutOut_of_forall_eval_eq_zero_imp_mem closed.subset fun p hp vanish => ?_
  have zero : P.coords p ∈ zeroLocus ℂ (P.ideal W) := cut _ fun F mem small =>
    vanish F ⟨mem, algebraicSizeLE_of_mem_smallPolysOver hσ small⟩
  exact closed.mem_of_proportional_of_mem_zeroLocus hp .rfl zero

section Component

variable (hV : P.HasEquationsOfSize (σ s) V T) (size : P.SizeLE (σ s) T)
include hV size

/-- Let `σ s` bound the degrees of the equations of `V` and of the model, and the degrees and
logarithmic heights of their coefficients over the constants `T`. Then the ideals of the components
of `V` are minimal primes over one set of polynomials that obey these bounds. -/
theorem IsCutOut.exists_ideal_mem_minimalPrimes :
    ∃ 𝓔 : Set (MvPolynomial P.κ ℂ), (∀ F ∈ 𝓔, F.AlgebraicSizeLE (σ s) T) ∧
      MapsTo P.ideal {W | P.IsComponent W V} (Ideal.span 𝓔).minimalPrimes := by
  -- Take the equations `𝓔` of the cone over `V`. They cut it out where an inequation `h` holds.
  obtain ⟨𝓔, 𝓧, small, cone_eq⟩ := (hV.sizeLE size).locallyClosed
  have le : Ideal.span 𝓔 ≤ P.ideal V := Ideal.span_le.2 fun F hF x hx => (cone_eq.le hx).1 F hF
  have locally : (P.cone V).IsZariskiOpenIn (zeroLocus ℂ (.span 𝓔)) := by
    rw [cone_eq, zeroLocus_span]
    rintro x ⟨-, h, inequation, ne⟩
    exact ⟨h, ne, fun y zero off => ⟨zero, h, inequation, off⟩⟩
  exact ⟨𝓔, fun F hF => small F (.inl hF),
    fun W hW => IsComponent.mem_minimalPrimes_of_isZariskiOpenIn hW hV.isClosed le locally⟩

variable (hσ : σ.Absorbs id) (hW : P.IsComponent W V)
include hσ hW

/-- The coordinates of the generic point of the cone over a component `W` of `V` are roots of size
`σ (s + 32)` over `T` and few algebraically independent parameters (`IsSmallFamily`). -/
theorem IsCutOut.isSmallFamily : IsSmallFamily σ (s + 32) T (range (P.coneGenericPoint W)) := by
  obtain ⟨𝓔, small, minimal⟩ := hV.exists_ideal_mem_minimalPrimes size
  specialize minimal hW
  rw [← IsSubvariety.ker_coneGenericPoint hW.isSubvariety] at minimal
  -- The equations have size `σ (s + 2)` over the roots of size `σ s`.
  refine (isSmallFamily_of_mem_minimalPrimes (s := s + 2) (S := smallPolyRoots (σ s) T)
    (by small [size.card_le]) ?_ minimal).of_subset_smallPolyRoots hσ (by small)
  exact fun F hF => (small F hF).mem_smallPolysOver size.card_le

/-- **Components of small sets are small.** Let the model and `σ` be as in the head of this section.
Let `V` be cut out by equations of degree at most `σ s` whose coefficients are algebraic over a set
`T`, by integer equations of degree and logarithmic height at most `σ s`. Then the same holds for
each component of `V` with the bound `σ (s + 229)`, a later term of the fast-growing sequence `σ`.
For `T = ∅` this bounds the degree and the height of the component. -/
theorem IsCutOut.of_isComponent : P.HasEquationsOfSize (σ (s + 229)) W T := by
  -- The equations of `W` are those of its generic point `w`.
  have subvariety : P.IsSubvariety W := hW.isSubvariety
  refine subvariety.isClosed.hasEquationsOfSize (s := s + 209) hσ ?_
  rw [← subvariety.ker_coneGenericPoint]
  -- If a vector `x` satisfies the small ones, then `w` specialises to `x`, so it satisfies all.
  intro x vanish
  show SpecializesOver ℂ (P.coneGenericPoint W) x
  exact (hV.isSmallFamily size hσ hW).specializesOver hσ (by small [size.card_le]) subset_rfl
    fun F small zero => vanish F zero (smallPolysOver_mono (by small) (by small) small)

omit hW in
/-- **Components are few and small.** Let `V`, the model and `σ` be as in the head of this section,
so that `σ s` bounds the number of coordinates, the degrees of their equations and the heights over
the constants `T`. Then `V` has at most `σ (s + 229)` components, by a coarse form of Bézout's
inequality, and this number bounds the degrees and heights of their equations. -/
theorem IsCutOut.familySizeLE_isComponent :
    P.FamilySizeLE (σ (s + 229)) {W | P.IsComponent W V} T := by
  refine ⟨?_, fun _ => hV.of_isComponent size hσ⟩
  -- A component is determined by its ideal, a minimal prime.
  obtain ⟨𝓔, small, minimal⟩ := hV.exists_ideal_mem_minimalPrimes size
  have injective : InjOn P.ideal {W | P.IsComponent W V} :=
    injOn_ideal.mono fun _ hW => hW.isSubvariety.isClosed
  calc _ ≤ _ := encard_le_encard_of_injOn minimal injective
    _ ≤ (σ (s + 14) : ℕ∞) :=
      encard_minimalPrimes_le_of_totalDegree_le (s := s + 2) (by small [size.card_le])
        fun F hF => (small F hF).1.trans (by small)
    _ ≤ σ (s + 229) := Nat.cast_le.2 (by small)

omit hW in
/-- **The dimension bounds the parameters.** Let `V` be a subvariety, as in the head of this
section. There are at most `σ (s + 60)` constants `E ⊆ T` such that the entries of each vector of
the cone over `V` are roots of size `σ (s + 60)` over `E` and at most `dim V + 1` parameters. -/
theorem IsCutOut.exists_parameters_card_le_dim (subvariety : P.IsSubvariety V) :
    ∃ E : Finset ℂ, ↑E ⊆ T ∧ E.card ≤ σ (s + 60) ∧
      ∀ x ∈ P.cone V, HasParametersLE (P.dim V + 1) (σ (s + 60)) E x := by
  -- The generic point `ξ` needs few constants `E`.
  obtain ⟨E, subset, few, family⟩ :=
    (hV.isSmallFamily size hσ subvariety.isComponent_self).exists_finset_constants_card_le hσ
  refine ⟨E, subset, few.trans (by small),
    fun x hx => hasParametersLE_of_hasSmallRelation fun d many J => ?_⟩
  -- More than `dim V + 1` coordinates of `ξ` are dependent, so have a small relation `Δ` over `E`.
  have dependent : ¬AlgebraicIndependent ℂ (P.coneGenericPoint V ∘ J) := fun free =>
    many.not_ge (by simpa [subvariety.dim_add_one] using free.card_le_pointDim)
  obtain ⟨Δ, small, ne, zero⟩ := hasSmallRelation_iff_exists_aeval_eq_zero.1 <|
    family.hasSmallRelation (range_comp_subset_range ..) dependent
  -- It holds on the whole cone.
  have equation : rename J Δ ∈ P.ideal V := by
    rwa [← subvariety.ker_coneGenericPoint, RingHom.mem_ker, aeval_rename]
  exact ⟨Δ, by small, ne, (eval_rename ..).symm.trans (equation x hx)⟩

end Component

end QuasiProjectiveModel

/-! ### Relations among parameters -/

namespace Finset

open IntermediateField

local notation "ℚ̄" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

variable {ι : Type} [Finite ι] {y : ι → ℂ} (D : Finset ℂ)

/-- The field `ℚ̄(D)` that a finite set `D` of complex numbers generates over the algebraic
numbers. -/
noncomputable abbrev adjoinField : IntermediateField ℚ̄ ℂ := adjoin ℚ̄ (Set.range ((↑) : D → ℂ))

/-- The *corank* of a finite set of complex numbers is the number of its members less their
transcendence degree. It counts the independent algebraic relations among them: it is zero for
`{π}`, and one for `{2}` and for `{π, π ^ 2}`. -/
noncomputable def corank : ℕ := D.card - pointDim ℚ̄ ((↑) : D → ℂ)

theorem corank_add_pointDim : D.corank + pointDim ℚ̄ ((↑) : D → ℂ) = D.card :=
  Nat.sub_add_cancel (by simpa using pointDim_le_fintypeCard (K := ℚ̄) ((↑) : D → ℂ))

variable {D} (root : ∀ j, y j ∈ smallPolyRoots (σ s) D)
include root

/-- If numbers of transcendence degree `τ` are algebraic over `D`, the corank of `D` is at most
`#D - τ`. -/
theorem corank_add_pointDim_le : D.corank + pointDim ℚ̄ y ≤ D.card := by
  have algebraic (j) : IsAlgebraic D.adjoinField (y j) :=
    isAlgebraic_of_mem_smallPolyRoots (subset_adjoin ℚ̄ _) (by simpa using root j)
  grw [pointDim_le_of_isAlgebraic algebraic, corank_add_pointDim]

omit root in
open scoped Classical in
/-- Let the vector of a generic point of `W` over `E` be algebraic over `E ∪ D`. Then `D` adds fewer
than `#D - dim W` relations to those of `E`. -/
theorem _root_.QuasiProjectiveModel.IsGenericPoint.corank_add_dim_lt {A : Type}
    {P : QuasiProjectiveModel A} {E : Finset ℂ} {W p x}
    (generic : P.IsGenericPoint E.adjoinField.toSubfield W p x)
    (root : ∀ i, x i ∈ smallPolyRoots (σ s) (E ∪ D :)) :
    (E ∪ D).corank + P.dim W < E.corank + D.card := by
  let a : E → ℂ := (↑)
  have both : (E ∪ D).corank + pointDim ℚ̄ (Sum.elim a x) ≤ (E ∪ D).card :=
    corank_add_pointDim_le
      (Sum.rec (fun c => mem_smallPolyRoots_of_mem (subset_union_left c.2)) root)
  have free : P.dim W < pointDim E.adjoinField x := generic.dim_lt_pointDim
  linarith [pointDim_sum_elim (K := ℚ̄) a x, E.corank_add_pointDim, E.card_union_le D]

omit root in
/-- Let the ratios of the coordinates of `p` be roots of size `σ s` over `D`. Then `p` is a generic
point over `ℚ̄` of some subvariety, with a vector whose entries are roots of size `σ (s + 10)` over
a set `E` of no larger corank. -/
theorem _root_.QuasiProjectiveModel.exists_isGenericPoint_corank_le {A : Type}
    {P : QuasiProjectiveModel A} {p}
    (hp : p ∈ P.carrier) (root : HasRatiosIn (smallPolyRoots (σ s) D) (P.coords p)) :
    ∃ W x, ∃ E : Finset ℂ, P.IsGenericPoint ℚ̄ W p x ∧ E.corank ≤ D.corank ∧
      ∀ l, x l ∈ smallPolyRoots (σ (s + 10)) E := by
  -- Take a vector `x` of the line of `p` that is generic over `D`, and add a nonzero entry to `D`.
  classical
  obtain ⟨W, x, line⟩ := P.exists_isGenericPoint_of_mem hp D.adjoinField.toSubfield
  obtain ⟨i, ne⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 (line.above.ne_zero (P.ne_zero p hp))
  let E := D ∪ {x i}
  have entries (l) : x l ∈ smallPolyRoots (σ (s + 10)) E := by
    have multiple : P.coords p l / P.coords p i * x i = x l := by
      simp [← line.above.div_eq, ne]
    exact multiple ▸ mul_mem_smallPolyRoots
      (smallPolyRoots_mono le_rfl subset_union_left (root l i))
      (mem_smallPolyRoots_of_mem (by simp [E]))
  -- One more number adds less than one relation, so none.
  have fewer : E.corank + P.dim W < D.corank + 1 := line.corank_add_dim_lt entries
  exact ⟨W, x, E, line.restrictScalars, by omega, entries⟩

/-- **Perron's theorem, counting relations.** Let the numbers `y`, of transcendence degree `τ`, be
algebraic over a finite set `D`, by integer equations of degree and logarithmic height at most
`σ s`. Then any `m > corank D + τ` of the `y` are a zero of a nonzero integer polynomial of degree
and logarithmic height at most `σ (s + 10)`, if `m` is at most the bound `σ.dim s` for numbers of
variables. The size of `D` plays no part. -/
theorem hasSmallRelation_of_corank_add_pointDim_lt {m} (many : D.corank + pointDim ℚ̄ y < m)
    (few : m ≤ σ.dim s) (c : Fin m → ι) : HasSmallRelation (σ (s + 10)) ∅ (y ∘ c) := by
  -- Take a transcendence basis `J` of `D` over the field `K` of the `y`. The rest of `D` has fewer
  -- than `m` members.
  classical
  let K := adjoin ℚ̄ (Set.range y)
  let x : D → ℂ := (↑)
  obtain ⟨J, card_J : J.card = pointDim K x, free : AlgebraicIndependent K fun j : J => x j, -⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
  have tower : pointDim ℚ̄ x ≤ pointDim ℚ̄ y + J.card := by
    rw [card_J, ← pointDim_sum_elim]
    exact pointDim_mono (by simp)
  have rest : Fintype.card (Jᶜ :) < m := by
    linarith [D.corank_add_pointDim, J.card_add_card_compl, Fintype.card_coe D, Fintype.card_coe Jᶜ]
  -- So the `y` have a small relation with the constants `J`. It does not involve `J`.
  let b (j : J) := x j
  have split : (D : Set ℂ) ⊆ ∅ ∪ Set.range b ∪ Set.range fun j : (Jᶜ :) => x j :=
    fun a (ha : a ∈ D) => by simp [b, x, ha, em]
  have relation : HasSmallRelation (σ (s + 10)) (∅ ∪ Set.range b) (y ∘ c) :=
    hasSmallRelation_of_card_lt (rest.le.trans few) (by simpa using rest)
      fun _ => smallPolyRoots_mono le_rfl split (root _)
  exact relation.exchange.resolve_right
    (·.not_algebraicIndependent (by simp [K, range_subset_iff, mem_adjoin_of_mem]) free)

end Finset

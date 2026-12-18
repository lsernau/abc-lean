import Lib.Abelian.LogGroup.UenoFibration
import New.Faltings.Cosets.UenoForms

/-!
# The coset through a point

This file gives the geometric step of the effective Faltings theorem
`exists_coset_of_bounded_complexity` in `Main`. The commutative group `G ⊆ ℙ^r` is defined over `k`,
and invariant forms with logarithmic poles span its cotangent spaces (`GroupWithLogForms`), as
for abelian varieties and tori but not for `𝔾_a`. Here `F ⊇ k` is a number field, `E` its algebraic
closure, and `e = 0` a subvariety. Function fields `L` and their copies lie in a large field `Ω`.
Size, level and small are as in the glossary of `UenoForms`. Main result
(`exists_isSubgroupOfSize_coset`): if the subvariety, the invariant forms and the group law
have small equations and the forms are closed, each `F`-point `P₀` of the subvariety lies on a coset
`Q + B` inside it. The subgroup `B`, possibly trivial, has a generic point with small equations. The
point `Q` has bounded degree over `F`, and its height is linear in `∑ log N v` over the boundary
primes of `P₀`, plus terms in `[F : ℚ]` and `disc F`.

The idea: `P₀` is generic up to a high level on a small subvariety `Y`. The general fibres of Ueno's
fibration `Y → Z` are cosets, and the log tensor bound controls the height of the image of `P₀` in
`Z`, since `Z` has small forms (`UenoForms`). Take for `Q` a point of the fibre through `P₀` at
which the parameters of the fibre have small integer values. The difference of two independent
generic points of a fibre is a generic point of `B`. For `Y = {x + y = 1} × 𝔾_m` in `𝔾_m³` and
`P₀ = (x, y, w)`, with `w` of any height, `B = 1 × 1 × 𝔾_m` and `Q = (x, y, n)` for a small integer
`n ≠ 0`; the bound for the height of `Q` has the shape of the abc inequality.
-/

open MvPolynomial NumberField Set Function Size FunctionField IntermediateField
variable {k F L E Ω ι κ : Type} [Field k] [Field F] [Field L] [Field E] [Field Ω] [Algebra k F]
  [Algebra k L] [Algebra k E] [Algebra k Ω] {r s : ℕ}

/-! ### A second point on a fibre

Take a variety with function field `L` and generic point `X.x`, fibred over a base with coordinates
`τ`, and let `u` be coordinates of the fibre. Two independent generic points of the fibre are small
roots over `τ` and two copies of `u`, and these parameters are algebraically independent. If one
copy of `X.x` is specialized by `z`, then the other can follow to a point that is small over `z τ`.

For the surface `b² = a³ + τ`, with `X.x = (a, b, τ)`, the second point is `(u, √(u³ + τ), τ)` for a
new indeterminate `u`. Give `u` a small integer value `n`; then `y = (n, √(n³ + z τ), z τ)` is small
over `z τ`, however high the values of `a` and `b` are. Pairs of points are written `Sum.elim ξ ζ`,
and `SpecializesOver k ξ η` says that `η` satisfies all equations of `ξ` over `k`. -/

namespace FunctionField

variable [IsAlgClosed E] [CharZero E] [Algebra F E] [IsScalarTower k F E]
  {z : Specialization L F} [Fintype ι] {X : AffineModel k L ι}

/-- **Small coordinates of the fibre.** Let the affine model `X` have level `s` (equations of size
`𝒮 s`), and let the subfield `C` of `L / k` have a transcendence basis `τ` of level `s`. Then
`L / C` has a transcendence basis `u` of level `s`, and the coordinates are small roots over `τ` and
`u`. -/
theorem AffineModel.IsSmallModel.exists_isTranscendenceBasis_forall_mem_smallPolyRoots [Finite κ]
    (hX : X.IsSmallModel 𝒮 s) {C : IntermediateField k L} {τ : κ → C}
    (hτ : IsTranscendenceBasis k τ) (small : range (algebraMap C L ∘ τ) ⊆ X.smallFunctions 𝒮 s) :
    ∃ (J : Type) (_ : Fintype J) (u : J → L), IsTranscendenceBasis C u ∧
      range u ⊆ X.smallFunctions 𝒮 s ∧
      ∀ l, X.x l ∈ smallPolyRoots (𝒮 (s + 10)) (range (algebraMap C L ∘ τ) ∪ range u) := by
  -- Choose `u` among the coordinates. With `τ` it forms a transcendence basis of `L / k`.
  have : Algebra.IsAlgebraic (Algebra.adjoin C (range X.x)) L :=
    Algebra.isAlgebraic_adjoin_of_adjoin_eq_top (adjoin_eq_top_of_adjoin_eq_top k X.adjoin_x)
  obtain ⟨J, basis : IsTranscendenceBasis C fun j : J ↦ X.x j⟩ :=
    exists_isTranscendenceBasis_restrict C X.x
  have both := hτ.sumElim_algebraMap basis
  refine ⟨J, .ofFinite J, _, basis, range_subset_iff.2 fun j ↦ hX.x_mem j, fun l ↦ ?_⟩
  simpa using hX.mem_smallPolyRoots_of_isAlgebraic (hX.x_mem l)
    (Sum.rec (range_subset_iff.1 small) fun j ↦ hX.x_mem j) (both.isAlgebraic_field.isAlgebraic _)

/-- **A second point on the fibre.** Let the affine model `X` have level `s`: its equations have
size (degree and logarithmic height) at most `𝒮 s`. Let the point `z` over `k` be defined on the
functions of level `s + 3000`. A subfield `C` of `L / k`, with a transcendence basis `τ` of level
`s`, gives a rational map from the variety to a base. Let `χ 0 ∘ X.x` and `χ 1 ∘ X.x` be two
independent generic points of the generic fibre (`IsFreeFamily`): `χ 0` and `χ 1` are embeddings of
`L` in `Ω` that agree on `C` and are otherwise independent. Then this pair is the generic point of a
variety over `k` of bounded degree and height: it is a small family of level `s + 10`
(`IsSmallFamily`). It specializes over `k` to a pair `(z X.x, y)` in which each `y l` is a root of
an equation of size `𝒮 (s + 50)` over the values `z τ`. The offsets only count algebraic steps. -/
theorem AffineModel.IsGenericAtLevel.exists_point_on_fibre_mem_smallPolyRoots [Fintype κ]
    (tame : X.IsGenericAtLevel 𝒮 s (s + 3000) z) (hom : IsAlgHomOn k z z.domain)
    {C : IntermediateField k L} [Algebra C Ω] [IsScalarTower k C Ω] {τ : κ → C}
    (hτ : IsTranscendenceBasis k τ)
    (small : range (algebraMap C L ∘ τ) ⊆ X.smallFunctions 𝒮 s) {χ : Fin 2 → L →ₐ[C] Ω}
    (free : IsFreeFamily C χ) :
    IsSmallFamily 𝒮 (s + 10) (∅ : Set k) (range (Sum.elim (χ 0 ∘ X.x) (χ 1 ∘ X.x))) ∧
    ∃ y : ι → E, SpecializesOver k (Sum.elim (χ 0 ∘ X.x) (χ 1 ∘ X.x))
      (Sum.elim (algebraMap F E ∘ z ∘ X.x) y) ∧
      ∀ l, y l ∈ smallPolyRoots (𝒮 (s + 50))
        (algebraMap F E '' (z '' range (algebraMap C L ∘ τ))) := by
  -- Choose coordinates `u` of the fibre. All `X.x` are small over `u` and the set `S` of the `τ`.
  obtain ⟨J, _, u, basis : IsTranscendenceBasis C u, u_small, root⟩ :=
    tame.toIsSmallModel.exists_isTranscendenceBasis_forall_mem_smallPolyRoots hτ small
  have both : IsTranscendenceBasis k (Sum.elim (algebraMap C L ∘ τ) u) :=
    hτ.sumElim_algebraMap basis
  set S := range (algebraMap C L ∘ τ)
  set A := S ∪ range u
  have few : Fintype.card κ + Fintype.card J ≤ 𝒮 s := by
    simpa using tame.card_le_of_algebraicIndependent both.1
  -- Regard the first copy as an inclusion `L ⊆ Ω`. The second copy `u'` of `u` is independent
  -- over `L`.
  algebraize [(χ 0).toRingHom]
  have : IsScalarTower k L Ω := .of_algHom ((χ 0).restrictScalars k)
  let u' := χ 1 ∘ u
  have second : IsFreeFamily L fun _ : Unit ↦ χ 1 :=
    free.over_copy (f := fun _ ↦ 1) (fun _ ↦ rfl) (injective_of_subsingleton _) (by simp)
  have independent : AlgebraicIndependent L u' :=
    (second basis).comp (Prod.mk ()) (Prod.mk_right_injective ())
  -- The second point is small over `u'` and `τ`, on which the embeddings agree.
  have agree : χ 1 '' S = algebraMap L Ω '' S :=
    image_congr <| forall_mem_range.2 fun i ↦
      ((χ 1).commutes (τ i)).trans ((χ 0).commutes (τ i)).symm
  have over_τ (l) : χ 1 (X.x l) ∈ smallPolyRoots (𝒮 (s + 10)) (algebraMap L Ω '' S ∪ range u') :=
    map_mem_smallPolyRoots (χ 1).toRingHom.injective
      (by simp [A, image_union, ← agree, u', range_comp]) (root l)
  -- So the pair `ξ` is small over `τ`, `u` and `u'`, which are the parameters of the family.
  set ξ := Sum.elim (χ 0 ∘ X.x) (χ 1 ∘ X.x)
  have pair (i) : ξ i ∈ smallPolyRoots (𝒮 (s + 10)) (algebraMap L Ω '' A ∪ range u') := by
    rcases i with l | l
    · exact map_mem_smallPolyRoots (algebraMap L Ω).injective subset_union_left (root l)
    · exact smallPolyRoots_mono le_rfl (by grind) (over_τ l)
  have family : IsSmallFamily 𝒮 (s + 10) (∅ : Set k) (range ξ) :=
    .of_algebraicIndependent (both.1.sumElim_comp independent) (by small [absorbs_id])
      (finite_range _) (by small [tame.card_le])
      (by simpa [A, S, range_comp, union_comm] using range_subset_iff.2 pair)
  -- As `z` is generic on `τ` and `u`, an extension `π` of `z` gives `u'` small integer values. It
  -- is defined on the pair, and `u'` drops out of the equations of the values.
  obtain ⟨π, above : π.LiesOver z,
      generic : π.IsGenericUpTo (𝒮 (s + 10)) (algebraMap L Ω '' A ∪ range u'),
      drop : ∀ Y ⊆ smallPolyRoots (𝒮 (s + 10)) A,
        ∀ g ∈ smallPolyRoots (𝒮 (s + 10)) (algebraMap L Ω '' Y ∪ range u'),
          π g ∈ smallPolyRoots (𝒮 (s + 50)) (algebraMap F E '' (z '' Y))⟩ :=
    (tame.isGenericUpTo (union_subset small u_small)).exists_liesOver_map_mem_smallPolyRoots
      (s := s + 10) E absorbs_id (by small) independent
  refine ⟨family, π ∘ χ 1 ∘ X.x, ?_,
    fun l ↦ drop S (fun _ ↦ mem_smallPolyRoots_of_mem ∘ .inl) _ (over_τ l)⟩
  -- Like `z`, it fixes `k`. So it specializes the pair, and on the first point it is `z`.
  have on_x : π ∘ χ 0 ∘ X.x = algebraMap F E ∘ z ∘ X.x :=
    funext fun l ↦ (above _ (tame.mem_domain (tame.x_mem l))).2
  rw [← on_x, ← Sum.comp_elim]
  exact (above.isAlgHomOn hom).specializesOver fun i ↦ generic (pair i)

end FunctionField

namespace Faltings.GroupWithLogForms

variable {G : GroupWithLogForms k r}

/-! ### The difference of two small points -/

/-- **If the locus of the difference of two small points is a subgroup, it is a small one.** Let the
polynomials for subtraction have size (degree and logarithmic height) `𝒮 s` over the roots of
integer polynomials of size `𝒮 s`. Let the coordinates of `P` and `Q` form a small family of
level `s`: they are roots of equations of size `𝒮 s` over independent parameters. Let the
subgroup `B` be the locus of `P - Q` over `E`. Then `B` satisfies `IsSubgroupOfSize m B` for
`m ≥ 𝒮 (s + 40)`: the point `P - Q` has affine coordinates with integer equations of size `m` over
an algebraically independent subfamily. For example `(1, u, 1 / u)` has equations of size `2` over
`u`. The offset only counts algebraic steps. -/
theorem isSubgroupOfSize_of_isSmallFamily [CharZero k] [Algebra.IsAlgebraic k E] [Algebra E Ω]
    [IsScalarTower k E Ω]
    (law : ∀ j l, G.law j l ∈ smallPolysOver (𝒮 s) (smallPolyRoots (𝒮 s) ∅) _)
    {P Q : G.Point Ω} {ξ ζ} (hP : (G.proj P).HasCoordinates ξ)
    (hQ : (G.proj Q).HasCoordinates ζ)
    (family : IsSmallFamily 𝒮 s (∅ : Set k) (range (Sum.elim ξ ζ)))
    {m : ℕ} (hm : 𝒮 (s + 40) ≤ m) {B : AddSubgroup (G.Point E)}
    (locus : ∀ b, b ∈ B ↔ (P - Q).Specializes E b) : G.IsSubgroupOfSize m B := by
  -- A law gives coordinates `z` that are small over the parameters `u`. Normalize them to `x`.
  have : CharZero Ω := Algebra.charZero_of_charZero k Ω
  obtain ⟨n, u, free, few, small⟩ := family.exists_parameters
  obtain ⟨j, o, ne_zero⟩ := (G.complete hP hQ).exists_ne_zero
  let z (l : Fin (r + 1)) : Ω := aeval (Sum.elim ξ ζ) (G.law j l)
  have has : (G.proj (P - Q)).HasCoordinates z := (G.complete hP hQ).has j o ne_zero
  have z_small (l) : z l ∈ smallPolyRoots (𝒮 (s + 20)) (algebraMap k Ω '' ∅ ∪ range u) :=
    aeval_mem_smallPolyRoots absorbs_id (law j l) image_smallPolyRoots_subset
      (range_subset_iff.1 small)
  let x (l) := z l / z o
  have x_small (l) : x l ∈ smallPolyRoots (𝒮 (s + 30)) (algebraMap k Ω '' ∅ ∪ range u) :=
    div_mem_smallPolyRoots (z_small l) (z_small o)
  -- So they are small over a transcendence basis `T` among them.
  obtain ⟨T, -, independent : AlgebraicIndependent k fun l : T ↦ x l, algebraic⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := k) x
  have x_root (l) : x l ∈ smallPolyRoots (𝒮 (s + 40)) (range fun l : T ↦ x l) := by
    simpa using mem_smallPolyRoots_of_isAlgebraic_adjoin free (by simpa using by small)
      (fun l : T ↦ x_small l) (x_small l) (algebraic l)
  replace independent : AlgebraicIndependent E fun l : T ↦ x l := independent.extendScalars E
  exact ⟨Ω, _, _, _, ‹_›, P - Q, o, x, T, has.div ne_zero,
    div_self ne_zero, independent, fun l ↦ (exceptional_optionElim_iff independent).2
      (smallPolyRoots_mono hm le_rfl (x_root l)),
    fun b ↦ (locus b).trans (Point.specializes_iff (has.div ne_zero))⟩

/-! ### The coset through a point -/

variable [CharZero E] [Algebra F E] [IsScalarTower k F E] [IsAlgClosed E]
  [Algebra.IsAlgebraic k E]

/-- **A small coset in the fibre of Ueno's fibration.** Level `s` means equations of degree and
logarithmic height at most `𝒮 s`. Let `P` be the generic point of a variety with an affine model `X`
of level `s`, let `z` be evaluation at a point `P₀` at which all functions of level `s + 3000` are
defined, and let the subtraction laws have level `s + 10`. Let `τ`, of level `s`, be a transcendence
basis of the function field of the base (`jetField`). Then `P₀` lies on a coset `Q + B` of
specializations of `P`, the subgroup satisfies `IsSubgroupOfSize m B` for `m ≥ 𝒮 (s + 50)`, and the
coordinates of `Q` are roots of size `𝒮 (s + 50)` over the values `z τ`. -/
theorem exists_isSubgroupOfSize_coset_specializes [CharZero k]
    {X : AffineModel k L (Fin (r + 1))} {z : Specialization L F}
    (tame : X.IsGenericAtLevel 𝒮 s (s + 3000) z) (hom : IsAlgHomOn k z z.domain)
    (law : ∀ j l, G.law j l ∈ smallPolysOver (𝒮 (s + 10)) (smallPolyRoots (𝒮 (s + 10)) ∅) _)
    {P : G.Point L} {o} (chart : P.InChart o X.x) {P₀ : G.Point E}
    (has₀ : (G.proj P₀).HasCoordinates (algebraMap F E ∘ z ∘ X.x))
    {D : Module.Basis (Fin X.n) L (Derivation k L L)} {p : ℕ} {τ : Fin p → P.jetField D}
    (hτ : IsTranscendenceBasis k τ) (small : range (algebraMap _ L ∘ τ) ⊆ X.smallFunctions 𝒮 s)
    {m : ℕ} (hm : 𝒮 (s + 50) ≤ m) :
    ∃ (B : AddSubgroup (G.Point E)) (Q y : _), P₀ - Q ∈ B ∧
      (∀ b ∈ B, P.Specializes k (Q + b)) ∧ G.IsSubgroupOfSize m B ∧
      (G.proj Q).HasCoordinates y ∧
      ∀ l, y l ∈ smallPolyRoots (𝒮 (s + 50))
        (algebraMap F E '' (z '' range (algebraMap _ L ∘ τ))) := by
  -- Two free copies of `P` over the base, with coordinates `ξ`, specialize to `P₀` and to a point
  -- `Q` that is small over the values of `τ`.
  let C := P.jetField D
  obtain ⟨χ, free : IsFreeFamily C χ⟩ := exists_isFreeFamily (k := C) C (Fin 2) X.fg.tower_top
  let ξ := Sum.elim (χ 0 ∘ X.x) (χ 1 ∘ X.x)
  obtain ⟨family : IsSmallFamily 𝒮 (s + 10) _ (range ξ), y,
      joint : SpecializesOver k ξ (Sum.elim (algebraMap F E ∘ z ∘ X.x) y), over_values⟩ :=
    tame.exists_point_on_fibre_mem_smallPolyRoots (E := E) hom hτ small free
  obtain ⟨_, _, over_E : SpecializesOver E ξ (Sum.elim _ y)⟩ := joint.exists_algebra
  obtain ⟨Q, has : (G.proj Q).HasCoordinates y, to_Q : (P.map (χ 1)).Specializes E Q⟩ :=
    (chart.map (χ 1)).exists_specializes (over_E.comp .inr)
  -- The locus `B` of their difference is the subgroup. It contains `P₀ - Q`, and `P` specializes to
  -- every point of `Q + B`.
  obtain ⟨B, mem_iff : ∀ b, b ∈ B ↔ (P.map (χ 0) - P.map (χ 1)).Specializes E b, stable⟩ :=
    Point.exists_addSubgroup_coset_specializes E free (P.isPrimitiveOver_jetField D)
  have has_copy (i) : (G.proj (P.map (χ i))).HasCoordinates (χ i ∘ X.x) :=
    chart.hasCoordinates.map (χ i)
  have sub_mem : P₀ - Q ∈ B :=
    (mem_iff _).2 (Point.sub_specializes_sub (has_copy 0) (has_copy 1) has₀ has over_E)
  -- The coordinates of the two copies form a small family, so their difference, the generic point
  -- of `B`, has small coordinates.
  have sized : G.IsSubgroupOfSize m B :=
    isSubgroupOfSize_of_isSmallFamily (P := P.map (χ 0)) (Q := P.map (χ 1)) law (has_copy 0)
      (has_copy 1) family hm mem_iff
  exact ⟨B, Q, y, sub_mem, stable Q to_Q, sized, has, over_values⟩

/-- **The coset through a point.** Levels are those of the standard scale `𝒮`. Let the invariant
forms of the group be closed. Let `g ≥ r + 1`, and let the coefficients of the forms, the
subtraction laws and the equations `e` of a subvariety `V` have level `g`: they are polynomials of
size `𝒮 g` over algebraic numbers of size `𝒮 g`. Let `𝒮 (g + 20) ≤ s`; making the point generic and
bounding the jets raise the level `g` by a polynomial in `r`, so not above `s`. Then an `F`-point
`P₀` of the subvariety lies on a coset `Q + B` inside it.

* For any `m ≥ 𝒮 s` the subgroup `B` satisfies `IsSubgroupOfSize m B`: it is the locus over `E` of a
  point whose affine coordinates have integer equations of size `m` over an independent subfamily.
  Size is an upper bound, so `m = 𝒮 s` is the strongest case. In `𝔾_m²`, embedded by
  `(1 : x : 1 / x : y : 1 / y)`, the subgroup `x y = 1` is the locus of `(1, u, 1 / u, 1 / u, u)`,
  which has equations of size `2` over `u`.
* The coordinates `y` of `Q` are roots of size `𝒮 s` over numbers in `F` of absolute height at most
  `𝒮 s (N + η)`, which bounds their degree and their height. Here `N` is the truncated count of the
  boundary primes of `P₀`, and `η` depends only on `𝒮 s` and on the degree and discriminant of `F`
  (`degreeDiscrError`). -/
theorem CutsOutSubvariety.exists_isSubgroupOfSize_coset [NumberField k] [NumberField F]
    {e : ι → MvPolynomial (Fin (r + 1)) k} {V : Set (G.Point E)} (cuts : G.CutsOutSubvariety e V)
    (closed : G.HasClosedForms) {g : ℕ} (r_le : r + 1 ≤ g)
    (equations : ∀ i, e i ∈ smallPolysOver (𝒮 g) (smallPolyRoots (𝒮 g) ∅) _)
    (laws : ∀ j l, G.law j l ∈ smallPolysOver (𝒮 g) (smallPolyRoots (𝒮 g) ∅) _)
    (forms : ∀ a o l, G.formCoeff a o l ∈ smallPolysOver (𝒮 g) (smallPolyRoots (𝒮 g) ∅) _)
    {P₀ : G.Point E} {x₀ : Fin (r + 1) → F}
    (has₀ : (G.proj P₀).HasCoordinates (algebraMap F E ∘ x₀)) (mem : P₀ ∈ V)
    (hs : 𝒮 (g + 20) ≤ s) {m : ℕ} (hm : 𝒮 s ≤ m) :
    ∃ (B : AddSubgroup (G.Point E)) (Q : G.Point E) (y : _), P₀ - Q ∈ B ∧ (∀ b ∈ B, Q + b ∈ V) ∧
      G.IsSubgroupOfSize m B ∧ (G.proj Q).HasCoordinates y ∧
      ∀ l, y l ∈ smallPolyRoots (𝒮 s) (algebraMap F E '' numbersOfHeightLE F
        (𝒮 s * (truncatedCount (G.boundaryPrimes x₀) + degreeDiscrError F (𝒮 s)))) := by
  -- The data are small at every level from `g` on.
  have small {τ : Type} {p : MvPolynomial τ k} (hp) {t S} (le : g ≤ t) :
      p ∈ smallPolysOver (𝒮 t) (smallPolyRoots (𝒮 t) S) τ :=
    smallPolysOver_mono (𝒮.mono le) (smallPolyRoots_mono (𝒮.mono le) (empty_subset _)) hp
  obtain ⟨o, x, inChart : P₀.InChart o (algebraMap F E ∘ x),
    primes : G.boundaryPrimes x = G.boundaryPrimes x₀, -⟩ := has₀.exists_inChart
  rw [← primes]
  -- The affine coordinates `x` are the values `z X.x` on a variety of some level `t`, with `z`
  -- generic up to a higher level: `d` levels more for the jets, and `3000` for the height bound.
  let d := 160 + 40 * (r + 1)
  have card : Nat.card (Fin (r + 1)) ≤ 𝒮.dim g := by simpa using! (by small : r + 1 ≤ 𝒮.dim g)
  obtain ⟨t, ⟨le : g ≤ t, t_le⟩, L, _, _, X, z,
      tame : X.IsGenericAtLevel 𝒮 t (t + (d + 3000)) z, rfl, hom⟩ :=
    AffineModel.exists_isGenericAtLevel_comp_eq k absorbs_id card (d + 3000) x
  rw [← add_assoc] at tame
  -- The level `t + d + 3000` is at most `g` plus a polynomial in `r`.
  have room : t + d + 3000 ≤ s := by
    grw [t_le, Nat.card_fin, ← hs]
    unfold d
    small
  -- The generic point `P` of this variety and its specializations lie in the subvariety.
  obtain ⟨P, chart : P.InChart o X.x, locus : ∀ R, P.Specializes k R → R ∈ V⟩ :=
    cuts.exists_inChart_of_isGenericAtLevel (fun i ↦ small (equations i) le) tame hom inChart mem
  -- The locus of `P` is fibred in cosets over a base with small moduli `τ`, of level `t + d`.
  obtain ⟨D, frame : P.IsDualFrame D⟩ := chart.exists_isDualFrame X.adjoin_x X.basis
  let Δ := G.boundaryRings X.x
  obtain ⟨p, τ : Fin p → P.jetField D, hτ : IsTranscendenceBasis k τ,
      moduli : X.IsAlgebraicOverTensorRatios 𝒮 (t + d) Δ (algebraMap _ L ∘ τ)⟩ :=
    frame.exists_isAlgebraicOverTensorRatios (t := t + d) chart closed tame.toIsSmallModel
      (fun a l ↦ small (forms a o l) le) (by omega)
  -- By the log tensor bound their values have height at most `h`.
  set h := 𝒮 s * (truncatedCount (G.boundaryPrimes (z ∘ X.x)) + degreeDiscrError F (𝒮 s))
  have meets : X.MeetsBoundaryOnlyAt 𝒮 (t + d) Δ z (G.boundaryPrimes (z ∘ X.x)) :=
    meetsBoundaryOnlyAt tame hom chart (by omega)
  have tame' : X.IsGenericAtLevel 𝒮 (t + d) (t + d + 3000) z := tame.mono (t.le_add_right d)
  have low : z '' range (algebraMap _ L ∘ τ) ⊆ numbersOfHeightLE F h :=
    image_subset_iff.2 <| range_subset_iff.2 <|
      tame'.absLogHeight₁_le_of_isAlgebraicOverTensorRatios absorbs_ack meets moduli
        (𝒮.mono (by omega))
  -- The fibre through `P₀` has a small coset `Q + B`, with `Q` small over these values.
  obtain ⟨B, Q, y, sub_mem, stable, sized_B, has, over_values⟩ :=
    exists_isSubgroupOfSize_coset_specializes tame' hom
      (fun j l ↦ small (laws j l) (by omega)) chart inChart.hasCoordinates hτ moduli.subset
      ((𝒮.mono (by omega)).trans hm)
  -- As `P` specializes to the points of `Q + B` (`stable`), they lie in the subvariety.
  exact ⟨B, Q, y, sub_mem, fun b hb ↦ locus _ (stable b hb), sized_B, has,
    fun l ↦ smallPolyRoots_mono (𝒮.mono (by omega)) (image_mono low) (over_values l)⟩

end Faltings.GroupWithLogForms


import Lib.Curve.PlaneModel.Small
import Lib.Curve.PlaneModel.SmallRelation
import Lib.Definable.Correspond.Basic

/-!
# Pairs of plane curves whose coefficients satisfy the same equations

This file transfers algebraic facts from a plane curve over a field `k` to one over a field `k'`, as
an isomorphism `k ≃ k'` would. In place of an isomorphism there is a finite set `A` of pairs
`(a, a') ∈ k × k'` such that the `a` and the `a'` satisfy the same integer polynomial equations up
to a bound (`SameSmallRelationsAt`). Bounds are terms of the fast growing sequence `Size.𝒮`: a
polynomial has size `𝒮 t`, or level `t`, if its degree is at most `𝒮 t` and its `ℓ¹`-norm at most `2
^ 𝒮 t`.

Take an integer polynomial `G(T, X, Y)`. Substituting the `a` or the `a'` for the variables `T`
gives two polynomials in `X`, `Y`, the components of a *polynomial over `A`*. If both define curves,
the second is called a *copy* of the first (`IsPlaneModelPair`). Likewise a rational expression in
the constants and the coordinates gives a function on each curve; the two are said to *correspond*
(`SameFunction`).

Let `k` and `k'` be algebraically closed. A curve has a copy
(`IsPlaneModel.exists_isPlaneModelPair`), because irreducibility depends only on equations of
bounded size. The coordinates of the two curves satisfy the same bounded equations
(`IsPlaneModelPair.sameSmallRelationsAt`), so linear independence passes to the copy. So do the
degrees of functions (`IsPlaneModelPair.finrank_eq_of_sameFunction`).
`Lib.Curve.Determined.Place` uses this to match the places of the two curves.

Reference: Grothendieck, EGA IV, 1966, §9; Noether, 1922; Ostrowski, Zur arithmetischen Theorie der
algebraischen Größen, 1919; cf. van den Dries, Schmidt, 1984.
-/

open IntermediateField Module MvPolynomial Set Size

variable {k K k' K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']
  {s t u : ℕ} {A A' : Set (k × k')}

variable {ξ : K × K} {ξ' : K' × K'} {f : K} {f' : K'} {ι : Type*}

/-! ### Corresponding functions -/

variable (A ξ ξ') in
/-- The pairs of `A`, as pairs of constant functions, together with the pairs of coordinates of two
plane curves; `ξ = (x, y)` are those of the first and `ξ' = (x', y')` those of the second.
Corresponding functions on the two curves are the same fraction in these: for example `a x + y` and
`a' x' + y'`, for `(a, a') ∈ A`. -/
def Curve.pairedGenerators : Set (K × K') :=
  Prod.map (algebraMap k K) (algebraMap k' K') '' A ∪ pairs ![ξ.1, ξ.2] ![ξ'.1, ξ'.2]

/-- The functions `f` and `f'` on two plane curves *correspond* at level `u`: they are the values of
one quotient of integer polynomials, of degree and logarithmic height at most `𝒮 u`, at the
constants and coordinates of the first and of the second curve. The condition is empty unless these
two families satisfy the same integer equations of size `𝒮 u` (`SameFraction`). This imitates a
function and its image under an isomorphism of curves. -/
abbrev Curve.SameFunction (A : Set (k × k')) (ξ : K × K) (ξ' : K' × K') : ℕ → K → K' → Prop :=
  SameFraction 𝒮 (pairedGenerators A ξ ξ')

/-- The first coordinates `ξ.1` and `ξ'.1` of the two curves correspond at every level. -/
@[corresponds]
theorem Curve.sameFunction_fst : SameFunction A ξ ξ' u ξ.1 ξ'.1 := .of_mem (.inr ⟨0, rfl⟩)

namespace Size.SameFraction

open Curve

/-- Corresponding constants correspond as functions on the two curves, at the same level. -/
@[corresponds]
theorem algebraMap {c : k} {c' : k'} (hc : SameFraction 𝒮 A u c c') :
    SameFunction A ξ ξ' u (algebraMap k K c) (algebraMap k' K' c') :=
  hc.map subset_union_left

/-- Corresponding functions still correspond over more pairs of constants and at a higher level. -/
theorem enlarge (hf : SameFunction A ξ ξ' u f f') (subset : A ⊆ A') (le : u ≤ t := by omega) :
    SameFunction A' ξ ξ' t f f' :=
  hf.mono (union_subset_union_left _ (image_mono subset)) le

/-- Correspondence of functions is preserved when the two curves are exchanged. -/
theorem symm (hf : SameFunction A ξ ξ' u f f') :
    SameFunction (Prod.swap ⁻¹' A) ξ' ξ u f' f := by
  simpa only [SameFunction, pairedGenerators, ← image_swap_eq_preimage_swap, image_union,
    swap_image_pairs, image_image] using! hf.swap

end Size.SameFraction

/-! ### Pairs of models -/

/-- The two components of a polynomial of level `s ≤ t` over `A` have the same monomials, so they
have the same degree in each variable. -/
theorem Size.SameSmallRelationsAt.degreeOf_map_eq (h : SameSmallRelationsAt 𝒮 A t)
    {G : MvPolynomial ι (k × k')} (hG : G ∈ smallPolysOver (𝒮 s) A ι) (i : ι)
    (le : s ≤ t := by omega) : (G.map (.snd k k')).degreeOf i = (G.map (.fst k k')).degreeOf i := by
  simp only [degreeOf_eq_sup, (h.of_le le).sameSmallRelations.support_map_eq hG]

namespace Curve

/-- A plane curve and its copy: `ξ = (x, y)` and `ξ' = (x', y')` generate the function fields
`K / k` and `K' / k'`, and their equations are the two components of one polynomial of size `𝒮 s`
over the pairs of constants `A`. The first and the second members of `A` satisfy the same integer
equations of size `𝒮 t`. The model case is a curve and its conjugate under an isomorphism
`k ≃ k'`. -/
structure IsPlaneModelPair (A : Set (k × k')) (s t : ℕ) (ξ : K × K) (ξ' : K' × K') : Prop
    extends SameSmallRelationsAt 𝒮 A t where
  /-- The equations of the two curves are the components of one polynomial of level `s` over `A`. -/
  exists_equation : ∃ G ∈ smallPolysOver (𝒮 s) A (Fin 2),
    IsPlaneModel (G.map (.fst k k')) ξ.1 ξ.2 ∧ IsPlaneModel (G.map (.snd k k')) ξ'.1 ξ'.2

/-- **A plane curve has a copy.** Size means degree and logarithm of the `ℓ¹`-norm, and `𝒮` is a
fast growing sequence of bounds. Let the equation `G` of a plane model over the algebraically closed
field `k` arise from an integer polynomial of size `𝒮 s` by substituting first members of pairs
`(a, a') ∈ A ⊆ k × k'` for some variables. If the `a` and the `a'` satisfy the same integer
equations of size `𝒮 t`, `t ≥ s + 30`, then substituting the `a'` gives the equation of a plane
model over the algebraically closed field `k'`, the copy (`IsPlaneModelPair`). The fields may have
any characteristics; `30` steps of `𝒮` suffice to test irreducibility. -/
theorem IsPlaneModel.exists_isPlaneModelPair [IsAlgClosed k] [IsAlgClosed k'] {G} {x y : K}
    (h : IsPlaneModel G x y) (hG : G ∈ smallPolysOver (𝒮 s) (Prod.fst '' A) (Fin 2))
    (alike : SameSmallRelationsAt 𝒮 A t) (le : s + 30 ≤ t := by omega) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra k' K') (_ : IsFunctionField k' K') (x' y' : K'),
      IsPlaneModelPair A s t (x, y) (x', y') := by
  -- The second equation is irreducible and has the same degree in `Y`.
  replace hG := (image_map_smallPolysOver (.fst k k')).ge hG
  obtain ⟨G, hG, rfl⟩ := hG
  obtain ⟨K', _, _, x', y', model⟩ := exists_isPlaneModel_of_irreducible
    (alike.irreducible_map_snd (by small) hG h.irreducible)
    ((alike.degreeOf_map_eq hG 1).trans_ne h.degreeOf_ne_zero)
  exact ⟨K', _, _, model.isFunctionField, x', y', alike, G, hG, h, model⟩

/-- A plane model forms a pair with itself, when each of its finitely many constants is paired with
itself. -/
theorem IsPlaneModel.isPlaneModelPair_self {G : MvPolynomial (Fin 2) k} {x y : K}
    (h : IsPlaneModel G x y) {T : Set k} (hG : G ∈ smallPolysOver (𝒮 s) T (Fin 2))
    (finite : T.Finite) :
    IsPlaneModelPair (graphOn id T) s t (x, y) (x, y) where
  toSameSmallRelationsAt :=
    ⟨absorbs_id, finite.image _, sameSmallRelations_graph_of_injective (RingHom.id k).injective T⟩
  exists_equation := by
    -- Both components of the image of `G` under the diagonal are `G`.
    let φ := (RingHom.id k).prod (.id k)
    refine ⟨G.map φ, (image_map_smallPolysOver φ).le ⟨G, hG, rfl⟩, ?_⟩
    simpa [φ, MvPolynomial.map_map, MvPolynomial.map_id] using h

namespace IsPlaneModelPair

variable (h : IsPlaneModelPair A s t ξ ξ')
include h

/-- A pair of plane models with its two curves exchanged is a pair of plane models. -/
theorem swap : IsPlaneModelPair (Prod.swap ⁻¹' A) s t ξ' ξ where
  toSameSmallRelationsAt := h.toSameSmallRelationsAt.swap
  exists_equation := by
    obtain ⟨G, hG, fst, snd⟩ := h.exists_equation
    let τ := (RingEquiv.prodComm : k × k' ≃+* k' × k).toRingHom
    refine ⟨G.map τ, image_swap_eq_preimage_swap ▸ (image_map_smallPolysOver τ).le ⟨G, hG, rfl⟩, ?_⟩
    simp only [MvPolynomial.map_map]
    exact ⟨snd, fst⟩

/-- A pair of plane models remains one if the level of its equation is raised and its constants are
enlarged to a set with the same relations at some level `t'`. -/
theorem mono {s' t' : ℕ} (subset : A ⊆ A') (alike : SameSmallRelationsAt 𝒮 A' t')
    (le : s ≤ s' := by exact le_rfl) : IsPlaneModelPair A' s' t' ξ ξ' :=
  have ⟨G, hG, models⟩ := h.exists_equation
  ⟨alike, G, smallPolysOver_mono (𝒮.mono le) subset hG, models⟩

/-- If `k'` is algebraically closed and `u + 11 ≤ t`, any at most `𝒮 u` numbers in `k` have partners
in `k'` over which the curves remain a pair, at the level `t - 11`. -/
theorem exists_union_pairs [IsAlgClosed k'] [Fintype ι] (card : Fintype.card ι ≤ 𝒮 u) (z : ι → k)
    (le : u + 11 ≤ t := by omega) : ∃ z', IsPlaneModelPair (A ∪ pairs z z') s (t - 11) ξ ξ' :=
  ((h.of_le (by omega)).exists_union_pairs (𝒮.le_size_of_level_le card (by omega)) z).imp
    fun _ ↦ h.mono subset_union_left

/-- The first curve has an equation of level `u` over the first members of `A`, for every
`u ≥ s`. -/
theorem exists_isPlaneModel (le : s ≤ u := by omega) :
    ∃ G ∈ smallPolysOver (𝒮 u) (Prod.fst '' A) (Fin 2), IsPlaneModel G ξ.1 ξ.2 := by
  obtain ⟨G, hG, fst, -⟩ := (h.mono subset_rfl h.toSameSmallRelationsAt le).exists_equation
  exact ⟨_, (image_map_smallPolysOver (.fst k k')).le ⟨G, hG, rfl⟩, fst⟩

/-- On each curve the coordinate `x` is not constant. -/
theorem transcendental : Transcendental k ξ.1 ∧ Transcendental k' ξ'.1 :=
  have ⟨_, _, fst, snd⟩ := h.exists_equation
  ⟨fst.transcendental, snd.transcendental⟩

/-- The function `x` has degree at most `𝒮 u`, for every `u ≥ s`. -/
theorem finrank_le (le : s ≤ u := by omega) : finrank k⟮ξ.1⟯ K ≤ 𝒮 u :=
  have ⟨_, hG, model⟩ := h.exists_isPlaneModel le
  model.finrank_le_totalDegree.trans (totalDegree_le_of_mem_smallPolysOver hG)

/-- If `s ≤ t`, the function `x` has the same degree on both curves. -/
theorem finrank_eq (le : s ≤ t := by omega) : finrank k'⟮ξ'.1⟯ K' = finrank k⟮ξ.1⟯ K := by
  obtain ⟨G, hG, fst, snd⟩ := h.exists_equation
  rw [fst.finrank_eq_degreeOf, snd.finrank_eq_degreeOf, h.degreeOf_map_eq hG 1]

/-- If `k` is algebraically closed, the genus of the first curve is at most `𝒮 (s + 1)`, as it is
below the square of the degree of the equation. -/
theorem genus_le [IsAlgClosed k] : genus k K ≤ 𝒮 (s + 1) := by
  obtain ⟨G, hG, model⟩ := h.exists_isPlaneModel le_rfl
  grw [model.genus_lt_totalDegree_sq, totalDegree_le_of_mem_smallPolysOver hG]
  small

/-- **The generic points satisfy the same equations.** Let `s ≤ u ≤ t - 20`. An integer polynomial
of degree and logarithmic height at most `𝒮 u` vanishes at `ξ` and the first members of `A`
if and only if it vanishes at `ξ'` and the second members. -/
theorem sameSmallRelationsAt (u : ℕ)
    (le : s ≤ u ∧ u + 20 ≤ t := by omega) : SameSmallRelationsAt 𝒮 (pairedGenerators A ξ ξ') u := by
  obtain ⟨G, hG, fst, snd⟩ := h.exists_equation
  -- The second point has a partner `w` with `w 0` transcendental.
  have constants : SameSmallRelationsAt 𝒮 A (u + 11) := h.of_le (by omega)
  obtain ⟨w, free, alike⟩ := constants.exists_algebraicIndependent_aeval_eq_zero_iff
    (y := ![ξ'.1, ξ'.2]) (e := ![0]) (by small) (by simpa using snd.transcendental)
  rw [← FinVec.etaExpand_eq w] at alike
  -- It is a generic point of the first curve, so it satisfies the same equations as `ξ`.
  have generic : IsIrreducibleEquation (G.map (.fst k k')) (w 0) (w 1) :=
    ⟨fst.irreducible, free.transcendental 0,
      (alike _ (mem_smallPolyValues_of_le hG le.1)).2 snd.aeval_eq_zero⟩
  exact ⟨h.absorbs, (h.finite.image _).union (finite_range _),
    sameSmallRelations_image_algebraMap_union_pairs.2 fun P hP ↦ by
      rw [fst.aeval_eq_zero_iff_dvd, ← generic.aeval_eq_zero_iff_dvd]
      exact alike P hP⟩

/-- Of two functions that correspond at a level `u` with `s ≤ u ≤ t - 20`, one is zero if and only
if the other is. -/
theorem eq_zero_iff (hf : SameFunction A ξ ξ' u f f')
    (le : s ≤ u ∧ u + 20 ≤ t := by omega) : f = 0 ↔ f' = 0 :=
  hf.agree_eq_zero (h.sameSmallRelationsAt u)

/-- Functions that correspond at a level `u` with `s ≤ u ≤ t - 23` satisfy the same integer
equations of size `𝒮 u`. -/
theorem sameSmallRelations_sameFunction (le : s ≤ u ∧ u + 23 ≤ t := by omega) :
    SameSmallRelations (𝒮 u) {z | SameFunction A ξ ξ' u z.1 z.2} :=
  fun _ mem ↦ h.eq_zero_iff (.of_mem_smallPolyValues_sameFraction mem)

/-- A quotient of level `r` in the coordinates and in constants that have partners in `A` has a copy
at each level `u ≥ r` with `s ≤ u ≤ t - 20`. -/
theorem exists_sameFunction {S : Set k} {r : ℕ} (subset : S ⊆ Prod.fst '' A)
    (mem : f ∈ smallFractions (𝒮 r) (planeGenerators S ξ.1 ξ.2))
    (le : r ≤ u ∧ s ≤ u ∧ u + 20 ≤ t := by omega) : ∃ f', SameFunction A ξ ξ' u f f' := by
  -- Lift the quotient to one in the paired generators.
  have paired : planeGenerators S ξ.1 ξ.2 ⊆ RingHom.fst K K' '' pairedGenerators A ξ ξ' := by
    grw [planeGenerators, subset]
    simp [pairedGenerators, image_union, image_image]
  obtain ⟨⟨_, f'⟩, lift, rfl⟩ :=
    ((h.sameSmallRelationsAt u).sameSmallRelations.image_smallFractions _).ge
    (smallFractions_mono (𝒮.mono le.1) paired mem)
  exact ⟨f', fun _ ↦ lift⟩

/-- Functions that correspond at level `u`, where `s ≤ u ≤ t - 20`, are quotients of level `u` in
the coordinates and the constants of their curves. -/
theorem mem_smallFractions (hf : SameFunction A ξ ξ' u f f')
    (le : s ≤ u ∧ u + 20 ≤ t := by omega) :
    f ∈ smallFractions (𝒮 u) (planeGenerators (Prod.fst '' A) ξ.1 ξ.2) ∧
      f' ∈ smallFractions (𝒮 u) (planeGenerators (Prod.snd '' A) ξ'.1 ξ'.2) := by
  -- Project the common quotient to its two components.
  have pair := hf (h.sameSmallRelationsAt u)
  simpa [pairedGenerators, planeGenerators, image_union, image_image] using
    And.intro (map_mem_smallFractions (.fst K K') (mapsTo_image ..) pair)
      (map_mem_smallFractions (.snd K K') (mapsTo_image ..) pair)

variable [IsAlgClosed k]

/-- **Functions of bounded degree involve few constants.** Let `k` be algebraically closed, and let
at most `𝒮 u` functions `f i` on the first curve have degree at most `𝒮 u`, where `u ≥ s`. Then the
`f i` are quotients of integer polynomials of degree and logarithmic norm at most `𝒮 (u + 10)` in
the coordinates and at most `𝒮 (u + 15)` constants. The numerals are not sharp. -/
theorem exists_forall_mem_smallFractions [Fintype ι] (card : Fintype.card ι ≤ 𝒮 u) {f : ι → K}
    (deg : ∀ i, finrank k⟮f i⟯ K ≤ 𝒮 u) (le : s ≤ u := by omega) :
    ∃ T : Finset k, T.card ≤ 𝒮 (u + 15) ∧
      ∀ i, f i ∈ smallFractions (𝒮 (u + 10)) (planeGenerators (T : Set k) ξ.1 ξ.2) := by
  obtain ⟨G, hG, model⟩ := h.exists_isPlaneModel le
  -- Write `f i = p i / q i`, with both terms of size `𝒮 (u + 10)` in `x`, `y` and all constants.
  have fraction (i) :
      f i ∈ smallFractions (𝒮 (u + 10)) (planeGenerators (univ : Set k) ξ.1 ξ.2) :=
    model.mem_smallFractions_of_finrank_le (totalDegree_le_of_mem_smallPolysOver hG) (deg i)
  choose p hp q hq q_ne eq using fraction
  -- The `p i` and `q i` are few in number, so together they involve a small set `T` of constants.
  obtain ⟨T, -, card_le, mem⟩ :=
    exists_finset_forall_mem_smallPolyValues (b := Sum.elim p q) (Sum.forall.2 ⟨hp, hq⟩)
  have few : T.card ≤ 𝒮 (u + 15) := by
    grw [card_le, Nat.card_sum, Nat.card_eq_fintype_card]
    small [h.absorbs]
  exact ⟨T, few, fun i ↦ ⟨p i, mem (.inl i), q i, mem (.inr i), q_ne i, eq i⟩⟩

/-- If `k` is algebraically closed, a function with a copy at level `u`, where `s ≤ u ≤ t - 20`, has
degree at most `𝒮 (u + 12)`. -/
theorem finrank_le_of_sameFraction (hf : SameFunction A ξ ξ' u f f')
    (le : s ≤ u ∧ u + 20 ≤ t := by omega) : finrank k⟮f⟯ K ≤ 𝒮 (u + 12) := by
  obtain ⟨G, hG, model⟩ := h.exists_isPlaneModel le.1
  grw [model.finrank_le_of_mem_smallFractions (h.mem_smallFractions hf).1,
    totalDegree_le_of_mem_smallPolysOver hG]
  small

/-- **Linear independence passes to the second curve.** Take two plane curves whose equations are
one polynomial of size `𝒮 s` (degree and logarithmic height) in two families of constants, which
satisfy the same integer equations of size `𝒮 t`. Let `k` be algebraically closed and
`s ≤ u ≤ t - 50`. Let at most `𝒮 u` functions `z i` on the first curve be linearly independent over
`k`. Then functions `z' i` on the second that are given by the same rational expressions of size
`𝒮 u` in constants and coordinates are linearly independent over `k'`. -/
theorem linearIndependent [Fintype ι] (card : Fintype.card ι ≤ 𝒮 u) {z : ι → K} {z' : ι → K'}
    (hz : ∀ i, SameFunction A ξ ξ' u (z i) (z' i))
    (indep : LinearIndependent k z) (le : s ≤ u ∧ u + 50 ≤ t := by omega) :
    LinearIndependent k' z' := by
  -- The coefficients `c'` of a relation on the copy have partners `c`. These give a relation on the
  -- first curve, so they are zero.
  rw [Fintype.linearIndependent_iff] at indep ⊢
  intro c' relation i
  obtain ⟨c, back⟩ := h.swap.exists_union_pairs card c'
  set B := Prod.swap ⁻¹' A ∪ pairs c' c
  have paired (i) : (c' i, c i) ∈ B := .inr ⟨i, rfl⟩
  have sum : SameFunction B ξ' ξ (u + 5) (∑ i, c' i • z' i) (∑ i, c i • z i) := by
    simpa only [Algebra.smul_def] using .sum (by small) fun i ↦
      .mul (.algebraMap (.of_mem (paired i))) ((hz i).symm.enlarge subset_union_left le_rfl)
  have zero : c i = 0 := indep c ((back.eq_zero_iff sum).1 relation) i
  exact (back.sameSmallRelations.eq_zero_iff (paired i)).2 zero

/-- **Degrees pass to the second curve.** Take two plane curves whose equations are one polynomial
of size `𝒮 s` (degree and logarithmic height) in two families of constants, which satisfy the same
integer equations of size `𝒮 t`. Let `k` be algebraically closed, and let one rational expression of
size `𝒮 u` in constants and coordinates give `f` on the first curve and `f'` on the second, where
`s ≤ u ≤ t - 70`. Then `[K' : k'(f')] = [K : k(f)]`. The numeral is not sharp. -/
theorem finrank_eq_of_sameFunction [IsFunctionField k K] [IsFunctionField k' K']
    (hf : SameFunction A ξ ξ' u f f') (le : s ≤ u ∧ u + 70 ≤ t := by omega) :
    finrank k'⟮f'⟯ K' = finrank k⟮f⟯ K := by
  -- The irreducible equation `H` of `x` and `f` is small over the constants of the first curve, so
  -- it is the first component of a small polynomial `G` over `A`.
  obtain ⟨E, hE, model⟩ := h.exists_isPlaneModel le.1
  obtain ⟨H, hH, fst⟩ := model.exists_small_isIrreducibleEquation hE
    (h.mem_smallFractions sameFunction_fst).1 (h.mem_smallFractions hf).1 h.transcendental.1
  have mem : H ∈ smallPolysOver (𝒮 (u + 15)) (Prod.fst '' A) (Fin 2) :=
    smallPolysOver_mono (by small) subset_rfl hH
  obtain ⟨G, hG, rfl⟩ := (image_map_smallPolysOver (.fst k k')).ge mem
  -- The second component `H'` is the irreducible equation of `x'` and `f'`, since these and the
  -- constants satisfy the same equations as their counterparts.
  let H' := G.map (.snd k k')
  have irreducible : Irreducible H' := h.irreducible_map_snd (by small) hG fst.irreducible
  have point : ∀ i, SameFunction A ξ ξ' (u + 15) (![ξ.1, f] i) (![ξ'.1, f'] i) :=
    Fin.forall_fin_two.2 ⟨sameFunction_fst, hf.of_le le_self_add⟩
  have related : SameSmallRelations (𝒮 (u + 15)) (pairedGenerators A (ξ.1, f) (ξ'.1, f')) :=
    h.sameSmallRelations_sameFunction.mono le_rfl
      (union_subset (fun _ constant ↦ .of_mem (.inl constant)) (range_subset_iff.2 point))
  have snd : IsIrreducibleEquation H' ξ'.1 f' := ⟨irreducible, h.transcendental.2,
    (sameSmallRelations_image_algebraMap_union_pairs.1 related G hG).1 fst.aeval_eq_zero⟩
  -- The degrees of `x` and `f` are the partial degrees of the equation times `[K : k(x, f)]`. The
  -- partial degrees and the degree of `x` are the same on both curves.
  have index : finrank k'⟮ξ'.1, f'⟯ K' = finrank k⟮ξ.1, f⟯ K :=
    mul_left_cancel₀ snd.degreeOf_ne_zero <| by
      rw [snd.degreeOf_mul_finrank, h.degreeOf_map_eq hG 1, fst.degreeOf_mul_finrank, h.finrank_eq]
  rw [← snd.degreeOf_zero_mul_finrank, h.degreeOf_map_eq hG 0, index,
    fst.degreeOf_zero_mul_finrank]

variable [IsAlgClosed k']

/-- **Functions of bounded degree have copies.** Let `k` and `k'` be algebraically closed. Let at
most `𝒮 u` functions `f i` have degree at most `𝒮 u`, where `s ≤ u` and `u + 51 ≤ t`. Then `A` lies
in a set `A'` of pairs of constants over which each `f i` and some function on the second curve are
the same fraction of size `𝒮 (u + 20)`. The curves form a pair over `A'` with the same equations of
size `𝒮 (t - 11)`: adding the new constants costs `11` steps of the scale. -/
theorem exists_superset_sameFraction_of_finrank_le [Fintype ι]
    (card : Fintype.card ι ≤ 𝒮 u) {f : ι → K} (deg : ∀ i, finrank k⟮f i⟯ K ≤ 𝒮 u)
    (le : s ≤ u ∧ u + 51 ≤ t := by omega) :
    ∃ A' ⊇ A, IsPlaneModelPair A' s (t - 11) ξ ξ' ∧
      ∃ f' : ι → K', ∀ i, SameFunction A' ξ ξ' (u + 20) (f i) (f' i) := by
  -- The functions are small quotients over a small set `T` of constants, which have partners.
  obtain ⟨T, few, mem⟩ := h.exists_forall_mem_smallFractions card deg
  obtain ⟨z', enlarged⟩ := h.exists_union_pairs (by simpa using few) ((↑) : T → k)
  exact ⟨_, subset_union_left, enlarged, Classical.skolem.1 fun i ↦
    enlarged.exists_sameFunction (by simp [image_union]) (mem i)⟩

/-- The case of one function: a function of degree at most `𝒮 u` has a copy over a larger set of
pairs of constants. -/
theorem exists_superset_sameFunction (deg : finrank k⟮f⟯ K ≤ 𝒮 u)
    (le : s ≤ u ∧ u + 51 ≤ t := by omega) :
    ∃ A' ⊇ A, IsPlaneModelPair A' s (t - 11) ξ ξ' ∧ ∃ f', SameFunction A' ξ ξ' (u + 20) f f' :=
  have ⟨A', subset, enlarged, f', hf⟩ :=
    h.exists_superset_sameFraction_of_finrank_le (ι := Unit) (𝒮.one_le _) fun _ ↦ deg
  ⟨A', subset, enlarged, f' (), hf ()⟩

end IsPlaneModelPair

end Curve

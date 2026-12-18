import Lib.Curve.Determined.Moduli
import New.Curves.CanonicalClass.Cover.Basic
import Lib.Height.Transfer.Close

/-!
# Freiman copies of a curve over other fields of constants

Inequalities pass from characteristic `p` to `ℂ(t)` and on to number fields by comparing a curve
with a *Freiman copy*, or *copy*, which this file defines and constructs. Let `C` be a cover over
`k` (`BranchedCover`) whose plane equation is a formula over `ℤ` in finitely many constants. A set
`G ⊆ k × k'` pairs each of these and each `b i` with a number of `k'`, its *partner*. A Freiman copy
(`IsFreimanCopy`) is a cover `C'` over `k'` given by the same formula in the partners, like the
reduction modulo a large prime.

Let `k`, `k'` be algebraically closed. Main result (`exists_isFreimanCopy`): if the constants and
their partners satisfy the same integer equations up to a large size, a copy exists, for `k'` of any
characteristic (an effective Lefschetz principle). Partners of moduli are
moduli (`IsFreimanCopy.mem_moduliOfSize`). A copy is *close* (`IsCloseFreimanCopy`) at absolute
values on `k` and `k'` if each small fraction has the same absolute value on both sides up to the
factor `exp ε`, and one of the two absolute values is trivial on the nonzero integers. It stays
close when more numbers get partners (`exists_partners`) and when `k'` is extended to `ℂ`
(`exists_baseChange`). So functions of small degree have copies (`exists_corresponds`), and points
have counterparts (`exists_isPointedPair`). Used in `Cover.Volume` and
`CanonicalClass.ChangeOfField`.
-/

open IntermediateField Module MvPolynomial Set Curve Size

namespace CanonicalClass.BranchedCover

/-! ### The two levels and the notions of the library

The level `s` bounds the formulas, which have size `𝒮 s` (glossary in `Cover.Defs`). The level `t`
bounds the equations that the partners keep. It has to be far above `s`, since a property of the
curve is decided by equations larger than its formulas: `y² = x² + a x + b` has size `2`, and in
characteristic zero it is irreducible unless `a² - 4 b`, of size `3`, vanishes. New partners keep
only smaller equations, so `t` drops by `90` when pairs are added. The hypotheses `room` ask for the
gap between `s` and `t`; the shifts only count steps of elimination and are not sharp.
* `SameSmallRelationsAt 𝒮 G t`: the first and the second members of the finite set `G` satisfy the
  same integer equations of size `𝒮 t`.
* `SameFraction 𝒮 G s z z'`: `z` is a fraction of size `𝒮 s` in the first members and `z'` the same
  fraction in the second members; the two *correspond*.
* `SameFunction G ξ ξ' s f f'`: the same for functions on two curves with the coordinates `ξ` and
  `ξ'`, which are added to `G` (`pairedGenerators`); a cover `C` has the coordinates `C.xy`.
* `IsPlaneModelPair G s t ξ ξ'`: `SameSmallRelationsAt 𝒮 G t` holds, and the two plane equations are
  one polynomial of size `𝒮 s` over `G`.
* `IsClose t ε G v v'`: fractions that correspond at level `t` have the same absolute value up to
  the factor `exp ε`. -/

variable {k K k' K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']
  {N g s t : ℕ} {G : Set (k × k')} (C : BranchedCover k K N g)
  (C' : BranchedCover k' K' N g)

variable (s t G) in
/-- The cover `C'` over `k'` is a *Freiman copy* of the cover `C` over `k`. The two sides of a set
`G` of at most `𝒮 s` pairs satisfy the same integer equations of size `𝒮 t`; the plane equations are
the same expression of size `𝒮 s` in these constants (`IsPlaneModelPair`), and the `b i` are paired.
So `G` is an analogue of a Freiman isomorphism, which keeps short additive relations. It holds
constants only. For example, let `C` be `y² = ∏ (x - b i)` with five distinct integers `b i`, and
let `G` consist of the pairs `(b i, b i mod p)`. If `p` is large, the `b i` satisfy the same
equations of size `𝒮 t` as their residues, and for large `s` the reduction modulo `p` is a copy. -/
structure IsFreimanCopy : Prop extends IsPlaneModelPair G s t C.xy C'.xy where
  /-- There are at most `𝒮 s` pairs of constants. -/
  ncard_le : G.ncard ≤ 𝒮 s
  /-- The numbers `b i` of the two covers are partners. -/
  b_mem (i) : (C.b i, C'.b i) ∈ G

/-- The cover over `k'` that is given by the equation of `C` in other constants. Let `k`, `k'` be
algebraically closed. Let the equations of `(x, y)` and of `(x', y')` be one formula of size `𝒮 s`
in the two sides of the set of pairs `G` (`IsPlaneModelPair`), and let `G` pair each `b i` with
`b' i`. If both sides satisfy the same equations of size `𝒮 t`, `t ≥ s + 700`, then genus, degree
and branch values pass from `C`, so `x'`, `y'` and the `b' i` form a cover. -/
def ofIsPlaneModelPair [IsAlgClosed k] [IsFunctionField k K] [IsAlgClosed k']
    [IsFunctionField k' K'] {x' y' : K'} {b' : Fin (N + 2) → k'}
    (h : IsPlaneModelPair G s t C.xy (x', y')) (b_mem : ∀ i, (C.b i, b' i) ∈ G)
    (room : s + 700 ≤ t := by omega) : BranchedCover k' K' N g :=
  -- The degree of `x` is small and the same on both curves, so its factorial stays invertible.
  have tame : IsTame k' x' :=
    ⟨h.finrank_eq ▸ h.factorial_ne_zero (h.finrank_le le_rfl) C.tame.out⟩
  { x := x', y := y', b := b', two_le := C.two_le, tame
    adjoin_eq_top := h.exists_equation.elim fun _ ⟨_, _, model⟩ ↦ model.adjoin_eq_top
    genus_eq := h.genus_eq.trans C.genus_eq
    isBranchSet := h.isBranchSet b_mem C.isBranchSet }

/-- **Existence of Freiman copies.** Let `k`, `k'` be algebraically closed, and let `G` be a set of
at most `𝒮 s` pairs whose sides satisfy the same integer equations of size `𝒮 t`, `t ≥ s + 1050`.
Let the equation of the cover `C` be a formula of size `𝒮 s` in a set `T` of first members, and let
the `b i` be first members too. Then the same formula in the second members defines a cover over
`k'`, of any characteristic, with its branch values among partners of the `b i`
(`IsFreimanCopy`). -/
theorem exists_isFreimanCopy [IsAlgClosed k] [IsFunctionField k K] [IsAlgClosed k'] {T : Set k}
    (model : ∃ E ∈ smallPolysOver (𝒮 s) T (Fin 2), IsPlaneModel E C.x C.y)
    (subset : range C.b ∪ T ⊆ Prod.fst '' G) (alike : SameSmallRelationsAt 𝒮 G t)
    (few : G.ncard ≤ 𝒮 s) (room : s + 1050 ≤ t := by omega) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra k' K') (_ : IsFunctionField k' K')
      (C' : BranchedCover k' K' N g), IsFreimanCopy s t G C C' := by
  -- Choose partners `b' i` and copy the plane model.
  choose b' b_mem using fun i ↦ show ∃ c, (C.b i, c) ∈ G by simpa using subset (.inl ⟨i, rfl⟩)
  obtain ⟨_, mem, model⟩ := model
  obtain ⟨K', _, _, _, x', y', h⟩ := model.exists_isPlaneModelPair
    (smallPolysOver_mono le_rfl (subset_union_right.trans subset) mem) alike
  exact ⟨K', _, _, ‹_›, C.ofIsPlaneModelPair h b_mem, h, few, b_mem⟩

namespace IsFreimanCopy

variable {C C'} (h : IsFreimanCopy s t G C C')
include h

/-- A copy stays a copy at a higher level `s'` and over a larger set of at most `𝒮 s'` pairs whose
sides have the same equations of size `𝒮 t'`. -/
theorem mono {H : Set (k × k')} {s' t' : ℕ} (subset : G ⊆ H) (few : H.ncard ≤ 𝒮 s')
    (alike : SameSmallRelationsAt 𝒮 H t') (le : s ≤ s' := by omega) : IsFreimanCopy s' t' H C C' :=
  ⟨h.toIsPlaneModelPair.mono subset alike le, few, fun i ↦ subset (h.b_mem i)⟩

/-- There are few numbers `b i`, since they are distinct and have partners in `G`. -/
theorem card_branch : N + 2 ≤ 𝒮 s := by
  have distinct : Function.Injective fun i ↦ (C.b i, C'.b i) :=
    .of_comp (f := Prod.fst) C.isBranchSet.injective
  simpa [ncard_range_of_injective distinct] using
    (ncard_le_ncard (range_subset_iff.2 h.b_mem) h.finite).trans h.ncard_le

/-- The genus is small, since the degree of the plane equation is. -/
theorem genus_le [IsAlgClosed k] [IsFunctionField k K] : g ≤ 𝒮 (s + 1) :=
  C.genus_eq.ge.trans h.toIsPlaneModelPair.genus_le

/-- **Partners of moduli are moduli.** Let `k`, `k'` be algebraically closed, and let the curve `C'`
over `k'` be given by the formulas of `C`, with each constant replaced by its partner in the set of
pairs `G` (`IsFreimanCopy`, at levels `s` and `t ≥ s + 1250` of the sequence of bounds `𝒮`). A
modulus of size `m` has an equation of degree and logarithmic height at most `m` over the
coefficients of all plane projections of the tricanonical curve (`moduliOfSize`), like the
`j`-invariant. If `(c, c') ∈ G` and `c` is a modulus of `C` of size `m ≤ 𝒮 s`, then `c'` is one of
`C'`. -/
theorem mem_moduliOfSize [IsAlgClosed k] [IsAlgClosed k'] [IsFunctionField k K]
    [IsFunctionField k' K']
    {c : k} {c' : k'} (hc : (c, c') ∈ G) {m : ℕ} (mem : c ∈ moduliOfSize k C.x m)
    (hm : m ≤ 𝒮 s) (room : s + 1250 ≤ t := by omega) : c' ∈ moduliOfSize k' C'.x m := by
  -- Take plane projections over `S'` for a basis `φ'` on the copy, and copy them back to `C`. They
  -- need only a set `T ⊆ S'` of at most `15 r ^ 2 * 2 ^ (15 r)` coefficients.
  rintro S' ⟨r, φ', i, j, basis', ne, projection'⟩
  have weight : 3 ≤ 𝒮 (s + 1) := by small
  have r_le : r ≤ 𝒮 (s + 6) := h.swap.rank_le weight basis'
  obtain ⟨T, among : (T : Set k') ⊆ S', few,
      root' : ∀ a, φ' a / φ' i ∈ smallPolyRoots (15 * r) (algebraMap k' K' '' T ∪ {φ' j / φ' i})⟩ :=
    exists_finset_forall_mem_smallPolyRoots projection'
  replace few : T.card ≤ 𝒮 (s + 1239) := few.trans (by simpa using by small [absorbs_id])
  -- The members `A' p` of `T` have partners `A p`. The `φ' a` are few functions of small degree, so
  -- they have copies `φ a` over a larger set of pairs `H`.
  let A' : T → k' := (↑)
  obtain ⟨A, back : IsPlaneModelPair (Prod.swap ⁻¹' G ∪ pairs A' A) s (t - 11) C'.xy C.xy⟩ :=
    h.swap.exists_union_pairs (by simpa using few) A'
  obtain ⟨H, subset, pair, φ, form : ∀ a, SameFunction H C'.xy C.xy (s + 26) (φ' a) (φ a)⟩ :=
    back.exists_superset_sameFraction_of_finrank_le (by small) fun a ↦
      back.finrank_le_of_mem_pluricanonical weight (basis'.mem a)
  -- Corresponding functions, such as the constants and the ratios of the forms, have the same small
  -- equations.
  let Z := {z : K' × K | SameFunction H C'.xy C.xy (s + 40) z.1 z.2}
  have related : SameSmallRelations (𝒮 (s + 40)) Z := pair.sameSmallRelations_sameFunction
  have constant (p) : (algebraMap k' K' (A' p), algebraMap k K (A p)) ∈ Z :=
    .algebraMap (.of_mem (subset (.inr ⟨p, rfl⟩)))
  have ratio (a) : (φ' a / φ' i, φ a / φ i) ∈ Z := show SameFunction .. by corresponds
  have partners : ∀ z' ∈ algebraMap k' K' '' T ∪ {φ' j / φ' i},
      ∃ z ∈ algebraMap k K '' range A ∪ {φ j / φ i}, (z', z) ∈ Z := by
    rintro _ (⟨a, ha, rfl⟩ | rfl)
    · exact ⟨_, .inl (mem_image_of_mem _ (mem_range_self _)), constant ⟨a, ha⟩⟩
    · exact ⟨_, .inr rfl, ratio j⟩
  -- So the equation of `φ' a / φ' i` passes to `φ a / φ i`, and the `φ a` have plane projections
  -- over `A`.
  have root (a) : φ a / φ i ∈ smallPolyRoots (15 * r) (algebraMap k K '' range A ∪ {φ j / φ i}) :=
    (related.mono (by small) le_rfl).mem_smallPolyRoots (ratio a) partners (root' a)
  have projection : HasPlaneProjectionsOver C.x (range A) :=
    ⟨r, φ, i, j, pair.isPluricanonicalBasis (by small) form basis', ne, root⟩
  -- The modulus `c` has an equation over `A`, which holds for `c'` over the partners `A' p` in
  -- `S'`.
  have equation : c ∈ smallPolyRoots m (range A) := mem projection
  exact (back.swap.sameSmallRelations.mono (by small) le_rfl).mem_smallPolyRoots (.inl hc)
    (forall_mem_range.2 fun p ↦ ⟨A' p, among p.2, .inr ⟨p, rfl⟩⟩) equation

end IsFreimanCopy

/-! ### Copies at close absolute values -/

/-- A *close Freiman copy*: a copy `C'` of `C` over the pairs of constants `G` (`IsFreimanCopy`),
with absolute values `v` on `k` and `v'` on `k'` that are `ε`-close (`IsClose`): corresponding
fractions of size `𝒮 t` have the same absolute value up to the factor `exp ε`, and one of `v`, `v'`
is trivial on the nonzero integers. It is the setting in which norms at a place of a number field,
or at a valuation modulo `p`, are compared with norms at a place of a function field.

For example, pair a prime `p > 2 ^ 𝒮 t` with the variable of `ℂ(T)`, and take the `p`-adic absolute
value and the place `T = 0` with `|T| = 1 / p`. The lowest coefficient of a nonzero integer
polynomial `P` of size `𝒮 t` is prime to `p`, so `|P(p)| = |P(T)|`, and each `ε > 0` serves.
Integers up to `2 ^ 𝒮 t` are fractions too; so above a smaller prime with `|p| = 1 / p` one has
`ε ≥ log p`, and at a complex place `ε ≥ 𝒮 t · log 2` (`IsClose.natCast_le`). -/
structure IsCloseFreimanCopy (s t : ℕ) (ε : ℝ) (G : Set (k × k')) (v : AbsoluteValue k ℝ)
    (v' : AbsoluteValue k' ℝ) : Prop extends IsFreimanCopy s t G C C', IsClose t ε G v v'

variable {C C'}

namespace IsCloseFreimanCopy

variable {ε : ℝ} {v : AbsoluteValue k ℝ} {v' : AbsoluteValue k' ℝ}
  (h : C.IsCloseFreimanCopy C' s t ε G v v')
include h

/-- The relation is symmetric: `C` is a close copy of `C'` over the swapped pairs. -/
theorem symm : C'.IsCloseFreimanCopy C s t ε (Prod.swap ⁻¹' G) v' v :=
  { h.swap, h.toIsClose.symm with
    ncard_le := image_swap_eq_preimage_swap ▸ (ncard_image_le h.finite).trans h.ncard_le
    b_mem := h.b_mem }

variable [IsAlgClosed k] [IsAlgClosed k']

/-- **Numbers have partners**, for `k`, `k'` algebraically closed. At most `𝒮 s'` numbers `z i` of
`k` have partners `z' i` in a larger set of pairs `H`, over which `C'` is still a close copy
(`IsCloseFreimanCopy`), at the levels `s' + 1` and `t - 90` and with the error `9 ε`. The factor `9`
and the loss of levels come from `IsClose.exists_union_pairs`; it only matters that they are
constants. -/
theorem exists_partners {ι : Type} [Fintype ι] (z : ι → k) (s' : ℕ)
    (card : Fintype.card ι ≤ 𝒮 s') (room : s ≤ s' ∧ s' + 90 < t := by omega) :
    ∃ H ⊇ G, C.IsCloseFreimanCopy C' (s' + 1) (t - 90) (9 * ε) H v v' ∧
      ∃ z' : ι → k', ∀ i, (z i, z' i) ∈ H := by
  -- There are at most `𝒮 s + 𝒮 s' ≤ 𝒮 (s' + 1)` old and new pairs, few enough to find partners.
  have count : G.ncard + Fintype.card ι ≤ 𝒮 (s' + 1) := by small [h.ncard_le]
  obtain ⟨z', close⟩ : ∃ z', IsClose (t - 90) (9 * ε) (G ∪ pairs z z') v v' :=
    h.toIsClose.exists_union_pairs (𝒮.le_size_of_level_le count (by omega)) z
  have few : (G ∪ pairs z z').ncard ≤ 𝒮 (s' + 1) := by
    grw [ncard_union_le, pairs, ncard_range_le_card, count]
  have copy : IsFreimanCopy (s' + 1) (t - 90) (G ∪ pairs z z') C C' :=
    h.mono subset_union_left few close.toSameSmallRelationsAt
  exact ⟨G ∪ pairs z z', subset_union_left, { copy, close with }, z', fun i ↦ .inr ⟨i, rfl⟩⟩

/-- **Functions of small degree have copies**, for `k`, `k'` algebraically closed. At most
`𝒮 (s + 10)` functions `f i` on `C` of degree at most `𝒮 (s + 10)` correspond to functions on `C'`
over a larger set of pairs `H`, over which `C'` is still a close copy, at the levels `s + 30` and
`t - 90` and with the error `9 ε`. -/
theorem exists_corresponds {ι : Type} [Fintype ι] (card : Fintype.card ι ≤ 𝒮 (s + 10)) {f : ι → K}
    (deg : ∀ i, finrank k⟮f i⟯ K ≤ 𝒮 (s + 10)) (room : s + 140 ≤ t := by omega) :
    ∃ H ⊇ G, C.IsCloseFreimanCopy C' (s + 30) (t - 90) (9 * ε) H v v' ∧
      ∀ i, ∃ f', SameFunction H C.xy C'.xy (s + 30) (f i) f' := by
  -- The functions are small fractions over a small set `T` of constants, which have partners.
  obtain ⟨T, few, mem⟩ := h.exists_forall_mem_smallFractions card deg
  obtain ⟨H, subset, copy, _, paired⟩ :=
    h.exists_partners ((↑) : T → k) (s + 29) (by simpa using by small)
  exact ⟨H, subset, copy,
    fun i ↦ copy.exists_sameFunction (fun a ha ↦ ⟨_, paired ⟨a, ha⟩, rfl⟩) (mem i)⟩

variable [IsFunctionField k K] [IsFunctionField k' K']

/-- **Points have counterparts**, for `k`, `k'` algebraically closed. For at most `𝒮 (s + 10)`
places `Q i` of `C` there are places `Q' i` of `C'` such that `Q i` and `Q' i` are the only poles of
two functions that correspond over a larger set of pairs `H` (`IsPointedPair`). So corresponding
functions have the same orders at `Q i` and `Q' i`, however many pairs are added later. -/
theorem exists_isPointedPair {ι : Type} [Fintype ι] (card : Fintype.card ι ≤ 𝒮 (s + 10))
    (Q : ι → Place k K) (room : s + 1300 ≤ t) :
    ∃ H ⊇ G, C.IsCloseFreimanCopy C' (s + 30) (t - 90) (9 * ε) H v v' ∧
      ∃ Q' : ι → Place k' K', ∀ i, IsPointedPair H (s + 30) (t - 90) C.xy C'.xy (Q i) (Q' i) := by
  choose f only deg using fun i ↦ h.exists_only_pole (Q i)
  obtain ⟨H, subset, copy, partner⟩ := h.exists_corresponds card fun i ↦ (deg i).trans (by small)
  choose f' same using partner
  choose Q' pointed using fun i ↦ copy.toIsPlaneModelPair.exists_isPointedPair (same i) (only i)
  exact ⟨H, subset, copy, Q', pointed⟩

omit h [IsAlgClosed k'] [IsFunctionField k' K'] in
/-- **Passing to the complex curve.** Let `k` be algebraically closed. Let `C'` be a close copy of
`C` (`IsCloseFreimanCopy`) at an absolute value that comes from an embedding of `k'` in `ℂ`, and let
`F` arise from the function field of `C'` by extending the constants to `ℂ`. The images of `x`, `y`
and the `b i` give a cover `B` over `ℂ` that is again a close copy of `C`, with the same `s`, `t`
and `ε`. Functions that correspond on `C` and `C'` still do on `C` and `B`. -/
theorem exists_baseChange [Algebra k' ℂ] {F : Type} [Field F] [Algebra ℂ F]
    [Algebra K' F] [IsFunctionField ℂ F]
    (h : C.IsCloseFreimanCopy C' s t ε G v (NumberField.place (algebraMap k' ℂ)))
    (extension : IsConstantExtension k' K' ℂ F) (room : s + 700 ≤ t := by omega) :
    ∃ (B : BranchedCover ℂ F N g) (H : Set (k × ℂ)), B.x = algebraMap K' F C'.x ∧
      B.b = algebraMap k' ℂ ∘ C'.b ∧ C.IsCloseFreimanCopy B s t ε H v
        (NormedField.toAbsoluteValue ℂ) ∧
      ∀ {u φ φ'}, SameFunction G C.xy C'.xy u φ φ' →
        SameFunction H C.xy B.xy u φ (algebraMap K' F φ') := by
  -- The image `E` of the equation stays small, so it stays irreducible.
  obtain ⟨_, _, _⟩ := extension.exists_isScalarTower
  let x := algebraMap K' F C'.x
  let y := algebraMap K' F C'.y
  let τ := (RingHom.id k).prodMap (algebraMap k' ℂ)
  let H := τ '' G
  have close : IsClose t ε H v (NormedField.toAbsoluteValue ℂ) := h.map
  obtain ⟨E₀, mem, fst, snd⟩ := h.exists_equation
  let E := E₀.map τ
  have small : E ∈ smallPolysOver (𝒮 s) H (Fin 2) :=
    (image_map_smallPolysOver τ).le ⟨_, mem, rfl⟩
  have first : IsPlaneModel (E.map (.fst k ℂ)) C.x C.y := by
    simpa only [E, MvPolynomial.map_map] using! fst
  have root : aeval ![x, y] (E.map (.snd k ℂ)) = 0 := by
    have image := congrArg (algebraMap K' F) snd.aeval_eq_zero
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap ℂ, ← FinVec.map_eq] at image
    simpa only [E, MvPolynomial.map_map, map_zero] using! image
  have irreducible : Irreducible (E.map (.snd k ℂ)) :=
    close.irreducible_map_snd (by small) small first.irreducible
  have second : IsPlaneModel (E.map (.snd k ℂ)) x y :=
    ⟨⟨irreducible, extension.transcendental C'.transcendental, root⟩,
      image_pair .. ▸ extension.adjoin_image_eq_top snd.adjoin_eq_top⟩
  have model : IsPlaneModelPair H s t C.xy (x, y) :=
    ⟨close.toSameSmallRelationsAt, E, small, first, second⟩
  have b_mem (i) : (C.b i, algebraMap k' ℂ (C'.b i)) ∈ H := ⟨_, h.b_mem i, rfl⟩
  -- Constants map to constants and coordinates to coordinates, so functions still correspond.
  have subset : Prod.map (RingHom.id K) (algebraMap K' F) ''
      pairedGenerators G C.xy C'.xy ⊆ pairedGenerators H C.xy (x, y) := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩ | ⟨i, rfl⟩, rfl⟩
    · exact .inl ⟨_, ⟨c, hc, rfl⟩, by simp [τ, Prod.map, ← IsScalarTower.algebraMap_apply]⟩
    · exact .inr ⟨i, by fin_cases i <;> rfl⟩
  have few : H.ncard ≤ 𝒮 s := (ncard_image_le h.finite).trans h.ncard_le
  exact ⟨C.ofIsPlaneModelPair model b_mem, H, rfl, rfl,
    { model, close with ncard_le := few, b_mem }, (·.map subset)⟩

end IsCloseFreimanCopy

end CanonicalClass.BranchedCover


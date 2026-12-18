import Lib.Elimination.Specialization.Bounds
import Lib.Field.Transcendence.Basis
import Lib.Valuation.Basic
import Lib.Valuation.Extension.Basic
import Lib.Valuation.Place.SpecializationExtension

/-!
# Transferring points between valued fields, with bounds

This file gives a bounded analogue of the extension step behind quantifier elimination for
algebraically closed valued fields. It transfers equations, inequations and weak inequalities of
valuations, in one direction; no formula is eliminated. Let `K`, `K'` be algebraically closed, with
valuation rings `O`, `O'`, and let `G ⊆ K × K'` be a finite set of pairs; the second entry of a pair
is the *partner* of the first. *Size* `g` means degree and logarithmic height at most `g` over given
constants, *small* means of size at most a term of a fast growing sequence `σ` that absorbs
exponentials (`σ.Absorbs id`), and a *small root* is a root of a nonzero small polynomial. The pairs
*preserve integrality* if both sides satisfy the same small equations and each small rational
expression that lies in `O` has its partner in `O'`. Any point over `K` with boundedly many
coordinates can then be added to such pairs, if one lowers the size by a constant number of steps in
`σ` (`Size.PreservesIntegrality.exists_union_pairs`). For `K' = K`, `O' = O` and boundedly many
pairs `(c, c)` the partner can be chosen among the small roots
(`Size.exists_preservesIntegrality_smallPolyRoots`). More generally, take boundedly many pairs
`(c, ψ c)` for an embedding `ψ : K → K'`, and bounds `a ∈ K`, `0 ≠ b ∈ K'` whose small powers they
respect. Then coordinates at most `|a|` have partners at most `|b|`, and the partners are small
roots over `b` and the `ψ c` (`Size.exists_preservesIntegrality_valuation_le`). A small root,
possibly zero, can replace a given bound (`Size.exists_mem_smallPolyRoots_valuation_le`).

All but the last are cases of the extension theorem of `Specialization.Bounds`. They are used in
`Specialization.Partner`, `Lib.Curve` and `New.Curves`.

Reference: Robinson, Complete Theories, 1956; Weispfenning, 1984; Kuhlmann, Lombardi, Perdry,
Dynamic computations inside the algebraic closure of a valued field, 2003, Theorems 3.1, 3.9, 3.16.
-/

open Set FunctionField

namespace Size

variable {K K' ι : Type*} [Field K] [Field K'] {σ : GrowthScale} {s t : ℕ}
  {O : ValuationSubring K} {O' : ValuationSubring K'} {G : Set (K × K')}

local notation "v" => O.valuation
local notation "v'" => O'.valuation

variable (σ G) in
/-- The pairs `G` form two finite families that have the *same small relations at level* `t`, that
is, the same relations of size `σ t`, in a scale that absorbs exponentials. This is a bounded form
of an isomorphism between the rings that the two families generate. -/
@[mk_iff]
structure SameSmallRelationsAt (t : ℕ) : Prop where
  /-- The scale absorbs exponentials: `σ s ≤ σ.dim (s + 1)`, so that `2 ^ σ s ≤ σ (s + 2)`. -/
  absorbs : σ.Absorbs id
  /-- There are finitely many pairs. -/
  finite : G.Finite
  /-- The same integer polynomials of size `σ t` vanish at the two families. -/
  sameSmallRelations : SameSmallRelations (σ t) G

theorem SameSmallRelationsAt.mono {H u} (h : SameSmallRelationsAt σ H u) (sub : G ⊆ H)
    (le : t ≤ u) :
    SameSmallRelationsAt σ G t :=
  ⟨h.absorbs, h.finite.subset sub, h.sameSmallRelations.mono (σ.mono le) sub⟩

theorem SameSmallRelationsAt.of_le {u} (h : SameSmallRelationsAt σ G u) (le : t ≤ u) :
    SameSmallRelationsAt σ G t :=
  h.mono subset_rfl le

variable (σ t O O' G) in
/-- The finitely many pairs `G` have the same small relations at level `t`, and a quotient of this
level that is integral on the first side is integral on the second. This imitates, up to size `σ t`,
the graph of a field embedding that maps `O` into `O'`. -/
structure PreservesIntegrality : Prop extends SameSmallRelationsAt σ G t where
  /-- If a quotient of size `σ t` has its first entry in `O`, then it has its second entry in
  `O'`. -/
  mem : ∀ x ∈ smallFractions (σ t) G, x.1 ∈ O → x.2 ∈ O'

/-- Pairs that preserve integrality at one level preserve it at every lower level. -/
theorem PreservesIntegrality.of_level_le (h : PreservesIntegrality σ t O O' G) (le : s ≤ t) :
    PreservesIntegrality σ s O O' G :=
  ⟨h.of_le le, fun x hx ↦ h.mem x (mem_smallFractions_of_le hx le)⟩

/-- Let `φ` and `ψ` map a ring to two fields, and let the nonzero elements of size `σ t` over a
finite family `y` be units. The pairs `(φ (y i), ψ (y i))` preserve integrality if `φ e ∈ O` implies
`ψ e ∈ O'` for the quotients `e` of size `σ t` over `y`. -/
theorem preservesIntegrality_pairs {A : Type*} [CommRing A] (φ : A →+* K) (ψ : A →+* K') [Finite ι]
    (y : ι → A) (hσ : σ.Absorbs id)
    (mem : ∀ e ∈ smallFractions (σ t) (range y), φ e ∈ O → ψ e ∈ O')
    (unit : ∀ a ∈ smallPolyValues (σ t) (range y), a ≠ 0 → IsUnit a := by simp) :
    PreservesIntegrality σ t O O' (pairs (φ ∘ y) (ψ ∘ y)) := by
  rw [show pairs (φ ∘ y) (ψ ∘ y) = φ.prod ψ '' range y from range_comp (φ.prod ψ) y]
  exact ⟨⟨hσ, (finite_range y).image _, sameSmallRelations_image_of_isUnit φ ψ unit⟩,
    image_smallFractions (φ.prod ψ) unit ▸ forall_mem_image.2 mem⟩

variable [IsAlgClosed K] [Fintype ι]

section Extension

variable [IsAlgClosed K']

open Pointwise in
/-- **Extension within bounds.** Let the two sides of a finite set of pairs `G` satisfy the same
equations of size `g = σ (t + 11)` (degree and logarithmic height), in a scale that absorbs
exponentials (`SameSmallRelationsAt`). Let `V` be a finite set of pairs `(a, b)`, `b ≠ 0`, read as
"what is at most `a` has a partner at most `b`". Let `G` respect them: `|x| ≤ |u|` implies `|x'| ≤
|u'|` for the values `(x, x')` at `G` of rational expressions of size `g` and the products `(u, u')`
of at most `g` members of `V`. Let `z` be a family of at most `σ t` numbers in `K`, and let
`s ≥ t + 10` satisfy `#G + #z ≤ σ s`. Then there are partners `z' i`, roots of size `σ (s + 21)`
(`smallPolyRoots`) over the second entries of `G` and `V`, such that `G ∪ (z, z')` preserves
integrality at size `σ t`, and `|z i| ≤ |a|` implies `|z' i| ≤ |b|` for `(a, b) ∈ V`. The offsets
come from `IsObeyedBy.exists_union_pairs`. -/
theorem SameSmallRelationsAt.exists_union_pairs_valuation_le
    (alike : SameSmallRelationsAt σ G (t + 11))
    (card : Fintype.card ι ≤ σ t) {V : Set (K × K')} (hV : V.Finite) (ne : ∀ u ∈ V, u.2 ≠ 0)
    (obeys : ∀ x ∈ Size.smallFractions (σ (t + 11)) G, ∀ k ≤ σ (t + 11), ∀ u ∈ V ^ k,
      v x.1 ≤ v u.1 → v' x.2 ≤ v' u.2)
    (le : t + 10 ≤ s) (few : G.ncard + Fintype.card ι ≤ σ s) (z : ι → K) :
    ∃ z', range z' ⊆ smallPolyRoots (σ (s + 21)) (Prod.snd '' (G ∪ V)) ∧
      PreservesIntegrality σ t O O' (G ∪ pairs z z') ∧
        ∀ i, ∀ u ∈ V, v (z i) ≤ v u.1 → v' (z' i) ≤ v' u.2 := by
  -- Take the bounds `V` with tolerance `1`: sums cost nothing, by the ultrametric inequality.
  -- Then to obey the bounds is to have the same relations and to respect `V` as in `obeys`.
  let ℬ : PartnerBounds K K' O.ValueGroup O'.ValueGroup (σ (s + 11)) :=
    { abs := v, abs' := v', bounds := V, tolerance := 1, finite := hV, ne_zero := ne
      one_le := le_rfl
      τ := 1, τ' := 1, add_le := (by simp), add_le' := (by simp), pow_mem := by simp }
  have start : ℬ.IsObeyedBy (σ (t + 11)) G := ⟨alike.sameSmallRelations, by simpa [ℬ] using obeys⟩
  obtain ⟨z', extended : ℬ.IsObeyedBy (σ t) (G ∪ pairs z z'), roots⟩ :=
    start.exists_union_pairs alike.absorbs alike.finite card le few z
  have keeps : ∀ x ∈ Size.smallFractions (σ t) (G ∪ pairs z z'),
      ∀ k ≤ σ t, ∀ u ∈ V ^ k, v x.1 ≤ v u.1 → v' x.2 ≤ v' u.2 := by
    simpa [ℬ] using extended.le
  refine ⟨z', roots, ?_, fun i u hu ↦ ?_⟩
  · -- For `k = 0` and `u = 1` this says that `|x| ≤ 1` implies `|x'| ≤ 1`, which is integrality.
    exact {
      absorbs := alike.absorbs
      finite := alike.finite.union (finite_range _)
      sameSmallRelations := extended.sameSmallRelations
      mem x hx := by simpa using keeps x hx 0 zero_le 1 }
  · -- For `k = 1` and `x = (z i, z' i)` it is the bound for `z' i`.
    have member : (z i, z' i) ∈ Size.smallFractions (σ t) (G ∪ pairs z z') :=
      mem_smallFractions_of_mem_smallPolyValues (mem_smallPolyValues_of_mem (.inr ⟨i, rfl⟩))
    exact keeps _ member 1 (σ.one_le t) u (by simpa)

/-- **Extension of pairs that preserve integrality.** Let finitely many pairs `G` preserve
integrality at size `σ (t + 11)`. Then at most `σ t` numbers `z` have partners `z'` such that `G`
and `(z, z')` preserve integrality at size `σ t`. The number of pairs does not matter. -/
theorem PreservesIntegrality.exists_union_pairs (h : PreservesIntegrality σ (t + 11) O O' G)
    (card : Fintype.card ι ≤ σ t) (z : ι → K) :
    ∃ z', PreservesIntegrality σ t O O' (G ∪ pairs z z') := by
  -- Extend within the one bound `V = {(1, 1)}`: to respect it is to preserve integrality. The
  -- level `s` only measures the size of `z'`, so take it large enough to bound the number of pairs.
  let s := t + 10 + (G.ncard + Fintype.card ι)
  have few : G.ncard + Fintype.card ι ≤ σ s := le_add_self.trans σ.strictMono.le_apply
  obtain ⟨z', -, keeps, -⟩ := h.exists_union_pairs_valuation_le card (V := {1})
    (finite_singleton 1) (ne := by simp) (obeys := fun x hx _ _ ↦ by simpa using h.mem x hx)
    le_self_add few z
  exact ⟨z', keeps⟩

end Extension

section Constants

variable (hσ : σ.Absorbs id) {S : Set K} (hS : S.Finite) (card : S.ncard + Fintype.card ι ≤ σ s)
include hσ hS card

/-- Let `σ` absorb exponentials (`hσ`). Let `ψ` embed `K` in `K'`, let `S ⊆ K` and let `z` be a
point over `K`, with `#S + #z ≤ σ s`. Let `b ≠ 0`, and let `|e| ≤ |a| ^ k` imply `|ψ e| ≤ |b| ^ k`
for `k ≤ σ (s + 11)` and for rational expressions `e` in `S` of this size (degree and logarithmic
height). Then some point `z'` over `K'` has `|z' i| ≤ |b|` whenever `|z i| ≤ |a|`, and the pairs
`(c, ψ c)`, `c ∈ S`, and `(z i, z' i)` preserve integrality at size `σ s`. The `z' i` are roots of
nonzero polynomials of size `σ (s + 31)` in `b` and `ψ S`. -/
theorem exists_preservesIntegrality_valuation_le [IsAlgClosed K'] (ψ : K →+* K') {a : K} {b : K'}
    (ne : b ≠ 0) (fits : ∀ e ∈ smallFractions (σ (s + 11)) S, ∀ k ≤ σ (s + 11),
      v e ≤ v a ^ k → v' (ψ e) ≤ v' b ^ k) (z : ι → K) :
    ∃ z', range z' ⊆ smallPolyRoots (σ (s + 31)) (insert b (ψ '' S)) ∧
      PreservesIntegrality σ s O O' (graphOn ψ S ∪ pairs z z') ∧
        ∀ i, v (z i) ≤ v a → v' (z' i) ≤ v' b := by
  have alike : SameSmallRelationsAt σ (graphOn ψ S) (s + 11) :=
    ⟨hσ, hS.image _, sameSmallRelations_graph_of_injective ψ.injective S⟩
  -- The quotients over the graph are the pairs `(e, ψ e)`, so they respect the bound `(a, b)`.
  have obeys : ∀ x ∈ smallFractions (σ (s + 11)) (graphOn ψ S), ∀ k ≤ σ (s + 11),
      v x.1 ≤ v a ^ k → v' x.2 ≤ v' b ^ k := fun x hx ↦ by
    obtain ⟨e, he, rfl⟩ := (image_smallFractions ((RingHom.id K).prod ψ)).ge hx
    exact fits e he
  have few : (graphOn ψ S).ncard + Fintype.card ι ≤ σ (s + 10) := by
    rw [ncard_graphOn]
    small
  -- The second entries of the graph and of the bound are `ψ S` and `b`.
  have constants : Prod.snd '' (graphOn ψ S ∪ {(a, b)}) = insert b (ψ '' S) := by
    simp [image_insert_eq]
  -- The claim is extension within bounds for `G = graphOn ψ S` and `V = {(a, b)}`.
  simpa only [constants, forall_mem_singleton] using alike.exists_union_pairs_valuation_le
    (by omega) (finite_singleton (a, b)) (by simpa) (by simpa using obeys) le_rfl few z

variable (O) in
/-- **Small copies.** Let `σ` absorb exponentials (`hσ`), and let `S ⊆ K` and the point `z` over `K`
have at most `σ s` members together. Then some point `z'`, made of roots of size `σ (s + 42)` over
`S`, satisfies the same equations of size `σ s` over `S` as `z`, and every quotient of that size
that is integral at `z` is integral at `z'`. -/
theorem exists_preservesIntegrality_smallPolyRoots (z : ι → K) :
    ∃ z', range z' ⊆ smallPolyRoots (σ (s + 42)) S ∧
      PreservesIntegrality σ s O O (graphOn id S ∪ pairs z z') := by
  -- Take `ψ = id` and the bounds `a = b = 1`.
  obtain ⟨z', small, keeps, -⟩ := exists_preservesIntegrality_valuation_le (O := O) (O' := O)
    hσ hS card (.id K) (a := 1) one_ne_zero (fun _ _ _ _ ↦ id) z
  replace small : range z' ⊆ smallPolyRoots (σ (s + 31)) (insert 1 S) := by simpa using small
  -- The constant `1` is itself a small root over `S`; to remove it costs ten levels.
  have root (y) (hy : y ∈ range z') : y ∈ smallPolyRoots (σ (s + 31 + 10)) S :=
    mem_smallPolyRoots_insert_trans (small hy) one_mem_smallPolyRoots
  exact ⟨z', fun y hy ↦ mem_smallPolyRoots_of_le (root y hy) (by omega), keeps⟩

end Constants

variable (O) in
/-- **A small root that can replace a given bound.** Let `S ⊆ K` be finite and `a ∈ K`. Some root
`b` of a nonzero polynomial of size `σ (s + 1)` (degree and logarithmic height) over `S` has
`|b| ≤ |a|`, and `|e| ≤ |a| ^ k` implies `|e| ≤ |b| ^ k` for `k ≤ σ s` and for rational
expressions `e` in `S` of size `σ s`. The number `b` may be zero. -/
theorem exists_mem_smallPolyRoots_valuation_le {S : Set K} (hS : S.Finite) (a : K) :
    ∃ b ∈ smallPolyRoots (σ (s + 1)) S, v b ≤ v a ∧
      ∀ e ∈ smallFractions (σ s) S, ∀ k ≤ σ s, v e ≤ v a ^ k → v e ≤ v b ^ k := by
  -- Take the largest small root with `|b| ≤ |a|`.
  obtain ⟨b, ⟨small, b_le⟩, largest⟩ :=
    exists_max_image {y ∈ smallPolyRoots (σ (s + 1)) S | v y ≤ v a}
    v ((finite_smallPolyRoots hS).sep _) ⟨0, zero_mem_smallPolyRoots, by simp⟩
  refine ⟨b, small, b_le, fun e he k hk le ↦ ?_⟩
  obtain rfl | pos := k.eq_zero_or_pos
  · simpa using le
  -- A radical `y` of a small quotient `p / q` is a root of `q X ^ k - p`.
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq e pos
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := he
  have root : y ∈ smallPolyRoots (σ (s + 1)) S :=
    mem_smallPolyRoots_of_mul_pow_mem k hq unit.ne_zero hp (by small)
  simp only [map_pow, pow_le_pow_iff_left₀ zero_le zero_le pos.ne'] at le ⊢
  exact largest y ⟨root, le⟩

end Size

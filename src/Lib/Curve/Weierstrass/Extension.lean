import Lib.Curve.Extension.Isomorphism
import Lib.Curve.Weierstrass.Form

/-!
# Weierstrass forms and extension of the constants

This file shows that Weierstrass forms are preserved by isomorphisms and by extension of the field
of constants. Let `L / K` and `L' / K'` be function fields over perfect fields, with rational places
`x` and `x'` (the centres), and let `φ : L → L'` be an embedding over `e : K → K'`. The pointed
curves `D` and `D'` add `n` marked places to each centre. A Weierstrass form (`IsWeierstrassForm`)
is a list of functions `f k = t ^ (-k) + ⋯` with poles only at the centre, where `t` is a
uniformiser; its coordinates are the coefficients of their equations and their values at the marks.

Suppose that the genera agree and that `x'` is unramified and the only place above `x`
(`Place.IsExtension`). Then each pole order at `x` is one at `x'`, and both places have as many gaps
as the genus, so the pole orders are the same (`Place.IsExtension.poleOrders_eq`). If the same holds
for each mark and the mark below it, then `φ` maps forms to forms
(`Pointed.IsExtension.isWeierstrassForm`). Such extensions occur in `Lib.Curve.Weierstrass.Normal`,
`Lib.Curve.Pointed.Expansion` and `Lib.Curve.Pointed.Splitting`.
-/

open LaurentSeries PointedCurve

namespace Curve

variable {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L'] [Algebra K L]
    [Algebra K' L'] {g n k : ℕ}
  {x : Place K L} {x' : Place K' L'} {D : Pointed K L n} {D' : Pointed K' L' n} {e : K →+* K'}
  {φ : L →+* L'} {t a : L}

namespace Place

variable (x x' e φ) in
/-- The embedding `φ : L → L'` of function fields lies over `e : K → K'` and preserves the genus,
and `x'` is unramified and the only place above `x`. The examples are isomorphisms
(`IsExtension.of_algEquiv`) and constant field extensions at a rational place
(`IsExtension.of_isConstantExtension`). -/
structure IsExtension : Prop where
  /-- The embedding `φ` restricts to `e` on the constants. -/
  commutes (c : K) : φ (algebraMap K L c) = algebraMap K' L' (e c)
  /-- The place `x'` lies above `x` and is unramified. -/
  centre (a : L) : x'.1 (φ a) = x.1 a
  /-- No other place lies above `x`. -/
  unique (Q : Place K' L') : (Q.1.comap φ).IsEquiv x.1 → Q = x'
  genus_eq : genus K' L' = genus K L

theorem IsExtension.ord_map (h : x.IsExtension x' e φ) : x'.ord (φ a) = x.ord a :=
  x'.1.ord_congr (h.centre a)

/-- Functions with poles only at `x` have poles only at `x'`, since each pole lies above `x`. -/
theorem IsExtension.regular [IsFunctionField K L] (h : x.IsExtension x' e φ) :
    ∀ a ∈ x.affineRing, φ a ∈ x'.affineRing := by
  intro a ha Q ne
  have constants : (Q.ring.comap φ).IsOver K := fun c ↦ by simp [h.commutes, Q.algebraMap_mem_ring]
  exact not_lt.1 fun pole ↦ ne (h.unique Q (isEquiv_comap_of_pole constants ha pole))

/-- If `a` has the value `c` at `x`, then `φ a` has the value `e c` at `x'`. -/
theorem IsExtension.mem_fibre (h : x.IsExtension x' e φ) {c : K} (ha : x ∈ fibre K a c) :
    x' ∈ fibre K' (φ a) (e c) := by
  rwa [Curve.mem_fibre, ← h.commutes, ← map_sub, h.centre]

/-- The image of a function `t ^ (-k) + ⋯` with no pole off `x` is `(φ t) ^ (-k) + ⋯` with no pole
off `x'`. -/
theorem IsExtension.isMonic [IsFunctionField K L] (h : x.IsExtension x' e φ)
    (ha : x.IsMonic t k a) : x'.IsMonic (φ t) k (φ a) :=
  ⟨h.ord_map.trans ha.ord_eq, h.regular a ha.regular, by simpa using h.mem_fibre ha.leading⟩

/-- An isomorphism over `K` that takes `x` to `x'` is a trivial extension of the constants. -/
theorem IsExtension.of_algEquiv [IsFunctionField K L] [Algebra K L']
    {x' : Place K L'} {φ : L ≃ₐ[K] L'} (centre : ∀ a, x'.1 (φ a) = x.1 a) :
    x.IsExtension x' (.id K) φ := by
  refine ⟨φ.commutes, centre, fun Q above ↦ eq_of_ring_le ?_, genus_congr φ⟩
  -- If `φ a` is regular at `Q`, then `a` is regular at `x`, so `φ a` is regular at `x'`.
  exact φ.surjective.forall.2 fun a ha ↦ (centre a).trans_le (above.le_one_iff_le_one.1 ha)

/-- **One equation, one curve.** Over a perfect field `K`, let `y`, `f` on one curve and `y'`, `f'`
on another have poles only at `x` and `x'`, of coprime positive orders `q` and `k`, with
`y = t ^ (-q) + ⋯`, `f = t ^ (-k) + ⋯` and likewise for `t'`. Let them satisfy the same equation
with the coefficients `c` (`IsWeierstrassPair`). Then the curves are isomorphic, by a map that takes
`x`, `y` to `x'`, `y'`, and the uniformiser `t` to `t' + ⋯`. -/
theorem IsWeierstrassPair.exists_algEquiv [PerfectField K] [IsFunctionField K L] [Algebra K L']
    [IsFunctionField K L'] {x' : Place K L'} {q k : ℕ} {c : Weierstrass.Term q k → K}
    {y f : L} {t' y' f' : L'}
    (h : x.IsWeierstrassPair t y f c) (h' : x'.IsWeierstrassPair t' y' f' c) : ∃ φ : L ≃ₐ[K] L',
      x.IsExtension x' (.id K) φ ∧ x'.IsTangent (φ t) t' ∧ φ y = y' := by
  -- The embedding is onto, as `y'` and `f'` generate.
  obtain ⟨ι, rfl, rfl⟩ :=
    h.isMonicPlaneModel.exists_algHom h'.isMonicPlaneModel.toIsIrreducibleEquation
  have onto : ι.fieldRange = ⊤ := eq_top_mono (IntermediateField.adjoin_le_iff.2
    (Set.pair_subset ⟨y, rfl⟩ ⟨f, rfl⟩)) h'.isMonicPlaneModel.adjoin_eq_top
  let φ := AlgEquiv.ofBijective ι ⟨ι.injective, AlgHom.fieldRange_eq_top.1 onto⟩
  -- An expansion at `x'` along `t'` takes `y'` and `f'` to monic poles. So composed with `ι` it is
  -- an expansion at `x` along `t`.
  have outer := isExpansionAlong_expansion h'.deg_eq h'.ord_eq
  have ⟨fst, snd, _⟩ := h'.series outer
  have inner := h.isExpansionAlong (ι := .comp _ ι) fst snd
  have centre (a) : x'.1 (ι a) = x.1 a :=
    (outer.valuation_map _).symm.trans (inner.valuation_map a)
  exact ⟨φ, .of_algEquiv centre, (outer.isTangent_iff.2 inner.startsWith).symm, rfl⟩

variable [IsFunctionField K L] [PerfectField K] [IsFunctionField K' L'] (hx : x.deg = 1)
  (hx' : x'.deg = 1)
include hx hx'

open scoped IntermediateField in
/-- In a constant field extension that keeps the genus (`IsConstantExtension.genus_eq`), a rational
place `x'` above a rational place `x` satisfies `IsExtension`: it is the only place above `x`, and
it is unramified. -/
theorem IsExtension.of_isConstantExtension [Algebra K K'] (h : IsConstantExtension K L K' L' φ)
    (genus_eq : genus K' L' = genus K L) (above : (x'.1.comap φ).IsEquiv x.1) :
    x.IsExtension x' (algebraMap K K') φ := by
  -- Let `y`, with a pole of order `q` at `x`, and `f` solve a Weierstrass equation. They generate
  -- `L'` as well, so there `y` has at most `q` poles.
  obtain ⟨q, k, y, f, c, pair⟩ := exists_isWeierstrassPair hx x.ord_uniformizer
  have top : K'⟮φ y, φ f⟯ = ⊤ :=
    Set.image_pair .. ▸ h.adjoin_image_eq_top pair.isMonicPlaneModel.adjoin_eq_top
  have degree : Module.finrank K'⟮φ y⟯ L' ≤ q :=
    ((pair.isRoot.map h.commutes).finrank_le pair.pos_fst top).2
  -- So its pole at `x'` has no higher order than that at `x`, and `x'` is unramified.
  have pole : x.ord y = -q := x.ord_eq_neg_of_valuation_eq_exp pair.isMonic_fst.valuation_eq
  have le : -q ≤ x'.ord (φ y) := by grw [← degree, ← x'.abs_ord_le_finrank, neg_abs_le]
  have unramified : x.1 = x'.1.comap φ := above.symm.eq_of_ord_neg x.ord_uniformizer
    (pole.trans_lt (by simp [pair.pos_fst])) (pole.trans_le le)
  have centre (a) : x'.1 (φ a) = x.1 a := congr($unramified.symm a)
  -- This pole uses up the degree. A place `Q` above `x` is a pole of `y`, so it is `x'`.
  have regular : φ y ∈ x'.affineRing :=
    x'.mem_affineRing_of_finrank_le hx' ((x'.1.ord_congr (centre y)).trans pole).le degree
  refine ⟨h.commutes, centre, fun Q hQ ↦ by_contra fun ne ↦ ?_, genus_eq⟩
  have finite : x.1 y ≤ 1 := hQ.le_one_iff_le_one.1 (regular Q ne)
  exact (pair.isMonic_fst.one_lt_valuation pair.pos_fst).not_ge finite

variable [PerfectField K']

/-- Let `x` and `x'` be rational places of function fields of the same genus `g`. If each pole order
at `x` is one at `x'`, then the two sets of pole orders are equal, since both have `g` gaps. -/
theorem poleOrders_eq_of_subset (genus_eq : genus K' L' = genus K L)
    (subset : x.poleOrders ⊆ x'.poleOrders) : x'.poleOrders = x.poleOrders :=
  have gaps := encard_compl_poleOrders hx'
  compl_injective <| (Set.finite_of_encard_eq_coe gaps).eq_of_subset_of_encard_le
    (Set.compl_subset_compl.2 subset) (by rw [gaps, encard_compl_poleOrders hx, genus_eq])

/-- An extension of the constants does not change the Weierstrass semigroup of a rational place. -/
theorem IsExtension.poleOrders_eq (h : x.IsExtension x' e φ) : x'.poleOrders = x.poleOrders :=
  poleOrders_eq_of_subset hx hx' h.genus_eq fun _ ⟨a, ha, pole⟩ ↦
    ⟨φ a, h.regular a ha, (h.centre a).trans pole⟩

/-- Each pole order at `x'` is the order of a monic function that comes from `L`. -/
theorem IsExtension.exists_isMonic (h : x.IsExtension x' e φ) (ht : x.ord t = 1)
    (hk : k ∈ x'.poleOrders) : ∃ a : x.affineRing, x'.IsMonic (φ t) k (φ a) :=
  have ⟨a, monic⟩ := Place.exists_isMonic hx ht ((h.poleOrders_eq hx hx').le hk)
  ⟨⟨a, monic.regular⟩, h.isMonic monic⟩

end Place

namespace Pointed

variable (D D' e φ) in
/-- The pointed curve `D'` arises from `D` by the extension `e` of the constants, with the embedding
`φ` of function fields: the centres satisfy `Place.IsExtension`, and the marks correspond. -/
structure IsExtension : Prop extends D.centre.IsExtension D'.centre e φ where
  /-- Each mark of `D'` is unramified and the only place above the corresponding mark of `D`. -/
  marked (i : Fin n) : (D.marked i).IsExtension (D'.marked i) e φ

variable [IsFunctionField K L] [PerfectField K] [IsFunctionField K' L'] [PerfectField K']

namespace IsExtension

variable (h : D.IsExtension D' e φ) {f : ℕ → L} {z : WeierstrassCoord g n → K}
include h

/-- An extension of the constants maps a Weierstrass form to a Weierstrass form, whose coordinates
are the images of the given ones. -/
theorem isWeierstrassForm (form : D.IsWeierstrassForm t f z) :
    D'.IsWeierstrassForm (φ t) (φ ∘ f) (e ∘ z) :=
  have same := h.poleOrders_eq D.deg_centre D'.deg_centre
  { genus_eq := h.genus_eq.trans form.genus_eq
    two_le := form.two_le
    weightMultiple_ne_zero := by simpa using (map_ne_zero e).2 form.weightMultiple_ne_zero
    monic k hk mem := h.isMonic (form.monic k hk (same.le mem))
    isRoot k mem := (form.isRoot k (same.le mem)).map h.commutes
    mem_fibre k i mem := (h.marked i).mem_fibre (form.mem_fibre k i (same.le mem))
    eq_zero := by simpa [same] using form.eq_zero }

/-- An extension of the constants maps a normal form to a normal form. -/
theorem isNormalForm (normal : D.IsNormalForm t z) : D'.IsNormalForm (φ t) (e ∘ z) :=
  have ⟨_, form⟩ := normal.exists_form
  normal.of_isWeierstrassForm (h.isWeierstrassForm form)
    (h.poleOrders_eq D.deg_centre D'.deg_centre) (by simp)

end IsExtension

/-- Let `D` and `D'` be pointed curves of genus `g`. If each pole order `0 < k ≤ baseOrder g` of `D`
is one of `D'`, then both curves have the same gaps. -/
theorem IsOfGenus.poleOrders_eq (h : D.IsOfGenus g) (h' : D'.IsOfGenus g)
    (subset : ∀ k ∈ Set.Ioc 0 (baseOrder g), k ∈ D.centre.poleOrders → k ∈ D'.centre.poleOrders) :
    D'.centre.poleOrders = D.centre.poleOrders := by
  refine Place.poleOrders_eq_of_subset D.deg_centre D'.deg_centre
    (h'.genus_eq.trans h.genus_eq.symm) fun k pole ↦ ?_
  -- Neither `0` nor a number from `2 g` on is a gap.
  obtain rfl | order | large : k = 0 ∨ k ∈ Set.Ioc 0 (baseOrder g) ∨ 2 * g ≤ k := by
    grind [lt_baseOrder g]
  · exact Place.zero_mem_poleOrders
  · exact subset k order pole
  · exact h'.mem_poleOrders large

end Pointed

end Curve

namespace PointedCurve

open Curve

/-- A pointed curve over the field `L`, together with a uniformiser at its centre and a normal form
whose coordinates are `x`. It witnesses that the vector `x` comes from a curve. -/
structure CurveOf {L : Type} [Field L] {g n : ℕ} (x : WeierstrassCoord g n → L) : Type 1 where
  /-- The function field. -/
  F : Type
  [field : Field F]
  [algebra : Algebra L F]
  [isFunctionField : IsFunctionField L F]
  /-- The centre and the marks. -/
  D : Pointed L F n
  /-- The uniformiser at the centre. -/
  t : F
  /-- The normal form for `t` has the coordinates `x`. -/
  isNormalForm : D.IsNormalForm t x

attribute [instance] CurveOf.field CurveOf.algebra CurveOf.isFunctionField

end PointedCurve

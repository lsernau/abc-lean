import Definitions.Curve.Pair
import Lib.Curve.Scheme.BaseChange
import Lib.Curve.Weierstrass.Extension

/-!
# Splitting a reduced divisor on a pointed curve

This file extends the base field of a curve until the points of a given divisor become rational. A
*pair* (`Pair`) is a smooth proper curve over a field `F`, here of characteristic zero, with a
rational point and a reduced divisor `Δ` that avoids the point. A *splitting* over an extension `E`
(`Pair.Split`) is a base change of the curve to `E`, with the point above the given one and a list
of `n` distinct rational points that make up the preimage of `Δ`.

In every splitting `n` is the degree of `Δ` (`Split.eq_degree`). A pair splits over each
algebraically closed extension (`Pair.nonempty_split`), and a pair over a number field splits over a
finite extension (`Pair.exists_numberField_split`). For the `E`-points of `Δ` are the
embeddings of its residue fields in `E`, and these are as many as the degree if `E` is large enough
(`Pair.exists_encard_points_eq_of_splits`). A splitting over `Ω ⊇ E` is a base change of each base
change of the curve to `E` (`Split.exists_isBaseChange`). In `New.Curves.SharpMordell` a splitting
is used to treat a pair as a function field with marked rational places (`Split.pointed`).
-/

open AlgebraicGeometry CategoryTheory CommRingCat Function
open IsLocalRing (closedPoint)

noncomputable section

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}

namespace SmoothCurve

/-- A curve with a rational point `x` and distinct rational points `y i` other than `x`, as a
function field with places (`Curve.Pointed`): the distinguished place is that of `x`, and the marked
places are those of the `y i`. -/
def Point.pointed {C : SmoothCurve F} (x : C.Point) {y : Fin n → C.Point}
    (ne : ∀ i, y i ≠ x) (distinct : y.Injective) : Curve.Pointed F C.field n where
  centre := x.place
  marked i := (y i).place
  deg_centre := x.deg_place
  deg_marked i := (y i).deg_place
  marked_ne i := Point.place_injective.ne (ne i)
  injective := Point.place_injective.comp distinct

/-- Let a rational point `x'` of a base change lie above the rational point `x`. Then the embedding
of the function fields preserves the genus, and the place of `x'` is unramified and is the only
place above that of `x` (`Curve.Place.IsExtension`). -/
theorem IsBaseChange.isExtension [CharZero F] {C : SmoothCurve F} {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} (hp : IsBaseChange p) {x : C.Point} {x' : C'.Point}
    (hx : p x'.centre = x.centre) :
    x.place.IsExtension x'.place (algebraMap F E) hp.fieldMap := by
  -- The function field of `C'` is the constant field extension of that of `C`. So it is enough that
  -- the place of `x'` lies above that of `x`, that is, that the same functions are regular at both.
  have constant := hp.isConstantExtension
  have regular_iff (f : C.field) : x'.place.1 (hp.fieldMap f) ≤ 1 ↔ x.place.1 f ≤ 1 := by
    rw [← x'.mem_localRing_centre, hp.fieldMap_mem_localRing_iff, hx, x.mem_localRing_centre]
  exact .of_isConstantExtension x.deg_place x'.deg_place constant constant.genus_eq
    (Valuation.isEquiv_iff_val_le_one.2 (regular_iff _))

namespace Pair

/-- A base change of a pair to a field `E` over which the divisor consists of `n` rational points,
with a numbering of these points. -/
structure Split (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  /-- The curve over `E`. -/
  C : SmoothCurve E
  /-- The projection to the curve over `F`. -/
  p : C.X ⟶ P.C.X
  /-- The point above the rational point of the pair. -/
  x : C.Point
  /-- The points above the divisor. -/
  y : Fin n → C.Point
  change : IsBaseChange p
  point : p x.centre = P.x.centre
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j ↦ (y j).centre

/-- The divisor of a pair is a finite set of closed points, so it is closed. -/
theorem isClosed (P : Pair F) : IsClosed (P.Δ : Set P.C.X) :=
  Set.biUnion_of_singleton (P.Δ : Set P.C.X) ▸ P.Δ.finite_toSet.isClosed_biUnion P.closed

/-- The residue field of a point of the divisor is finite over `F`, since the point is closed. -/
instance (P : Pair F) (c : P.Δ) : Module.Finite F (P.C.X.residueField c) :=
  finite_residueField (P.closed c c.2)

/-- The degree of the divisor is the sum of the degrees of the residue fields of its points. -/
theorem degree_eq_sum (P : Pair F) :
    P.degree = ∑ c : P.Δ, Module.finrank F (P.C.X.residueField c) := by
  simp [degree, Scheme.Hom.residueDegree_eq_finrank, ← P.Δ.sum_attach]

variable (P : Pair F) (E) in
/-- The set `Δ(E)` of the `E`-valued points of the divisor of a pair: the morphisms from `Spec E` to
the curve over `F` whose image lies in `Δ`. -/
def points : Set (Spec (.of E) ⟶ P.C.X) :=
  {q | P.C.IsPointOver E q ∧ q (closedPoint E) ∈ P.Δ}

/-- **The degree is the number of points.** There is a polynomial `q` over `F` such that, over every
extension `E` in which `q` splits, the number of `E`-valued points of the divisor is its degree. -/
theorem exists_encard_points_eq_of_splits [CharZero F] (P : Pair F) : ∃ q : Polynomial F,
    ∀ (E : Type) [Field E] [Algebra F E], (q.map (algebraMap F E)).Splits →
      (P.points E).encard = P.degree := by
  -- Multiply the minimal polynomials of generators of the residue fields `κ c`.
  let κ (c : P.Δ) := P.C.X.residueField c
  let b (c) := Field.powerBasisOfFiniteOfSeparable F (κ c)
  refine ⟨∏ c, minpoly F (b c).gen, fun E _ _ splits ↦ ?_⟩
  -- Each `κ c` has as many embeddings in `E` as its degree.
  rw [Polynomial.map_prod, Polynomial.splits_prod_iff
    (by simp [minpoly.ne_zero_of_finite])] at splits
  have card_eq (c : P.Δ) : Nat.card (κ c →ₐ[F] E) = Module.finrank F (κ c) := by
    rw [AlgHom.natCard_of_powerBasis (b c) (Algebra.IsSeparable.isSeparable ..)
      (splits c (by simp)), (b c).finrank]
  -- These embeddings are the points.
  let point (φ : Σ c, κ c →ₐ[F] E) :=
    Spec.map (ofHom φ.2.toRingHom) ≫ P.C.X.fromSpecResidueField φ.1
  have image_eq (φ) : point φ (closedPoint _) = φ.1 := P.C.X.fromSpecResidueField_apply φ.1 _
  have injective : Injective point := fun ⟨c, φ⟩ ⟨c', φ'⟩ eq ↦ by
    obtain rfl : c = c' := Subtype.ext (by simpa only [image_eq] using congr($eq (closedPoint _)))
    rw [cancel_mono, Spec.map_inj] at eq
    exact congrArg _ (AlgHom.ext fun a ↦ congr($eq a))
  have range_eq : Set.range point = P.points E := by
    refine subset_antisymm (Set.range_subset_iff.2 fun φ ↦ ⟨?_, image_eq φ ▸ φ.1.2⟩) fun q
      ⟨hq, mem⟩ ↦ ?_
    · simp [IsPointOver, point, isPointOver_fromSpecResidueField, ← Spec.map_comp, ← ofHom_comp]
    -- A point `q` factors through the residue field at its image, so by a map over `F`.
    obtain ⟨φ, eq⟩ : ∃ φ, point ⟨⟨_, mem⟩, φ⟩ = q :=
      exists_algHom_comp_eq (A := κ ⟨_, mem⟩) (isPointOver_fromSpecResidueField _) hq
        ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField E _ q⟩
    exact ⟨_, eq⟩
  rw [← range_eq, injective.encard_range, degree_eq_sum, ENat.card_eq_coe_natCard, Nat.card_sigma]
  simp only [card_eq, κ]

/-- Over an algebraically closed field the number of points of the divisor is its degree. -/
theorem encard_points [CharZero F] [IsAlgClosed E] {P : Pair F} :
    (P.points E).encard = P.degree :=
  P.exists_encard_points_eq_of_splits.choose_spec E (IsAlgClosed.splits _)

variable {P : Pair F}

/-- In a splitting, the points above the divisor differ from the distinguished point. -/
theorem Split.ne (σ : P.Split E n) (i : Fin n) : σ.y i ≠ σ.x :=
  fun eq ↦ P.off (σ.point ▸ σ.divisor.ge ⟨i, congrArg Point.centre eq⟩)

/-- For a base change over which the divisor of a pair consists of rational points (`Pair.Split`),
the function field with its places (`Curve.Pointed`): the distinguished place lies above the base
point of the pair, and the marked places lie above the divisor. -/
def Split.pointed (σ : P.Split E n) : Curve.Pointed E σ.C.field n :=
  σ.x.pointed σ.ne σ.injective

variable [CharZero F]

/-- A splitting with `2 g + n ≥ 2` satisfies the standing hypotheses for Weierstrass forms
(`IsOfGenus`), with the genus `g` of the curve of the pair. -/
theorem Split.isOfGenus (σ : P.Split E n) (two_le : 2 ≤ 2 * P.C.genus + n) :
    σ.pointed.IsOfGenus P.C.genus :=
  have := Algebra.charZero_of_charZero F E
  ⟨σ.change.genus_eq, two_le, PointedCurve.weightMultiple_ne_zero _⟩

variable {C' : SmoothCurve E} {p : C'.X ⟶ P.C.X} (hp : IsBaseChange p)
include hp

omit [CharZero F] in
/-- The projection maps the rational points of the base change that lie above the divisor
bijectively onto the `E`-valued points of the divisor. -/
theorem bijOn_points :
    Set.BijOn (fun y : C'.Point ↦ y.1 ≫ p) {y | p y.centre ∈ P.Δ} (P.points E) := by
  simpa using! hp.bijOn_comp.inter_mapsTo
    (Set.mapsTo_preimage _ {r : Spec (.of E) ⟶ _ | r (closedPoint E) ∈ P.Δ}) Set.inter_subset_right

/-- In a base change of the curve, `n` distinct rational points above the divisor make up its whole
preimage if and only if `n` is the degree of the divisor. -/
theorem preimage_eq_range_iff {y : Fin n → C'.Point} (hy : y.Injective)
    (mem : ∀ i, p (y i).centre ∈ P.Δ) :
    p ⁻¹' P.Δ = Set.range (fun i ↦ (y i).centre) ↔ n = P.degree := by
  -- Change the base once more, to an algebraic closure of `E`. There the set `T` of the rational
  -- points above the divisor has `P.degree` members, and `n` of them are the lifts of the `y i`.
  obtain ⟨C'', q, hq⟩ := C'.exists_isBaseChange (AlgebraicClosure E)
  obtain ⟨up, above, injective, lift⟩ := hq.exists_point_above
  let T := {z : C''.Point | (q ≫ p) z.centre ∈ P.Δ}
  have card : T.encard = P.degree :=
    (Set.encard_congr (bijOn_points (hq.comp hp)).equiv).trans encard_points
  have subset : Set.range (up ∘ y) ⊆ T :=
    Set.range_subset_iff.2 fun i ↦ by simpa [T, above] using mem i
  calc _ ↔ (q ≫ p) ⁻¹' P.Δ = Set.range fun i ↦ (up (y i)).centre := by
        rw [← lift y, ← hq.surjective.preimage_injective.eq_iff]
        rfl
    _ ↔ T = Set.range (up ∘ y) := eq_range_centre_iff (P.isClosed.preimage (q ≫ p).continuous)
    _ ↔ (Set.range (up ∘ y)).encard = T.encard :=
        ⟨fun eq ↦ by rw [eq],
          fun eq ↦ ((Set.finite_range _).eq_of_subset_of_encard_le subset eq.ge).symm⟩
    _ ↔ n = P.degree := by simp [(injective.comp hy).encard_range, card]

omit hp

/-- In a splitting, the number of the listed points above the divisor is the degree of the
divisor. -/
theorem Split.eq_degree (σ : P.Split E n) : n = P.degree :=
  (preimage_eq_range_iff σ.change σ.injective fun i ↦ σ.divisor.ge ⟨i, rfl⟩).1 σ.divisor

variable (P E) in
/-- A pair splits over each field `E` over which the divisor has as many points as its degree. This
hypothesis is supplied automatically if `E` is algebraically closed. -/
theorem nonempty_split (card : (P.points E).encard = P.degree := by exact Pair.encard_points) :
    Nonempty (P.Split E P.degree) := by
  obtain ⟨C', p, hp⟩ := P.C.exists_isBaseChange E
  obtain ⟨up, above, -⟩ := hp.exists_point_above
  -- List the rational points `y i` of the base change above the divisor.
  have := (Set.finite_of_encard_eq_coe card).to_subtype
  let y : Fin P.degree ≃ {z : C'.Point | p z.centre ∈ P.Δ} :=
    ((bijOn_points hp).equiv.trans (Finite.equivFinOfCardEq (congrArg ENat.toNat card))).symm
  have injective : Injective fun i ↦ (y i).1 := Subtype.val_injective.comp y.injective
  have divisor : p ⁻¹' P.Δ = Set.range fun i ↦ (y i).1.centre :=
    (preimage_eq_range_iff hp injective fun i ↦ (y i).2).2 rfl
  exact ⟨⟨C', p, up P.x, _, hp, above _, injective, divisor⟩⟩

variable (P E) in
/-- Let `k` be an algebraic closure of a number field `E ⊇ F`. A pair over `F` splits over some
number field between `E` and `k` that contains a given finite set `B`. -/
theorem exists_numberField_split [NumberField E] {k : Type} [Field k] [IsAlgClosed k] [Algebra F k]
    [Algebra E k] [IsScalarTower F E k] [Algebra.IsAlgebraic E k] {B : Set k} (finite : B.Finite) :
    ∃ M : IntermediateField E k, NumberField M ∧ B ⊆ M ∧ Nonempty (P.Split M P.degree) := by
  -- The pair splits over each field that splits some polynomial `q`. Take a number field `M` that
  -- contains `B` and the roots of `q`.
  obtain ⟨q, count⟩ := P.exists_encard_points_eq_of_splits
  obtain ⟨M, numberField, subset⟩ :=
    NumberField.exists_intermediateField_subset E (finite.union (q.rootSet_finite k))
  obtain ⟨subset : B ⊆ M, roots : q.rootSet k ⊆ M⟩ := Set.union_subset_iff.1 subset
  exact ⟨M, numberField, subset, P.nonempty_split M
    (count M ((M.restrictScalars F).splits_of_splits (IsAlgClosed.splits _) roots))⟩

omit [CharZero F] in
/-- Let `τ` be a base change to `Ω` of a curve with a rational point and a divisor that splits there
(`Pair.Split`), and let `C'` be a base change of the curve to a field `E ⊆ Ω`, with the point `x`
above the rational point. Then the projection of `τ` factors through a base change `q` of `C'`, and
the distinguished point of `τ` lies above `x`. -/
theorem Split.exists_isBaseChange {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra E Ω]
    [IsScalarTower F E Ω] (τ : P.Split Ω n) (hp : IsBaseChange p) {x : C'.Point}
    (hx : p x.centre = P.x.centre) :
    ∃ q : τ.C.X ⟶ C'.X, IsBaseChange q ∧ q ≫ p = τ.p ∧ τ.x.1 ≫ q = Spec.algebraMap E Ω ≫ x.1 := by
  -- The map `q` comes from the universal property of the fibre product `C'`.
  obtain ⟨q, q_p : q ≫ p = τ.p, q_hom⟩ := IsPullback.exists_lift hp τ.p
    (τ.C.hom ≫ Spec.algebraMap E Ω) (by simp [τ.change.w, Spec.algebraMap_comp])
  have hq : IsBaseChange q :=
    .of_right (by simpa [q_p, IsBaseChange, Spec.algebraMap_comp] using τ.change) q_hom hp
  -- Both points of `C'` lie over `E`, and they map to the rational point of the pair.
  refine ⟨q, hq, q_p, hp.hom_ext ?_ (by simp [q_hom, reassoc_of% τ.x.2, x.2])⟩
  simp [q_p, τ.change.comp_eq_algebraMap_comp τ.point, hp.comp_eq_algebraMap_comp hx,
    Spec.algebraMap_comp_assoc]

end Pair

end SmoothCurve

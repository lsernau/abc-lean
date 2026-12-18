import Lib.Elimination.Root.Splitting
import New.Curves.SharpMordell.PointedCurve.Radius

/-!
# The least radius is attained by a number of bounded degree and height

This file shows that among the rescalings that make a pointed curve integral there is a best one,
and that it lies in a finite set that does not depend on the valuation. This makes its logarithm `ψ`
a divisor (`PsiDivisor`) and keeps the height bound effective. Let `x` be the normal form of a
pointed curve over `L`, `2 g + n ≥ 2` (see the glossary in `PointedCurve.Defs`). A *radius* is a
number `r` such that the uniformiser `r t` has an integral Weierstrass form (`IsRadius`). Write the
coordinates of a form as `a p ^ p.weight`; the `a p` are its *weighted roots* (`formRoots`). The
largest `a p` of pole order at least `2 g` is a radius, like `max (|a₄| ^ (1 / 4), |a₆| ^ (1 / 6))`;
each radius is at least such a number.

A *small root* is something else: a number that is algebraic over `powers x`, like `(a₄³, a₆²)`, by
an integer equation whose degree and height have a bound in terms of `g` and `n`. The bound is
written `𝒮 (s + 250)`, for the fast growing sequence `𝒮` and a large level `s ≥ g + n + 1000`; the
`250` counts elimination steps, with slack. Small roots are finitely many.
They are taken over the powers, not over `x`, since `HeightBound` finds its parameters among these.

**Result** (`exists_isLeastRadiusAt`, near the end): if `L` contains the small roots, a
least radius exists and is one of them. So a finite extension of `L` has least radii at all
valuation rings (`IsModuliPoint.exists_forall_isLeastRadiusAt`). Indeed a vector of weighted roots
that a radius bounds can be replaced by one of small roots with the same bound and the same small
equations, so again one of weighted roots (`Lib.Elimination.Specialization.SmallPartner`).
-/

open MvPolynomial Set Size FunctionField

namespace PointedCurve

variable {L L' : Type} [Field L] [Field L'] {g n : ℕ} {x a : WeierstrassCoord g n → L} {s : ℕ}

variable (x) in
/-- The vectors of weighted roots: the `a` such that the powers `a p ^ p.weight` are the coordinates
of a Weierstrass form of `x`, like `a₄ ^ (1 / 4)` and `a₆ ^ (1 / 6)` for an elliptic curve. All
their entries scale with the first power of the tangent vector, as radii do. -/
def formRoots : Set (WeierstrassCoord g n → L) :=
  {a | (fun p : WeierstrassCoord g n ↦ a p ^ p.weight) ∈ forms x}

variable (x s) in
/-- The members of `formRoots x` whose entries are roots of nonzero polynomials over `powers x` of
size (bound for degree and height) `𝒮 (s + 250)`. They are finitely many, and the least radius is
found among their entries; `IsRadius.exists_mem_smallFormRoots` stays within this size. -/
def smallFormRoots : Set (WeierstrassCoord g n → L) :=
  {a ∈ formRoots x | ∀ p, a p ∈ smallPolyRoots (𝒮 (s + 250)) (range (powers x))}

/-!
### Weighted roots and radii

Here `v` is a valuation or an absolute value: a multiplicative map, of a type `F`, to an ordered
group with zero `Γ`. So the finite and the infinite places are treated at once.
-/

section Size

variable {F Γ : Type} [CommGroupWithZero Γ] [LinearOrder Γ] [ZeroLEOneClass Γ] [PosMulStrictMono Γ]
  [MulPosStrictMono Γ] [FunLike F L Γ] [MonoidWithZeroHomClass F L Γ] [NonnegHomClass F L Γ] (v : F)

/-- Let the powers `a p ^ p.weight` be a form of `x`, and let `v` be a valuation or an absolute
value. A number `r` that bounds the entries `a p` of pole order at least `2 g` is a radius for the
unit ball. -/
theorem isRadius_of_mem_formRoots (ha : a ∈ formRoots x) {r : L}
    (le : ∀ p : High g n, v (a p) ≤ v r) : IsRadius x {c | v c ≤ 1} r :=
  (isRadius_iff_exists_mem_forms v).2
    ⟨_, ha, fun p ↦ by simpa using pow_le_pow_left₀ (apply_nonneg v _) (le p) p.1.weight⟩

/-- The largest of the weighted roots `a p` of pole order at least `2 g` is a radius for the unit
ball of `v`. -/
theorem exists_isRadius_of_mem_formRoots (ha : a ∈ formRoots x) :
    ∃ i : High g n, IsRadius x {c | v c ≤ 1} (a i) ∧
      ∀ p : High g n, v (a p) ≤ v (a i) := by
  have : Nonempty (High g n) := (exists_ne_zero_of_mem_forms ha).nonempty
  obtain ⟨i, largest⟩ := Finite.exists_max fun p : High g n ↦ v (a p)
  exact ⟨i, isRadius_of_mem_formRoots v ha largest, largest⟩

end Size

/-- Over an algebraically closed field, the uniformiser `r t` has an integral Weierstrass form
(`IsRadius`) if and only if the coordinates of some form have weighted roots `a p` (`formRoots`)
with `|a p| ≤ |r|` for each index `p` of pole order at least `2 g`. -/
theorem isRadius_iff_exists_mem_formRoots [IsAlgClosed L] {O : ValuationSubring L} {r : L} :
    IsRadius x O r ↔ ∃ a ∈ formRoots x, ∀ p : High g n, O.valuation (a p) ≤ O.valuation r := by
  rw [show (O : Set L) = {c | O.valuation c ≤ 1} by simp]
  refine ⟨fun radius ↦ ?_, fun ⟨a, ha, le⟩ ↦ isRadius_of_mem_formRoots O.valuation ha le⟩
  -- Take the weighted roots `a` of a form `z` with `|z p| ≤ |r| ^ p.weight`.
  obtain ⟨z, form, le⟩ := (isRadius_iff_exists_mem_forms O.valuation).1 radius
  choose a root using fun p : WeierstrassCoord g n ↦ IsAlgClosed.exists_pow_nat_eq
    (z p) p.weight_pos
  refine ⟨a, by simpa [formRoots, root] using form, fun p ↦ ?_⟩
  exact le_of_pow_le_pow_left₀ p.1.weight_pos.ne' zero_le (by simpa [← root] using le p)

section Level

variable (hs : g + n + 1000 ≤ s) {O : ValuationSubring L} {U : ValuationSubring L'}
include hs

/-- Let `(x, a)` and `(x', a')` satisfy the same integer polynomial equations of size `𝒮 (s + 4)`
(`SameSmallRelations`). If `a` lies in `formRoots x`, then `a'` lies in `formRoots x'`. -/
theorem mem_formRoots_of_sameSmallRelations {A : Set (L × L')}
    (alike : SameSmallRelations (𝒮 (s + 4)) A)
    {x' a' : WeierstrassCoord g n → L'} (hx : ∀ p : WeierstrassCoord g n, (x p, x' p) ∈ A)
    (pair : ∀ p : WeierstrassCoord g n, (a p, a' p) ∈ A) (ha : a ∈ formRoots x) :
    a' ∈ formRoots x' :=
  mem_forms_of_sameSmallRelations
    (by omega) alike.smallPolyValues (mem_smallPolyValues_of_mem <| hx ·)
    (fun p : WeierstrassCoord g n ↦ show (a p, a' p) ^ p.weight ∈ smallPolyValues (𝒮 (s + 2)) A by
      small [pair p, weight_le_size hs p]) ha

/-- **A radius passes to a second valued field.** Let `r` be a radius of `x` at `O`: the uniformiser
`r t` has an integral Weierstrass form. Let `τ` embed `L` in a field with a valuation ring `U`, both
fields being algebraically closed, and let `b ≠ 0` be as large as `r`, as far as the rational
expressions `e` in `x` of degree and height at most `𝒮 (s + 15)` can tell: `|e| ≤ |r| ^ k` implies
`|τ e| ≤ |b| ^ k`. Then the curve over the second field has Weierstrass equations with coefficients
`a p ^ p.weight` (`formRoots`), where `|a p| ≤ |b|` in the pole orders from `2 g` on and the `a p`
are algebraic over `x` and `b` of degree and height at most `𝒮 (s + 35)`. -/
theorem IsRadius.exists_mem_formRoots_map [IsAlgClosed L] [IsAlgClosed L'] {r : L}
    (radius : IsRadius x O r) (τ : L →+* L') {b : L'} (ne : b ≠ 0)
    (fits : ∀ e ∈ smallFractions (𝒮 (s + 15)) (range x), ∀ k ≤ 𝒮 (s + 15),
      O.valuation e ≤ O.valuation r ^ k → U.valuation (τ e) ≤ U.valuation b ^ k) :
    ∃ a ∈ formRoots (τ ∘ x), range a ⊆ smallPolyRoots (𝒮 (s + 35)) (insert b (τ '' range x)) ∧
      ∀ p : High g n, U.valuation (a p) ≤ U.valuation b := by
  -- Take roots `c` of a form with `|c p| ≤ |r|`, and a vector `a` with the same small equations.
  obtain ⟨c, hc : c ∈ formRoots x, c_le⟩ := isRadius_iff_exists_mem_formRoots.1 radius
  obtain ⟨a, small, near, le : ∀ p, O.valuation (c p) ≤ O.valuation r → U.valuation (a p) ≤ _⟩ :=
    exists_preservesIntegrality_valuation_le (s := s + 4) absorbs_id (finite_range x)
      (by small [card_weierstrassCoord_le_size hs]) τ ne fits c
  have alike : SameSmallRelations (𝒮 (s + 4)) (graphOn τ (range x) ∪ pairs c a) :=
    near.sameSmallRelations
  -- The pairs `(x p, τ (x p))` lie in the first set, the pairs `(c p, a p)` in the second.
  have ha : a ∈ formRoots (τ ∘ x) :=
    mem_formRoots_of_sameSmallRelations hs alike
      (hx := fun p ↦ .inl ⟨x p, ⟨p, rfl⟩, rfl⟩) (pair := fun p ↦ .inr ⟨p, rfl⟩) hc
  exact ⟨a, ha, small, fun p ↦ le p (c_le p)⟩

/-- **Each radius can be matched by a form of bounded degree and height.** Let `x` list the
Weierstrass coefficients of a pointed curve over an algebraically closed field, and let `r` be
a *radius* at `O`: multiplied by `r`, the uniformiser at the centre has integral Weierstrass
equations. Then the curve has equations with coefficients `a p ^ p.weight`, where `|a p| ≤ |r|` in
the pole orders from `2 g` on and the `a p` are *small roots* (`smallFormRoots`): roots of
polynomials over `powers x`, the coefficients raised to a common weight, whose degree and height are
at most `𝒮 (s + 250)`, for any level `s ≥ g + n + 1000`; this bound does not depend on `x`. -/
theorem IsRadius.exists_mem_smallFormRoots [IsAlgClosed L] {r : L} (radius : IsRadius x O r) :
    ∃ a ∈ smallFormRoots x s, ∀ p : High g n, O.valuation (a p) ≤ O.valuation r := by
  -- Replace `r` by a small root `b` with `|b| ≤ |r|`.
  obtain ⟨b, b_small : b ∈ smallPolyRoots (𝒮 (s + 16)) _, b_le, fits⟩ :=
    exists_mem_smallPolyRoots_valuation_le (s := s + 15) O (finite_range x) r
  -- It is not zero. Otherwise each `ε ≠ 0` at a valuation ring `V ⊇ L` could replace `r` as well,
  -- so it would bound the roots of a form and be a radius.
  have ne : b ≠ 0 := by
    rintro rfl
    obtain ⟨_, _, _, τ, V, constants, ε, ne, not_radius⟩ :=
      radius.isModuliPoint.exists_not_isRadius
    have zero (e k) (le : O.valuation e ≤ O.valuation 0 ^ k) :
        V.valuation (τ e) ≤ V.valuation ε ^ k := by
      -- For `k = 0` the constant `e` is integral, and for `k > 0` it is zero.
      cases k <;> simp_all
    obtain ⟨c, hc, -, le : ∀ p : High g n, V.valuation (c p) ≤ V.valuation ε⟩ :=
      radius.exists_mem_formRoots_map hs τ ne fun e he k hk le ↦ zero e k (fits e he k hk le)
    exact not_radius (isRadius_iff_exists_mem_formRoots.2 ⟨c, hc, le⟩)
  -- So `b` bounds the roots `a` of a form, which are small over `b` and `x`, hence over `x`.
  obtain ⟨a, ha : a ∈ formRoots x, over_b, le⟩ := radius.exists_mem_formRoots_map hs (.id L) ne fits
  have small (p) : a p ∈ smallPolyRoots (𝒮 (s + 45)) (range x) :=
    mem_smallPolyRoots_insert_trans (by simpa using over_b ⟨p, rfl⟩) (by small [b_small])
  -- The `x p` are roots of their powers, so `a` is small over the powers too; the levels `200` and
  -- `250` leave slack.
  have x_small : range x ⊆ smallPolyRoots (𝒮 (s + 200)) (range (powers x)) :=
    range_subset_iff.2 fun p ↦ by small [mem_smallPolyRoots_powers (x := x) hs p]
  exact ⟨a, ⟨ha, fun p ↦ mem_smallPolyRoots_of_subset_smallPolyRoots absorbs_id (small p) x_small⟩,
    fun p ↦ (le p).trans b_le⟩

variable (splits : ContainsSmallPolyRoots (𝒮 (s + 250)) (range (powers x)))
include splits

omit hs in
/-- If `L` contains the small roots over `powers x`, then each member of `smallFormRoots` over an
extension comes from one over `L`. -/
theorem exists_comp_eq_of_mem_smallFormRoots {ρ : L →+* L'} {c}
    (hc : c ∈ smallFormRoots (ρ ∘ x) s) :
    ∃ a ∈ smallFormRoots x s, ρ ∘ a = c := by
  have small (p) : c p ∈ smallPolyRoots (𝒮 (s + 250)) (ρ '' range (powers x)) := by
    simpa only [← range_comp', map_powers] using! hc.2 p
  choose a a_small value using fun p ↦ splits.smallPolyRoots_image_subset ρ (small p)
  obtain rfl : ρ ∘ a = c := funext value
  exact ⟨a, ⟨mem_forms_of_map ρ (by simpa [formRoots, Function.comp_def] using hc.1), a_small⟩, rfl⟩

/-- If `L` contains the small roots over `powers x`, then `smallFormRoots x s` is not empty, since
`1` is a radius at the trivial valuation. -/
theorem smallFormRoots_nonempty (point : IsModuliPoint x) : (smallFormRoots x s).Nonempty :=
  let Ω := AlgebraicClosure L
  have radius : IsRadius (algebraMap L Ω ∘ x) (⊤ : ValuationSubring Ω) 1 :=
    ⟨_, by simpa using point.map _, fun _ ↦ trivial⟩
  have ⟨_, hc, _⟩ := radius.exists_mem_smallFormRoots hs
  (exists_comp_eq_of_mem_smallFormRoots splits hc).imp fun _ ↦ And.left

/-- Let `s` be large and let `L` contain the small roots over `powers x`. A number `r` is at most
every radius of `x` above the valuation ring `O` if each member of `smallFormRoots` has an entry, of
pole order at least `2 g`, that is at least `r` at `O`. -/
theorem isBelowRadii_of_forall_valuation_le {r : L}
    (least : ∀ a ∈ smallFormRoots x s, ∃ p : High g n, O.valuation r ≤ O.valuation (a p)) :
    IsBelowRadii x O r := by
  rintro M _ _ ρ U rfl c radius
  obtain ⟨_, small, le⟩ := radius.exists_mem_smallFormRoots hs
  obtain ⟨a, ha, rfl⟩ := exists_comp_eq_of_mem_smallFormRoots splits small
  obtain ⟨p, r_le⟩ := least a ha
  exact ((U.isEquiv_valuation_comap ρ).le_iff_le.1 r_le).trans (le p)

variable (O) in
/-- **The least radius is attained and small.** Let `x` be the normal form of a pointed curve over
`L`, and let the level `s` be large for `g` and `n`. Let the polynomials over
`powers x` of degree and height at most `𝒮 (s + 250)` split in `L` (`ContainsSmallPolyRoots`). Then
at each valuation ring `O` of `L` one of them has a root `r` such that the uniformiser `r t` has an
integral Weierstrass form, and no smaller `r` in an extension has one (`IsLeastRadiusAt`). -/
theorem exists_isLeastRadiusAt (point : IsModuliPoint x) :
    ∃ r ∈ smallPolyRoots (𝒮 (s + 250)) (range (powers x)), IsLeastRadiusAt x O r := by
  -- Take the least of the small radii. Each member of `smallFormRoots` gives one.
  let R := {r ∈ smallPolyRoots (𝒮 (s + 250)) (range (powers x)) | IsRadius x O r}
  have mem (a) (ha : a ∈ smallFormRoots x s) : ∃ p : High g n, a p ∈ R :=
    (exists_isRadius_of_mem_formRoots O.valuation ha.1).imp
      fun p radius ↦ ⟨ha.2 p, by simpa using radius.1⟩
  obtain ⟨a, ha⟩ := smallFormRoots_nonempty hs splits point
  obtain ⟨r, ⟨small, radius⟩, least⟩ := R.exists_min_image O.valuation
    ((finite_smallPolyRoots (finite_range _)).sep _) ⟨_, (mem a ha).choose_spec⟩
  exact ⟨r, small, radius,
    isBelowRadii_of_forall_valuation_le hs splits fun a ha ↦ (mem a ha).imp fun _ ↦ least _⟩

end Level

/-- A subfield `E` of an algebraically closed field `Ω` that holds the small roots in `Ω` over the
powers of a point over `E` contains all its small roots. -/
theorem containsSmallPolyRoots_powers {F Ω : Type} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    {E : IntermediateField F Ω} {x : WeierstrassCoord g n → E} {N : ℕ}
    (subset : smallPolyRoots N (range (powers (algebraMap E Ω ∘ x))) ⊆ E) :
    ContainsSmallPolyRoots N (range (powers x)) :=
  .of_subset_range (algebraMap E Ω) fun a ha ↦
    ⟨⟨a, subset (by simpa only [← range_comp', map_powers] using! ha)⟩, rfl⟩

/-- **The least radius is attained over a finite extension.** Let `x` be the normal form of a
pointed curve over `L`. There is a finite extension `E` of `L` such that at each valuation ring of
`E` some `a ∈ E` is a radius, and no radius in any extension is smaller (`IsLeastRadiusAt`). -/
theorem IsModuliPoint.exists_forall_isLeastRadiusAt (hx : IsModuliPoint x) :
    ∃ (E : IntermediateField L (AlgebraicClosure L)) (_ : FiniteDimensional L E),
      ∀ O, ∃ a, IsLeastRadiusAt (algebraMap L E ∘ x) O a := by
  -- Adjoin the finite set `T` of the small roots.
  let s := g + n + 1000
  let Ω := AlgebraicClosure L
  let T := smallPolyRoots (𝒮 (s + 250)) (range (powers (algebraMap L Ω ∘ x)))
  have : Finite T := finite_smallPolyRoots (finite_range _)
  let E := IntermediateField.adjoin L T
  have splits : ContainsSmallPolyRoots (𝒮 (s + 250)) (range (powers (algebraMap L E ∘ x))) :=
    containsSmallPolyRoots_powers (IntermediateField.subset_adjoin L T)
  exact ⟨E, inferInstance,
    fun O ↦ (exists_isLeastRadiusAt le_rfl O splits (hx.map _)).imp fun _ ↦ And.right⟩

end PointedCurve

import Lib.Curve.Reduction.AlmostAll
import New.Curves.SharpMordell.Pair.Disc
import New.Curves.SharpMordell.Pair.GoodReduction
import New.Curves.SharpMordell.Pair.Sections
import New.Curves.SharpMordell.Ring.HeightBound

/-!
# The height bounds for smooth projective curves

This main file of the folder proves the explicit bounds of the sharp Mordell inequality;
`SharpMordell.Main` passes to Weil heights. Take a *pair*: a smooth projective curve of genus `g`
over a number field `F`, a rational base point with a uniformiser `t`, and a reduced divisor `Δ` of
degree `n` off it. Its *conductor* is `(∑ log N l + log |discr F|) / [F : ℚ]`, summed over the
primes of bad reduction. Let `s` bound `g + n` and `[F : ℚ]`.

Two heights of the cotangent line at the base point, both averages over the places, are then at most
`(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2)`, with Ackermann's function `ack`. One is the *disc
height*, for `g > 0` defined by expansions with integral coefficients (`discLe_conductor`, the
theorem to read); for `g = 0`, `n = 3` the bound is of `abc` type.
The other, for `2 g + n ≥ 2`, is defined by differentials with poles on `Δ`
(`canonicalLe_conductor`). Call `r` a *radius* if `r t` has integral Weierstrass equations,
as when `|a₄| ≤ |r|⁴`, `|a₆| ≤ |r|⁶` for an elliptic curve. The log Jacobian bound, a form of
Vojta's inequality, bounds the average of `log |r|` for some choice of radii (`Ring.HeightBound`,
`Split.exists_radiiHeightLE`), and radii bound both heights (`Pair.Disc`, `Pair.Sections`).
-/

open SmoothCurve DiscHeight
open AlgebraicGeometry CategoryTheory Module NumberField PointedCurve

namespace SharpMordell

variable {F E : Type} [Field F] [Field E] [Algebra F E] {m s : ℕ} (P : Pair F)

/-! ### Bad primes and the conductor -/

/-- A pair without divisor has good reduction exactly where the curve has: by the valuative
criterion a rational point extends to a section of a proper model. -/
theorem isGoodAt_iff_hasGoodReduction (empty : P.Δ = ∅) (O : ValuationSubring F) :
    P.IsGoodAt O ↔ P.C.HasGoodReduction O := by
  refine ⟨fun ⟨𝒳, _, t, i, _, smooth, proper, generic, _⟩ ↦ ⟨𝒳, t, i, smooth, proper, generic⟩, ?_⟩
  rintro ⟨𝒳, t, i, smooth, proper, generic⟩
  obtain ⟨z, extends_x, is_section⟩ := exists_lift_of_universallyClosed t (p := P.x.1 ≫ i)
    (b := 𝟙 _) (by simp [generic.w, reassoc_of% P.x.2])
  have closed : IsClosedImmersion z := by
    have : IsClosedImmersion (z ≫ t) := is_section ▸ inferInstance
    exact .of_comp z t
  have etale : Etale (z ≫ t) := is_section ▸ inferInstance
  refine ⟨𝒳, _, t, i, z, smooth, proper, generic, closed, etale, ?_⟩
  -- The generic fibre of the section is the point `x`.
  simp [empty, generic.preimage_range_section P.x.2 is_section extends_x.symm,
    Point.range_eq_singleton_centre P.x]

variable [NumberField F]

/-- A pair has finitely many primes of bad reduction, where `C` has no smooth proper model on which
`x + Δ` stays étale. -/
theorem finite_bad : P.bad.Finite :=
  P.C.finite_setOf_not_hasEtaleReduction (𝓞 F) (P.Δ.finite_toSet.insert _)
    (P.x.isClosed_centre.union P.isClosed)

theorem conductor_eq : P.conductor = truncatedCount P.bad + Real.log (rootDiscr F) := by
  rw [log_rootDiscr]
  exact add_div ..

theorem conductor_nonneg : 0 ≤ P.conductor :=
  conductor_eq P ▸ add_nonneg truncatedCount_nonneg (log_rootDiscr_nonneg F)

/-!
### The disc height

A *disc* at a place is a parameter `X / μ + ⋯` in which, for `2 g ≤ k ≤ 4 g`, some function with
pole order `k`, no other pole and leading coefficient one has coefficients and values at the marks
of size at most one. At a good prime, a coordinate of the residue disc of the base point is an
example. In positive genus the disc height is the infimum of the averages of `-log |μ|` over the
places.
-/

variable {P} (hs : P.C.genus + P.degree ≤ s) (hF : finrank ℚ F ≤ s)
include hs hF

/-- **The bound for the radii of a pair** with `2 g + n ≥ 2`. Let `s`
bound `g + n` and `[F : ℚ]`. Let `τ` be a *splitting*, the base change
of the pair to an algebraic closure with the points of the divisor numbered. For some uniformiser
`t` the marked curve `τ.pointed` has normalised Weierstrass equations between functions `f k`,
with the vector of coefficients `x`, and radii `r` (factors that make the equations for `r t`
integral) whose `log |r|` is at most
`(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2) - discLoss g`
on average over the places. The constant `discLoss g`
depends on the genus only; it is the loss in passing from radii to discs. This is the step that uses
Vojta's inequality, through the version for rings (`HasNormalForm.radiiHeightLE`). -/
theorem Split.exists_radiiHeightLE {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] (τ : P.Split Ω P.degree) (two_le : 2 ≤ 2 * P.C.genus + P.degree) :
    ∃ (t : _) (x : WeierstrassCoord P.C.genus P.degree → Ω), τ.pointed.IsNormalForm t x ∧
      RadiiHeightLE x ((1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2) - discLoss P.C.genus) := by
  -- The bound is known for rings of Laurent series (`HasNormalForm.radiiHeightLE`). The splitting
  -- is the curve of the ring of expansions at `P.x`, marked at the zeros `χ i` of the ideal `I`.
  obtain ⟨j, hj⟩ := exists_isExpansion P.x
  obtain ⟨I, hI⟩ := Pair.exists_isIdeal hj
  let χ := τ.character hj
  obtain ⟨t, ι, e, ring : IsRingOf χ τ.pointed (τ.change.fieldMap t) ι e⟩ :=
    τ.exists_isRingOf hj
  obtain ⟨x, normal⟩ := (τ.isOfGenus two_le).exists_isNormalForm ring.ord_eq
  have point : HasNormalForm χ x := ⟨⟨_, _, _, normal⟩, ι, e, ring⟩
  -- At a good prime a rescaling of `x` is good. The zeros `χ i` are the evaluations at the points
  -- of the étale divisor, which inertia fixes; so it fixes `x`.
  have good_over (l) (hl : l ∉ P.bad) (W : ValuationSubring Ω)
      (hW : W.LiesOver l.valuationRing) : IsGoodOver F x W :=
    have good : P.IsGoodAt _ := not_not.1 hl
    { exists_isGoodAt unit := good.exists_isGoodAt_scale hW unit normal
      mem_inertiaField := point.mem_of_forall_mem fun i _ ⟨_, hσ⟩ ↦
        good.apply_evalAt hW hσ (τ.mem_points i) _ }
  rw [conductor_eq]
  exact ⟨_, x, normal, point.radiiHeightLE (τ.areZeros hj hI) hs hF (finite_bad P) good_over⟩

/-- **The bound for discs.** Let `s` bound `g + n` and `[F : ℚ]`. In every genus there are discs of
height at most `(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2)`. In genus zero the disc
height is the height of the differences of the points of the divisor. The constant is a value of
Ackermann's function because the proof bounds degrees and heights through repeated elimination. -/
theorem discLe_conductor : P.DiscLe ((1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2)) := by
  obtain two_le | lt_two := le_or_gt 2 (2 * P.C.genus + P.degree)
  · obtain ⟨τ⟩ := P.nonempty_split (AlgebraicClosure F)
    obtain ⟨t, x, normal, radii⟩ := Split.exists_radiiHeightLE hs hF τ two_le
    simpa using τ.discLe normal radii
  -- A line with at most one mark has height zero.
  refine ⟨fun E _ _ _ u f n α hf hα ↦ ?_, fun _ _ hg ↦ by omega⟩
  have : Subsingleton (Fin n) := by
    rw [Fin.subsingleton_iff_le_one, ← hf.degree_eq hα]
    omega
  rw [diffHeight, Height.logHeight_eq_zero_of_subsingleton]
  positivity [conductor_nonneg P]

/-- **The bound for differentials.** Let `s` bound `g + n` and `[F : ℚ]`, let `2 g + n ≥ 2`
and `m > 0`, and let `C` be the base change of the curve to a finite
extension `E`, with the point `x` above the base point. At each place of `E` take an `m`-fold
differential `ω` with poles above the divisor, a nonzero value at `x` and *norm at most one*:
`∫ |ω| ^ (2 / m) ≤ 1` at an infinite place, and `ω` is an integral multiple of some `(du / u) ^ m`
at each valuation ring above a finite place. The logarithms of the sizes of these values have a sum
of at most `m [E : ℚ] ((1 + 1 / (s + 1)) * conductor + ack 6 (s + 2))`. -/
theorem canonicalLe_conductor [NumberField E] {C : SmoothCurve E} {p : C.X ⟶ P.C.X}
    (hp : IsBaseChange p) {x : C.Point} (hx : p x.centre = P.x.centre)
    (two_le : 2 ≤ 2 * P.C.genus + P.degree) (hm : 0 < m) :
    CanonicalLe x (p ⁻¹' P.Δ) m
      (m * finrank ℚ E * ((1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2))) := by
  -- A splitting `τ` over an algebraic closure is a base change `q` of `C`.
  obtain ⟨τ⟩ := P.nonempty_split (AlgebraicClosure E)
  obtain ⟨q, hq, q_p : q ≫ p = τ.p, point : τ.x.1 ≫ q = Spec.algebraMap E _ ≫ x.1⟩ :=
    τ.exists_isBaseChange hp hx
  have above : q τ.x.centre = x.centre :=
    congr($point (IsLocalRing.closedPoint _)).trans (specMap_comp_apply_closedPoint ..)
  have marks : q ⁻¹' (p ⁻¹' P.Δ) = Set.range fun i ↦ (τ.y i).centre := by
    simp [← τ.divisor, ← q_p, Set.preimage_comp]
  -- Its radii bound the sections at the cost of `discLoss g`.
  have : Algebra.IsAlgebraic F (AlgebraicClosure E) := .trans F E _
  obtain ⟨t, ξ, normal, radii⟩ := Split.exists_radiiHeightLE hs hF τ two_le
  simpa using hq.canonicalLe_of_radiiHeightLE above marks.le normal radii hm

end SharpMordell

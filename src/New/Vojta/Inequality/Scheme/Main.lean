import New.Vojta.Inequality.Scheme.SmallFrames
import Lib.Scheme.SmoothProper.LocalHeight

/-!
# Vojta's inequality off the exceptional set, and a guide to steps 9 to 12

This is the main file of `New.Vojta`. Let `V` be a smooth proper variety over a number field `k`,
with divisors `K` (canonical), `D` (effective, reduced, with normal crossings) and `A` (big). Main
result, `Presentation.vojta_inequality`: for points `P` over number fields `F`, off a proper closed
set that depends on `ε` and `[F : k₀]`, `h_K + h_D ≤ N⁽¹⁾ + δ_F - δ_{k₀} + ε h_A + error`. Here
`N⁽¹⁾` counts at most once each prime where `P` meets `D`, and `k₀` is any subfield of `F`.
`Constants` writes the constants as towers of exponentials. `Theorems.vojta_truncated` takes
`k₀ = ℚ` for bounded degree, where the error is constant, and `Theorems.vojta_all_degrees` takes
`k₀ = F`, where it holds a large multiple of `δ_F` and a power of `1 + log [F : ℚ]`.

## The argument

Over a function field, at a point that `n` derivations move in all `n` directions, one evaluates
`dlog u₁ ∧ ⋯ ∧ dlog uₙ` on them and applies the product formula. A number field has no derivations,
so tangent vectors `v` at a point `x` of height at most `J` replace them; `v` is *short* of log
length `ℓ` if `v / x` has only simple poles along `ord x` and is at most `exp ℓ` at infinity.

* (a) Step 9. For large `J`, given coordinates of `x` lie on a hypersurface of bounded degree and
  low height, or there are as many independent short vectors of total length at most `ε J`
  (`LogTangent.hasBoundedHeightRelation_or_hasShortFamily`, `TangentVectors.Main`). This is the one
  use here of the Witt vanishing theorem (`WittVanishing.Atlas.exists_vanishingChain`), with a
  polynomial in Witt coordinates that imitates a power of the volume form
  (`WittJet.exists_isAuxiliary`).
* (b) Step 9. Tangent vectors that are short also for a few small polynomials in the coordinates
  extend to algebraic functions at little cost, as in `x′ / x = s′ / (2 s)` for
  `x ^ 2 = s = y₁ + y₂` (`Vojta.exists_liftsTangentVectors`, `TangentLifting.Main`).
* (c) Step 10. An induction on foliations (`Foliation.Main`) excludes linear forms of very negative
  height, so by transference (`AdelicNorm.mem_span_isShort`) the span of the vectors of length `ε J`
  holds all vectors tangent to the relations of a larger size `E`
  (`Vojta.relationTangentSpace_le_span_isShort`, `ShortBasis.Main`).
* (d) Step 11. The error in (c) holds a large multiple of the log root discriminant of the field. So
  apply it over `k₀`, at the coefficients of the minimal polynomials, and move the roots
  (`RootVelocity.Main`; `Vojta.exists_arithmeticDerivations`, `Derivations.Main`).
* (e) Step 12. The poles of these vectors have rank one, so a wedge of `dlog` has a simple pole up
  to the ramification of `F` over `k₀`, of mean at most `δ_F - δ_{k₀}` by Dedekind
  (`isEffectiveOfDegreeLE_valueGroupStep_under_sub`; `Determinant`, then
  `Vojta.exists_abs_logJacobian_le` in `LogJacobianBound`).
* (f) Each place `w` of `F` has a shadow in the function field (`exists_approximatesPlace`).
  There a top form with divisor `K`, with or without poles along `D`, is a multiple of such a wedge
  (`FrameLemma`; `exists_small_frames` in `SmallFrames`).
* (g) The product formula sums the bounds (`height_add_height_le`), and `ε h_A` pays for `ε J`, as a
  big divisor dominates heights (`height_basis_le_mul_height_big`).

The theorems cited give their constants outright. Where a head says "given `g` and `ε` there is
`E`", the statement holds for every `E` above an explicit bound in `g` and an integer for `1 / ε`.
In (a) the integer is `B`, and the bound is a double exponential for the degree `κ`. In (b) and (c)
the data are at most a term `σ s` of a growth scale, `1 / ε` is this term, and the bound is made
from `σ (s + c)`; read the offset `c` as "bounded". In (d) and (e) the bound is
`inequalityConstant a B`, for `a` the dimension plus `[F : k₀]`. The class `HasSmallInterpolants`,
where it occurs, holds for every number field. `Inequality.Projective` is a side branch, for
projective points and an empty divisor `D`.

Read the part in the order `AuxiliaryPolynomial`, `Abc`, `TangentVectors`, `TangentLifting`,
`RootVelocity`, `RelativeAbc`, `Foliation`, `ShortBasis`, `Derivations`, `Inequality`; `Abc` and
`RelativeAbc` are side branches, not used here.

## Standing letters and words

* `F` is the field of the point, `k₀` the subfield of (d) (`k` outside `Inequality`), `L` a Galois
  extension of `F`, and `δ_F = log |D_F| / [F : ℚ]` the log root discriminant. A bare `δ` is a
  derivation or, in `TangentLifting`, a share of the height.
* `J` bounds heights and `ℓ` is a log length. A height is *low* if it is at most `ε J`. The integer
  that stands for `1 / ε` is `n` in the last section here, `B` in `LogJacobianBound`, `Derivations`
  and `TangentVectors.Main`, and a term `a = 𝓈 s` of a growth scale in `ShortBasis` and `Foliation`,
  where `η` is such a share `J / a`. In this file `η` is the error term `degreeDiscrError k₀ E`. In
  `TangentLifting` and `RootVelocity`, `ε` is the dual number with `ε ^ 2 = 0`.
* *Size* `g` (also `a`, `b`, `B`, `e`): degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. A *small*
  equation, relation, root or function has an equation of bounded size; its value and height may be
  large. `E` is a size far above all others, up to which the point has no relation.
* `σ`, `ρ`, `𝓈` are growth scales, and a *level* is an index of a scale (in `Foliation` and for
  small functions only of the scale `slowest`).
* A place `w` has an absolute value `w.abs` that extends one of `ℚ`, and `w.norm` is its power to
  the local degree. `l.normalised P w` is a local height divided by the local
  degree, `w.valueGroupStep = -log |π|_w` for a uniformiser `π` (`0` at infinity), and
  `P.specialization` is evaluation at `P`.
* A *frame* is here a tuple of `n = dim V` functions; it is a basis of tangent vectors in
  `TangentVectors` and `Foliation`.
* `Δ : Presentation K D A g` holds charts, a transcendence basis `τ`, a top form `φ dτ`, equations
  `κ`, `h`, `a` of the three divisors and sections `Δ.σ` of `Δ.m A`. Small functions of level `s`
  are roots over `τ` of a size that grows with `s` (`smallFunctions`) and is at most `maxSize g`.
  Off `Δ.exceptional e` the roots of size `e` have values (`SmallFrames`).
* The *shadow* of `w` is a valuation ring of the function field that orders small functions as `w`
  orders their values at `P`, up to a fixed integer (`ApproximatesPlace`).
* A *modulus* `N` (no relation to ray classes) makes the `O(1)` of a Weil function `λ` explicit:
  `|λ_w + log |f|_w| ≤ |log |N|_w|` for the equation `f` on a chart, wherever the chart coordinates
  are at most `exp |log |G!|_w|` (`HasModulus`). For `λ_w = log max |xⱼ / x₀|_w` on `ℙⁿ` and the
  standard charts, `N = G!` serves.
-/

open AlgebraicGeometry Module Set FunctionField NumberField Real Size
open GrowthScale (slowest)

namespace SmoothProperVariety

open Vojta LogTangent Growth

namespace Presentation

variable {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k} {K D A B : V.Divisor}
  {g : ℕ} {Δ : Presentation K D A g} {F : Type} [Field F] [NumberField F] [Algebra k F]
  {P : V.Point F} {l lK lD lA : V.LocalHeight} {f : Fin (Δ.q + 1) → V.K} {N : ℕ+} {w : Place F}
  {O : ValuationSubring V.K} {i : Fin (Δ.q + 1)} (k₀ : Type) [Field k₀] [NumberField k₀]
  [Algebra k₀ F]

/-! ### Shadows of places -/

/-- The integer `M` such that passing from a place `w` to its shadow, a valuation ring that imitates
it, costs at most `|log |M|_w|`: the factorial of three exponentials of the largest size of a
function in the proof, as `exists_approximatesPlace` requires. -/
def shadowError (g : ℕ) : ℕ+ := factorial (tower 3 (maxSize g))

/-- The constant `2 (log N + log M + 1)`, where `N` bounds the errors of the local heights (a
modulus, `HasModulus`) and `M = shadowError g` those of the shadows; `|log |N|_w|` has the average
`2 log N`. Off the exceptional set the height of the big divisor plus this constant is nonnegative,
and a multiple of it bounds the heights of the coordinates (`height_basis_le_mul_height_big`). -/
noncomputable abbrev heightShift (g : ℕ) (N : ℕ+) : ℝ := 2 * (log (N : ℕ) + log (shadowError g) + 1)

section OffExceptionalSet

variable (H : P.pt ∉ Δ.exceptional (maxSize g))
include H

/-- At a point `P` off the exceptional set each place `w` has a shadow: a valuation ring `O` over
`ℚ` that contains the small functions whose value at `P` has absolute value at most `1` at `w`, and
whose small members have values of absolute value at most `exp |log |M|_w|` for `M = shadowError g`.
It replaces the reduction of `P` modulo `w` on an integral model, also at infinite places: on `ℙ¹`
with `|t(P)|_w > M` it contains `1 / t` but not `t`, so it is the local ring at `∞`. Small means of
level `130` (`smallFunctions`), which covers all functions compared below. -/
theorem exists_approximatesPlace (w : Place F) :
    ∃ O, P.specialization.ApproximatesPlace ℚ
      (Δ.smallFunctions 130) |log (w.abs (shadowError g))| w O :=
  have dim_le := Δ.dim_le
  P.specialization.exists_approximatesPlace Δ.atlas.independent (by small)
    (fun _ hf ↦ mem_domain H hf) (tower_mono le_rfl (by small)) w

/-- **An inequality at the shadow holds at the place, with the local height for the equation.** If
`|a| ≤ |f i ^ n · b|` at the valuation ring `O`, for an integer `n` of either sign with
`|n| ≤ g + 1`, then `|a(P)|_w ≤ exp (|log |M|_w| + |n| |log |N|_w| - n λ) |b(P)|_w`. Here the point
`P` is off the exceptional set (`H`), and `O` imitates the place `w` at `P` up to
`M = shadowError g` (`hO`, the shadow). The function `f i` is the equation of a divisor `B` on the
chart `i` (`hf`), whose coordinates lie in `O` (`hi`). The number `λ` is the local height `l` of `B`
at `w` over the local degree, and `N` is its modulus: `λ` is within `|log |N|_w|` of
`-log |f i (P)|_w` (`h`). The functions `a` and `b` are small of level `75` (`smallFunctions`), so
that `a / (f i ^ n · b)` stays within the level `130` of the shadow. It is used with `n = 1` for `K`
and `D`, and with `n = -m` for the sections of `m A`. -/
theorem abs_le_of_valuation_le (h : Δ.atlas.HasModulus B f l (shadowError g) N)
    (hf : Δ.atlas.IsEquationOfSize g B i (f i))
    (hO : P.specialization.ApproximatesPlace ℚ
      (Δ.smallFunctions 130) |log (w.abs (shadowError g))| w O)
    (hi : ∀ j, Δ.atlas.t i j ∈ O) (n : ℤ) {a b : V.K}
    (le : O.valuation a ≤ O.valuation (f i ^ n * b)) (ha : a ∈ Δ.smallFunctions 75)
    (hb : b ∈ Δ.smallFunctions 75) (hn : n.natAbs ≤ g + 1 := by omega) :
    w.abs (P.specialization a) ≤
      exp (|log (w.abs (shadowError g))| + |(n : ℝ)| * |log (w.abs N)| - n * l.normalised P w) *
        w.abs (P.specialization b) := by
  set μ := |log (w.abs (shadowError g))|
  set ν := |log (w.abs N)|
  -- The equation is a unit at `P`, so `P` is off the support of `B`. The coordinates of the chart
  -- are small members of the shadow. So the modulus applies.
  have mem := mem_chart H i
  have unit := isUnitIn_of_isAlgebraicOfSize H hf.2 (hf.1.ne_zero mem)
  have hB : P.pt ∉ B.support := (Divisor.notMem_support_iff (hf.1.isUnitIn_div mem)).2 unit
  have close : |l.normalised P w + log (w.abs (P.specialization (f i)))| ≤ ν :=
    hasModulus_iff.1 h i ⟨P, w⟩
      ⟨mem, fun j ↦ hO.abs_le _ (Δ.mem_smallPolyRoots (Δ.size.2 i j)) (hi j)⟩ hB
  -- Multiply this by `n`, to bound the value of `f i ^ n`.
  have power_le :
      log (w.abs (P.specialization (f i ^ n))) ≤ |(n : ℝ)| * ν - n * l.normalised P w := by
    rw [P.specialization.map_zpow unit.mem unit.inv_mem, map_zpow₀, log_zpow, le_sub_iff_add_le',
      ← mul_add]
    grw [← close, ← abs_mul, ← le_abs_self]
  have power_small : f i ^ n ∈ Δ.smallFunctions 12 :=
    zpow_mem_smallPolyRoots (Δ.mem_smallPolyRoots hf.2) (by small)
  have mul_small : f i ^ n * b ∈ Δ.smallFunctions 100 := by small
  calc w.abs (P.specialization a)
      ≤ exp μ * w.abs (P.specialization (f i ^ n * b)) :=
        hO.abs_le_mul_of_valuation_le (mem_smallPolyRoots_of_le ha (by omega)) mul_small le
    _ = exp μ * w.abs (P.specialization (f i ^ n)) * w.abs (P.specialization b) := by
        rw [P.specialization.map_mul (unit.zpow n).mem (mem_domain H hb), map_mul, mul_assoc]
    _ ≤ _ := by grw [add_sub_assoc, exp_add, ← power_le, ← le_exp_log]

/-! ### The heights of the values of `τ`

A big divisor dominates heights: off a proper closed set `h_B ≤ C h_A + O(1)` for every divisor `B`,
by Kodaira's lemma (Vojta, Diophantine Approximations and Value Distribution Theory, 1987, §1.2).
This is proved here with explicit constants, for the heights of the functions `τ l` only. -/

/-- For `P` off the exceptional set `Δ.exceptional (maxSize g)`, the sections of `m A` map `P` to a
projective point of height at most `m h_A` up to a constant: the height plus one is at most
`m (h_A + 2 (log N + log M + 1))` (`heightShift`). Here `h_A` is the absolute height given by `lA`,
`N` is a modulus for `lA`, and `M = shadowError g`. This is an explicit form of the positivity in
Weil's height machine (Hindry, Silverman, Diophantine Geometry, Thm B.3.2). -/
theorem absLogHeight_sections_add_one_le (hA : Δ.atlas.HasModulus A Δ.a lA (shadowError g) N) :
    absLogHeight (P.specialization ∘ Δ.σ) + 1 ≤
      Δ.m * (lA.height P + heightShift g N) := by
  -- At each shadow `O` a section is at most `a ^ (-m)`, for the local equation `a` of `A` on a
  -- chart that contains the centre of `O`. This bounds its value at the place.
  obtain ⟨⟨m_pos : 0 < Δ.m, ne : Δ.σ 0 ≠ 0, isSection : ∀ l, A.IsSection Δ.m (Δ.σ l), -⟩,
    m_le : Δ.m ≤ g, size⟩ := Δ.sections
  have local_le (w : Place F) (l) : w.abs (P.specialization (Δ.σ l)) ≤
      exp (|log (w.abs (shadowError g))| + Δ.m * (|log (w.abs N)| + lA.normalised P w)) := by
    obtain ⟨O, shadow⟩ := exists_approximatesPlace H w
    obtain ⟨i, x, hx : x ∈ (Δ.atlas.U i).1, -, centre : (localRing x : Set V.K) ⊆ O⟩ :=
      Δ.atlas.exists_localRing_le shadow.isOver
    have hi (j) : Δ.atlas.t i j ∈ O := centre ((Δ.atlas.coordinates i).apply_mem_localRing hx j)
    obtain ⟨-, -, equation : Δ.atlas.IsEquationOfSize g A i (Δ.a i)⟩ := Δ.equations i
    have poles : O.valuation (Δ.σ l) ≤ O.valuation (Δ.a i ^ (-Δ.m : ℤ) * 1) := by
      simpa using (isSection l).valuation_le equation.1 hx centre
    simpa [mul_add, add_assoc] using abs_le_of_valuation_le H hA equation shadow hi
      (n := -Δ.m) (a := Δ.σ l) (b := 1) poles (Δ.mem_smallPolyRoots (size l)) one_mem_smallPolyRoots
  -- Average over the places, where `|log |N|_w|` has the mean `2 log N`.
  have finite := hA.hasFiniteSupport_normalised (notMem_support_big H)
  have value_ne : P.specialization (Δ.σ 0) ≠ 0 :=
    Point.specialization_ne_zero (isUnitIn_of_isAlgebraicOfSize H (size 0) ne)
  have height_le : absLogHeight (P.specialization ∘ Δ.σ) ≤
      2 * log (shadowError g) + Δ.m * (2 * log (N : ℕ) + lA.height P) := by
    refine (absLogHeight_le_placeAverage (x := P.specialization ∘ Δ.σ)
      (Function.ne_iff.2 ⟨0, value_ne⟩) local_le).trans_eq ?_
    rw [placeAverage_add, placeAverage_const_mul, placeAverage_add,
      Place.placeAverage_abs_log_abs_natCast, Place.placeAverage_abs_log_abs_natCast,
      LocalHeight.height_eq_placeAverage]
  have loss_le : log (shadowError g) + 1 ≤ Δ.m * (log (shadowError g) + 1) :=
    le_mul_of_one_le_left (by positivity) (mod_cast m_pos)
  unfold heightShift
  linarith

/-- Off the exceptional set the height of the big divisor is bounded below:
`h_A ≥ -2 (log N + log M + 1)` (`heightShift`), for a modulus `N` and `M = shadowError g`. -/
theorem height_add_nonneg (hA : Δ.atlas.HasModulus A Δ.a lA (shadowError g) N) :
    0 ≤ lA.height P + heightShift g N := by
  refine (pos_of_mul_pos_right
    (lt_of_lt_of_le ?_ (absLogHeight_sections_add_one_le H hA)) Δ.m.cast_nonneg).le
  positivity [absLogHeight_nonneg (P.specialization ∘ Δ.σ)]

/-- **A big divisor dominates heights.** The height `h_A(P)` bounds the heights of the coordinates
of a point `P` off the exceptional set. For the transcendence basis `τ` of the function field,
`h(τ l (P)) ≤ C (h_A(P) + 2 (log N + log M + 1))` (`heightShift`). The constants `C = maxSize g`
and `M = shadowError g` depend only on the bound `g` for the degrees and heights of charts and
equations. The integer `N` is such that the local heights `lA` are within `|log |N|_w|` of
`-log |a|_w`, for the local equations `a` of `A`, where the chart coordinates are at most
`exp |log |M|_w|`. -/
theorem height_basis_le_mul_height_big (hA : Δ.atlas.HasModulus A Δ.a lA (shadowError g) N) (l) :
    absLogHeight₁ (P.specialization (Δ.atlas.τ l)) ≤
      maxSize g * (lA.height P + heightShift g N) := by
  -- The function `τ l` is a small root over the ratios `y` of the sections, and so is its value.
  obtain ⟨⟨-, ne, -, independent⟩, m_le, size⟩ := Δ.sections
  have basis := Δ.atlas.isTranscendenceBasis
  have dim_le := Δ.dim_le
  let y (i : Fin V.dim) := Δ.σ i.succ / Δ.σ 0
  have σ_small (i) : Δ.σ i ∈ Δ.smallFunctions 0 := Δ.mem_smallPolyRoots (size i)
  have y_small (i) : y i ∈ Δ.smallFunctions 10 := div_mem_smallPolyRoots (σ_small _) (σ_small 0)
  have basis_y : IsTranscendenceBasis _ y :=
    independent.isTranscendenceBasis_of_trdeg_le_of_finite basis.cardinalMk_eq_trdeg.ge
  have root : Δ.atlas.τ l ∈ smallPolyRoots (slowest (100 * g + 20)) (range y) := by
    -- Change the transcendence basis from `τ` to `y`; this costs `10` levels.
    have few : Fintype.card (Fin V.dim) ≤ slowest.dim (100 * g + 10) := by small
    simpa using mem_smallPolyRoots_of_isAlgebraic_adjoin (S := ∅) basis.1 few (hy := by simpa)
      (ha := mem_smallPolyRoots_of_mem (by simp)) (basis_y.isAlgebraic_field.isAlgebraic _)
  -- The point is generic on `τ`, so up to a smaller size also on `τ` with the few small roots `y`.
  have tame : P.specialization.IsGenericUpTo (slowest (100 * g + 21)) (range y) := by
    have roots : range y ⊆ Δ.smallFunctions 21 :=
      range_subset_iff.2 fun i ↦ mem_smallPolyRoots_of_le (y_small i) (by omega)
    have both : P.specialization.IsGenericUpTo (slowest (100 * g + 21))
        (range Δ.atlas.τ ∪ range y) :=
      (isGenericUpTo H).union (finite_range y) (card := by small) roots
    exact both.mono le_rfl subset_union_right
  have value_root : P.specialization (Δ.atlas.τ l) ∈
      smallPolyRoots (slowest (100 * g + 20)) (range (P.specialization ∘ y)) :=
    range_comp _ y ▸ tame.val_mem_smallPolyRoots root
  -- The height of `y` is at most that of the sections.
  have height_y :
      affineAbsLogHeight (P.specialization ∘ y) ≤ absLogHeight (P.specialization ∘ Δ.σ) := by
    have unit := isUnitIn_of_isAlgebraicOfSize H (size 0) ne
    have value (i) :
        P.specialization (y i) = P.specialization (Δ.σ i.succ) / P.specialization (Δ.σ 0) :=
      P.specialization.map_div (mem_domain H (σ_small _)) unit.mem unit.inv_mem
    rw [show P.specialization ∘ y = _ from funext value]
    exact affineAbsLogHeight_div_le_absLogHeight (P.specialization ∘ Δ.σ) Fin.succ 0
  set x := lA.height P + heightShift g N
  have nonneg : 0 ≤ x := height_add_nonneg H hA
  calc absLogHeight₁ (P.specialization (Δ.atlas.τ l))
    _ ≤ 2 * slowest (100 * g + 20) * (affineAbsLogHeight (P.specialization ∘ y) + 1) :=
        absLogHeight₁_le_of_mem_smallPolyRoots value_root
    _ ≤ 2 * slowest (100 * g + 20) * Δ.m * x := by
        grw [height_y, absLogHeight_sections_add_one_le H hA, mul_assoc _ _ x]
    _ ≤ maxSize g * x := by
        gcongr
        small

end OffExceptionalSet

/-! ### The inequality

In the next two theorems `D` has normal crossings, and the local heights `λ_K` and `λ_D` are within
`|log |N|_w|` of those given by the equations in `Δ` (`HasModulus`). The integer `n` is at least
`maxSize g`, which bounds the degrees and heights of all functions in the proof. The point `P` is
off the exceptional set of size `E > inequalityConstant (g + [F : k₀]) n`. The values of `τ` have
height at most `J`.
-/

section Inequality

variable (hK : Δ.atlas.HasModulus K Δ.κ lK (shadowError g) N)
  (hD : Δ.atlas.HasModulus D Δ.h lD (shadowError g) N) (crossings : D.IsNormalCrossings) {n E : ℕ}
  (hn : maxSize g ≤ n) (hE : inequalityConstant (g + finrank k₀ F) n < E)
  (hP : P.pt ∉ Δ.exceptional E) {J : ℝ} (hJ : 0 ≤ J)
  (height_le : ∀ l, absLogHeight₁ (P.specialization (Δ.atlas.τ l)) ≤ J)
include hK hD crossings hn hE hP hJ height_le

/-- **Vojta's inequality at each place.** Let `φ dτ` be the top form with divisor `K`, and `λ_K`,
`λ_D` the local heights of `P`, with the modulus `N`. At each place `w` of `F`,
`log |φ(P)|_w ≤ min (λ_D, -log |π|_w) + γ w - λ_K - λ_D + 2 |log |M N|_w|`. Here `π` is a
uniformiser (`|π| = 1` at infinity), and `M = shadowError g` bounds the error in passing from `w` to
a valuation of the function field. The function `γ` has average at most
`δ_F - δ_{k₀} + (J + E η) / n`, where `δ` is the log root discriminant, `J` bounds the heights of
the values at `P` of the transcendence basis `τ`, the integer `n` is large (`hn`) and `E` much
larger (`hE`), and `η = degreeDiscrError k₀ E` is an error term in the degree and the discriminant
of `k₀`. -/
theorem exists_abs_form_le :
    ∃ γ : Place F → ℝ, γ.HasFiniteSupport ∧
      placeAverage γ ≤
        log (rootDiscr F) - log (rootDiscr k₀) + (J + E * degreeDiscrError k₀ E) / n ∧
      ∀ w : Place F, w.abs (P.specialization Δ.φ) ≤
        exp (min (lD.normalised P w) w.valueGroupStep + γ w +
          2 * (|log (w.abs (shadowError g))| + |log (w.abs N)|) -
            (lK.normalised P w + lD.normalised P w)) := by
  -- Finitely many frames bound `φ` at all shadows, and `γ` bounds their logarithmic Jacobians.
  have H : P.pt ∉ Δ.exceptional (maxSize g) :=
    notMem_exceptional_of_le hP (hn.trans ((le_inequalityConstant ..).trans hE.le))
  let d := partials k Δ.atlas.τ
  obtain ⟨Φ, small, card, frames⟩ := Δ.exists_small_frames crossings
  have dim_le : V.dim ≤ g := Δ.dim_le
  obtain ⟨γ, finite, average_le, jacobian_le⟩ :=
    exists_abs_logJacobian_le F k₀ Δ.atlas.isTranscendenceBasis small
      (dim_le := by omega) (card_le := card.trans hn)
      (size_le := le_trans (by small) hn) hE (isGenericUpTo hP) hJ height_le
  have jacobian_small {u} (hu : ∀ l, u l ∈ Φ) : logJacobian d u ∈ Δ.smallFunctions 75 :=
    Δ.atlas.isTranscendenceBasis.logJacobian_mem_smallPolyRoots
      (GrowthScale.le_dim_of_le_two_pow V.dim.sq_le_two_pow_succ (by omega)) fun l ↦ small (hu l)
  refine ⟨γ, finite, average_le, fun w ↦ ?_⟩
  -- Let `α`, `β` be the local heights of `K`, `D`. The shadow costs `μ`, a local equation `ν`.
  set α := lK.normalised P w
  set β := lD.normalised P w
  set μ := |log (w.abs (shadowError g))|
  set ν := |log (w.abs N)|
  obtain ⟨O, hO⟩ := exists_approximatesPlace H w
  -- At the shadow a frame of units `z` bounds `φ / κ`, and a frame `u` bounds `j(z) / h`.
  obtain ⟨i, z, u, hi, hz, hu, units : ∀ l, O.valuation (z l) = 1,
      regular : O.valuation Δ.φ ≤ O.valuation (Δ.κ i * logJacobian d z),
      logarithmic : O.valuation (logJacobian d z) ≤ O.valuation (Δ.h i * logJacobian d u)⟩ :=
    frames O hO.isOver
  obtain ⟨hκ, hh, -⟩ := Δ.equations i
  have φ_le : w.abs (P.specialization Δ.φ) ≤
      exp (μ + ν - α) * w.abs (P.specialization (logJacobian d z)) := by
    simpa using abs_le_of_valuation_le H hK hκ hO hi 1
      (by simpa using regular) (Δ.mem_smallPolyRoots Δ.form.2) (jacobian_small hz)
  obtain far | near := le_total β w.valueGroupStep
  · -- Far from `D` bound `j(z)` directly. Units of the shadow have values within `μ` of the units.
    have z_le : w.abs (P.specialization (logJacobian d z)) ≤ exp (γ w + μ) :=
      (jacobian_le z hz w).le_of_abs_log_le (abs_nonneg _) fun l ↦
        hO.abs_log_le_of_valuation_eq_one (small (hz l)) (units l)
    grw [φ_le, z_le, ← exp_add, exp_le_exp]
    linarith [min_eq_left far, show 0 ≤ ν from abs_nonneg _]
  · -- Near `D` use `u`. The equation `h` of `D` gains `β`, and the Jacobian of `u` loses a step.
    have z_le : w.abs (P.specialization (logJacobian d z)) ≤
        exp (μ + ν - β) * w.abs (P.specialization (logJacobian d u)) := by
      simpa using abs_le_of_valuation_le H hD hh hO hi 1
        (by simpa using logarithmic) (jacobian_small hz) (jacobian_small hu)
    have u_le : w.abs (P.specialization (logJacobian d u)) ≤ exp (γ w + w.valueGroupStep) := by
      simpa only [w.under_self] using (jacobian_le u hu w).le_pole
    grw [φ_le, z_le, u_le, ← exp_add, ← exp_add, exp_le_exp]
    linarith [min_eq_right near]

/-- **Vojta's inequality with the heights of `τ` as an error.** For `D` with normal crossings and
`P` off `Δ.exceptional E`,
`h_K + h_D ≤ N⁽¹⁾ + δ_F - δ_{k₀} + (J + E η) / n + ∑ v ∈ S, log Norm(v) + 4 log (M N)`. Here `S` is
a finite set of places of `k`, where an infinite place adds `0` to the sum, and `N⁽¹⁾` is the
truncated count outside `S`. Further `δ_F` is the log root discriminant of `F`, `J ≥ 0` bounds the
heights of the values of `τ`, `η = degreeDiscrError k₀ E`, `M = shadowError g`, and the integer `N`
is the modulus of the local heights (`HasModulus`). The integers `n` and `E` are large:
`n ≥ maxSize g` (`hn`) and `E > inequalityConstant (g + [F : k₀]) n` (`hE`). -/
theorem height_add_height_le (S : Finset (Place k)) :
    lK.height P + lD.height P ≤
      lD.truncatedCount P S + (log (rootDiscr F) - log (rootDiscr k₀)) +
        (J + E * degreeDiscrError k₀ E) / n + ∑ v ∈ S, v.logNorm +
        4 * (log (shadowError g) + log (N : ℕ)) := by
  -- By the product formula for `φ(P)` its local bounds have a nonnegative average. The average of a
  -- local height is the height, and that of its truncation is about the truncated count.
  have H : P.pt ∉ Δ.exceptional (maxSize g) :=
    notMem_exceptional_of_le hP (hn.trans ((le_inequalityConstant ..).trans hE.le))
  obtain ⟨γ, finite, average_le, φ_le⟩ :=
    exists_abs_form_le k₀ hK hD crossings hn hE hP hJ height_le
  have finite_K := hK.hasFiniteSupport_normalised (notMem_support_canonical H)
  have finite_D := hD.hasFiniteSupport_normalised (notMem_support_boundary H)
  have finite_min := LocalHeight.hasFiniteSupport_min_valueGroupStep finite_D
  have φ_ne : P.specialization Δ.φ ≠ 0 := Point.specialization_ne_zero
    (isUnitIn_of_isAlgebraicOfSize H Δ.form.2 (left_ne_zero_of_smul Δ.form.1.1))
  have product : lK.height P + lD.height P ≤
      placeAverage (fun w ↦ min (lD.normalised P w) w.valueGroupStep) + placeAverage γ +
        2 * (2 * log (shadowError g) + 2 * log (N : ℕ)) := by
    have nonneg := placeAverage_nonneg_of_abs_le φ_ne φ_le
    rwa [placeAverage_sub, placeAverage_add, placeAverage_add, placeAverage_add,
      placeAverage_const_mul, placeAverage_add, Place.placeAverage_abs_log_abs_natCast,
      Place.placeAverage_abs_log_abs_natCast, ← lK.height_eq_placeAverage,
      ← lD.height_eq_placeAverage, sub_nonneg] at nonneg
  linarith [LocalHeight.placeAverage_min_le_truncatedCount_add finite_D S]

end Inequality

/-- **Vojta's inequality**, truncated and explicit. Let `D` have normal crossings and `0 < ε ≤ 1`.
At the points `P` over `F` off `Δ.exceptional E`,
`h_K + h_D ≤ N⁽¹⁾ + δ_F - δ_{k₀} + ε h_A + E η + 6 log N + ∑ v ∈ S, log Norm(v)`, where `N⁽¹⁾` sums
over the places `w` not above `S` the local height of `D` capped at `log Norm(w)`, and `k₀` is a
subfield of `F`.

* `Δ` gives charts and equations of size `g`, and `m = maxSize g` is the largest size of a
  function in the proof. `E` exceeds `inequalityConstant (g + [F : k₀]) (⌈1 / ε⌉ m)` (`hE`).
* The three local heights are within `|log |N|_w|` of those given by the equations in `Δ`, where the
  chart coordinates are at most `exp |log |M|_w|` for `M = shadowError g`. The mean `2 log N` of
  this bound is lost once for each of `K`, `D`, `A`.
* `δ_F` is the log root discriminant of `F`, and `η = degreeDiscrError k₀ E` is
  `(1 + log [k₀ : ℚ]) ^ E + δ_{k₀}`, so `1` for `k₀ = ℚ`. -/
theorem vojta_inequality {ε : ℝ} (crossings : D.IsNormalCrossings) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hK : Δ.atlas.HasModulus K Δ.κ lK (shadowError g) N)
    (hD : Δ.atlas.HasModulus D Δ.h lD (shadowError g) N)
    (hA : Δ.atlas.HasModulus A Δ.a lA (shadowError g) N) {E : ℕ}
    (hE : inequalityConstant (g + finrank k₀ F) (⌈ε⁻¹⌉₊ * maxSize g) < E)
    (hP : P.pt ∉ Δ.exceptional E) (S : Finset (Place k)) :
    lK.height P + lD.height P ≤
      lD.truncatedCount P S + (log (rootDiscr F) - log (rootDiscr k₀)) + ε * lA.height P +
        E * degreeDiscrError k₀ E + 6 * log (N : ℕ) + ∑ v ∈ S, v.logNorm := by
  -- Apply `height_add_height_le` with `n` above `m / ε` and a bound `J` for the heights of the
  -- values of `τ`.
  set m := maxSize g
  set n := ⌈ε⁻¹⌉₊ * m
  set η := degreeDiscrError k₀ E
  set δ := log (rootDiscr F) - log (rootDiscr k₀)
  have le_n : m ≤ n := Nat.le_mul_of_pos_left _ (Nat.ceil_pos.2 (inv_pos.2 hε))
  have H : P.pt ∉ Δ.exceptional m :=
    notMem_exceptional_of_le hP (le_n.trans ((le_inequalityConstant ..).trans hE.le))
  let M := shadowError g
  let c := 2 * (log (N : ℕ) + log M + 1) -- this is `heightShift g N`
  let J := m * (lA.height P + c)
  have nonneg : 0 ≤ lA.height P + c := height_add_nonneg H hA
  have main : lK.height P + lD.height P ≤ lD.truncatedCount P S + δ + (J + E * η) / n +
      ∑ v ∈ S, v.logNorm + 4 * (log M + log (N : ℕ)) :=
    height_add_height_le k₀ hK hD crossings le_n hE hP (by positivity)
      (height_basis_le_mul_height_big H hA) S
  -- It remains to bound its error terms. The height of `A` pays for `J / n`.
  have div_le : J / n ≤ ε * lA.height P + c := by
    have fraction_le : (⌈ε⁻¹⌉₊ : ℝ)⁻¹ ≤ ε := inv_le_of_inv_le₀ hε (Nat.le_ceil _)
    rw [Nat.cast_mul, mul_comm, mul_div_mul_left _ _ (GrowthScale.cast_pos _ _).ne']
    grw [div_eq_inv_mul, fraction_le, mul_add, mul_le_of_le_one_left (by positivity : 0 ≤ c) hε₁]
  -- One half of `E η` pays for `E η / n`, the other for the losses from the shadows.
  have one_le : 1 ≤ η := one_le_degreeDiscrError k₀ E
  have half : E * η / n ≤ E * η / 2 := by
    gcongr
    exact mod_cast (GrowthScale.two_le ..).trans le_n
  have loss_le : 12 * (log M + 1) ≤ E * η := by
    grw [← one_le, mul_one, ← hE]
    simp only [M, shadowError, factorial, PNat.mk_coe]
    exact mul_log_factorial_le_inequalityConstant (by linarith [finrank_pos (R := k₀) (M := F)])
  unfold c at div_le
  linarith only [main, add_div J (E * η) n, div_le, half, loss_le]

end Presentation

end SmoothProperVariety

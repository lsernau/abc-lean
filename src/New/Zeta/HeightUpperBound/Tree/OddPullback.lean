import New.Lift.FullNorm.Shear
import New.Lift.FullNorm.Rules
import Lib.Polynomial.ProjectiveLine.FourNodes
import New.Zeta.HeightUpperBound.Tree.FamilyFibre

/-!
# Pull-backs with odd ramification at four harmonic points

This file gives the lower bound behind one step (`FourLines`) in the upper bound of the
Castelnuovo–Severi inequality; `X` is the filtration cone of a number field `L ∋ I = √-1`. Let `h`
be the fibre at `I` of the Harder–Narasimhan filtration of weights at `0, 1, -1, ∞`. For a limit `ξ`
of finite degree of filtrations of the trivial bundle by subbundles, `⟪ξ(I), h⟫` is at least the
sum of the *local parabolic degrees* of the weights on `ξ` less the degree of `ξ` (a degree of
quotient bundles, so nonnegative). The idea is to test this with the
pull-back of `ξ` by a map of degree `d` that fixes the four points with odd ramification `e v`,
`∑ e v = 2 d + 2`, and takes `I` to `± I`: the identity for `e = 1`. The degree grows at most
`d`-fold, and a weight `e z` has at least `e` times the local parabolic degree of `z`.

Main result (`MeetsConditions.exists_le_parabolicDegree`): let `η` meet lower bounds `c v` for the
local parabolic degrees of weights `z v`, that is, for what each adds to the parabolic degree, with
the degree bound `Δ`. For the orders `e = 2 (m + a) + 1` at `0, ∞` and `2 m + 1` at `± 1` some
pull-back of `η` has at `I` the fibre of `η` at `± I`, and the parabolic degree at least
`∑ e v c v - d Δ` for the weights `e v • z v`. In `FourLines`, `η` is the curve through the digit
points of the pairs of vectors `(V + s W, W)` (`IsJetCurve`).

Such a map must meet `2 d + 2` linear conditions on `2 d + 2` coefficients, so a count does not give
it. For odd maps `d + 1` coefficients are left for `d` conditions. This is why the points are
harmonic and the orders are odd. The proof does not count: the map is written down from a divided
difference (`RationalMap.exists_fixes_fourMarkedPoints`).
-/

open NumberField Discrete CatZeroCone ModP Filter ParabolicBundle
  LimitBundleFiltration Finset DigitProfile
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}

/-- Pull-back does not lower products with constant filtrations, as it keeps norms, does not
increase distances and fixes the constants. -/
theorem _root_.ParabolicBundle.LimitBundleFiltration.inner_const_le_inner_pullback
    (η : LimitBundleFiltration X) (φ : RationalMap L) (o : X) :
    ⟪η, const o⟫ ≤ ⟪η.pullback φ, const o⟫ := by
  have contracts : IsNormPreservingContraction fun ξ : LimitBundleFiltration X => ξ.pullback φ :=
    MetricLatticeHom.isNormPreservingContraction_mapUltralimit _
  simpa only [pullback_const] using contracts.inner_le_inner_map η (const o)

/-- **Test filtrations at four harmonic points.** Let `η` meet the conditions `Test` with the degree
bound `Δ`. Let `e v` be `2 (m + a) + 1` at `0, ∞` and `2 m + 1` at `± 1`, and `d = 4 m + 2 a + 1`.
Some pull-back `ξ` of `η` has at `I = √-1` the fibre of `η` at `(-1) ^ a I`, and for conditions
`(v, z v, c v)` it has the parabolic degree at least `∑ e v c v - d Δ` for the weights
`e v • z v`. -/
theorem _root_.ParabolicBundle.LimitBundleFiltration.MeetsConditions.exists_le_parabolicDegree
    {η : LimitBundleFiltration X} {Test Δ} (meets : η.MeetsConditions Test Δ) {I : 𝓞 L}
    (sq_eq : I ^ 2 = -1) (m a : ℕ) :
    letI e : _ → ℝ≥0 := onAxes (2 * (m + a) + 1) (2 * m + 1)
    ∃ φ : RationalMap L, (η.pullback φ).fibre (I : L) = η.fibre (((-1) ^ a * I : 𝓞 L) : L) ∧
      ∀ z c : _ → _, (∀ v, Test (fourMarkedPoints _ v) (z v) (c v)) →
        ∑ v, e v * c v - (4 * m + 2 * a + 1) * Δ ≤
          parabolicDegree (fourMarkedPoints L) (fun v => e v • z v) (η.pullback φ) := by
  -- Pull back by a map `φ` of degree `d` that fixes the four points to the orders `e v`.
  set ν := fourMarkedPoints L
  set e : _ → ℝ≥0 := onAxes _ _
  obtain ⟨φ, degree_eq, fixes, value⟩ := RationalMap.exists_fixes_fourMarkedPoints L (m + a) m
  refine ⟨φ, ?_, fun z c tests => ?_⟩
  · -- The map takes `I` to `I ^ d = (-1) ^ a I`.
    replace sq_eq : (I : L) ^ 2 = -1 := mod_cast sq_eq
    rw [fibre_pullback, value _ sq_eq]
    simp [pow_succ, pow_mul, sq_eq, add_right_comm m a, ← two_mul, pow_add]
  let κ (v) := localParabolicDegree (ν v) (z v) η
  have tested {C : Type} [Fintype C] {j : C → Option (Fin 3)} (apart : j.Injective) :
      ∑ w, c (j w) - Δ ≤ ∑ w, κ (j w) - η.degree := by
    simp only [κ, ν, ← map_fourMarkedPoints (algebraMap (𝓞 L) L)]
    exact meets.sum_sub_le (tests <| j ·) ((fourMarkedPoints _).injective.comp apart)
  -- Use the conditions at all four points, and those at `0` and `∞` alone.
  have four : ∑ v, c v - Δ ≤ ∑ v, κ v - η.degree := tested Function.injective_id
  have two : c none + c (some 0) - Δ ≤ κ none + κ (some 0) - η.degree := by
    simpa only [Fin.sum_univ_two] using! tested (j := ![none, some 0]) (by decide)
  -- The orders are `2 m + 1` at each point and `2 a` more at `0` and `∞`.
  have weighted (f : _ → ℝ) :
      ∑ v, e v * f v = (2 * m + 1) * ∑ v, f v + 2 * a * (f none + f (some 0)) := by
    simp [e, Fin.sum_univ_succ]
    ring
  calc ∑ v, e v * c v - (4 * m + 2 * a + 1) * Δ
    _ ≤ ∑ v, e v * κ v - φ.degree * η.degree := by
        -- The degree `d = (2 m + 1) + 2 a + 2 m` leaves `2 m` uses of `deg η ≤ Δ`.
        push_cast [weighted, degree_eq]
        linear_combination (2 * m + 1 : ℝ) * four + (2 * a : ℝ) * two +
          (2 * m : ℝ) * meets.degree_le
    _ ≤ _ := by
        -- This is the bound for a pull-back; the multiplicities of `φ` are the `e v`.
        have orders (v) : e v = (onAxes (2 * (m + a) + 1) (2 * m + 1) v : ℕ) := by
          fin_cases v <;> simp [e]
        simpa only [orders] using!
          meets.finite.sum_sub_le_parabolicDegree_pullback z fixes

end FiltrationCone


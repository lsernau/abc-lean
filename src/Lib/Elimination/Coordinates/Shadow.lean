import Lib.Elimination.Arithmetic.Height
import Lib.Elimination.Coordinates.Sizing
import Lib.Elimination.Arithmetic.Shadow
import Lib.Field.Adjoin
import Lib.NumberField.Place.LocalError
import Lib.Elimination.Coordinates.Frame
import Lib.Elimination.Derivation.Tangent

/-!
# Approximating the places of a number field by valuation rings of a function field

This file turns inequalities at the valuation rings of a function field `K / k` into inequalities
for the values of its functions at a point `z` with coordinates in a number field. It concerns the
*small* functions, the roots of polynomials of bounded degree and height over the coordinates `X`,
and a point where all of these are defined (`IsGenericAtLevel`). A valuation ring `O` *approximates*
a place `w` with error `μ w` if it contains each small `a` with `|z a|_w ≤ 1`, and
`|z a|_w ≤ exp (μ w)` for each small `a ∈ O`. This is `ApproximatesPlace`, defined with an example
in `Lib.Elimination.Arithmetic.Shadow`; such a ring is also called a *shadow* of `w`.

If the chosen constants in `k` have values of height at most `H`, then all places are approximated
by valuation rings over `k`, with errors that form an Arakelov divisor of degree `O(H)`
(`exists_isEffectiveOfDegreeLE_approximatesPlace`). The idea is that a small function integral over
others satisfies a monic equation of bounded size, which bounds its value. So a function that is
not small, but has poles of bounded size, has a substitute for its value (`exists_abs_mul_le`). This
serves for height bounds, in `New.GeneralType.BigPairs.LogTensorBound`, in `Lib.Height.Transfer` and
for pointed curves.

Reference: Weil, Arithmetic on algebraic varieties, 1951.
-/

open Set Size NumberField Real IntermediateField

namespace FunctionField.AffineModel

variable {k K F ν : Type} [Field k] {𝔠 : Finset k} [Field K] [Algebra k K]
    [Field F] [NumberField F]
  [Finite ν] {X : AffineModel k K ν 𝔠} {σ : GrowthScale} {s t : ℕ} {z : Specialization K F}
  {H : ℝ} [CharZero k] (tame : X.IsGenericAtLevel σ s t z) (hH : 1 ≤ H)
  (low : z '' (algebraMap k K '' 𝔠) ⊆ numbersOfHeightLE F H)
include tame hH low

/-- **Every place is approximated by a valuation ring, with total error `O(H)`.** For each place `w`
some valuation ring `O ⊇ k` satisfies: `|z a|_w ≤ 1` implies `a ∈ O`, which implies
`|z a|_w ≤ exp (μ w)`, for all `a` of *level* `s` (with an equation of size at most `σ s`). The
errors `μ` form an effective Arakelov divisor of normalised degree at most `σ (s + 300) * H`. Here
the coordinates have level `s`, the point `z` is defined on all functions of level `t ≥ s + 500`,
and `H ≥ 1` bounds the heights of its values on the chosen constants. -/
theorem IsGenericAtLevel.exists_isEffectiveOfDegreeLE_approximatesPlace
    (hs : s + 500 ≤ t := by omega) :
    ∃ μ, IsEffectiveOfDegreeLE (σ (s + 300) * H) μ ∧
      ∀ w, ∃ O, z.ApproximatesPlace k (X.smallFunctions σ s) (μ w) w O := by
  -- The small constants `S` are bounded in number and their values have height `O(H)`, so these
  -- values are at most `exp (m w)` for an effective `m` of degree `O(H)`.
  have absorbs := tame.absorbs
  let S := algebraMap k K '' smallPolyRoots (σ (s + 200)) 𝔠
  have S_small : S ⊆ X.smallFunctions σ (s + 200) := image_smallPolyRoots_subset
  have := (X.finite_smallFunctions.subset S_small).fintype
  have card : Fintype.card S ≤ σ (s + 206) := by simpa using tame.ncard_le absorbs S_small
  have root (e : S) : z e ∈ smallPolyRoots (σ (s + 200)) (z '' (algebraMap k K '' 𝔠)) :=
    (tame.generic.mono le_rfl subset_union_left).val_mem_smallPolyRoots
      (by simpa using image_smallPolyRoots_subset (U := ∅) e.2)
  obtain ⟨m, cost, abs_le⟩ := exists_isEffectiveOfDegreeLE_abs_le fun e : S ↦ z e
  replace cost : IsEffectiveOfDegreeLE (σ (s + 211) * H) m := cost.mono <|
    (affineAbsLogHeight_le_sum _).trans <|
      sum_absLogHeight₁_le_mul_of_mem_smallPolyRoots absorbs (by small) root hH low
  -- The error `μ` is the bound for polynomials of size `b` in numbers at most `exp (m w)`.
  let b := σ (s + 61)
  let μ (w : Place F) := b * (m w + w.arch)
  have budget : b * (σ (s + 211) + 1) ≤ σ (s + 300) := by
    unfold b
    small
  have degree : IsEffectiveOfDegreeLE (σ (s + 300) * H) μ := by
    refine ((cost.add isEffectiveOfDegreeLE_arch).const_mul b.cast_nonneg).mono ?_
    grw [hH, ← budget]
    push_cast
    linarith
  have regular : z.IsGenericUpTo (σ (s + 10)) _ := tame.generic.mono (σ.mono (by omega)) le_rfl
  refine ⟨μ, degree, fun w ↦ z.exists_approximatesPlace_of_abs_le (toFinite _) regular
    (degree.nonneg w) fun a Y members inverse integral le_one ↦ ?_⟩
  -- A small function `a` that is integral over a set `Y` of others, among them its inverse, is a
  -- polynomial of size `b` in `Y` and `S`. Evaluate it at the point.
  have family := tame.isSmallFamily absorbs members
  have polynomial : a ∈ smallPolyValues b (S ∪ Y) :=
    family.mem_smallPolyValues_smallPolyRoots_of_isIntegral absorbs inverse integral
  have value : z a ∈ smallPolyValues b (z '' (S ∪ Y)) := z.map_mem_smallPolyValues
    (union_subset (fun _ hc ↦ tame.mem_domain (S_small hc)) fun _ hy ↦ regular (members (.inr hy)))
    polynomial
  have bounded : ∀ x ∈ z '' (S ∪ Y), w.abs x ≤ exp (m w) := by
    rintro _ ⟨c, constant | mem, rfl⟩
    · exact abs_le w ⟨c, constant⟩
    · exact (le_one c mem).trans (one_le_exp (cost.nonneg w))
  exact abs_le_exp_of_mem_smallPolyValues w.abs (cost.nonneg w) bounded value

/-- **A function with poles of bounded size has a value, up to a small loss.** A function
has *level* `s` if it has an equation of degree and height bounded by `σ s` over the transcendence
basis and the chosen constants. At each valuation ring `O ⊇ k` let `|f a| ≤ |b|` for some `a ≠ 0`
and `b` of level `s`. The function `f ≠ 0` itself may have no bounded equation, and then need not be
defined at `z`. Still some number `c ≠ 0` behaves like `z f`: each place `w` has a valuation ring
`V ⊇ k` that nearly decides `|z a|_w ≤ 1` for `a` of level `s` (`ApproximatesPlace`), and
`|f a| ≤ |b|` at `V` implies `|c · z a|_w ≤ exp (μ w) |z b|_w` for `a` and `b` of level `s`. The
losses `μ` form an effective Arakelov divisor of degree at most `σ (s + 600) * H`, where `H ≥ 1`
bounds the heights of the values of the chosen constants. Here the coordinates have level `s`, the
point `z` is generic up to level `t ≥ s + 800`, and each term `σ (r + 1)` exceeds a tower of
exponentials of height `σ r` (`hσ`). -/
theorem IsGenericAtLevel.exists_abs_mul_le (hσ : σ.Absorbs (ack 4)) (hs : s + 800 ≤ t) {f : K}
    (ne : f ≠ 0)
    (bounded : ∀ O : ValuationSubring K, O.IsOver k → ∃ a ∈ X.smallFunctions σ s,
      ∃ b ∈ X.smallFunctions σ s, a ≠ 0 ∧ O.valuation (f * a) ≤ O.valuation b) :
    ∃ c ≠ (0 : F), ∃ μ, IsEffectiveOfDegreeLE (σ (s + 600) * H) μ ∧
      ∀ w, ∃ V, z.ApproximatesPlace k (X.smallFunctions σ s) (μ w) w V ∧
        ∀ a ∈ X.smallFunctions σ s, ∀ b ∈ X.smallFunctions σ s,
          V.valuation (f * a) ≤ V.valuation b → w.abs (c * z a) ≤ exp (μ w) * w.abs (z b) := by
  -- View `f * y ∈ O`, for `y` in the set `T` of functions of level `s + 10`, as a test on `f`. At
  -- each `O` the function `f` passes some test `y = a / b ≠ 0`.
  let T := X.smallFunctions σ (s + 10)
  have poles (O : ValuationSubring K) (hO : O.IsOver k) : ∃ y ∈ T, y ≠ 0 ∧ f * y ∈ O :=
    have ⟨a, ha, b, hb, a_ne, le⟩ := bounded O hO
    ⟨a / b, div_mem_smallPolyRoots ha hb, div_ne_zero a_ne fun zero ↦ by simp_all,
      mul_div_assoc f a b ▸ O.div_mem_of_valuation_le le⟩
  -- So `f` is a combination of small functions `g` that pass at each `O` the tests that `f` passes
  -- at a twin `V`, a ring with the same members of `T`. Take `c = z g` for one such `g ≠ 0`.
  have spanned : f ∈ Submodule.span k {g ∈ X.smallFunctions σ (s + 250) |
      ∀ O : ValuationSubring K, O.IsOver k → ∃ V : ValuationSubring K, V.IsOver k ∧
        T ∩ V = T ∩ O ∧ ∀ y ∈ T, f * y ∈ V → g * y ∈ O} :=
    (tame.mono le_self_add).mem_span_of_exists_mul_mem hσ poles
  obtain ⟨g, ⟨small, passes⟩, g_ne : g ≠ 0⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span spanned .id ne
  obtain ⟨μ, effective, rings⟩ :=
    (tame.mono (s.le_add_right 300)).exists_isEffectiveOfDegreeLE_approximatesPlace hH low
  refine ⟨z g, tame.map_ne_zero small g_ne, μ, effective, fun w ↦ ?_⟩
  -- Let `O` approximate `w`. Its twin `V` does so too, at level `s`.
  obtain ⟨O, approximates : z.ApproximatesPlace k (X.smallFunctions σ (s + 300)) (μ w) w O⟩ :=
    rings w
  obtain ⟨V, hV, twin, tests⟩ := passes O approximates.isOver
  refine ⟨V, approximates.of_inter_eq (by small) hV (inter_eq_inter_mono_left twin (by small [T])),
    fun a ha b hb le ↦ ?_⟩
  -- The test `a / b` turns `|f a| ≤ |b|` at `V` into `|g a| ≤ |b|` at `O`.
  replace le : O.valuation (g * a) ≤ O.valuation b := by
    obtain rfl | b_ne := eq_or_ne b 0
    · simp_all
    rw [ValuationSubring.valuation_le_iff_div_mem _ b_ne, mul_div_assoc] at le ⊢
    exact tests _ (div_mem_smallPolyRoots ha hb) le
  -- Both `g * a` and `b` have level `s + 260`, within the range that `O` approximates.
  calc w.abs (z g * z a) = w.abs (z (g * a)) := by rw [tame.map_mul small ha]
    _ ≤ exp (μ w) * w.abs (z b) :=
      approximates.abs_le_mul_of_valuation_le (s := s + 260) (by small) (by small) le

end FunctionField.AffineModel


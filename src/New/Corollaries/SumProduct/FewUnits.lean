import Lib.Elimination.Tactic
import Lib.Field.Adjoin
import Lib.Height.Discriminant
import New.Vojta.Inequality.LogJacobianBound

/-!
# Few units are near one

This file is the arithmetic half of part (iv) of the sum–product theorem (plan in `Main`):
it bounds the number of units near one, while `SumProduct.Main` finds many among the ratios
`c / c'`. Let `K` be a number field of degree `d`. A *divisor* `Δ` is a real function of finite
support on the places, and its *degree* `L` is its average. It asks for `|x - 1|_w` below about
`exp (-Δ w) |x|_w`; the *total depth* of `x` is the part of `L` from the places where `x` satisfies
this. A *unit near one* (`IsUnitNearOne`) is a unit outside the support of `Δ`, of height at most
`u L` and total depth at least `L / u`, for a constant `u ≥ d`.

Main result (`encard_isUnitNearOne_le_tower`): if `Δ` is positive on its support, and at a prime at
least `-log |π|_w` for a uniformiser `π`, the number of these units is bounded in terms of `u`.
Apply Vojta's inequality, in the form of the log Jacobian bound, to `k`
units as one point of `(ℙ¹ ∖ {0, 1, ∞}) ^ k`. The depths add up to `k L / u`, while primes and
discriminant count once, for about `6 u⁵ L` (`sum_depth_le`). So `k = 7 u⁶` units have bounded
height (`absLogHeight₁_le_of_isUnitNearOne`), unless they have a *small relation*: they are a zero
of a nonzero integer polynomial of bounded degree and coefficients. But units of bounded height have
a small relation too. So all `k`-tuples of units near one lie on one hypersurface of bounded degree,
and this degree bounds the number of the units (`encard_isUnitNearOne_le_two_pow`).
-/

open Finset Real NumberField Module IntermediateField Size Growth

namespace SumProduct

variable {K : Type} [Field K] [NumberField K] {k E : ℕ} {x : Fin k → K} {Δ : Place K →₀ ℝ}

/-! Notation for a place `w` above `p` or `∞`. The absolute value `w.abs` extends the usual one of
`ℚ`, and `placeAverage f = (∑ [K_w : ℚ_p] * f w) / [K : ℚ]`. At a prime
`w.valueGroupStep = -log |π|_w` for a uniformiser `π`, so `[K_w : ℚ_p] * w.valueGroupStep` is
`log N(w)`; at an infinite place the step is `0`. -/

/-- `x` is close to one at `w`, to *depth* `t`: `|x - 1|` is at most `exp (-t) |x|` at a prime `w`,
and at most `exp (20 - t) |x|` at an infinite place (`w.arch` is `0` or `1` accordingly). For
example `1 + 1 / n` is close to one at the real place to depth `log n`. The `20` covers the factor
`24 ^ 5` that is lost there because the absolute value is not ultrametric (`Place.exists_grids`). -/
def IsCloseToOne (w : Place K) (t : ℝ) (x : K) : Prop :=
  w.abs (x - 1) ≤ exp (20 * w.arch - t) * w.abs x

open Classical in
variable (Δ) in
/-- The part of the divisor `Δ` at the places `w` where `x` is close to one to depth `Δ w`
(`IsCloseToOne`); it is `0` at the other places. Its degree is the *total depth* of `x`. -/
noncomputable abbrev depth (x : K) : Place K →₀ ℝ :=
  Δ.filter fun w ↦ IsCloseToOne w (Δ w) x

variable (Δ) in
/-- A unit near one for a divisor `Δ` of degree `L = placeAverage Δ`: a unit outside the support of
`Δ`, of height at most `u L` and of total depth at least `L / u`. So the depth is a fixed share of
the bound for the height. Example: `x = 9 / 8` over `ℚ` and `u = 2`, where `Δ` is `log 2`, `log 3`,
`log 9` at `2`, `3`, `∞`. The depth `log 9` is attained at infinity, where `|x - 1| = |x| / 9`, and
`L = log 54`. -/
structure IsUnitNearOne (u : ℝ) (x : K) : Prop where
  abs_eq_one : ∀ w, Δ w = 0 → w.abs x = 1
  height_le : absLogHeight₁ x ≤ u * placeAverage Δ
  le_depth : placeAverage Δ / u ≤ placeAverage (depth Δ x)

variable {u : ℕ} (hu : finrank ℚ K ≤ u)

include hu in
/-- For a prime `w` of `K` above the prime `w'` of a subfield `F`, with uniformisers `π` and `π'`,
we have `-log |π'|_w ≤ u (-log |π|_w)`, as the ramification index is at most
`[K : F] ≤ [K : ℚ] ≤ u`. At infinite places both sides are `0`. -/
theorem _root_.NumberField.Place.valueGroupStep_under_le (F : Type) [Field F] [NumberField F]
    [Algebra F K] : ∀ w : Place K, (w.under F).valueGroupStep ≤ u * w.valueGroupStep
  | .infinite _ => by simp
  | .finite p => by
    have nonneg := (Place.finite p).valueGroupStep_nonneg
    grw [Place.valueGroupStep_under, ← hu, ← finrank_top_le_finrank_of_isScalarTower ℚ F K,
      ← p.ramificationIdx_le_finrank (K := F)]

section Vojta

/-! Let `k` numbers `x i` have heights at most `H` and be a zero of no nonzero integer polynomial of
size `E` (degree `≤ E`, `ℓ¹`-norm `≤ 2 ^ E`), for `E` large against `k` and `u ≥ [K : ℚ]`. In
`inequalityConstant (2 k + u) 3` the first argument bounds `k + [K : ℚ]` and the number `2 k` of the
`x i` and `x i - 1`, and `3` is the size of their equations. -/

variable {H : ℝ} (hE : Vojta.inequalityConstant (2 * k + u) 3 ≤ E)
  (free : ¬ HasSmallRelation E ∅ x) (hH : 0 ≤ H) (height_le : ∀ i, absLogHeight₁ (x i) ≤ H)
include hE free

omit [NumberField K] in
/-- Numbers without a small relation are neither `0` nor `1`, which are roots of size `2 ≤ E`. -/
theorem sub_ne_zero_of_not_hasSmallRelation (i) (j : Fin 2) : x i - j.val ≠ 0 := by
  refine sub_ne_zero.2 fun eq ↦ free (.of_mem_smallPolyRoots (i := i) ?_)
  have two_le : 2 ≤ E := by linarith [Vojta.le_inequalityConstant (2 * k + u) 3]
  exact eq ▸ smallPolyRoots_mono two_le le_rfl
    (mem_smallPolyRoots_succ_of_mem_smallPolyValues (natCast_mem_smallPolyValues j.is_le))

include hu hH height_le

/-- The log Jacobian bound for the numbers `x i - j i`, whose logarithmic Jacobian on the vectors
`x i ∂/∂(x i)` is `∏ x i / (x i - j i)`. Let the `x i` have heights at most `H` and be a zero of no
nonzero integer polynomial of size `E`. There is a function `γ` on the places with average at most
`log |D_K| / [K : ℚ] + H + E` such that, for all `j i ∈ {0, 1}`, this product is at most `exp (γ w)`
at `w` up to one simple pole (`LEUpToSimplePole`): it is at most `exp (γ w) / |π|_w` for a
uniformiser `π`, and at most `exp (γ w)` if the `x i - j i` are units at `w`. -/
theorem exists_leUpToSimplePole_prod_div :
    ∃ γ : Place K → ℝ, γ.HasFiniteSupport ∧ placeAverage γ ≤ log (rootDiscr K) + (H + E) ∧
      ∀ (j : Fin k → Fin 2) (w : Place K), Vojta.LEUpToSimplePole K w (fun i ↦ x i - (j i).val)
        (γ w) (∏ i, x i / (x i - (j i).val)) := by
  -- Apply the log Jacobian bound to the point `z` with the coordinates `x i` and `x i - 1`. On the
  -- vectors `x i ∂/∂(x i)` the form `⋀ dlog (x i - j i)` has the value `∏ x i / (x i - j i)`. The
  -- coordinates are the values of small polynomials `P` at `z ∘ c = x`.
  let z (l : Fin k × Fin 2) := x l.1 - l.2.val
  let c (i : Fin k) : Fin k × Fin 2 := (i, 0)
  let P (l : Fin k × Fin 2) : MvPolynomial (Fin k) ℤ := .X l.1 - .C l.2.val
  have value (l) : z l = (P l).aeval (z ∘ c) := by simp [z, c, P]
  have size (l) : PolySizeLE 2 (P l) :=
    mem_smallPolyValues_range_X.1 <|
      sub_mem_smallPolyValues_succ_of_mem ⟨_, rfl⟩ (natCast_mem_smallPolyValues l.2.is_le)
  have root (l) : z l ∈ smallPolyRoots 3 (Set.range (z ∘ c)) :=
    mem_smallPolyRoots_succ_of_mem_smallPolyValues (value l ▸ (size l).aeval_mem _)
  replace free : ¬ HasSmallRelation E ∅ (z ∘ c) := by simpa [z, c, Function.comp_def]
  -- Take tangent vectors `v` dual to `x` with bounded logarithmic Jacobians.
  let C := log (rootDiscr K) - log (rootDiscr ℚ) + (H + E * degreeDiscrError ℚ E) / (3 : ℕ)
  obtain ⟨v, tangent : ∀ b, v b ∈ relationTangentSpace 3 z,
      dual : ∀ b i, v b (c i) = if b = i then 1 else 0, bounded : Vojta.LogJacobiansLE K z C v⟩ :=
    Vojta.exists_logJacobiansLE_of_not_hasSmallRelation K ℚ root (dim_le := by simp; omega)
      (B_pos := three_pos) (card_le := by simp; omega) hE free hH (height_le := by simpa [z, c])
  have C_le : C ≤ log (rootDiscr K) + (H + E) := by
    simpa [C, degreeDiscrError] using div_le_self (add_nonneg hH E.cast_nonneg) (by norm_num)
  -- They move `x i - 1` as they move `x i`.
  have moves (b l) : v b l = if b = l.1 then 1 else 0 := by
    rw [apply_eq_derivAlong_of_lt (tangent b) (size l) (by omega) (value l),
      map_sub, MvPolynomial.derivAlong_C]
    simp [dual]
  -- The multiples `v' b = x b • v b` are the vectors `x b ∂/∂(x b)`, and the bound passes to them.
  let v' := Matrix.diagonal x * Matrix.of v
  have moves' (b l) : v' b l = if b = l.1 then x b else 0 := by simp [v', moves]
  obtain ⟨γ, finite, average_le : placeAverage γ ≤ C, jacobian_le : ∀ I w,
      Vojta.LEUpToSimplePole K w (z ∘ I) (γ w) (Matrix.of fun b i ↦ v' b (I i) / z (I i)).det⟩ :=
    bounded.mul (.diagonal x)
  refine ⟨γ, finite, average_le.trans C_le, fun j w ↦ ?_⟩
  -- The logarithmic Jacobian matrix of the `x i - j i` on the `v' b` is diagonal.
  have diagonal : (Matrix.of fun b i ↦ v' b (i, j i) / z (i, j i)) =
      .diagonal fun i ↦ x i / z (i, j i) := by
    ext b i
    simp +contextual [moves', Matrix.diagonal_apply, ite_div]
  simpa only [diagonal, Matrix.det_diagonal] using! jacobian_le (fun i ↦ (i, j i)) w

/-- **A form of Vojta's inequality on a power of the line without `0`, `1`, `∞`**, place by place.
Let the
`x i` have heights at most `H` and satisfy no relation of size `E`. There is an error term `γ`, a
function on the places with average at most `log |D_K| / [K : ℚ] + H + E`, such that
`∑ log⁺ |x i / (x i - 1)|_w ≤ γ w - log |π|_w`, and `γ w ≥ 0` where all `x i` are units. Here `π` is
a uniformiser at a prime, and `|π|_w = 1` at an infinite place. The term `log |π|_w` appears once,
however many `x i - 1` vanish at `w`. Averaged over the places, this bounds the proximity to `1` by
a truncated count, the discriminant and an error. -/
theorem vojta_inequality_sum_posLog :
    ∃ γ : Place K → ℝ, γ.HasFiniteSupport ∧ placeAverage γ ≤ log (rootDiscr K) + (H + E) ∧
      (∀ w, ∑ i, log⁺ (w.abs (x i / (x i - 1))) ≤ γ w + w.valueGroupStep) ∧
      ∀ w, (∀ i, w.abs (x i) = 1) → 0 ≤ γ w := by
  -- Both claims are bounds for a product `∏ x i / (x i - j i)`.
  obtain ⟨γ, finite, average_le, prod_le⟩ :=
    exists_leUpToSimplePole_prod_div hu hE free hH height_le
  have ne := sub_ne_zero_of_not_hasSmallRelation hE free
  refine ⟨γ, finite, average_le, fun w ↦ ?_, fun w unit ↦ ?_⟩
  · -- Take `x i - 1` where it is smaller than `x i`, else `x i`. The bound allows one simple pole.
    have choice (i) : ∃ j : Fin 2,
        log⁺ (w.abs (x i / (x i - 1))) = log (w.abs (x i / (x i - j.val))) := by
      -- `log⁺ a` is `0` (take `j = 0`) or `log a` (take `j = 1`).
      simp [posLog, le_total]
    choose j eq using choice
    have pos (i) : 0 < w.abs (x i / (x i - (j i).val)) :=
      w.abs.pos (div_ne_zero (by simpa using ne i 0) (ne i _))
    rw [← exp_le_exp]
    calc exp (∑ i, log⁺ (w.abs (x i / (x i - 1))))
      _ = w.abs (∏ i, x i / (x i - (j i).val)) := by
        simp only [eq, exp_sum, exp_log (pos _), map_prod]
      _ ≤ exp (γ w + w.valueGroupStep) := by simpa only [w.under_self] using (prod_le j w).le_pole
  · -- Where the `x i` are units, take them all: the product is one, and no pole is needed.
    have le : w.abs (∏ i, x i / (x i - (0 : Fin 2).val)) ≤ exp (γ w + 0) :=
      (prod_le 0 w).le_of_abs_log_le le_rfl (by simp [unit])
    simpa [unit] using le

/-- Vojta's inequality for the proximity to `1` without the discriminant of `K`. Let `u ≥ [K : ℚ]`,
and let the `x i` have heights at most `H` and satisfy no relation of size `E`. There is a function
`γ` on the places with average at most `4 u ^ 4 (H + 1) + H + E` such that
`∑ log⁺ |x i / (x i - 1)|_w ≤ γ w - u log |π|_w`, and `γ w ≥ 0` where all `x i` are units. Here `π`
is a uniformiser at a prime, and `|π|_w = 1` at an infinite place. -/
theorem vojta_inequality_sum_posLog_of_height_le :
    ∃ γ : Place K → ℝ, γ.HasFiniteSupport ∧ placeAverage γ ≤ 4 * u ^ 4 * (H + 1) + (H + E) ∧
      (∀ w, ∑ i, log⁺ (w.abs (x i / (x i - 1))) ≤ γ w + u * w.valueGroupStep) ∧
      ∀ w, (∀ i, w.abs (x i) = 1) → 0 ≤ γ w := by
  -- Work in the field `F` of the `x i`. Their heights bound its discriminant (Silverman).
  set F := adjoin ℚ (Set.range x)
  let y (i) : F := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have F_le : finrank ℚ F ≤ u := (finrank_bot_le_finrank_of_isScalarTower ℚ F K).trans hu
  have y_le (i) : absLogHeight₁ (y i) ≤ H := by
    simpa [← absLogHeight₁_map (algebraMap F K), y] using height_le i
  have discr_le : log (rootDiscr F) ≤ 4 * u ^ 4 * (H + 1) := by
    grw [log_rootDiscr_le_log_abs_discr, log_abs_discr_le_of_generators_height_le
      (adjoin_range_coord_eq_top ℚ x) hH (Set.forall_mem_range.2 y_le), F_le]
  have y_free : ¬ HasSmallRelation E ∅ y := fun relation ↦ free <| by
    simpa using! (hasSmallRelation_map_iff (algebraMap F K).injective).2 relation
  obtain ⟨γ, finite, average_le, sum_le, nonneg⟩ :=
    vojta_inequality_sum_posLog F_le hE y_free hH y_le
  -- Read each place of `K` at the place of `F` below it.
  refine ⟨(γ <| ·.under F), Place.hasFiniteSupport_comp_under K finite,
    by grw [placeAverage_under K finite, average_le, discr_le], fun w ↦ ?_,
    fun w unit ↦ nonneg _ (by simpa [← Place.abs_algebraMap, y] using unit)⟩
  grw [← w.valueGroupStep_under_le hu F]
  simpa [← Place.abs_algebraMap, y] using sum_le (w.under F)

/-- **Vojta's inequality bounds the total depth.** Let the `k` numbers `x i` have heights at most
`H` and satisfy no relation of size `E`. Let them be units outside the support of the divisor `Δ`,
and on this support let `Δ w` be at least `w.valueGroupStep` (`-log |π|_w` for a uniformiser `π`, or
`0` at an infinite place). The total depth of `x i` is the degree of the part of `Δ` at the places
where it is close to one (`depth`). These add up to at most `20 k + 4 u ^ 4 (H + 1) + H + E + u L`,
where `u ≥ [K : ℚ]` and `L` is the degree of `Δ`. The point is that `H` and `L` count once for all
`k` numbers; only the loss `20` at the infinite places (`IsCloseToOne`) is paid `k` times. -/
theorem sum_depth_le (step_le : ∀ w, Δ w ≠ 0 → w.valueGroupStep ≤ Δ w)
    (unit : ∀ i w, Δ w = 0 → w.abs (x i) = 1) :
    ∑ i, placeAverage (depth Δ (x i)) ≤
      20 * k + (4 * u ^ 4 * (H + 1) + (H + E)) + u * placeAverage Δ := by
  -- The depth is at most the proximity to `1`, up to `20` at infinite places. All depths are
  -- gained, and one pole is lost.
  obtain ⟨γ, finite, average_le, sum_le : ∀ w,
      ∑ i, log⁺ (w.abs (x i / (x i - 1))) ≤ γ w + u * w.valueGroupStep, γ_nonneg⟩ :=
    vojta_inequality_sum_posLog_of_height_le hu hE free hH height_le
  have ne := sub_ne_zero_of_not_hasSmallRelation hE free
  have depth_le (w i) : depth Δ (x i) w ≤ 20 * w.arch + log⁺ (w.abs (x i / (x i - 1))) := by
    rw [Finsupp.filter_apply]
    split_ifs with close
    · have le : exp (Δ w - 20 * w.arch) ≤ w.abs (x i / (x i - 1)) := by
        grw [map_div₀, le_div_iff₀ (by simpa using ne i 1), show w.abs (x i - 1) ≤ _ from close,
          ← mul_assoc, ← exp_add]
        simp
      grw [posLog, ← le_max_right, ← le]
      simp
    · exact add_nonneg (by positivity) posLog_nonneg
  have local_le (w) : ∑ i, depth Δ (x i) w ≤ k * 20 * w.arch + (γ w + u * Δ w) := by
    by_cases zero : Δ w = 0
    · simp [zero, Finsupp.filter_apply]
      positivity [γ_nonneg w (unit · w zero)]
    grw [depth_le, ← step_le w zero, ← sum_le w]
    simp [sum_add_distrib, mul_assoc]
  -- Average over the places.
  grw [← placeAverage_sum, placeAverage_mono local_le, placeAverage_add, placeAverage_add,
    average_le]
  simp [placeAverage_const_mul, mul_comm, add_assoc]

omit hH height_le in
/-- **Units near one without a small relation have bounded height.** Let `u ≥ [K : ℚ]`, and let the
divisor `Δ`, of degree `L`, be at least `-log |π|_w` on its support (`π` a uniformiser). Take
`k ≥ 7 u ^ 6` units outside this support, of height at most `u L`, each close to one at places that
make up at least `L / u` of the degree (`IsUnitNearOne`). Let no nonzero integer polynomial of
degree at most `E` and `ℓ¹`-norm at most `2 ^ E` vanish at them, where `E` is at least the constant
of Vojta's inequality. Then their heights are at most `20 k + 4 u ^ 4 + E`, the terms of
`sum_depth_le` that do not grow with `L`. -/
theorem absLogHeight₁_le_of_isUnitNearOne (step_le : ∀ w, Δ w ≠ 0 → w.valueGroupStep ≤ Δ w)
    (hk : 7 * u ^ 6 ≤ k) (near : ∀ i, IsUnitNearOne Δ u (x i)) (i : Fin k) :
    absLogHeight₁ (x i) ≤ 20 * k + 4 * u ^ 4 + E := by
  -- The depths add up to at least `7 u ^ 5 L`, and Vojta's inequality allows about `6 u ^ 5 L`.
  have one_le : (1 : ℝ) ≤ u := mod_cast finrank_pos.trans_le hu
  set L := placeAverage Δ
  have L_nonneg : 0 ≤ L := placeAverage_nonneg fun w ↦ by grind [w.valueGroupStep_nonneg]
  have le_k : (7 * u ^ 6 : ℝ) ≤ k := mod_cast hk
  have le := calc 7 * u ^ 5 * L
    _ = 7 * u ^ 6 * (L / u) := by field
    _ ≤ ∑ _ : Fin k, L / u := by simpa using by gcongr
    _ ≤ ∑ i, placeAverage (depth Δ (x i)) := sum_le_sum fun i _ ↦ (near i).le_depth
    _ ≤ 20 * k + (4 * u ^ 4 * (u * L + 1) + (u * L + E)) + u * L :=
        sum_depth_le hu hE free (by positivity) (near · |>.height_le) step_le (near · |>.abs_eq_one)
  have le_pow : u * L ≤ u ^ 5 * L := by bound
  calc absLogHeight₁ (x i) ≤ u * L := (near i).height_le
    _ ≤ _ := by linarith

end Vojta

/-! ### The bound -/

variable (step_le : ∀ w, Δ w ≠ 0 → w.valueGroupStep ≤ Δ w)
include hu step_le

/-- A bound for the number of units near one by a term of a fast growing sequence `σ`
(`GrowthScale`). Let the divisor `Δ`, of degree `L`, be at least `-log |π|_w` on its support (`π` a
uniformiser). Count the units outside this support, of height at most `u L`, that are close to one
at places which make up at least `L / u` of the degree (`IsUnitNearOne`). Let `k ≥ 7 u ^ 6`, and let
the index `t` be large: `k + u` is at most `σ.dim t`, the bound for numbers of variables that comes
with `σ`, and `σ t` bounds the constant of Vojta's inequality for the `2 k` coordinates `x i`,
`x i - 1` in a field of degree at most `u` (`hE`). Then there are at most `2 ^ σ (t + 15)` such
units. -/
theorem encard_isUnitNearOne_le_two_pow {σ : GrowthScale} {t : ℕ} (hk : 7 * u ^ 6 ≤ k)
    (le_dim : k + u ≤ σ.dim t) (hE : Vojta.inequalityConstant (2 * k + u) 3 ≤ σ t) :
    {x | IsUnitNearOne Δ u x}.encard ≤ (2 ^ σ (t + 15) : ℕ) := by
  -- Every `k`-tuple of units near one has a relation of size `σ (t + 11)`.
  have related (x : Fin k → K) (near : ∀ i, IsUnitNearOne Δ u (x i)) :
      HasSmallRelation (σ (t + 11)) ∅ x := by
    by_cases related : HasSmallRelation (σ t) ∅ x
    · exact related.mono (by small) le_rfl
    -- Otherwise the `x i` have bounded height; each sum or product in the bound costs a level of
    -- `σ`.
    have level : 20 * k + 4 * u ^ 4 + σ t ≤ σ (t + 9) := by small
    have height_le (i) := calc absLogHeight₁ (x i)
      _ ≤ 20 * k + 4 * u ^ 4 + σ t :=
        absLogHeight₁_le_of_isUnitNearOne hu hE related step_le hk near i
      _ ≤ σ (t + 9) := mod_cast level
    -- So the first of them is a root of a small polynomial, and that is a relation of `x`.
    have k_pos : 0 < k := hk.trans_lt' (by positivity [finrank_pos.trans_le hu])
    have root : x ⟨0, k_pos⟩ ∈ smallPolyRoots (σ (t + 11)) ∅ :=
      mem_smallPolyRoots_empty_of_absLogHeight₁_le (by small) (height_le _)
    exact .of_mem_smallPolyRoots (smallPolyRoots_mono le_rfl (Set.empty_subset _) root)
  -- All such tuples lie on one hypersurface `Q = 0`, and the degree of `Q` bounds the count.
  obtain ⟨Q, Q_ne, Q_small, vanishes⟩ := exists_common_equation_of_hasSmallRelation (k := K)
    (τ := Fin k) Set.finite_empty (n := k) (by simp) (σ (t + 11))
  have on_grid (x : Fin k → K) (near : ∀ i, IsUnitNearOne Δ u (x i)) : Q.eval x = 0 :=
    vanishes K x (by simpa using related x near)
  calc {x | IsUnitNearOne Δ u x}.encard
    _ ≤ Q.totalDegree := Q.encard_le_totalDegree_of_eval_eq_zero Q_ne on_grid
    _ ≤ (2 ^ σ (t + 15) : ℕ) := by
        grw [totalDegree_le_of_mem_smallPolysOver Q_small]
        exact Nat.cast_le.2 (Nat.pow_le_pow_right two_pos (by small))

/-- **Few units are near one.** Let `u ≥ [K : ℚ]` (`hu`). Let the divisor `Δ` be positive on its
support, and at each prime `w` of it at least `-log |π|_w`, for a uniformiser `π` at `w`
(`step_le`). Then the number of units near one for `Δ`, of degree `L` (`IsUnitNearOne`: units
outside the support of `Δ`, of height at most `u L` and total depth at least `L / u`), is bounded in
terms of `u` alone: if `u` is at most a tower of three twos with `y` on top, the number is at most a
tower of nine twos with `y + 20` on top. -/
theorem encard_isUnitNearOne_le_tower {y : ℕ} (u_le_tower : u ≤ tower 3 y) :
    {x | IsUnitNearOne Δ u x}.encard ≤ tower 9 (y + 20) := by
  -- Take `k = 7 u ^ 6` units at a time. The constant of Vojta's inequality is then at most a tower
  -- of five twos with a polynomial `t` in `u` on top. That is `σ t` for the scale `σ` of such
  -- towers, and `2 ^ σ (t + 15)` is a tower of six twos.
  let k := 7 * u ^ 6
  let t := 3 + (2 * k + u) + (100 * (2 * k + u + 1)) ^ 4
  let σ := GrowthScale.fixedTower 2
  have hE : Vojta.inequalityConstant (2 * k + u) 3 ≤ σ t := Vojta.inequalityConstant_le_tower _ _
  have le_dim : k + u ≤ σ.dim t := (le_tower 4 t).trans' (by omega)
  -- As a polynomial in `u ≤ tower 3 y`, the number `t + 15` is at most `tower 3 (y + 20)`.
  have t_le : t + 15 ≤ GrowthScale.fixedTower 0 (y + 20) := by
    unfold t k
    small [show u ≤ GrowthScale.fixedTower 0 y from u_le_tower]
  calc {x | IsUnitNearOne Δ u x}.encard
    _ ≤ (2 ^ σ (t + 15) : ℕ) := encard_isUnitNearOne_le_two_pow hu step_le le_rfl le_dim hE
    _ ≤ tower 6 (tower 3 (y + 20)) := Nat.cast_le.2 (tower_mono (k := 6) le_rfl t_le)
    _ = tower 9 (y + 20) := by rw [tower_tower]

end SumProduct

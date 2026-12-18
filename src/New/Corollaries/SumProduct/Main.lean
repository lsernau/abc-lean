import New.Corollaries.SumProduct.EntropyBounds
import New.Corollaries.SumProduct.FewUnits

/-!
# The sum–product theorem for three sets

This is the main file of the folder (glossary in `SlopeClustering`), a consequence of the log
Jacobian bound. Let `A`, `B`, `C` be nonempty subsets of size at most `N`
of a number field `K`, with `0 ∉ A ∪ C`, and let `s ≥ 1`. If `|A + B| ≤ |A| |B| / N ^ (1 / s)` and
`|A C| ≤ |A| |C| / N ^ (1 / s)`, then `N` is bounded in terms of `s` and `[K : ℚ]`
(`lt_card_add_or_lt_card_mul` in `Explicit`, from `exists_two_pow_lt_encard_isUnitNearOne` at the
end of this file).
For `K = ℚ` and `A = B = C` this gives the conjecture of Erdős and Szemerédi,
`max(|A + A|, |A A|) ≥ |A| ^ (2 - ε)` for large `A`. The bound depends on the degree, so nothing is
said about sets of real numbers in general.

The picture. The powers `1, 2, 4, …` have few products; their ratios are units outside `2` and `∞`,
but are not close to `1` there. The integers `M + 1, …, M + N` with `M ≫ N` have few sums; their
ratios are close to `1` at `∞`, but involve many primes. The proof shows that a counterexample has
many ratios with both properties, and Vojta's inequality allows only few.

Read `(a, b, c)` as the point `(b, a c)` on the line `z + x c = (a + b) c`.
* (i) Few sums and products mean few points and lines. So the triples for a subset of `C` can be cut
  into well connected *pieces*, not all single, such that every event about `c` keeps a share of its
  entropy when piece and point are known (`Refinement`).
* (ii) So if piece and point mostly determine `log |c|_w` up to `t`, the mean of `|log |c / c'|_w|`
  in a piece, the `spread`, is `O(t)` (`EntropyBounds`).
* (iii) As `|dz| = |c| |dx|` on a line, they do so, unless `c / c'` is often close to `1` to depth
  `t` (`SlopeClustering`).
* (iv) Take `t` a small share of the spread. In the mean over the places, many ratios are then
  *units near one*: units outside a finite set of places, and close to `1` there to a total depth
  comparable to the bound for their height. By Vojta's inequality such units are few (`FewUnits`).
-/

open Finset Real NumberField AbsoluteValue
open scoped BigOperators

namespace SumProduct

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {A B C : Finset K} {u : ℕ}

/-! ### Closeness to one

These lemmas translate between part (iii) and `IsCloseToOne`, and pass from one place to all. -/

omit [DecidableEq K] in
/-- The closeness of two slopes in part (iii). If `c' ≠ 0` and `|c - c'|` is at most `exp (-t) |c|`,
or `24 ^ 5` times that at an infinite place, then `c / c'` is close to one to depth `t`. -/
theorem isCloseToOne_div_of_abs_sub_le {w : Place K} {c c' : K} {t : ℝ} (hc' : c' ≠ 0)
    (sub_le : w.abs (c - c') ≤ (24 ^ w.arch) ^ 5 * (exp (-t) * w.abs c)) :
    IsCloseToOne w t (c / c') := by
  have pow_le : ((24 : ℝ) ^ w.arch) ^ 5 ≤ exp (20 * w.arch) := by
    have le_exp : (24 : ℝ) ≤ exp 1 ^ 4 := by
      grw [← exp_one_gt_d9]
      norm_num
    grw [le_exp, ← pow_mul, ← pow_mul, exp_one_pow]
    exact le_of_eq (by congr 1; push_cast; ring)
  calc w.abs (c / c' - 1)
    _ = w.abs (c - c') / w.abs c' := by rw [div_sub_one hc', map_div₀]
    _ ≤ exp (20 * w.arch) * (exp (-t) * w.abs c) / w.abs c' := by grw [sub_le, pow_le]
    _ = _ := by rw [← mul_assoc, ← exp_add, map_div₀, mul_div_assoc, sub_eq_add_neg]

omit [DecidableEq K] in
/-- At a prime the values `log |x|_w` are discrete, so a positive depth may be raised to their
positive generator `valueGroupStep` (which is `0` at an infinite place). -/
theorem IsCloseToOne.max_valueGroupStep {w : Place K} {t : ℝ} {x : K} (h : IsCloseToOne w t x)
    (t_pos : 0 < t) : IsCloseToOne w (max w.valueGroupStep t) x := by
  obtain w | p := w
  · simpa [t_pos.le] using h
  obtain rfl | ne := eq_or_ne x 0
  · simpa [IsCloseToOne] using h
  refine max_rec' (IsCloseToOne _ · x) ?_ h
  -- Here `|(x - 1) / x| < 1`, and a strict bound improves by a step.
  have lt : (Place.finite p).abs ((x - 1) / x) < 1 := by
    grw [map_div₀, div_lt_one (AbsoluteValue.pos _ ne)]
    exact h.trans_lt (by simpa [ne])
  simpa [IsCloseToOne, div_le_iff₀, ne] using Place.abs_le_exp_neg_valueGroupStep _ lt

omit [DecidableEq K] in
/-- A random unit of small mean height and large mean depth is often a unit near one. Let `Δ ≥ 0` be
a divisor with the average `L` over the places (`placeAverage`), let `x` be a random unit outside
its support, and let `u > 1`. If `u` times
the mean total depth of `x` is at least `2 L + 𝔼 h(x)`, then `IsUnitNearOne Δ u x` has probability
above `1 / u`. -/
theorem one_lt_mul_prob_isUnitNearOne {Ω : Type} {F : Finset Ω} {x : Ω → K} {Δ : Place K →₀ ℝ}
    {u : ℝ} (hF : F.Nonempty) (one_lt : 1 < u) (nonneg : ∀ w, 0 ≤ Δ w)
    (unit : ∀ ω ∈ F, ∀ w, Δ w = 0 → w.abs (x ω) = 1)
    (deep : 2 * placeAverage Δ + 𝔼 ω ∈ F, absLogHeight₁ (x ω) ≤
      u * 𝔼 ω ∈ F, placeAverage (depth Δ (x ω))) :
    1 < u * F.prob (IsUnitNearOne Δ u <| x ·) := by
  -- A number whose total depth is at least `(L + h) / u` is a unit near one, as the total depth is
  -- at most `L`. By the reverse Markov inequality this happens often.
  set L := placeAverage Δ
  have L_nonneg : 0 ≤ L := placeAverage_nonneg nonneg
  have le_L (y : K) : u * placeAverage (depth Δ y) ≤ u * L := by
    gcongr
    exact placeAverage_mono fun w ↦ by grind [Finsupp.filter_apply]
  let excess (y : K) := u * placeAverage (depth Δ y) - (L + absLogHeight₁ y)
  have near (ω) (hω : ω ∈ F) (le : 0 ≤ excess (x ω)) : IsUnitNearOne Δ u (x ω) :=
    { abs_eq_one := unit ω hω
      height_le := by linarith [le_L (x ω)]
      le_depth := (div_le_iff₀' (by positivity)).2 (by linarith [absLogHeight₁_nonneg (x ω)]) }
  have excess_le (y : K) : excess y ≤ u * L := by linarith [le_L y, absLogHeight₁_nonneg y]
  have le_mean : L ≤ 𝔼 ω ∈ F, excess (x ω) := by
    simp only [excess, expect_sub_distrib, expect_add_distrib, ← mul_expect, expect_const hF]
    linarith
  grw [← prob_mono near]
  exact one_lt_mul_prob_nonneg hF one_lt L_nonneg (fun _ _ ↦ excess_le _) le_mean

/-! ### Many ratios are units near one

In this section `τ` is a `Refinement`: a subset of `C`, classes of `A`, and pieces of `A × B × C`.
Its `point` at `(a, b, c)` is `(b, a c)` with the class of `a`, and its potential is the mean of
`k max(m, log d) - log #piece - log #classFibre`, where `d` is the lesser number of triples of the
piece at the point and on the line. In this section *degree* means such a count, a degree in the
graph of points and lines. At the maximum piece and point hide `a` and `c`, which gives
(ii) (`spread_lt`), and no cut improves a piece (`HasNoImprovingCut`), which gives (iii)
(`exists_approx_log_abs`). The integer constants are chosen in this order, each large in terms of
those before it.
* `k` is the weight of the degrees in the potential.
* `u` is the constant of the units near one, and `1 / u` their share among the ratios in a piece;
  by `hu` it is below the share of close slopes that (iii) gives at the odds that (ii) needs.
* `m` is the floor for the log degrees in the potential, and `2 ^ m` the number of units found; by
  `hm`, in a piece with two triples an event with degrees at most `exp m` has probability at most
  `1 / u`. -/

namespace Refinement

variable {τ : Refinement A B C} {k m : ℕ} {w : Place K}

variable (w) in
/-- How often the slope `c = ω.c` is close to another in the set of triples `F`: the share of the
`(a', b', c')` in `F` for which `c / c'` is close to one at `w` to depth `Δ` (`IsCloseToOne`). It
counts as zero if `F` is a single triple, since the only ratio is then `c / c`. -/
noncomputable def closeShare (Δ : ℝ) (F : Finset (Triple K)) (ω : Triple K) : ℝ :=
  F.prob fun ω' ↦ 1 < #F ∧ IsCloseToOne w Δ (ω.c / ω'.c)

variable (τ) in
@[fun_prop] theorem hasFiniteSupport_spread : τ.spread.HasFiniteSupport := by
  unfold spread
  fun_prop

/-- The average of the spread over the places is twice the mean height of `c / c'`. -/
theorem placeAverage_spread :
    placeAverage τ.spread = 2 * 𝔼 ω ∈ τ.triples, 𝔼 ω' ∈ τ.piece ω, absLogHeight₁ (ω.c / ω'.c) := by
  unfold spread
  simp only [mul_expect, ← placeAverage_abs_log_abs]
  rw [placeAverage_expect]
  exact expect_congr rfl fun _ _ ↦ placeAverage_expect

variable (hC : 0 ∉ τ.slopes)
include hC

/-- For two triples of one piece, `c / c'` is a unit at every place of spread zero. -/
theorem abs_div_eq_one (hw : τ.spread w = 0) {ω ω' : Triple K} (hω : ω ∈ τ.triples)
    (hω' : ω' ∈ τ.piece ω) : w.abs (ω.c / ω'.c) = 1 := by
  have zero : ∀ ω ∈ τ.triples, ∀ ω' ∈ τ.piece ω, log (w.abs (ω.c / ω'.c)) = 0 := by
    simpa only [spread, expect_eq_zero_iff_of_nonneg, expect_nonneg, abs_nonneg, implies_true,
      abs_eq_zero] using hw
  exact eq_one_of_pos_of_log_eq_zero (w.abs.pos (by grind [mem_fibre])) (zero ω hω ω' hω')

variable (hu : exp ((11 * k) ^ 8) ≤ u) (hm : (k * (2 * u) : ℝ) ≤ m)
include hu hm

/-- **The point nearly determines `log |c|`, unless values of `c` are often close.** Let `τ` be a
`Refinement` whose slopes `c` are nonzero, and `F` a set of its triples `(a, b, c)`, read as points
`(b, a c)` on lines `z + x c = (a + b) c`. Suppose that `F` is nonempty, `k ≥ 1`, and the entropy of
every partition of `F` is at most `k` times the mean loss of `logDegree` when triples are counted in
their part only (`HasNoImprovingCut`). Let `u ≥ exp ((11 k) ^ 8)`, `m ≥ 2 k u` and `t > 0`. Let `p`
be the probability that `c / c'` is close to one at the place `w` to depth `t` (`IsCloseToOne`) for
two random triples of `F`, or `0` if `F` has only one (the mean of `closeShare`). Then `log |c|_w`
is within `t` of a function `Γ` of `τ.point`, that is of `(b, a c)` and the part of `τ.classes` that
holds `a`, outside an event of probability at most `(12 + u p) / exp ((11 k) ^ 4)`. -/
theorem exists_approx_log_abs {t : ℝ} (t_pos : 0 < t) (F : Finset (Triple K))
    (uncut : HasNoImprovingCut k m τ.point F) (subset : F ⊆ τ.triples) :
    ∃ Γ : K × K × Finset K → ℝ,
      exp ((11 * k) ^ 4) * F.prob (fun ω ↦ t < |log (w.abs ω.c) - Γ (τ.point ω)|) ≤
        12 + u * 𝔼 ω ∈ F, closeShare w t F ω := by
  obtain single | two := le_or_gt #F 1
  · -- There is only one slope.
    obtain ⟨ω, rfl⟩ := card_eq_one.1 (single.antisymm uncut.nonempty.card_pos)
    use fun _ ↦ log (w.abs ω.c)
    simp [closeShare, prob, filter_singleton, t_pos.not_gt]
  -- Apply the result of `SlopeClustering` to the points `(b, a c)` on the lines
  -- `z + x c = (a + b) c`.
  have c_ne : ∀ ω ∈ F, ω.c ≠ 0 := by grind
  -- The odds are `r`, and the exponent of the expander is `4 k`.
  have one_le := uncut.one_le
  set r := exp ((11 * k) ^ 4)
  have le_r : 3 ≤ r := (add_one_le_exp _).trans' (by grw [← one_le]; norm_num)
  have pow_le := calc r ^ (4 * k + 1) ^ 4
      _ ≤ r ^ (11 * k) ^ 4 := pow_le_pow_right₀ (by linarith) <|
        Nat.pow_le_pow_left (by norm_cast at one_le; omega) 4
      _ = exp ((11 * k) ^ 8) := by
        rw [← exp_nat_mul]
        exact congrArg exp (by push_cast; ring)
      _ ≤ u := hu
  have expander : HasLargeComponents (4 * k) F (fun ω ↦ (ω.b, ω.a * ω.c))
      fun ω ↦ (ω.c, ω.a * ω.c + ω.b * ω.c) :=
    uncut.hasLargeComponents.mono (by grind [point, line])
  have thin (b : K) : u * F.prob (·.b = b) ≤ 1 := uncut.mul_prob_eq_le_one two hm b
  obtain ⟨Γ, le⟩ := expander.exists_approx_log_abs_slope w le_r c_ne pow_le thin t
  refine ⟨fun (x, z, _) ↦ Γ x z, le.trans ?_⟩
  gcongr with ω
  exact prob_mono fun ω' hω' close ↦ ⟨two, isCloseToOne_div_of_abs_sub_le (c_ne ω' hω') close⟩

variable (hA : 0 ∉ A) (hk : (1 : ℝ) ≤ k) (h : IsMaxOn (potential k m) Set.univ τ)
include hA hk h

/-- **If `log |c|` varies, then the values of `c` in a piece are often close.** Let `τ` maximise
`potential k m`, with `0 ∉ A`, nonzero slopes `c` and `k ≥ 1`, and let `u ≥ exp ((11 k) ^ 8)`,
`m ≥ 2 k u` and `t > 0`. Take a random triple `(a, b, c)`
and a random triple `(a', b', c')` in its piece. Suppose that the mean of `|log |c / c'|_w|` (the
`spread`) is at least `200 k ^ 2 t`. Then with probability above `200 k ^ 2 / u` the piece has two
or more triples and `c / c'` is close to one to depth `t` (`closeShare`). -/
theorem lt_mul_expect_closeShare {t : ℝ} (t_pos : 0 < t) (large : 200 * k ^ 2 * t ≤ τ.spread w) :
    200 * k ^ 2 < u * 𝔼 ω ∈ τ.triples, closeShare w t (τ.piece ω) ω := by
  -- Otherwise, by (iii), piece and point determine `log |c|` up to `t`, outside an event so
  -- unlikely that (ii) applies.
  by_contra! seldom
  choose! Γ le using exists_approx_log_abs hC hu hm (w := w) t_pos
  let Off (F : Finset (Triple K)) (ω : Triple K) := t < |log (w.abs ω.c) - Γ F (τ.point ω)|
  have mul_le := calc exp ((11 * k) ^ 4) * τ.triples.prob (fun ω ↦ Off (τ.piece ω) ω)
      _ = 𝔼 ω ∈ τ.triples, exp ((11 * k) ^ 4) * (τ.piece ω).prob (Off (τ.piece ω)) := by
        rw [← mul_expect, expect_prob_fibre _ Off]
      _ ≤ 𝔼 ω ∈ τ.triples, (12 + u * 𝔼 χ ∈ τ.piece ω, closeShare w t (τ.piece ω) χ) :=
        expect_le_expect fun ω hω ↦ le _ (hasNoImprovingCut h hk hω) (fibre_subset ω)
      _ ≤ 12 + 200 * k ^ 2 := by
        grw [expect_add_distrib, expect_const τ.nonempty, ← mul_expect, expect_expect_fibre_self,
          seldom]
  have rare : 36 * k ^ 2 * τ.triples.prob (fun ω ↦ Off (τ.piece ω) ω) ≤ exp (-(9 * k) ^ 4) := by
    refine le_of_mul_le_mul_left ?_ (exp_pos ((11 * k) ^ 4))
    grw [mul_left_comm, mul_le, ← exp_add, ← add_one_le_exp]
    nlinarith [one_le_pow₀ hk (n := 2)]
  exact (spread_lt hA hC hk h t_pos (Γ := Γ.uncurry) rare).not_ge large

/-- At a place of positive spread, `lt_mul_expect_closeShare` holds for the depth
`spread / (200 k ^ 2)`, and at a prime this depth may be raised to `valueGroupStep`. -/
theorem lt_mul_expect_closeShare_max (pos : 0 < τ.spread w) : 200 * k ^ 2 < u * 𝔼 ω ∈ τ.triples,
    closeShare w (max w.valueGroupStep (τ.spread w / (200 * k ^ 2))) (τ.piece ω) ω := by
  have depth_pos : 0 < τ.spread w / (200 * k ^ 2) := by positivity
  refine (lt_mul_expect_closeShare hC hu hm hA hk h depth_pos
    (mul_div_cancel₀ _ (by positivity)).le).trans_le ?_
  gcongr with ω
  exact prob_mono fun _ _ ↦ And.imp_right (·.max_valueGroupStep depth_pos)

omit [NumberField K] hA hu in
/-- A likely property of the ratios has many witnesses. Let `τ` maximise `potential k m`, with
nonzero slopes `c` and `k ≥ 1`, and let
`m ≥ 2 k u`. Fix a kept triple `(a, b, c)` whose piece has at least two kept triples. If `c / c'`
satisfies `Q` with probability above `1 / u`, for a random kept triple `(a', b', c')` of this piece,
then more than `2 ^ m` elements of `K` satisfy `Q`. -/
theorem two_pow_lt_encard_of_prob_div {Q : K → Prop} {ω} (hω : ω ∈ τ.triples)
    (two : 1 < #(τ.piece ω)) (likely : 1 < u * (τ.piece ω).prob (Q <| ω.c / ·.c)) :
    (2 ^ m : ℕ) < {x | Q x}.encard := by
  -- Otherwise the event `E` is unlikely: it has few triples at each point, as they differ in `c'`.
  by_contra! few
  let ratio (χ : Triple K) := ω.c / χ.c
  let E (χ : Triple K) := Q (ratio χ)
  have thin (χ) (holds : E χ) : log #(((τ.piece ω).fibre E χ).fibre τ.point χ) ≤ m := by
    set t := ((τ.piece ω).fibre E χ).fibre τ.point χ
    -- The ratios at the triples of `t` satisfy `Q`, and slope and point determine the triple.
    have maps : Set.MapsTo ratio t {x | Q x} := fun _ ↦ by grind [mem_fibre]
    have injective : Set.InjOn ratio t := fun χ hχ χ' hχ' eq ↦ by
      have same : χ.c = χ'.c := by simpa [ratio, div_eq_mul_inv, show ω.c ≠ 0 by grind] using eq
      grind [mem_fibre, point, show χ.c ≠ 0 by grind [mem_fibre]]
    have card_le : #t ≤ 2 ^ m := mod_cast (Set.encard_le_encard_of_injOn maps injective).trans few
    calc log #t ≤ log (2 ^ m : ℕ) := log_natCast_le_log_natCast card_le
      _ = m * log 2 := by simp
      _ ≤ m := by grw [log_two_le_one, mul_one]
  exact likely.not_ge <| (hasNoImprovingCut h hk hω).mul_prob_le_one_of_degree_le two hm
    fun χ _ holds ↦ .inr (thin χ holds)

/-- **Many units are near one.** Let the refinement `τ` of `A × B × C` maximise `potential k m`,
with `0 ∉ A`, nonzero slopes `c` and `k ≥ 1`, and
let some piece have at least two of the kept triples (`τ.triples`). Let the constants be large in
the order `k`, `u`, `m`, namely `u ≥ exp ((11 k) ^ 8)` and `m ≥ 2 k u`. Then there is a divisor `Δ`,
at least `w.valueGroupStep` at each `w` in its support, with more than `2 ^ m` units near one: units
outside the support, of height at most `u L` and total depth at least `L / u`, where `L` is the
average of `Δ` (`IsUnitNearOne`). The proof finds them among the ratios of two elements of `C`. -/
theorem exists_two_pow_lt_encard_isUnitNearOne {ω₀} (hω₀ : ω₀ ∈ τ.triples)
    (two : 1 < #(τ.piece ω₀)) :
    ∃ Δ : Place K →₀ ℝ, (∀ w, Δ w ≠ 0 → w.valueGroupStep ≤ Δ w) ∧
      (2 ^ m : ℕ) < {x | IsUnitNearOne Δ u x}.encard := by
  -- At the places of nonzero spread ask for the depth `spread / (200 k ^ 2)`, raised to
  -- `valueGroupStep`. The average `L` of this divisor bounds the mean height of `c / c'`.
  let c : ℝ := 200 * k ^ 2
  have le_c : 4 ≤ c := by linarith [one_le_pow₀ hk (n := 2)]
  obtain ⟨Δ, Δ_eq⟩ : ∃ Δ : Place K →₀ ℝ, ∀ w,
      Δ w = if τ.spread w = 0 then 0 else max w.valueGroupStep (τ.spread w / c) :=
    ⟨.ofSupportFinite _ (τ.hasFiniteSupport_spread.subset (by simp +contextual)),
      congrFun Finsupp.ofSupportFinite_coe⟩
  have spread_nonneg (w) : 0 ≤ τ.spread w := by unfold spread; positivity
  have div_le (w) : τ.spread w / c ≤ Δ w := by grind
  have spread_le_mul (w) : τ.spread w ≤ c * Δ w := (div_le_iff₀' (by positivity)).1 (div_le w)
  have step_le (w) (ne : Δ w ≠ 0) : w.valueGroupStep ≤ Δ w := by grind
  have nonneg (w) : 0 ≤ Δ w := by grind [w.valueGroupStep_nonneg]
  set L := placeAverage Δ
  have L_nonneg : 0 ≤ L := placeAverage_nonneg nonneg
  let height (ω) := 𝔼 ω' ∈ τ.piece ω, absLogHeight₁ (ω.c / ω'.c)
  have height_le : 2 * 𝔼 ω ∈ τ.triples, height ω ≤ c * L := by
    rw [← placeAverage_spread, ← placeAverage_const_mul]
    exact placeAverage_mono spread_le_mul
  -- At each place of the support the ratios are often close, so their mean total depth is large.
  let meanDepth (ω) := placeAverage fun w ↦ Δ w * closeShare w (Δ w) (τ.piece ω) ω
  have often (w) : c * Δ w ≤ u * 𝔼 ω ∈ τ.triples, Δ w * closeShare w (Δ w) (τ.piece ω) ω := by
    obtain zero | pos := (spread_nonneg w).eq_or_lt'
    · simp [Δ_eq, zero]
    have lt : c < u * 𝔼 ω ∈ τ.triples, closeShare w (Δ w) (τ.piece ω) ω := by
      rw [Δ_eq, ite_eq_right pos.ne']
      exact lt_mul_expect_closeShare_max hC hu hm hA hk h pos
    rw [← mul_expect]
    linear_combination mul_le_mul_of_nonneg_left lt.le (nonneg w)
  have mean_le := calc 𝔼 ω ∈ τ.triples, (2 * L + height ω)
      _ ≤ c * L := by
        rw [expect_add_distrib, expect_const τ.nonempty]
        linear_combination height_le / 2 + L * le_c / 2
      _ ≤ 𝔼 ω ∈ τ.triples, u * meanDepth ω := by
        rw [← mul_expect, ← placeAverage_expect, ← placeAverage_const_mul, ← placeAverage_const_mul]
        exact placeAverage_mono often
  -- So it is large at some triple, in a piece with two triples: single triples have no depth.
  obtain ⟨ω, hω, two, deep⟩ :
      ∃ ω ∈ τ.triples, 1 < #(τ.piece ω) ∧ 2 * L + height ω ≤ u * meanDepth ω := by
    by_contra! lt
    refine mean_le.not_gt (expect_lt_expect (fun ω hω ↦ ?_) ⟨ω₀, hω₀, lt ω₀ hω₀ two⟩)
    by_cases two : 1 < #(τ.piece ω)
    · exact (lt ω hω two).le
    · have height_nonneg : 0 ≤ height ω := expect_nonneg fun _ _ ↦ absLogHeight₁_nonneg _
      have no_depth : meanDepth ω = 0 := by simp [meanDepth, closeShare, two, prob]
      rw [no_depth, mul_zero]
      positivity
  -- Its ratios are often units near one, and so there are many.
  have unit (ω') (hω' : ω' ∈ τ.piece ω) (w) (zero : Δ w = 0) : w.abs (ω.c / ω'.c) = 1 := by
    have spread_le : τ.spread w ≤ 0 := by simpa [zero] using spread_le_mul w
    exact abs_div_eq_one hC (spread_le.antisymm (spread_nonneg w)) hω hω'
  have depth_eq : meanDepth ω = 𝔼 ω' ∈ τ.piece ω, placeAverage (depth Δ (ω.c / ω'.c)) := by
    classical
    rw [← placeAverage_expect]
    simp only [meanDepth, closeShare, two, true_and, prob_eq_expect, mul_expect, mul_boole,
      Finsupp.filter_apply]
  have one_lt : (1 : ℝ) < u := (one_lt_exp_iff.2 (by positivity)).trans_le hu
  have likely : 1 < u * (τ.piece ω).prob (IsUnitNearOne Δ u <| ω.c / ·.c) :=
    one_lt_mul_prob_isUnitNearOne (fibre_nonempty hω) one_lt nonneg unit (by rwa [← depth_eq])
  exact ⟨Δ, step_le, two_pow_lt_encard_of_prob_div hC hm hk h hω two likely⟩

end Refinement

end SumProduct

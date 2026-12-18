import Lib.Probability.Quantile
import Lib.Valuation.AbsoluteValue.Grids

/-!
# Sum–product: glossary, and clustering of slopes in well connected incidences

This folder, with the last step in `SumProduct.Explicit`, proves that `A + B` and `A C` cannot
both be small, for large finite sets in a number field (`SumProduct.Main`, the main file), from the
log Jacobian bound. In a variant of Elekes's argument, `(a, b, c)` is the
incidence of the point `(b, a c)` with the line `z + x c = (a + b) c`, and few sums and products
mean few points and lines. The plan, in four parts, is in the head of `Main`. Read it and the
glossary below, then (i) `Refinement`, (ii) `EntropyBounds`, (iii) this file, (iv) `FewUnits` and
`Main`. This file comes first in the imports and does not use (i) and (ii).

Let `|·|` be the absolute value at a place `w` of a number field `K`. Let `D` be `1` if `w` is a
prime and `24` if it is infinite, so that `|a + b| ≤ D max(|a|, |b|)`. Take a finite set of
incidences of points `(x, z)` with lines `z + x y = t`, `y ≠ 0`, well connected through common
points and lines; in use `x = b`, `z = a c`, `y = c`, `t = (a + b) c`. Main result
(`HasLargeComponents.exists_approx_log_abs_slope`): if no value of `x` is frequent, the point
mostly determines `log |y|` up to `T`, unless two slopes are often within `D⁵ exp (-T) |y|` of each
other. The idea: if a function of the point is within `ρ` of a function of the line along a
component, its values there cluster at the scale `ρ`. If `x` clusters at the scale `ρ` and `z` at
the scale `η`, then `|y| ≈ η / ρ`, as `|dz| = |y| |dx|` along a line.

## Glossary

Incidences (this file). Probabilities `s.prob E` are for the uniform law on a finite set `s`, and
`r * s.prob E ≤ 3` is written for `s.prob E ≤ 3 / r`.
* Slope: the coefficient `y`, or `c`, of the line `z + x y = t`; the geometric slope is `-y`.
* `Reaches`: connected in the graph of points and lines by edges (incidences) in an event `E`.
* `HasLargeComponents`: for `r ≥ 3`, a set of more than a fraction `1 / r` of the edges has a
  connected component with more than a fraction `r⁻ⁿ`. Such a graph is called an expander here.
* `quantileRadius`: least radius of a ball about a centre `o` with a fraction `1 / q` of the values.
* Grid: one of three families of nested partitions of `K`, whose cells of width `ρ` have diameter at
  most `D ρ` (`Place.exists_grids`). An exceptional event is split by grid, each part of probability
  at most `1 / r`; hence the recurring `3 / r`.

The increment argument (`Refinement`, `EntropyBounds`), for finite `A`, `B`, `C ⊆ K` and
natural numbers `k`, `m`.
* `Triple`: `(a, b, c)`, the incidence of the point `(b, a c)` with `z + x c = (a + b) c`.
* `Refinement`: a subset of `C` (`slopes`), a partition of `A` into `classes` and a partition
  of `A × B × C` into `pieces`; the class of `a` is counted as part of the `point`.
* `logDegree`: `max m (log d)`, with `d` the smaller degree of the point and the line of a triple.
* `potential`: mean over the triples of `k · logDegree` in the piece, minus the logarithms of the
  numbers of triples in the piece and in the class.
* `HasNoImprovingCut`: the entropy of every partition of a set of triples is at most `k` times the
  mean fall of `logDegree` from the set to the part.
* `HidesEntropy`: conditioning on `W` divides the entropy of the event `E` by at most `k`.
* `Crosses`: a real number crosses the threshold `τ` if `τ` lies between `0` and it.

Heights (`FewUnits`, `Main`), for places `w` of a number field.
* `IsCloseToOne`: `|x - 1|_w ≤ exp (-t) |x|_w`, up to a constant if `w` is infinite; `t` is the
  depth.
* Divisor: a real function `Δ` of finite support on the places; its average `L` is its degree.
* `depth`: the part of `Δ` where `x` is close to one to depth `Δ w`; its degree is the total depth.
* `IsUnitNearOne`: a unit outside the support of `Δ`, of height `≤ u L` and total depth `≥ L / u`.
* `closeShare`: share of the triples of a piece whose slope `c'` has `c / c'` close to one.
* `spread`: mean of `|log |c / c'|_w|` over two triples of one piece.
-/

open Finset NumberField Real Relation
open scoped BigOperators

namespace SumProduct

variable {K : Type} [Field K] [NumberField K] {w : Place K}

-- The factor lost in the triangle inequality and in the cells of `Place.exists_grids`.
local notation "D" => (24 : ℝ) ^ w.arch

variable {Ω β γ : Type} {q r : ℝ} {n : ℕ} {s : Finset Ω} {P : Ω → β} {L : Ω → γ}
  {f g x y z : Ω → K}

variable (s w q f) in
/-- The least radius of a closed ball about `o` that contains `f ω` for a share at least `1 / q` of
the `ω ∈ s` (for `q ≥ 1` and `s` nonempty). It is the scale on which the values of `f` cluster about
`o`; for example it is `0` if `f` takes the value `o` with probability at least `1 / q`. -/
noncomputable abbrev quantileRadius (o : K) : ℝ := s.quantile (w.abs <| o - f ·) q

/-- **Choice of a centre.** Let `c` be a nonempty finite set of centres `o : O`, and for each
`o : O` let `E o` be an event of probability at most `3 / (r q)`. Every value `l` of `L` can choose
an `o l` at which `F l` is at most its `1 / q`-quantile on `c`, in such a way that the event
`E (o l)` for the value `l = L ω` has probability at most `3 / r`. -/
theorem exists_centre {O : Type} {c : Finset O} (hc : c.Nonempty) (hr : 0 ≤ r) (hq : 1 ≤ q)
    (L : Ω → γ) (F : γ → O → ℝ) {E : O → Ω → Prop} (rare : ∀ o, r * q * s.prob (E o) ≤ 3) :
    ∃ o : γ → O, (∀ l, F l (o l) ≤ c.quantile (F l) q) ∧
      r * s.prob (fun ω ↦ E (o (L ω)) ω) ≤ 3 := by
  -- Choose the centre for which `E o` is least likely given `L = l`. By Markov's inequality this
  -- conditional probability `p l o` is at most `q` times its mean over all centres.
  classical
  let Low (l o) := F l o ≤ c.quantile (F l) q
  let p (l o) := (open Classical in {ω ∈ s | L ω = l}).prob (E o)
  have exists_le (l) : ∃ o, Low l o ∧ p l o ≤ q * 𝔼 o' ∈ c, p l o' := by
    have likely : 1 ≤ q * c.prob (Low l) := (quantile_le_iff hc hq).1 le_rfl
    have nonempty : {o ∈ c | Low l o}.Nonempty := by grind [prob_eq_zero_iff, filter_nonempty_iff]
    obtain ⟨o, ho, least⟩ := exists_min_image _ (p l) nonempty
    simp only [mem_filter, and_imp] at ho least
    refine ⟨o, ho.2, (le_mul_of_one_le_right prob_nonneg likely).trans ?_⟩
    grw [mul_left_comm, mul_prob_le_expect (fun _ _ ↦ prob_nonneg) least]
  choose o low le using exists_le
  -- Average over the fibres of `L`.
  have total (E : Ω → Prop) : s.prob E = 𝔼 ω ∈ s, (s.fibre L ω).prob E :=
    (expect_prob_fibre L fun _ ↦ E).symm
  refine ⟨o, low, ?_⟩
  calc r * s.prob (fun ω ↦ E (o (L ω)) ω) = r * 𝔼 ω ∈ s, p (L ω) (o (L ω)) := by
        rw [total]
        congr! 2 with ω
        exact prob_congr (by simp +contextual)
    _ ≤ r * 𝔼 ω ∈ s, q * 𝔼 o' ∈ c, p (L ω) o' := by grw [expect_le_expect fun ω _ ↦ le (L ω)]
    _ = 𝔼 o' ∈ c, r * q * s.prob (E o') := by
        simp only [← mul_expect, mul_assoc, total (E _)]
        rw [expect_comm]
        rfl
    _ ≤ 3 := expect_le hc fun _ _ ↦ rare _

/-- If `a ≤ b` and the logarithms differ by more than `T`, then `a ≤ exp (-T) b`. -/
theorem le_exp_neg_mul {a b T : ℝ} (le : a ≤ b) (hb : 0 ≤ b) (lt : T < |log b - log a|) :
    a ≤ exp (-T) * b := by
  obtain nonpos | pos := le_or_gt a 0
  · exact nonpos.trans (by positivity)
  rw [abs_of_nonneg (sub_nonneg.2 (log_le_log pos le))] at lt
  rw [← exp_log (pos.trans_le le), ← exp_add, ← log_le_iff_le_exp pos]
  linarith

/-- If `z` and `x` cluster, so do the intercepts `z + x a` of the lines of slope `a` through the
points `(x, z)`. Take `x` and `z` at two independent random members of `s`. If `z` is within `η` of
`z₀` with probability `≥ 1 / q`, and `x` within `ρ` of `x₀` with probability `≥ 1 / q'`, then
`z + x a` is within `D max(η, ρ |a|)` of `z₀ + x₀ a` with probability `≥ 1 / (q q')`, for
`D = 24 ^ w.arch`. -/
theorem quantileRadius_intercept_le (hs : s.Nonempty) {q' : ℝ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (x₀ z₀ a : K) :
    quantileRadius w (q * q') (s ×ˢ s) (fun o ↦ z o.1 + x o.2 * a) (z₀ + x₀ * a) ≤
      D * max (quantileRadius w q s z z₀) (quantileRadius w q' s x x₀ * w.abs a) := by
  set η := quantileRadius w q s z z₀
  set ρ := quantileRadius w q' s x x₀
  have near_z : 1 ≤ q * s.prob (fun χ ↦ w.abs (z₀ - z χ) ≤ η) :=
    (quantile_le_iff hs hq).1 le_rfl
  have near_x : 1 ≤ q' * s.prob (fun χ ↦ w.abs (x₀ - x χ) ≤ ρ) :=
    (quantile_le_iff hs hq').1 le_rfl
  have near_intercept (o : Ω × Ω) (_ : o ∈ s ×ˢ s)
      (near : w.abs (z₀ - z o.1) ≤ η ∧ w.abs (x₀ - x o.2) ≤ ρ) :
      w.abs (z₀ + x₀ * a - (z o.1 + x o.2 * a)) ≤ D * max η (ρ * w.abs a) :=
    calc _ = w.abs (z₀ - z o.1 + (x₀ - x o.2) * a) := congrArg w.abs (by ring)
      _ ≤ _ := by grw [w.abs.add_le_two_pow_arch_mul_max, show (2 : ℝ) ≤ 24 by norm_num, map_mul,
        near.1, near.2]
  grw [quantile_le_iff (hs.product hs) (by bound), one_le_mul_of_one_le_of_one_le near_z near_x,
    mul_mul_mul_comm, ← prob_product, prob_mono near_intercept]

variable (s P L) in
/-- `ω` reaches `χ` if a chain of steps, possibly empty, leads from `ω` to `χ`, each to a member of
`s` in the event `E` with the same point `P` or the same line `L`. For `ω` in `E` this is its
connected component in the bipartite graph of points and lines whose edges are the incidences in
`E`. -/
abbrev Reaches (E : Ω → Prop) : Ω → Ω → Prop :=
  ReflTransGen fun ω χ ↦ χ ∈ s ∧ E χ ∧ (P ω = P χ ∨ L ω = L χ)

variable (n s P L) in
/-- An expansion property of the graph of points and lines whose edges are the members of `s`: for
`r ≥ 3`, any set of edges of share above `1 / r` has a connected component of share above `r⁻ⁿ`. A
complete bipartite graph has it with `n = 2`, by the Cauchy–Schwarz inequality. A graph with `3 ^ n`
components of equal size does not have it. -/
structure HasLargeComponents : Prop where
  nonempty : s.Nonempty
  /-- For `r ≥ 3`, an event of probability above `1 / r` has a member that reaches a share above
  `r⁻ⁿ` of `s`. -/
  exists_reach {r : ℝ} {E : Ω → Prop} : 3 ≤ r → 1 < r * s.prob E →
    ∃ ω ∈ s, E ω ∧ 1 < r ^ n * s.prob (Reaches s P L E ω)

namespace HasLargeComponents

/-- An expander stays one if its points and lines are replaced by others that join more edges. For
example points may be merged, or lines, or the two may be exchanged. -/
theorem mono {β' γ' : Type} {P' : Ω → β'} {L' : Ω → γ'} (h : HasLargeComponents n s P L)
    (joins : ∀ ω, ∀ χ ∈ s, P ω = P χ ∨ L ω = L χ → P' ω = P' χ ∨ L' ω = L' χ) :
    HasLargeComponents n s P' L' where
  nonempty := h.nonempty
  exists_reach {r E} hr likely := by
    obtain ⟨ω, hω, hE, large⟩ := h.exists_reach hr likely
    have reaches (χ) (_ : χ ∈ s) : Reaches s P L E ω χ → Reaches s P' L' E ω χ :=
      ReflTransGen.mono (fun _ _ ⟨mem, hE, step⟩ ↦ ⟨mem, hE, joins _ _ mem step⟩) ω χ
    exact ⟨ω, hω, hE, by grw [← prob_mono reaches, ← large]⟩

/-- Let the graph with the values of `f` as points and those of `g` as lines satisfy
`HasLargeComponents n`, and let `D = 24 ^ w.arch`. Outside an event of probability at most `3 / r`,
the ball of radius `D |f - g|` about `f` has a share `≥ r⁻ⁿ` of the values of `f`. So `g` cannot
approximate `f` much better than the scale on which `f` clusters. -/
theorem mul_prob_lt_quantileRadius (h : HasLargeComponents n s f g) (hr : 3 ≤ r) :
    r * s.prob (fun ω ↦ D * w.abs (f ω - g ω) < quantileRadius w (r ^ n) s f (f ω)) ≤ 3 := by
  -- Sort the exceptions by the grid in which `f` and `g` share a cell of width their distance.
  obtain ⟨grid, diameter_le, share⟩ := w.exists_grids
  let ρ (ω : Ω) := w.abs (f ω - g ω)
  let E (i ω) := D * ρ ω < quantileRadius w (r ^ n) s f (f ω) ∧ grid i (ρ ω) (f ω) (g ω)
  suffices seldom : ∀ i, r * s.prob (E i) ≤ 1 by
    have three (ω) (_ : ω ∈ s) (lt : D * ρ ω < quantileRadius w (r ^ n) s f (f ω)) :
        E 0 ω ∨ E 1 ω ∨ E 2 ω := by simpa [E, lt, Fin.exists_fin_succ] using share (f ω) (g ω)
    grw [prob_mono three, prob_or_le, prob_or_le]
    linarith [seldom 0, seldom 1, seldom 2]
  -- The values of `f` on a component lie in one cell, whose width is the longest of these
  -- distances. So they lie within `D` times this distance, which is below the quantile radius.
  classical
  refine fun i ↦ le_of_not_gt fun lt ↦ ?_
  obtain ⟨ω, hω, hE, large : 1 < r ^ n * s.prob (Reaches s f g (E i) ω)⟩ := h.exists_reach hr lt
  set Reach := Reaches s f g (E i) ω
  have stays {χ} (reach : Reach χ) : χ ∈ s ∧ E i χ := by cases reach <;> tauto
  obtain ⟨χ, hχ, longest⟩ : ∃ χ, (χ ∈ s ∧ Reach χ) ∧ ∀ χ' ∈ s, Reach χ' → ρ χ' ≤ ρ χ := by
    simpa using exists_max_image {χ ∈ s | Reach χ} ρ ⟨ω, mem_filter.2 ⟨hω, .refl⟩⟩
  let cell := Quotient.mk (grid i (ρ χ))
  have both {χ'} (reach : Reach χ') : cell (f χ') = cell (g χ') := by
    obtain ⟨mem, -, same⟩ := stays reach
    exact Quotient.sound ((grid i).mono (longest χ' mem reach) same)
  have inside {χ'} (reach : Reach χ') : cell (f χ') = cell (f ω) := by
    induction reach with
    | refl => rfl
    | tail reach step ih =>
      -- A step keeps `f` or `g`, and both lie in one cell before and after it.
      grind [both reach, both (reach.tail step)]
  have in_ball (χ') (_ : χ' ∈ s) (reach : Reach χ') : w.abs (f χ - f χ') ≤ D * ρ χ :=
    diameter_le (w.abs.nonneg _) (Quotient.exact ((inside hχ.2).trans (inside reach).symm))
  have radius_le : quantileRadius w (r ^ n) s f (f χ) ≤ D * ρ χ := by
    grw [quantile_le_iff h.nonempty (one_le_pow₀ (by linarith)), large, prob_mono in_ball]
  exact radius_le.not_gt (stays hχ.2).2.1

/-! ### Incidences

Each `ω` is the incidence of the point `(x, z)` with the line through it of slope `y`. The line is
given by `y` and its intercept `z + x y`. -/

variable (h : HasLargeComponents n s (fun ω ↦ (x ω, z ω)) fun ω ↦ (y ω, z ω + x ω * y ω))
  (hr : 3 ≤ r)
include h hr

/-- If the abscissae `x` cluster, so do the ordinates `z`, since moving by `ρ` in `x` along the line
`z + x y = t` moves `z` by `ρ |y|`. Let `r ≥ 3` and `q ≥ 1`, and let `n` be the exponent in
`HasLargeComponents`. Outside an event of probability at most `3 / r`: if the ball of radius `ρ`
about `x ω` has a share `≥ 1 / q` of the values of `x`, the ball of radius `D ρ |y ω|` about `z ω`
has a share `≥ (r q)⁻ⁿ` of those of `z`. -/
theorem mul_prob_lt_quantileRadius_ordinate (hq : 1 ≤ q) :
    r * s.prob (fun ω ↦ D * quantileRadius w q s x (x ω) * w.abs (y ω) <
      quantileRadius w ((r * q) ^ n) s z (z ω)) ≤ 3 := by
  -- The line determines its ordinate `g x₀` at any fixed `x₀`, so this is seldom close to `z`.
  let g (x₀ : K) (ω : Ω) := z ω + x ω * y ω - x₀ * y ω
  have rare (o) : r * q * s.prob
      (fun ω ↦ D * w.abs (z ω - g (x o) ω) < quantileRadius w ((r * q) ^ n) s z (z ω)) ≤ 3 := by
    have expander : HasLargeComponents n s z (g (x o)) := h.mono (by grind)
    exact expander.mul_prob_lt_quantileRadius (by nlinarith)
  -- Let each `ω` choose an abscissa `x₀` near its own. For an exception `g x₀` is close to `z`.
  obtain ⟨o, near, seldom⟩ :=
    exists_centre h.nonempty (by linarith) hq id (fun ω o ↦ w.abs (x ω - x o)) rare
  grw [← seldom]
  gcongr
  refine prob_mono fun ω _ exception ↦ exception.trans_le' ?_
  have gap : g (x (o ω)) ω - z ω = (x ω - x (o ω)) * y ω := by ring
  grw [id, w.abs.map_sub, gap, map_mul, near, mul_assoc]

/-- If the ordinates `z` cluster, so do the intercepts `z' + x' y` of the parallels to the line of
`ω` through the points `(x', z')`, with `x'` and `z'` taken at two independent random members of
`s`. Let `r ≥ 3`, `q ≥ 1`, `q' = (r q)ⁿ`, and let no slope be zero. Outside an event of probability
at most `3 / r`: if the ball of radius `η` about `z ω` has a share `≥ 1 / q` of the ordinates, the
ball of radius `D² η` about the intercept at `ω` has a share `≥ 1 / (q q')` of these intercepts. -/
theorem mul_prob_lt_quantileRadius_intercept (hy : ∀ ω ∈ s, y ω ≠ 0) (hq : 1 ≤ q) :
    r * s.prob (fun ω ↦ D ^ 2 * quantileRadius w q s z (z ω) < quantileRadius w (q * (r * q) ^ n)
      (s ×ˢ s) (fun o ↦ z o.1 + x o.2 * y ω) (z ω + x ω * y ω)) ≤ 3 := by
  -- Exchange the axes: the line `z + x y = t` is also `x + z y⁻¹ = t / y`. So mostly a share
  -- `1 / q'` of the abscissae lies within `D η / |y|` of `x`.
  have exchanged : HasLargeComponents n s (fun ω ↦ (z ω, x ω))
      fun ω ↦ ((y ω)⁻¹, x ω + z ω * (y ω)⁻¹) := h.mono (by grind)
  grw [← exchanged.mul_prob_lt_quantileRadius_ordinate (w := w) hr hq]
  gcongr
  refine prob_mono fun ω hω ↦ lt_imp_lt_of_le_imp_le fun ρ_le ↦ ?_
  set q' := (r * q) ^ n
  set η := quantileRadius w q s z (z ω)
  have hq' : 1 ≤ q' := one_le_pow₀ (by nlinarith)
  have η_le : η ≤ D * η :=
    le_mul_of_one_le_left (quantile_nonneg fun _ _ ↦ w.abs.nonneg _) (by bound)
  -- The intercepts lie within `D max(η, ρ |y|)`, for the radius `ρ ≤ D η / |y|` of the abscissae.
  calc _ ≤ D * max η (D * η * w.abs (y ω)⁻¹ * w.abs (y ω)) := by
        grw [quantileRadius_intercept_le h.nonempty hq hq', ρ_le]
    _ = D ^ 2 * η := by simp [hy ω hω, η_le, sq, mul_assoc]

/-- If the ordinates cluster on a scale far below that of the abscissae, then the slopes cluster.
Let `r ≥ 3`, `q ≥ 1`, `q' = (r q)ⁿ`, and `n`, `D` be the constants of `HasLargeComponents` and of
the ultrametric inequality. At `ω` take the least radii of three balls: `η` about `z ω` with a share
`1 / q` of the ordinates, `ρ` about `x ω` with a share `r⁻ⁿ` of the abscissae, and `μ` about `y ω`
with a share `(r q q')⁻ⁿ` of the slopes. If no slope is zero, then `ρ μ ≤ D⁴ η` outside an event of
probability at most `9 / r`. -/
theorem mul_prob_lt_quantileRadius_slope (hy : ∀ ω ∈ s, y ω ≠ 0) (hq : 1 ≤ q) :
    r * s.prob (fun ω ↦ D ^ 4 * quantileRadius w q s z (z ω) < quantileRadius w (r ^ n) s x (x ω) *
      quantileRadius w ((r * (q * (r * q) ^ n)) ^ n) s y (y ω)) ≤ 9 := by
  -- Join `(x, z)` to a centre `(x₀, z₀)` close to its line: mostly `ρ ≤ D |x - x₀|`, and
  -- `μ ≤ D |y - chord|`, and the product of these distances is `|z + x y - (z₀ + x₀ y)|`.
  -- A centre is a point `(x₀, z₀)` made of an ordinate and an abscissa of `s`. The parallels to a
  -- line through the centres have intercepts that cluster at a scale `ν`; mostly `ν ≤ D² η`.
  set q' := (r * q) ^ n
  have hq' : 1 ≤ q' := one_le_pow₀ (by nlinarith)
  let η (ω : Ω) := quantileRadius w q s z (z ω)
  let line (ω : Ω) := (y ω, z ω + x ω * y ω)
  let intercept (a : K) (o : Ω × Ω) := z o.1 + x o.2 * a
  let ν (l : K × K) := quantileRadius w (q * q') (s ×ˢ s) (intercept l.1) l.2
  let Sparse (ω) := D ^ 2 * η ω < ν (line ω)
  have sparse : r * s.prob Sparse ≤ 3 := h.mul_prob_lt_quantileRadius_intercept hr hy hq
  -- The point `(x, z)` determines the slope of its chord to a fixed centre, so this is seldom close
  -- to `y`.
  set μ := quantileRadius w ((r * (q * q')) ^ n) s y
  let chord (o : Ω × Ω) (ω : Ω) := (z o.1 - z ω) / (x ω - x o.2)
  let NearChord (o ω) := D * w.abs (y ω - chord o ω) < μ (y ω)
  have rare (o) : r * (q * q') * s.prob (NearChord o) ≤ 3 := by
    have expander : HasLargeComponents n s y (chord o) := h.mono (by grind)
    exact expander.mul_prob_lt_quantileRadius (by grw [hr, ← hq, ← hq', mul_one, mul_one])
  -- Let each line choose a centre such that the parallel through it has a near intercept. As the
  -- line determines `x₀`, this is seldom close to `x`.
  have centres := h.nonempty.product h.nonempty
  obtain ⟨o, low : ∀ l : K × K, w.abs (l.2 - intercept l.1 (o l)) ≤ ν l,
      seldom : r * s.prob (fun ω ↦ NearChord (o (line ω)) ω) ≤ 3⟩ :=
    exists_centre centres
      (by linarith) (by bound) line (fun l o ↦ w.abs (l.2 - intercept l.1 o)) rare
  set ρ := quantileRadius w (r ^ n) s x
  have expander : HasLargeComponents n s x fun ω ↦ x (o (line ω)).2 := h.mono (by grind)
  let NearCentre (ω) := D * w.abs (x ω - x (o (line ω)).2) < ρ (x ω)
  have close : r * s.prob NearCentre ≤ 3 := expander.mul_prob_lt_quantileRadius hr
  -- It remains to see that every exception lies in one of these three events.
  suffices cover : ∀ ω ∈ s, D ^ 4 * η ω < ρ (x ω) * μ (y ω) →
      Sparse ω ∨ NearChord (o (line ω)) ω ∨ NearCentre ω by
    grw [prob_mono cover, prob_or_le, prob_or_le]
    linarith
  simp only [Sparse, NearChord, NearCentre]
  intro ω hω exception
  by_contra! ⟨ν_le, μ_le, ρ_le⟩
  refine exception.not_ge ?_
  -- The slopes of the line and the chord differ by the gap of the intercepts divided by `x - x₀`.
  set o := o (line ω)
  have mul_le : w.abs (x ω - x o.2) * w.abs (y ω - chord o ω) ≤
      w.abs (z ω + x ω * y ω - intercept (y ω) o) := by
    obtain eq | ne := eq_or_ne (x ω - x o.2) 0
    · simp [eq]
    · rw [← map_mul, mul_sub, mul_div_cancel₀ _ ne]
      exact (congrArg w.abs (by ring)).le
  have μ_nonneg : 0 ≤ μ (y ω) := quantile_nonneg fun _ _ ↦ w.abs.nonneg _
  calc ρ (x ω) * μ (y ω) ≤ D * D * ν (line ω) := by
        grw [ρ_le, μ_le, mul_mul_mul_comm, mul_le.trans (low (line ω))]
    _ ≤ D * D * (D ^ 2 * η ω) := by grw [ν_le]
    _ = _ := by ring

variable (w) in
/-- **The point nearly determines `log |y|`, unless slopes are often close.** Each member of `s` is
a point `(x, z)` on a line `z + x y = t` with `y ≠ 0`; `D` is the factor in the ultrametric
inequality and `n` the exponent in `HasLargeComponents`. Let `r ≥ 3` and `u ≥ r ^ (n + 1) ^ 4`, and
let `x` take each value with probability at most `1 / u`. Let `p` be the probability that
`|y - y'| ≤ D⁵ exp (-T) |y|` for two random slopes. Then `log |y|` is within `T` of a function `Γ`
of the point, outside an event of probability at most `(12 + u p) / r`. -/
theorem exists_approx_log_abs_slope (hy : ∀ ω ∈ s, y ω ≠ 0) {u : ℝ}
    (hu : r ^ (n + 1) ^ 4 ≤ u) (thin : ∀ x₀, u * s.prob (x · = x₀) ≤ 1) (T : ℝ) :
    ∃ Γ : K → K → ℝ, r * s.prob (fun ω ↦ T < |log (w.abs (y ω)) - Γ (x ω) (z ω)|) ≤
      12 + u * 𝔼 ω ∈ s,
        s.prob fun ω' ↦ w.abs (y ω - y ω') ≤ D ^ 5 * (exp (-T) * w.abs (y ω)) := by
  -- Take radii `ρ`, `η`, `μ` for `x`, `z`, `y`, for shares that are inverse powers of `r`, with
  -- exponents at most `(n + 1) ^ 4`. Up to powers of `D`, mostly `ρ μ ≤ η ≤ ρ |y|`. So
  -- `μ ≤ θ ≤ |y|` for `θ = η / ρ`; take `Γ = log θ`. If `Γ` is off by `T`, then `μ ≤ exp (-T) |y|`.
  have one_le_r : 1 ≤ r := by linarith
  let q := (r * r ^ n) ^ n
  let q' := (r * (q * (r * q) ^ n)) ^ n
  obtain ⟨hq, hq'⟩ : 1 ≤ q ∧ 1 ≤ q' := by constructor <;> bound
  obtain ⟨pow_le, q'_le⟩ : r * r ^ n ≤ u ∧ r * q' ≤ u := by
    -- The exponents of `r` are `n + 1` and `1 + (n ^ 2 + n) (n ^ 2 + n + 1)`.
    simp only [q, q', ← pow_succ', ← pow_mul, ← pow_add]
    split_ands <;>
      exact (pow_le_pow_right₀ one_le_r (by nlinarith [(n ^ 2).zero_le, (n ^ 3).zero_le])).trans hu
  let ρ := quantileRadius w (r ^ n) s x
  let η := quantileRadius w q s z
  let μ := quantileRadius w q' s y
  let Up (ω) := D * ρ (x ω) * w.abs (y ω) < η (z ω)
  let Wide (ω) := D ^ 4 * η (z ω) < ρ (x ω) * μ (y ω)
  have up : r * s.prob Up ≤ 3 := h.mul_prob_lt_quantileRadius_ordinate hr (by bound)
  have wide : r * s.prob Wide ≤ 9 := h.mul_prob_lt_quantileRadius_slope hr hy hq
  -- A ball with a share `1 / q` of the values has a share `r / u` of them, if `r q ≤ u`.
  have le_share {q R f o} (hq : 1 ≤ q) (q_le : r * q ≤ u) (le : quantileRadius w q s f o ≤ R) :
      r ≤ u * s.prob fun ω ↦ w.abs (o - f ω) ≤ R := by
    grw [← q_le, mul_assoc, ← (quantile_le_iff h.nonempty hq).1 le, mul_one]
    exact prob_nonneg
  -- The scale `θ = η / (D ρ)` is a function of the point; `ρ > 0` as no value of `x` is frequent.
  have ρ_pos (x₀) : 0 < ρ x₀ := by
    by_contra! le
    have likely : r ≤ u * s.prob (x · = x₀) := by
      simpa [sub_eq_zero, eq_comm] using le_share (by bound) pow_le le
    linarith [thin x₀]
  let θ (x₀ z₀ : K) := η z₀ / (D * ρ x₀)
  use fun x₀ z₀ ↦ log (θ x₀ z₀)
  -- Outside `Up` and `Wide`, a slope far above `θ` is close to a share `r / u` of the slopes.
  let share (ω) := s.prob fun ω' ↦ w.abs (y ω - y ω') ≤ D ^ 5 * (exp (-T) * w.abs (y ω))
  have many (ω) (_ : ω ∈ s) (off : T < |log (w.abs (y ω)) - log (θ (x ω) (z ω))|) :
      Up ω ∨ Wide ω ∨ r ≤ u * share ω := by
    simp only [or_iff_not_imp_left, Up, Wide, not_lt]
    intro (η_le : η (z ω) ≤ D * ρ (x ω) * w.abs (y ω))
      (mul_le : ρ (x ω) * μ (y ω) ≤ D ^ 4 * η (z ω))
    have pos := ρ_pos (x ω)
    have θ_le : θ (x ω) (z ω) ≤ w.abs (y ω) := (div_le_iff₀' (by positivity)).2 η_le
    have μ_le := calc μ (y ω)
        _ ≤ D ^ 4 * η (z ω) / ρ (x ω) := (le_div_iff₀' pos).2 mul_le
        _ = D ^ 5 * θ (x ω) (z ω) := by simp [θ, field]
        _ ≤ D ^ 5 * (exp (-T) * w.abs (y ω)) := by grw [le_exp_neg_mul θ_le (w.abs.nonneg _) off]
    exact le_share hq' q'_le μ_le
  -- By Markov's inequality few slopes are close to such a share.
  have few : r * s.prob (r ≤ u * share ·) ≤ 𝔼 ω ∈ s, u * share ω :=
    mul_prob_le_expect (fun _ _ ↦ mul_nonneg (hu.trans' (by positivity)) prob_nonneg) fun _ _ ↦ id
  -- Add the three bounds.
  grw [prob_mono many, prob_or_le, prob_or_le, mul_expect]
  linarith [up, wide, few]

end HasLargeComponents

end SumProduct

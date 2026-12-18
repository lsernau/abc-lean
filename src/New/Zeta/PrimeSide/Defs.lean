import Lib.Analysis.Mellin.Window

/-!
# The Castelnuovo–Severi inequality for primes: the two sides

This file opens `New.Zeta`, step 7 of the overview, *Castelnuovo–Severi for primes* (CS), which
gives the Riemann hypothesis for Dedekind zeta functions and the conjectures of Dedekind and Artin.
CS bounds the prime side of Weil's explicit formula by a product of two degrees, like
`D · D ≤ 2 d₁ d₂` for a correspondence `D` on a curve; the explicit formula itself is not used. It
is proved by bounding one sum of heights from below and from above. Read this file, then the
consequences (`RiemannHypothesis`, `Artin`), then the proof from the top: `CastelnuovoSeveri` (the
main theorem `exists_castelnuovoSeveri` and the whole argument), `WindowStack`, `LocalGain`,
`HeightLowerBound`, `FixedPrime` (the term of one prime), `HeightUpperBound`. The plan of each of
the last three folders is in its `Main`.

Let `G` be a finite group, `Λ σ m` real numbers for `σ ∈ G`, `m ∈ ℕ`, and `q ≥ 2`. The trapezoid
`φ = trapezoid q` is the mean of the indicators of `(l, q l]` over `1 / 2 ≤ 1 / l < 1`: it rises
from `0` to `1` on `(1, 2]`, is `1` up to `q`, and falls to `0` on `(q, 2 q]`. Let `x ≥ log (2 q)`
and `s i = exp (i x)`; here `i` is an index, not `√-1`. For `i < N` put `h i * φ(μ / s i)` at an
element `τ i` of `G`; `f_τ` is the sum of those at `τ`, and `f` the sum of all. The inequality says
that some `C` has, for all `x`, `N`, `τ i` and `h i > 0`,

`∑_{m, σ, τ} Λ σ m ∫ f_τ(m μ) f_{σ τ}(μ) dμ`
`  ≤ ∫ f dμ * ∫ f dμ / μ + C ∑ s i * (h i)² * ((i + 1) x + log N)`.

Both sides are quadratic forms in the `h i`; the right side is defined by its coefficients. The
inequality is proved (`exists_castelnuovoSeveri`) for the Galois group `G` of a Galois number field
`L` that contains `√-1`, some `q ≥ 2` (a prime in the proof), and von Mangoldt's function `Λ σ` of
the powers, with Frobenius element `σ` (`frobeniusVonMangoldt`), of the primes above some `Q`
(`roughPart`). On these prime powers the mean of the `Λ σ` over `σ` is the usual `Λ`, and each `Λ σ`
has density one; so the main term has no factor `1 / |G|`. The Riemann hypothesis needs only
`N = 2`, `h = (1, exp (-x / 2))`. With `X = exp x`, `g y = ∫ φ(y μ) φ(μ) dμ` and `κ = ∫ g` this
gives `∑ Λ σ m * g (m / X) ≤ κ X + O(√X log X)`, an upper bound with square-root error. Large `N`
serves the conjectures of Dedekind and Artin.

## Glossary

* *sheet*: a half-line `{τ} × ℝ₊`, with the coordinate `μ`.
* *ladder* (`Ladder`): the *scales* `s i`, `i < N`, each on a sheet; the intervals `(s i, 2 q s i]`
  are disjoint. In the code `x` is `T.step`.
* *amplitude*: the factor `h` of `h φ(μ / s)`. The word *height* is kept for Arakelov heights.
* *prime side* (`primeSide`, of `Ladder.trapezoids`): the left side above; it stands for half of
  `D · D` without the diagonal `m = 1`.
* *degrees*: the *Lebesgue weight* `∫ f dμ` and the *mass* `∫ f dμ / μ`; they stand for `d₁`, `d₂`
  (`Ladder.degreeProduct`).
* *error term* (`Ladder.errorTerm`): the sum that `C` multiplies above. As `∫ f² dμ` is of the order
  of `∑ s i * (h i)²`, it stands for the diagonal terms of the explicit formula, up to a logarithm.
* *window*: an interval `(l, q l]`; a *period* is one whose ratio is the prime `p` at hand. The
  profile `DigitProfile.window n lo hi` is a rectangle: `n` digits over any interval.
* *digit* (not used before `CastelnuovoSeveri`): `f_τ(μ)` is read as a number of digits of the
  conjugate `τ V` of a random integer `V`, in base a prime `P → ∞`. No expansion of `V` is taken; it
  would have one digit. The digits are those of a uniform residue `E` modulo `P ^ k`, each of
  entropy `log P` spread over `μ` with the measure `dμ / μ`, and the *digit point* (`digitPoint`)
  compares `E + V` with `E`. A window holds the part `log q` of a digit. So `n` digits over one
  window can hold the entropy `n log q`, and do for `V` uniform in `[0, q ^ n)`, `q` prime. See the
  head of `New.Lift.DigitPoint.DigitFiltration`.
* Primes in the later files: `q` is the ratio of the windows, `Q` the bound up to which primes are
  left out of `Λ`, `p` a prime of the sum, and `P` the base of the digits. `HeightUpperBound` has a
  prime `S.Q` of its own.
-/

open MeasureTheory Mellin Real Set

namespace ExplicitFormula

variable {G : Type*} {N : ℕ} {q : ℝ}

section PrimeSide

variable [Group G] [Fintype G] (Λ : G → ℕ → ℝ) {f : G → ℝ → ℝ}

variable (f) in
/-- The *prime side* `∑_{m, σ, τ} Λ σ m ∫ f_τ(m μ) f_{σ τ}(μ) dμ` of Weil's explicit formula, for
weights `Λ σ m` and functions `f_τ`, `τ ∈ G`, on `ℝ₊`; the integral is `Mellin.correlation`. The
series over `m` is finite if the `f_τ` vanish off some `(1, B]` (`primeSide_eq_sum`). -/
noncomputable def primeSide : ℝ :=
  ∑' m : ℕ, ∑ σ, Λ σ m * ∑ τ, correlation (f τ) (f (σ * τ)) m

/-- If the `f_τ` vanish off `(1, B]`, only the `m ≤ B` contribute to the prime side. -/
theorem primeSide_eq_sum {B : ℕ} (subset : ∀ τ, (f τ).support ⊆ Ioc 1 (B : ℝ)) :
    primeSide Λ f = ∑ σ, ∑ m ∈ Finset.Iic B, Λ σ m * ∑ τ, correlation (f τ) (f (σ * τ)) m := by
  have vanishes (τ τ') (m : ℕ) (large : m ∉ Finset.Iic B) : correlation (f τ) (f τ') m = 0 := by
    contrapose! large
    simpa using (support_correlation_subset (subset τ) (subset τ') large).2
  exact (tsum_eq_sum fun m large => by simp [vanishes _ _ m large]).trans Finset.sum_comm

/-- The prime side is homogeneous of degree two. -/
theorem primeSide_div (c : ℝ) : primeSide Λ (f · · / c) = primeSide Λ f / c ^ 2 := by
  simp only [primeSide, correlation, div_mul_div_comm _ c, ← sq, integral_div]
  simp only [← Finset.sum_div, ← mul_div_assoc, tsum_div_const]

end PrimeSide

/-- The positions of `N` trapezoids of ratio `q ≥ 2`: the `i`-th has the scale `exp (i x)` and lies
on a half-line `{τ} × ℝ₊` (a sheet). The number `x` is so large that the intervals `(s, 2 q s]` at
the scales `s`, which contain the supports, are disjoint. -/
structure Ladder (G : Type*) (N : ℕ) (q : ℝ) where
  /-- The element `τ` of `G` whose half-line contains the trapezoid. -/
  sheet : Fin N → G
  /-- The logarithm `x` of the ratio of two consecutive scales. -/
  step : ℝ
  two_le : 2 ≤ q
  le_step : log (2 * q) ≤ step

namespace Ladder

variable (T : Ladder G N q) (h : Fin N → ℝ)

include T in
theorem one_le_log {y : ℝ} (le : 2 * q ≤ y) : 1 ≤ log y := by
  grw [le_log_iff_exp_le (by linarith [T.two_le]), exp_one_lt_three]
  linarith [T.two_le]

theorem one_le_step : 1 ≤ T.step := (T.one_le_log le_rfl).trans T.le_step

/-- The left end `exp (i x)` of the support of the `i`-th trapezoid. -/
noncomputable def scale (i : Fin N) : ℝ := exp (i * T.step)

theorem scale_pos (i : Fin N) : 0 < T.scale i := exp_pos _

theorem one_le_scale (i : Fin N) : 1 ≤ T.scale i := one_le_exp (by positivity [T.one_le_step])

/-- Two distinct scales differ by a factor of at least `2 q`. -/
theorem mul_scale_le {i : Fin N} {j : ℕ} (lt : i < j) : 2 * q * T.scale i ≤ exp (j * T.step) := by
  have step_nonneg : 0 ≤ T.step := zero_le_one.trans T.one_le_step
  grw [scale, le_exp_log (2 * q), T.le_step, ← exp_add, ← one_add_mul,
    show (1 + i : ℝ) ≤ j from mod_cast by omega]

/-! ### The error term -/

/-- The error term `∑ s i (h i)² ((i + 1) x + log N)` of the Castelnuovo–Severi inequality, for the
amplitudes `h i` at the scales `s i = exp (i x)`. Up to a constant, `s i (h i)²` is the integral of
the square of the `i`-th trapezoid. -/
noncomputable def errorTerm : ℝ := ∑ i, T.scale i * h i ^ 2 * ((i + 1) * T.step + log N)

/-- The error term is at least `∑ s i (h i)²`. -/
theorem sum_le_errorTerm : ∑ i, T.scale i * h i ^ 2 ≤ T.errorTerm h := by
  refine Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (by positivity [T.scale_pos i]) ?_
  grw [← T.one_le_step, ← log_natCast_nonneg]
  simp

variable {h} in
/-- Small amplitudes cost little: for `h i > 0` with the sum `M`, and `c > 0`, the sum of the
`s i (h i)² log (c N x M / h i)` is at most `c + 2` times the error term. This sum is the error
of the upper bound for heights in `exists_castelnuovoSeveri`, and the source of the factor
`(i + 1) x + log N`. -/
theorem sum_mul_log_le_errorTerm (pos : ∀ i, 0 < h i) {c : ℝ} (hc : 0 < c) :
    ∑ i, T.scale i * h i ^ 2 * log (c * (N * T.step) * (∑ j, h j) / h i) ≤
      (c + 2) * T.errorTerm h := by
  -- Use `log t ≤ t` for `t = c M / (s i N h i)`, and `M² ≤ N ∑ (h i)²`.
  set M := ∑ j, h j
  set x := T.step
  have each (i) : T.scale i * h i ^ 2 * log (c * (N * x) * M / h i) ≤
      2 * (T.scale i * h i ^ 2 * ((i + 1) * x + log N)) + c * (h i * M / N) := by
    have M_pos : 0 < M := Finset.sum_pos (fun j _ => pos j) ⟨i, Finset.mem_univ i⟩
    have N_pos : (0 : ℝ) < N := mod_cast i.pos
    have x_pos : 0 < x := one_pos.trans_le T.one_le_step
    have ⟨s_pos, h_pos⟩ := And.intro (T.scale_pos i) (pos i)
    let t := c * M / (T.scale i * N * h i)
    have log_le := calc log (c * (N * x) * M / h i)
      _ = log (T.scale i * N ^ 2 * x * t) := congrArg log (by field [t])
      _ = i * x + 2 * log N + log x + log t := by
          simp (disch := positivity) [log_mul, scale, x]
      _ ≤ 2 * ((i + 1) * x + log N) + t := by
          grw [log_le_self x_pos.le, log_le_self (x := t) (by positivity)]
          linarith [(by positivity : 0 ≤ i * x)]
    grw [log_le]
    exact le_of_eq (by field [t])
  have square := calc M ^ 2 / N
    _ ≤ ∑ i, h i ^ 2 := div_le_of_le_mul₀ N.cast_nonneg (by positivity)
        (by simpa [mul_comm] using sq_sum_le_card_mul_sum_sq (s := .univ) (f := h))
    _ ≤ ∑ i, T.scale i * h i ^ 2 :=
        Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _) (T.one_le_scale i)
    _ ≤ T.errorTerm h := T.sum_le_errorTerm h
  calc _ ≤ 2 * T.errorTerm h + c * (M ^ 2 / N) := by
        grw [each, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
          ← Finset.sum_mul, ← sq]
        rfl
    _ ≤ _ := by linear_combination c * square

/-! ### The two sides for a sum of trapezoids -/

/-- The product `∫ f dμ * ∫ f dμ / μ` of the two *degrees* of `f μ = ∑ h i * φ(μ / s i)`, where
`φ = trapezoid q` and the `s i` are the scales. As `∫ φ dμ / μ = log q` (`mellin_trapezoid_zero`),
the degrees are `∫ φ dμ * ∑ h i * s i` and `log q * ∑ h i`. It is the term of each of the two poles
in Weil's explicit formula. -/
noncomputable def degreeProduct : ℝ :=
  (∫ μ in Ioi 0, trapezoid q μ) * log q * (∑ i, h i * T.scale i) * ∑ j, h j

open Classical in
/-- The function `f_τ` of the inequality: the sum of the `h i * φ(μ / s i)`, `φ = trapezoid q`, with
the amplitudes `h i` and the scales `s i = T.scale i`, over the `i` placed at the element `τ` of
`G`.
-/
noncomputable def trapezoids (τ : G) (μ : ℝ) : ℝ :=
  ∑ i with T.sheet i = τ, h i * trapezoid q (μ / T.scale i)

/-- The prime side of the sum of the `h i * φ(μ / s i)`, `φ = trapezoid q`, `s i = T.scale i`,
placed at the elements `τ i = T.sheet i` of `G`, is a quadratic form in the amplitudes `h i`: the
coefficient of `h i * h j` is `s j ∑ₘ Λ (τ j (τ i)⁻¹) m * g (m s j / s i)`, where
`g y = ∫ φ(y μ) φ(μ) dμ` is `autocorrelation q y`. -/
theorem primeSide_trapezoids [Group G] [Fintype G] (Λ : G → ℕ → ℝ) :
    primeSide Λ (T.trapezoids h) = ∑ i, ∑ j, h i * h j * T.scale j * ∑' m : ℕ,
      Λ (T.sheet j * (T.sheet i)⁻¹) m * autocorrelation q (m / (T.scale i / T.scale j)) := by
  classical
  let φ (i μ) := trapezoid q (μ / T.scale i)
  let w (i j) (m : ℝ) := autocorrelation q (m / (T.scale i / T.scale j))
  let σ (i j) := T.sheet j * (T.sheet i)⁻¹
  have pos := T.scale_pos
  have q_pos : 0 < q := two_pos.trans_le T.two_le
  have integrable (i j) (m : ℝ) : IntegrableOn (fun μ => φ i (m * μ) * φ j μ) (Ioi 0) :=
    -- The first factor is bounded by one, and the second is integrable.
    (integrableOn_trapezoid_div (one_lt_two.trans_le T.two_le) (pos j)).bdd_mul
      (Measurable.aestronglyMeasurable (by fun_prop)) <| .of_forall fun _ =>
        (norm_of_nonneg (trapezoid_nonneg ..)).trans_le (trapezoid_le_one ..)
  -- Multiply out on two sheets, and integrate term by term.
  have pair (i j m) : correlation (φ i) (φ j) m = T.scale j * w i j m :=
    correlation_comp_div (pos j)
  have sheets (τ τ') (m : ℝ) : correlation (T.trapezoids h τ) (T.trapezoids h τ') m =
      ∑ i with T.sheet i = τ, ∑ j with T.sheet j = τ', h i * h j * T.scale j * w i j m := by
    rw [← Finset.sum_product']
    set pairs := ({i | T.sheet i = τ} : Finset _) ×ˢ ({j | T.sheet j = τ'} : Finset _)
    calc
      _ = ∫ μ in Ioi 0, ∑ x ∈ pairs, h x.1 * h x.2 * (φ x.1 (m * μ) * φ x.2 μ) := by
          simp [correlation, trapezoids, Finset.sum_mul_sum, pairs, Finset.sum_product,
            mul_mul_mul_comm, φ]
      _ = _ := by
          rw [integral_finsetSum _ fun _ _ => (integrable ..).const_mul _]
          simp only [integral_const_mul, mul_assoc, ← pair, correlation]
  -- The pair `i`, `j` lies on the sheets `τ`, `σ' τ` only for `τ = T.sheet i` and `σ' = σ i j`.
  let a (i j) (m : ℕ) := h i * h j * T.scale j * (Λ (σ i j) m * w i j m)
  have term (m : ℕ) := calc
    ∑ σ', Λ σ' m * ∑ τ, correlation (T.trapezoids h τ) (T.trapezoids h (σ' * τ)) m
    _ = ∑ i, ∑ j, ∑ σ' with T.sheet j = σ' * T.sheet i,
          Λ σ' m * (h i * h j * T.scale j * w i j m) := by
        simp [sheets, Finset.sum_filter, Finset.mul_sum, Finset.sum_comm (s := .univ (α := G))]
    _ = ∑ i, ∑ j, a i j m := by
        simp [← mul_inv_eq_iff_eq_mul, Finset.sum_filter, a, σ, mul_left_comm (Λ _ _)]
  -- Each pair has finitely many terms, so the series can be exchanged with the sums over pairs.
  have summable (i j) : Summable (a i j) :=
    (summable_of_ne_finset_zero fun m far => mul_eq_zero_of_right _
      (autocorrelation_div_eq_zero q_pos (div_pos (pos i) (pos j)) far)).mul_left _
  calc primeSide Λ (T.trapezoids h) = ∑' m, ∑ i, ∑ j, a i j m := tsum_congr term
    _ = ∑ i, ∑ j, ∑' m, a i j m := by simp [Summable.tsum_finsetSum, summable, summable_sum]
    _ = _ := by simp only [a, tsum_mul_left, σ, w]

end Ladder

end ExplicitFormula

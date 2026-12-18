import Lib.LFunction.Artin.OneSidedBound
import New.Zeta.CastelnuovoSeveri

/-!
# The Castelnuovo–Severi inequality as a bound for error terms

This folder deduces the Riemann hypothesis for number fields from the Castelnuovo–Severi inequality
for primes (CS, step 7 of the overview), as Weil's bound for curves follows from `D · D ≤ 2 d₁ d₂`.
This file turns CS into upper bounds for the error terms of a smoothed Chebotarev theorem. `Main`,
to be read next, has the main theorem: such bounds leave no nontrivial zero off the critical line.

The words *ladder*, *sheet*, *amplitude* and *prime side* are those of `PrimeSide.Defs`. Let
`L ∋ √-1` be a Galois number field, `G` its group and `q > 1`. For `σ ∈ G` let `Λ_σ ≥ 0` be von
Mangoldt's function of the powers of the primes `p > Q` with Frobenius element `σ`, scaled to have
density one (`frobeniusVonMangoldt`, `roughPart`). Let
`φ = trapezoid q`, with the corners `1`, `2`, `q`, `2 q` if `q ≥ 2`. Put
`w(t) = ∫ φ(t μ) φ(μ) dμ` (`autocorrelation q`), a bump that vanishes for `t > 2 q`, and
`κ = ∫ w(t) dt = ∫ φ dμ * ∫ φ dμ / μ`. The *prime error* (`primeError`)

`e_σ(u) = (∑ₘ Λ_σ(m) w(m / eᵘ) - κ (eᵘ + 1)) / e^(u / 2)`

compares the sum with its expected size `κ eᵘ`; the second `κ` adds a term bounded for `u ≥ 0`. By
CS there are `q`, `Q ≥ (2 q)²` and `C` such that for all `x ≥ log (2 q)`, `N`, `τᵢ ∈ G` and
`yᵢ > 0`,

`∑_{j < i < N} yᵢ yⱼ e_{τⱼ τᵢ⁻¹}((i - j) x) ≤ C ∑ᵢ yᵢ² ((i + 1) x + log N)`

(the *ladder bound*, `HasLadderBound`). Proof: take the amplitudes `hᵢ = yᵢ / √sᵢ` at the
scales `sᵢ = (eˣ) ^ i`, and let `j < i`, `u = (i - j) x`. The pair `(i, j)` gives
`hᵢ hⱼ sⱼ ∑ₘ Λ_{τⱼ τᵢ⁻¹}(m) w(m / eᵘ)` on the prime side. In the main term `κ ∑ hᵢ sᵢ * ∑ hⱼ` the
pairs `(i, j)` and `(j, i)` give `hᵢ hⱼ sⱼ κ (eᵘ + 1)`, and `hᵢ hⱼ sⱼ e^(u / 2) = yᵢ yⱼ`.
The case `N = 2`, `x = u`, `y₀ = y₁ = 1`, `τ₀ = σ`, `τ₁ = 1` gives `e_σ(u) ≤ C' u` for
`u ≥ log (2 q)`. For smaller `u > 0` only `m ≤ (2 q)²` count, so `e_σ(u) ≤ 0` if `Q ≥ (2 q)²`
(`hasOneSidedPrimeBound`). `Main` uses this linear bound, and
`New.Zeta.Artin.Positivity` uses large `N`.
-/

open Filter Finset LSeries Mellin NumberField Real

namespace ExplicitFormula

/-- The *ladder bound* for a function `e` on `G × ℝ` and the steps from `x₀` on. There is `C ≥ 0`
such that for all `x ≥ x₀`, all `τ i ∈ G` and all `y i > 0`, the sum over `j < i < N` of
`y i * y j * e (τ j (τ i)⁻¹) ((i - j) x)` is at most `C ∑ (y i)² ((i + 1) x + log N)`. The case
`N = 2` bounds `e σ u` above by `C (3 u + 2 log 2)` for `u ≥ x₀`. If `e` does not depend on `σ`,
large `N` excludes a positive mean value in `u` (`HasLadderBound.nonpos_of_hasSmoothMean`). -/
def HasLadderBound {G : Type*} [Group G] (x₀ : ℝ) (e : G → ℝ → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ x ≥ x₀, ∀ {N : ℕ} (τ : Fin N → G) {y : Fin N → ℝ}, (∀ i, 0 < y i) →
    ∑ j, ∑ i > j, y i * y j * e (τ j * (τ i)⁻¹) ((i - j) * x) ≤
      C * ∑ i, y i ^ 2 * ((i + 1) * x + log N)

variable {L : Type} [Field L] [NumberField L] {Q : ℕ} {q : ℝ}

variable (L) in
/-- **The Castelnuovo–Severi inequality as a bound for prime errors.** Let `L ∋ √-1` be Galois over
`ℚ`. Let `e σ u` be the normalised error in a count near `exp u`, smoothed by trapezoids of ratio
`q`, of the powers of primes above `Q` with Frobenius element `σ` (`primeError`). For some `q > 1`,
`Q ≥ (2 q)²` and `C`, the sum of `y i * y j * e (τ j (τ i)⁻¹) ((i - j) x)` over `j < i < N` is at
most `C ∑ (y i)² ((i + 1) x + log N)`, for all `x ≥ log (2 q)`, `N`, `τ i ∈ Gal(L/ℚ)`, `y i > 0`.
This is `exists_castelnuovoSeveri` for bumps `trapezoid q` at the scales `(exp x) ^ i`, the rungs of
a *ladder*, with its main term moved to the left. -/
theorem exists_hasLadderBound [IsGalois ℚ L] [Fact (IsSquare (-1 : L))] :
    ∃ q > (1 : ℝ), ∃ Q : ℕ, (2 * q) ^ 2 ≤ Q ∧
      HasLadderBound (log (2 * q)) (primeError L Q q) := by
  -- Take the amplitudes `h i = y i / √(s i)`. Both sides of the inequality are sums over pairs, of
  -- `P i j` and of `D i j`, and for `j < i` the term of the statement is `P i j - D i j - D j i`.
  -- This is at most `a i j + a j i` for the differences `a = P - D`.
  obtain ⟨q, hq, Q, hQ, C, hC, inequality⟩ := exists_castelnuovoSeveri L
  set κ := (∫ μ in Set.Ioi 0, trapezoid q μ) * log q
  have one_lt : 1 < q := one_lt_two.trans_le hq
  have κ_nonneg : 0 ≤ κ :=
    mul_nonneg (MeasureTheory.integral_nonneg (trapezoid_nonneg q)) (log_pos one_lt).le
  refine ⟨q, one_lt, Q, hQ, C + κ, by positivity, fun x le_x N τ y pos => ?_⟩
  let T : Ladder Gal(L/ℚ) N q := ⟨τ, x, hq, le_x⟩
  let Λ (σ : Gal(L/ℚ)) := roughPart Q (frobeniusVonMangoldt L σ)
  let root (i : Fin N) := exp (i * T.step / 2)
  have scale_eq (i) : T.scale i = root i ^ 2 := by simp [Ladder.scale, root, sq, ← exp_add]
  let h (i) := y i / root i
  have h_pos (i) : 0 < h i := by positivity [pos i]
  let S (i j) := smoothedSum q (Λ (T.sheet j * (T.sheet i)⁻¹)) (T.scale i / T.scale j)
  let P (i j) := h i * h j * T.scale j * S i j
  let D (i j) := κ * (h i * T.scale i) * h j
  let a (i j) := P i j - D i j
  -- The terms of the prime side are nonnegative.
  have P_nonneg (i j) : 0 ≤ P i j := by
    have nonneg : 0 ≤ S i j := tsum_nonneg fun n => mul_nonneg
      (Set.indicator_nonneg (fun m _ => frobeniusVonMangoldt_nonneg L _ m) n)
      (autocorrelation_nonneg ..)
    positivity [h_pos i, h_pos j, T.scale_pos j]
  -- For `u = (i - j) x` we have `exp u = s i / s j` and `exp (u / 2) = root i / root j`.
  have pair (i j) : y i * y j * primeError L Q q (T.sheet j * (T.sheet i)⁻¹) ((i - j) * T.step) ≤
      a i j + a j i :=
    calc _ = y i * y j * ((S i j - κ * (T.scale i / T.scale j + 1)) / (root i / root j)) := by
          simp only [primeError, integral_autocorrelation one_lt, sub_mul _ _ T.step,
            sub_div (_ * T.step), exp_sub]
          rfl
      _ = P i j - (D i j + D j i) := by
          simp only [P, D, h, scale_eq]
          field [root]
      _ ≤ _ := by linear_combination P_nonneg j i
  -- The inequality bounds the sum of the `a i j` over all pairs.
  have all := calc ∑ j, ∑ i, a i j
    _ = primeSide Λ (T.trapezoids h) - T.degreeProduct h := by
        rw [sum_comm, T.primeSide_trapezoids]
        simp only [a, D, sum_sub_distrib, ← mul_sum, ← sum_mul]
        rfl
    _ ≤ C * T.errorTerm h := sub_le_iff_le_add'.2 (inequality N T h h_pos)
  -- The diagonal joins the error term.
  have diagonal := calc -∑ j, a j j
    _ ≤ κ * ∑ j, T.scale j * h j ^ 2 := by
        rw [← sum_neg_distrib, mul_sum]
        exact sum_le_sum fun j _ => by linear_combination P_nonneg j j
    _ ≤ κ * T.errorTerm h := by grw [T.sum_le_errorTerm]
  have square (i) : T.scale i * h i ^ 2 = y i ^ 2 := by
    rw [scale_eq]
    field [h, root]
  -- The pairs `(i, j)` and `(j, i)` with `j < i` are all pairs off the diagonal.
  calc _ ≤ ∑ j, ∑ i > j, (a i j + a j i) := sum_le_sum fun j _ => sum_le_sum fun i _ => pair i j
    _ = ∑ j, ∑ i, a i j - ∑ j, a j j := by
        simp [sum_sum_Ioi_add_eq_sum_sum_off_diag, compl_eq_univ_sdiff]
    _ ≤ (C + κ) * T.errorTerm h := by linarith [all, diagonal]
    _ = (C + κ) * ∑ i, y i ^ 2 * ((i + 1) * T.step + log N) := by
        simp only [Ladder.errorTerm, square]

/-- **The one-sided bound.** Let `q > 1` and `Q ≥ (2 q)²`. If the normalised errors `e σ u` in the
count of primes (`primeError`) satisfy the quadratic inequality `HasLadderBound` for
`x ≥ log (2 q)`, then `e σ u ≤ C u` for some `C ≥ 0`, all `σ` and all `u > 0`. The hypothesis on `Q`
covers the `u ≤ log (2 q)`. -/
theorem HasLadderBound.hasOneSidedPrimeBound
    (h : HasLadderBound (log (2 * q)) (primeError L Q q)) (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) :
    HasOneSidedPrimeBound L Q q := by
  obtain ⟨C, hC, ladder⟩ := h
  refine ⟨hq, hQ, 5 * C, by positivity, fun σ u pos => ?_⟩
  obtain near | far := le_total u (log (2 * q))
  · -- Only `m ≤ 2 q exp u ≤ Q` have a nonzero weight, and these terms are left out.
    exact (primeError_nonpos hq hQ σ near).trans (by positivity)
  -- Take `N = 2`, `x = u`, `y = 1`: the scales `1` and `exp u` on the sheets `σ` and `1`.
  have two : primeError L Q q σ u ≤ C * (u + log 2 + ((1 + 1) * u + log 2)) := by
    simpa [show Ioi (1 : Fin 2) = ∅ from rfl] using ladder u far ![σ, 1] (y := 1) (by simp)
  have log_le : log 2 ≤ u := (log_le_log two_pos (by linarith)).trans far
  grw [two, log_le]
  linarith

end ExplicitFormula

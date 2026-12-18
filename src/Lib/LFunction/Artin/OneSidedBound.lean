import Lib.Analysis.Mellin.SmoothMean
import Lib.LFunction.Artin.Completed

/-!
# One-sided bounds for prime errors give the Riemann hypothesis

This file deduces the Riemann hypothesis for the subfields of a Galois number field `L` from upper
bounds alone in a smoothed Chebotarev theorem. For `σ ∈ Gal(L/ℚ)` count the powers of the primes
`p > Q` near `exp u` with Frobenius element `σ`, using the weight `w = autocorrelation q`, a bump
function with Mellin transform `ŵ`. The *prime error* `e σ u` (`primeError`) is the error of this
count divided by `exp (u / 2)`. The *error term* `E χ u` (`artinPrimeError`) of a function `χ` on
`Gal(L/ℚ)` is the mean of `χ σ * e σ u * exp (u / 2)` over `σ`, and `L(s, χ)` is its Artin
L-function (`artinLSeries`). Let `f` be `L(s, χ)` without its pole at `1`
(`ContinuesArtinLSeries`). The Laplace transform of `E χ` is `-ŵ f' / f`, up to a function
holomorphic for `re s > 0` (`hasLaplaceSingularPart_artinPrimeError`).

The main result (`RiemannHypothesis.of_hasOneSidedPrimeBound`) assumes `q > 1`, `Q ≥ (2 q)²` and
`e σ u ≤ C u` for some `C ≥ 0`, all `σ` and all `u > 0` (the *one-sided bound*).
Then `|e σ u| ≤ 2 C u - e σ u`, so averaging over `σ` bounds
`|E χ u|` by a multiple of `b u = 2 C u exp (u / 2) - E 1 u ≥ 0`. No lower bound for `E 1`, the
error term of Riemann's `ζ`, is assumed. In the disc `|s - 3 / 2| ≤ 1` the Laplace transform of `b`
has no pole except at `1 / 2`, since `ζ` has no zero there
(`entireZeta_rat_ne_zero_of_mem_closedBall`). As `b ≥ 0`, Landau's lemma makes its integral converge
for `re s > 1 / 2`, and so the transform of `E χ` is holomorphic there. But a zero `ρ` of `L(s, χ)`
with `1 / 2 < re ρ < 1` would be a pole of it, as `ŵ(ρ) ≠ 0`. For `ζ` alone,
`E 1 u ≤ C u exp (u / 2)` and Landau's lemma suffice; the bound for `|e σ u|` serves the other `χ`.
`New.Zeta.RiemannHypothesis.ErrorTerms` supplies the one-sided bound, and
`New.Zeta.Artin.Positivity` uses the residues on the critical line
(`HasOneSidedPrimeBound.hasSmoothMean`).

Reference: Bombieri, Counting points on curves over finite fields, Séminaire Bourbaki 430, 1974;
Landau, 1905, as in Montgomery, Vaughan, Multiplicative Number Theory I, 2007, Lemma 15.1.
-/

open Complex Filter Finset LSeries Mellin Topology
open scoped BigOperators

namespace NumberField

variable {q : ℝ} {Q : ℕ} {L : Type} [Field L] [NumberField L]

variable (L) in
/-- The *prime error* of `σ`: the normalised error term of a smoothed Chebotarev theorem at
`x = exp u`. Sum `frobeniusVonMangoldt L σ m` over the powers `m` of primes greater than `Q` with
the weight `autocorrelation q (m / x)`, a continuous bump that vanishes for `m > 2 q x`
(`smoothedSum`), and subtract `κ (x + 1)`; divide by `√x`, the size of the error under the Riemann
hypothesis. The constant `κ` is the integral of the bump; the two main terms come from the poles of
the completed zeta function at `1` and `0`. -/
noncomputable def primeError (Q : ℕ) (q : ℝ) (σ : Gal(L/ℚ)) (u : ℝ) : ℝ :=
  (smoothedSum q (roughPart Q (frobeniusVonMangoldt L σ)) u.exp -
    (∫ y in Set.Ioi 0, autocorrelation q y) * (u.exp + 1)) / (u / 2).exp

/-- For `exp u ≤ 2 q` and `(2 q)² ≤ Q` the prime error is at most zero: the weighted sum vanishes,
and only the main terms remain. -/
theorem primeError_nonpos {u : ℝ} (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q)
    (σ : Gal(L/ℚ)) (hu : u ≤ (2 * q).log) : primeError L Q q σ u ≤ 0 := by
  have nonneg : 0 ≤ ∫ y in Set.Ioi 0, autocorrelation q y :=
    MeasureTheory.integral_nonneg (autocorrelation_nonneg q)
  simp only [primeError, smoothedSum_roughPart_eq_zero _ hq hQ hu, zero_sub, neg_div, neg_nonpos]
  positivity

variable (L) in
/-- The error term of a smoothed prime number theorem for `χ` at `x = exp u`: the mean over `σ` of
`χ σ` times the prime error of `σ`. The factor `exp (u / 2)` undoes the division by `√x`. -/
noncomputable def artinPrimeError (χ : Gal(L/ℚ) → ℂ) (Q : ℕ) (q u : ℝ) : ℂ :=
  𝔼 σ, χ σ * (primeError L Q q σ u * exp (u / 2))

/-- At `x = exp u` the error term of `χ` is a smoothed sum less a main term. The sum (`smoothedSum`)
is that of the coefficients of `-L' / L` without the powers of the primes up to `Q` (`roughPart`).
The main term is the mean of `χ` times `κ (x + 1)`, where the integral `κ` of the weight
`autocorrelation q` is written as its Mellin transform at `1`. In this form the Laplace transform
can be read off term by term. -/
theorem artinPrimeError_eq_smoothedSum_sub (χ : Gal(L/ℚ) → ℂ) (hq : 0 < q) (u : ℝ) :
    artinPrimeError L χ Q q u = smoothedSum q (roughPart Q (artinVonMangoldt L χ)) u.exp -
      (𝔼 σ, χ σ) * (mellin (ofReal ∘ autocorrelation q) 1 * (exp u + 1)) := by
  -- The smoothed sums are finite, so the mean is taken term by term.
  let a := roughPart Q (artinVonMangoldt L χ)
  let b (σ : Gal(L/ℚ)) := roughPart Q (frobeniusVonMangoldt L σ)
  let κ := mellin (ofReal ∘ autocorrelation q) 1
  have a_eq (m) : a m = 𝔼 σ, χ σ * b σ m := by
    by_cases mem : m ∈ (Q + 1).smoothNumbers <;> simp [a, b, mem, artinVonMangoldt]
  have termwise : smoothedSum q a u.exp = 𝔼 σ, χ σ * (smoothedSum q (b σ) u.exp : ℝ) := by
    simp [smoothedSum_eq_sum _ hq u.exp_pos, a_eq, mul_sum, expect_sum_comm, expect_mul, mul_assoc]
  have integral_eq : κ = ∫ y in Set.Ioi 0, autocorrelation q y := mellin_ofReal_one _
  calc _ = 𝔼 σ, (χ σ * (smoothedSum q (b σ) u.exp : ℝ) - χ σ * (κ * (exp u + 1))) := by
        simp [artinPrimeError, primeError, b, integral_eq, mul_sub]
    _ = _ := by rw [expect_sub_distrib, ← termwise, expect_mul]

variable (L) in
/-- `f` continues the Artin L-function of `χ` with its pole at `1` removed. The order of this pole
is the mean `r` of `χ`. For the constant `1` the continuation is `(s - 1) ζ(s)`. -/
structure ContinuesArtinLSeries (χ : Gal(L/ℚ) → ℂ) (f : ℂ → ℂ) : Prop where
  meromorphic : Meromorphic f
  /-- The mean of `χ` is a natural number `r`, and `f` is `(s - 1) ^ r L(s, χ)` for `re s > 1`. -/
  exists_eq : ∃ r : ℕ, 𝔼 σ, χ σ = r ∧ ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ r * artinLSeries L χ s

/-- If `χ` has the mean one and its L-function is the zeta function of a number field `K`, then the
entire function `(s - 1) ζ_K(s)` continues it. -/
theorem ContinuesArtinLSeries.entireZeta (K : Type*) [Field K] [NumberField K] {χ : Gal(L/ℚ) → ℂ}
    (mean : 𝔼 σ, χ σ = 1) (eq : ∀ {s : ℂ}, 1 < s.re → artinLSeries L χ s = dedekindZeta K s) :
    ContinuesArtinLSeries L χ (entireZeta K) where
  meromorphic := (differentiable_entireZeta K).meromorphic
  exists_eq := ⟨1, mod_cast mean, fun s hs => by
    rw [entireZeta_eq_sub_one_mul_dedekindZeta K hs, eq hs, pow_one]⟩

/-- Let `f` continue the L-function of `χ` without its pole at `1`. Take the error term of the
smoothed prime number theorem for `χ` over the powers of primes beyond `Q` (`artinPrimeError`), as a
function of `u = log x`. For `re s > 1` its Laplace transform is, up to a function holomorphic on
`re s > 0`, the product of `-f' / f` and the Mellin transform of the smoothing function
`autocorrelation q`. The lower bound for `Q` makes the smoothed sum vanish for `x = exp u ≤ 1`. -/
theorem hasLaplaceSingularPart_artinPrimeError {χ : Gal(L/ℚ) → ℂ} {f : ℂ → ℂ}
    (hf : ContinuesArtinLSeries L χ f) (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) :
    HasLaplaceSingularPart (artinPrimeError L χ Q q)
      (-mellin (ofReal ∘ autocorrelation q) * logDeriv f) := by
  -- The first part of the main term `r * K 1 * (exp u + 1)` gives a pole at `1`, and the second is
  -- constant.
  obtain ⟨r, mean, eq⟩ := hf.exists_eq
  let a := roughPart Q (artinVonMangoldt L χ)
  let K := mellin (ofReal ∘ autocorrelation q)
  have split (u : ℝ) : artinPrimeError L χ Q q u =
      smoothedSum q a u.exp + -r * (K 1 * exp u) + -r * K 1 * 1 := by
    rw [artinPrimeError_eq_smoothedSum_sub χ (one_pos.trans hq), mean]
    ring
  -- The three terms have the singular parts `K s * S s`, `-r * K s / (s - 1)` and `0`, where `S` is
  -- the Dirichlet series of `-L' / L`. Their sum is `-K f' / f`.
  let S := LSeries (artinVonMangoldt L χ)
  have series : HasLaplaceSingularPart (fun u => smoothedSum q a u.exp) (K * S) :=
    hasLaplaceSingularPart_smoothedSum (isBigO_artinVonMangoldt L χ) hq hQ
  have pole : HasLaplaceSingularPart (fun u => K 1 * exp u) fun s => K s / (s - 1) :=
    .const_mul_exp (differentiable_mellin_autocorrelation hq)
  rw [funext split]
  refine ((series.add_mul _ pole).add_mul _ .one).congr fun s hs => ?_
  calc K s * S s + -r * (K s / (s - 1)) + -r * K 1 * 0
    _ = -K s * (r / (s - 1) - S s) := by ring
    _ = -K s * logDeriv f s := by
        rw [logDeriv_eq_of_eq_pow_mul_ofLogDeriv (isBigO_artinVonMangoldt L χ) eq hs]

variable (L) in
/-- The *one-sided bound*: the upper half of a smoothed Chebotarev theorem with the error term
`√x log x`. The powers near `x = exp u` of the primes above `Q` are counted with the bump
`autocorrelation q` as weight, and the error of the count for `σ`, divided by `√x` (`primeError`),
is bounded above by a multiple of `u`. -/
structure HasOneSidedPrimeBound (Q : ℕ) (q : ℝ) : Prop where
  /-- The bump is not zero. -/
  one_lt : 1 < q
  /-- So many primes are left out that the smoothed counts vanish for `u ≤ 0`. -/
  sq_le : (2 * q) ^ 2 ≤ Q
  /-- For some `C ≥ 0` the prime error of each `σ` at each `u > 0` is at most `C u`. -/
  exists_le : ∃ C ≥ 0, ∀ σ : Gal(L/ℚ), ∀ u > 0, primeError L Q q σ u ≤ C * u

variable [IsGalois ℚ L]

namespace HasOneSidedPrimeBound

variable (h : HasOneSidedPrimeBound L Q q)
include h

open scoped ComplexOrder in
/-- **The Laplace transform of the error term converges to the right of the critical line.** Let the
normalised errors in the counts of primes (`primeError`) be bounded above by a multiple of `u`
(`HasOneSidedPrimeBound`). Then for every function `χ` on `Gal(L/ℚ)` the Laplace integral of the
error term of `χ` (`artinPrimeError`) converges absolutely for `re s > 1 / 2` and is
`O((re s - 1 / 2)⁻²)` for `1 / 2 < re s ≤ 3 / 2` (`HasTemperedLaplace`). No lower bound for the
errors is needed (Bombieri's averaging). -/
theorem hasTemperedLaplace_artinPrimeError (χ : Gal(L/ℚ) → ℂ) :
    HasTemperedLaplace (artinPrimeError L χ Q q) (1 / 2) := by
  -- As `e σ u ≤ C u`, the error term `E` of the constant `1` gives the majorant
  -- `b u = ‖χ‖ (2 C u exp (u / 2) - E u)`.
  let e (σ : Gal(L/ℚ)) := primeError L Q q σ
  let E := artinPrimeError L (fun _ : Gal(L/ℚ) => 1) Q q
  obtain ⟨hq, hQ, C, hC, le : ∀ σ, ∀ u > 0, e σ u ≤ C * u⟩ := h
  have abs_le (u) (pos : u > 0) (σ) : |e σ u| ≤ 2 * C * u - e σ u :=
    abs_le'.2 ⟨by linarith [le σ u pos], by linarith [mul_nonneg hC pos.le]⟩
  let b (u : ℝ) := 𝔼 σ, ‖χ‖ * ((2 * C * u - e σ u) * Real.exp (u / 2))
  have norm_le (u : ℝ) (pos : u > 0) := calc ‖artinPrimeError L χ Q q u‖
    _ ≤ 𝔼 σ, ‖χ σ * (e σ u * exp (u / 2))‖ := RCLike.norm_expect_le (K := ℂ)
    _ = 𝔼 σ, ‖χ σ‖ * (|e σ u| * Real.exp (u / 2)) := by simp [norm_exp]
    _ ≤ b u := expect_le_expect fun σ _ => by grw [norm_le_pi_norm, abs_le u pos]
  have majorant (u : ℝ) (pos : u > 0) := calc (‖artinPrimeError L χ Q q u‖ : ℂ)
    _ ≤ b u := real_le_real.2 (norm_le u pos)
    _ = ‖χ‖ * (2 * C * u * exp (u / 2) - E u) := by
        simp [b, E, e, artinPrimeError, ← mul_expect, expect_sub_distrib, sub_mul]
    _ = ‖χ‖ * (2 * C) * u * exp ((1 / 2 : ℝ) * u) + -‖χ‖ * E u := by
        push_cast
        ring_nf
  -- The singular part `G` of the transform of `E` has no pole in the closed unit disc about
  -- `3 / 2`, as `(s - 1) ζ(s)` has no zero there.
  let G := -mellin (ofReal ∘ autocorrelation q) * logDeriv (entireZeta ℚ)
  have zeta : HasLaplaceSingularPart E G :=
    hasLaplaceSingularPart_artinPrimeError (.entireZeta ℚ (by simp) (artinLSeries_one ℚ L)) hq hQ
  have entire (z) : AnalyticAt ℂ (entireZeta ℚ) z := (differentiable_entireZeta ℚ).analyticAt z
  have analytic : AnalyticOnNhd ℂ G (Metric.closedBall (1 / 2 + 1) 1) := fun z hz =>
    ((differentiable_mellin_autocorrelation hq).analyticAt z).neg.mul
      ((entire z).deriv.div (entire z) (entireZeta_rat_ne_zero_of_mem_closedBall hz))
  -- Landau's lemma for a majorant `C' u exp (β u) + c E u`, with `β = 1 / 2`.
  have measurable : Measurable (artinPrimeError L χ Q q) := by
    unfold artinPrimeError primeError Finset.expect
    fun_prop
  exact zeta.hasTemperedLaplace (β := 1 / 2) (C := ‖χ‖ * (2 * C)) (c := -‖χ‖) (by norm_num)
    (by simpa using analytic) measurable majorant

/-! The next three theorems read the orders of an L-function off the Laplace transform of its error
term. In them `f` continues the L-function of `χ` (`hf`) and has the order `n` at `ρ` (`order`). -/

variable {χ : Gal(L/ℚ) → ℂ} {f : ℂ → ℂ} (hf : ContinuesArtinLSeries L χ f) {ρ : ℂ} {n : ℤ}
  (order : meromorphicOrderAt f ρ = n)
include hf order

/-- **The residue of the Laplace transform.** Assume the one-sided bound, and let the continuation
`f` of the L-function of `χ` have the order `n` at a point `ρ` with `re ρ ≥ 1 / 2`. As `s → ρ` from
the right, `s - ρ` times the Laplace transform of the error term of `χ` tends to `-ŵ(ρ) n`, where
`ŵ` is the Mellin transform of `autocorrelation q`. -/
theorem tendsto_sub_mul_laplace (hρ : 1 / 2 ≤ ρ.re) :
    Tendsto (fun s => (s - ρ) * laplace (artinPrimeError L χ Q q) s) (𝓝[{s | ρ.re < s.re}] ρ)
      (𝓝 (-mellin (ofReal ∘ autocorrelation q) ρ * n)) := by
  -- The singular part is `-ŵ f' / f`, and `f' / f` has the residue `n`.
  have entire := (differentiable_mellin_autocorrelation h.one_lt).neg
  refine (hasLaplaceSingularPart_artinPrimeError hf h.one_lt h.sq_le).tendsto_sub_mul_laplace
    (by norm_num) (h.hasTemperedLaplace_artinPrimeError χ).analyticOnNhd
    (entire.meromorphic.mul hf.meromorphic.logDeriv) hρ ?_
  simpa [mul_left_comm] using entire.continuous.continuousWithinAt.tendsto.mul
    (tendsto_sub_mul_logDeriv (hf.meromorphic ρ) order)

/-- **No zeros or poles in the open right half of the critical strip.** Assume the one-sided bound.
If the continuation `f` of the L-function of `χ` has the order `n` at a point `ρ` with
`1 / 2 < re ρ < 1`, then `n = 0`. On the line `re ρ = 1` the Mellin transform of the weight has
zeros, and nothing follows at them. -/
theorem order_eq_zero (hρ : ρ.re ∈ Set.Ioo (1 / 2) 1) : n = 0 := by
  -- The Laplace transform is holomorphic at `ρ`, so the residue `-ŵ(ρ) n` is zero.
  have regular := (h.hasTemperedLaplace_artinPrimeError χ).analyticOnNhd ρ hρ.1
  have : (𝓝[{s | ρ.re < s.re}] ρ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by simp)
  simpa [mellin_autocorrelation_ne_zero h.one_lt ⟨one_half_pos.trans hρ.1, hρ.2⟩] using
    tendsto_nhds_unique (h.tendsto_sub_mul_laplace hf order hρ.1.le)
      (regular.continuousAt.tendsto_sub_mul_zero _)

/-- **On the critical line the residue is a mean value.** Assume the one-sided bound for the prime
errors `e σ u` (`primeError`), and let the continuation `f` of the L-function of `χ` have the order
`n` at a point `ρ` with `re ρ = 1 / 2`. Let `v u` be the mean over `σ` of
`re (χ σ * exp ((1 / 2 - ρ) u)) * e σ u`. Then the dilates `x ↦ v (T x)` tend as distributions, for
`T → ∞`, to the constant `-re ŵ(ρ) n`, where `ŵ` is the Mellin transform of the weight
`autocorrelation q` (`HasSmoothMean`). -/
theorem hasSmoothMean (hρ : ρ.re = 1 / 2) :
    HasSmoothMean (fun u => 𝔼 σ, (χ σ * exp ((1 / 2 - ρ) * u)).re * primeError L Q q σ u)
      (-(mellin (ofReal ∘ autocorrelation q) ρ).re * n) := by
  -- The function is the real part of the error term of `χ` times `exp (-ρ u)`, whose smooth mean
  -- is the residue of the Laplace transform.
  have eq_re (u : ℝ) : 𝔼 σ, (χ σ * exp ((1 / 2 - ρ) * u)).re * primeError L Q q σ u =
      (artinPrimeError L χ Q q u * exp (-(ρ * u))).re := by
    simp only [artinPrimeError, expect_mul, re_expect, ← re_mul_ofReal]
    congr! 2
    simp [sub_mul, exp_sub, exp_neg, inv_mul_eq_div, field]
  have tauberian : HasSmoothMean (fun u => artinPrimeError L χ Q q u * exp (-(ρ * u)))
      (-mellin (ofReal ∘ autocorrelation q) ρ * n) :=
    (hρ ▸ h.hasTemperedLaplace_artinPrimeError χ).hasSmoothMean
      (h.tendsto_sub_mul_laplace hf order hρ.ge)
  convert tauberian.map reCLM using 1
  · exact funext eq_re
  · simp

end HasOneSidedPrimeBound

/-- **One-sided bounds give the Riemann hypothesis.** Let `K` be embedded in the Galois number field
`L`. For `σ ∈ Gal(L/ℚ)` count the powers near `x` of the primes above `Q` with Frobenius element
`σ`, with a weight of width `q > 1`, where `Q ≥ (2 q)²`. Suppose that these counts exceed their main
term by at most a constant times `√x log x` (`HasOneSidedPrimeBound`). Then all zeros of the
completed zeta function of `K` have the real part `1 / 2`. -/
theorem RiemannHypothesis.of_hasOneSidedPrimeBound {K : Type*} [Field K] [NumberField K]
    (i : K →+* L) (bound : HasOneSidedPrimeBound L Q q) : RiemannHypothesis K := by
  -- By the functional equation it is enough to exclude a zero `ρ` to the right of the line. It lies
  -- in the critical strip, where the order is zero.
  suffices le : ∀ ρ, dedekindXi K ρ = 0 → ρ.re ≤ 1 / 2 from fun ρ zero => by
    linarith [le ρ zero, le (1 - ρ) ((dedekindXi_one_sub K ρ).trans zero), sub_re 1 ρ, one_re]
  intro ρ zero
  by_contra! lt
  rw [dedekindXi_eq_zero_iff (one_half_pos.trans lt)] at zero
  have lt_one : ρ.re < 1 := not_le.1 (entireZeta_ne_zero K · zero)
  -- `ζ_K` is the L-function of the character induced from `1` on the group `H` that fixes the
  -- image of `K` under the embedding `i`. Its mean is `1`.
  classical
  let H := fixingSubgroup Gal(L/ℚ) (Set.range i)
  have continues : ContinuesArtinLSeries L (H.inducedClassFun 1) (entireZeta K) :=
    .entireZeta K ((H.expect_inducedClassFun 1).trans (by simp))
      (artinLSeries_inducedClassFun_fixingSubgroup i)
  -- The order `n` at `ρ` is finite, as it is finite at `1`.
  have entire := differentiable_entireZeta K
  obtain ⟨n, order⟩ := WithTop.ne_top_iff_exists.1 <|
    continues.meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall.1
      ⟨1, by simp [entire.meromorphicOrderAt_eq_zero_iff.2 (entireZeta_one_ne_zero K)]⟩ ρ
  obtain rfl : n = 0 := bound.order_eq_zero continues order.symm ⟨lt, lt_one⟩
  exact entire.meromorphicOrderAt_eq_zero_iff.1 order.symm zero

end NumberField

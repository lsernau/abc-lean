import New.Zeta.HeightLowerBound.Main
import New.Zeta.HeightUpperBound.Main

/-!
# The Castelnuovo–Severi inequality for a Galois number field

This is the main file of step 7 of the overview, *Castelnuovo–Severi for primes* (CS): it joins
`HeightLowerBound` and `HeightUpperBound` to the inequality of `PrimeSide.Defs`, for
`RiemannHypothesis` and `Artin`. Let `L ∋ √-1` be a Galois number field of degree `d`, `G` its
group, and `Λ σ` von Mangoldt's function of the prime powers with Frobenius element `σ`. Let `φ` be
the trapezoid, the mean of the indicators of the *windows* `(l, q l]` over `1 / 2 ≤ 1 / l < 1`. Put
the `h i * φ(μ / s i)`, `i < N`, `h i > 0`, `s i = (exp x) ^ i`, `x ≥ log (2 q)`, at elements
of `G`; `f_τ` sums those at `τ`, and `f` all. For some `q ≥ 2`, with the primes up to some `Q` left
out (`exists_castelnuovoSeveri`; the three terms are `primeSide` of `trapezoids`, `degreeProduct`
and `errorTerm`),

`∑ Λ σ m ∫ f_τ(m μ) f_{σ τ}(μ) dμ ≤ ∫ f dμ * ∫ f dμ / μ + C ∑ s i (h i)² ((i + 1) x + log N)`.

Compare `D · D ≤ 2 d₁ d₂` in Weil's proof: `f` plays `D`, the left side `B` half of `D · D`, and the
two integrals `d₁` and `d₂`. The sum has no diagonal term `m = 1`; the error, `∫ f² dμ` up to a
logarithm, takes its place. The tool is a height, bounded in two ways.

## The argument

1. By scaling let the `h i` be large integers `n i`, and replace the trapezoid `i` by a count of
   `n i` windows. Take one random vector `V` over `𝓞 L` of house at most `exp z`. The windows at the
   scale `i`, read as numbers of digits of the conjugates `τ V`, give a *digit point* `y i`, a limit
   of filtrations. No expansion of `V` is taken (`PrimeSide.Defs` says what a digit is).
2. Upper bound: `∑ H(y i) ≤ z ∫ f dμ` for each entry of `V`, up to errors; this plays
   `log |τ v| ≤ z` (`exists_nearHeightLEOn_windowStack`, in `HeightUpperBound.Main`).
3. Heights are nonnegative. They are subadditive, also after the lattices at some `𝔭` are moved.
   Add a point of height zero that makes the sum of the `y i` zero. Then `∑ H(y i)` is at least the
   sum of `log N𝔭 / d` times *local gains*, which play local intersection numbers (`LocalGain`).
   This takes the place of the Hodge index theorem. Arithmetic enters through subadditivity,
   which rests on the slope inequality of step 4 (`capacity_bound`), and through `H ≥ 0`
   (`bddAbove_boxDeg`).
4. At `𝔭` over `p > Q` the gain is at least Weil's term `∑ ∫ f_τ(p ^ j μ) f_{c ^ j τ}(μ) dμ`, `c` a
   Frobenius element. Digits at `(τ, p μ)` and `(c τ, μ)` are orthogonal over `L`, but at `𝔭`
   the first acts as one more digit at the place of the second (`FixedPrime.Main`). Gains come from
   such coincidences. For `V` uniform on `[0, p²)`, one digit over an interval `(t, p t]` gives a
   point orthogonal to `𝓘(V mod p)` over `L` and equal to it after reduction at `𝔭` (see
   `digitPoint`). The lattices at `𝔭` are moved along a test point chosen for `f`;
   `FixedPrime.Polygon` computes the case `f = 1` on `(1, p²]`.
5. For this `V` must be uniform modulo high powers of all these `p`, so it is large:
   `V = U + Q ^ r W`, where `U` is a sum of independent uniform residues, one for the modulus
   `Q ^ r` and one for each modulus up to its square root. So `U` has size `O(Q ^ r)` and is uniform
   modulo each of these numbers separately, not jointly; each prime uses its own modulus only. Here
   `W` carries the digits, of entropy `∫ f dμ / μ`, so its house is about `exp (d⁻¹ ∫ f dμ / μ)`,
   and `z ≈ r log Q + d⁻¹ ∫ f dμ / μ` (`RandomVector`). The primes over `Q` together give back
   about `r log Q ∫ f dμ`, because `V` is uniform modulo `Q ^ r`.
6. So `B / d + r log Q ∫ f dμ ≤ ∑ H(y i)` up to errors
   (`index_inequality`, named after the Hodge index theorem).
   Compare with 2 and cancel the terms in `r`: `B ≤ ∫ f dμ * ∫ f dμ / μ` up to errors
   (`Ladder.primeSide_le_of_nearHeightLEOn`).

## Taken from `New.Lift`

The head of `New.Lift.FullNorm.Main` has the argument of that part and its letters.

* The filtration cone `X` over `L` (`FiltrationCone`, from `AdelicModel.nonempty`), with a sum `∔`,
  an inner product, and points `𝓘(Z) = info X Z` of squared norm the entropy of `Z`.
* Digit points `ζ a V` (`digitPoint`). At full norm (`HasFullNorm`; so for `V` uniform modulo a high
  power of a prime, `IsPeriodSum.hasFullNorm_hom`) they are additive in the weights `a`, with
  `⟪ζ a V, ζ b V⟫ = ∑ ∫ a b dμ / μ` (`HasFullNorm.digitPoint_add`, `HasFullNorm.inner_digitPoint`).
* The height `H` is nonnegative, subadditive and zero on `𝓘(Z)` (`lipschitzHeight_nonneg`,
  `lipschitzHeight_coneAdd_le`, `lipschitzHeight_info`). Discs about the marked points bound it
  for a Harder–Narasimhan fibre on `ℙ¹` (`lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs`).
* At `𝔭` a reduction `x̄` and a pairing `⟪y, x⟫ ≤ β(y, x) ≤ ⟪ȳ, x̄⟫`
  (`FiltrationCone.LocalPairing`). Digits over `n` intervals `(t, p t]` reduce to `𝓘(V mod p ^ n)`
  if this residue is uniform (`IsPeriodSum.red_digitPoint`).
* At full norm the digit points of pairs `(A + s B, B)`, with one more digit on the first member,
  are the fibres at `s` of a limit of filtrations by subbundles on `ℙ¹`; a digit at `μ` costs the
  degree `μ` and has the order of contact `μ` (`exists_isJetCurve`; at `𝔭`,
  `SplittingHoms.samePairing_shear`).

## Letters

Primes: `q` the ratio of the windows, `Q` the cut-off, `p` a prime of the sum, `P` the base of the
digits, which tends to infinity; the field `S.Q` of `HeightUpperBound` is a further prime and does
not occur here. In the order of choice: `q`, `Q`, a constant `c`; the ladder `T`; the `n i`, with
the sum `M`; the size `z = c N x M`; a set `γ` of *copies* that indexes the entries of `V`, as the
upper bound needs many, and whose size cancels. The size must be so large since the primes up to
about `t = exp (N x)` count, each with a modulus of up to `t ^ O(M)`. Scaling the `n i` keeps
`z / n i` fixed, so `z / n i ≤ log (n i)` can hold, as the upper bound requires. That bound has the
error `s i (n i)² log (z / n i)`, and `log (z / n i) = O(log (N x)) + log (M / n i)`; both terms
lead to the factor `(i + 1) x + log N` (`Ladder.sum_mul_log_le_errorTerm`). A bound `D` *up to the
distance* `ρ` means `H_Λ ≤ D + Λ ρ` for the `Λ`-Lipschitz heights (`NearHeightLE`).
-/

open Function Filter Set Discrete NumberField ModP FiltrationCone HeightUpperBound
  DigitProfile Real
open scoped CatZeroCone

noncomputable section

namespace ExplicitFormula

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Fact (IsSquare (-1 : L))]

/-- **The Castelnuovo–Severi inequality for primes**, the analogue for `L` of `D · D ≤ 2 d₁ d₂` on
the square of a curve. Let `L ∋ √-1` be Galois over `ℚ`, and let `Λ σ m` be the sum of `log N𝔭` over
the primes `𝔭` with `m` a power of their residue characteristic modulo which `σ` acts as
`y ↦ y ^ m`. Let `φ = trapezoid q`, supported in `(1, 2 q]`, let `x ≥ log (2 q)`, and for `i < N`
put `h i * φ(μ / s i)`, `h i > 0`, `s i = (exp x) ^ i`, at an element of `Gal(L/ℚ)` (the
`Ladder` `T` holds `x` and these elements); `f_τ` is the sum of those at `τ`, and `f` that of all.
There are a `q ≥ 2`, a `Q ≥ (2 q)²` and a `C > 0` such that the sum of
`Λ σ m ∫ f_τ(m μ) f_{σ τ}(μ) dμ` over `σ`, `τ` and the powers `m` of primes above `Q` (`roughPart`)
is always at most `∫ f dμ * ∫ f dμ / μ + C ∑ s i * (h i)² * ((i + 1) x + log N)`. The bound
`Q ≥ (2 q)²` serves `hasOneSidedPrimeBound`: it makes the sum vanish for two scales of ratio at
most `2 q`. -/
theorem exists_castelnuovoSeveri :
    ∃ q ≥ (2 : ℝ), ∃ Q : ℕ, (2 * q) ^ 2 ≤ Q ∧ ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (T : Ladder Gal(L/ℚ) N q) (h : Fin N → ℝ), (∀ i, 0 < h i) →
        primeSide (LSeries.roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoids h) ≤
          T.degreeProduct h + C * T.errorTerm h := by
  -- Take for `q` a prime under an unramified prime `𝔮` of degree one, so that windows of ratio `q`
  -- stand for residues modulo a conjugate of `𝔮` (`RandomVector`). Primes less than `Q` may ramify
  -- or fail to separate the conjugates (`index_inequality`), and the term at `Q` cancels most of
  -- the size of the random integers.
  -- In a filtration cone `X` over `L`, the upper bound for the heights of the digit points is the
  -- hypothesis under which the index inequality bounds the prime side.
  obtain ⟨X⟩ := (AdelicModel.nonempty L).map FiltrationCone.mk
  obtain ⟨𝔮, lt_p⟩ := PadicIntPoint.exists_lt_p L 2
  -- By `upper`, if `y₀ ≤ z / n i ≤ log (n i)`, the height of `n i` windows on integers of size
  -- `exp z` is at most its main term plus `C * s i * (n i)² * log (z / n i)` on each copy.
  obtain ⟨C, hC, upper⟩ := exists_nearHeightLEOn_windowStack X (q := 𝔮.p) (mod_cast lt_p)
  obtain ⟨y₀, upper⟩ := eventually_atTop.1 upper
  -- By `lower`, such a bound for some `z ≥ c₀ N x ∑ n i` bounds the prime side beyond a large
  -- prime `Q ≥ (2 q)²`.
  obtain ⟨Q₀, lower⟩ := eventually_atTop.1 (Ladder.primeSide_le_of_nearHeightLEOn X 𝔮)
  obtain ⟨Q, le_Q, prime⟩ := Nat.exists_infinite_primes (max Q₀ ((2 * 𝔮.p) ^ 2))
  obtain ⟨Q₀_le, le_Q⟩ := max_le_iff.1 le_Q
  obtain ⟨c₀, c₀_pos, C', hC', lower⟩ := lower Q Q₀_le prime
  obtain ⟨c, c₀_le, y₀_le⟩ := exists_ge_ge c₀ y₀
  have c_pos := c₀_pos.trans_le c₀_le
  set d := Fintype.card Gal(L/ℚ)
  refine ⟨𝔮.p, mod_cast lt_p.le, Q, mod_cast le_Q, d * (C * (c + 2) + C'), by positivity,
    fun N T h => ?_⟩
  -- By scaling it is enough to take large integers `n i` for the `h i`, and on the left side the
  -- count of `n i` windows for the trapezoid `i`. Take `z = c N x ∑ n i`; then `z / n i` is in
  -- the range of the upper bound.
  refine T.primeSide_le_of_nat (c * (N * T.step)) fun n le_n => ?_
  set z := c * (N * T.step) * ∑ j, (n j : ℝ)
  have step_pos := one_pos.trans_le T.one_le_step
  have n_pos (i) : (0 : ℝ) < n i := (exp_pos _).trans_le (le_n i)
  have le_ratio (i) : c ≤ z / n i := by
    have one_le : 1 ≤ N * T.step := one_le_mul_of_one_le_of_one_le (mod_cast i.pos) T.one_le_step
    have n_le := Finset.single_le_sum (fun j _ => (n_pos j).le) (Finset.mem_univ i)
    rw [le_div_iff₀ (n_pos i)]
    calc c * n i = c * 1 * n i := by ring
      _ ≤ c * (N * T.step) * ∑ j, (n j : ℝ) := by gcongr
  -- The bound for the scale `i` holds if the number of copies is a multiple of `m i`. Take the
  -- product of these numbers.
  choose m m_pos heights using fun i =>
    upper (z / n i) (y₀_le.trans (le_ratio i)) (n i) (le_n i) _ (T.scale_pos i)
  have : NeZero (∏ i, m i) := .of_pos (Finset.prod_pos fun i _ => m_pos i)
  replace heights (i) := heights i (Fin (∏ i, m i)) (by simp [Finset.dvd_prod_of_mem])
  simp only [div_mul_cancel₀ z (n_pos _).ne'] at heights
  -- The main term is `∫ f dμ * ∫ f dμ / μ`. The errors of the upper bound and of the index
  -- inequality are at most multiples of the error term, as small amplitudes cost little.
  let mainTerm := T.degreeProduct (n ·)
  let size (i) := T.scale i * n i ^ 2
  have small : ∑ i, size i * log (z / n i) ≤ (c + 2) * T.errorTerm (n ·) :=
    T.sum_mul_log_le_errorTerm n_pos c_pos
  have sizes : ∑ i, size i ≤ T.errorTerm (n ·) := T.sum_le_errorTerm _
  calc primeSide (LSeries.roughPart Q <| frobeniusVonMangoldt L ·) (T.sheetWindowCount n · ·)
    _ ≤ mainTerm + d * ∑ i, (C * (size i * log (z / n i)) + C' * size i) :=
        lower T (mod_cast n_pos) (by grw [c₀_le]) heights
    _ ≤ mainTerm + d * (C * ((c + 2) * T.errorTerm (n ·)) + C' * T.errorTerm (n ·)) := by
        grw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, small, sizes]
    _ = mainTerm + d * (C * (c + 2) + C') * T.errorTerm (n ·) := by ring

end ExplicitFormula

import New.Zeta.HeightUpperBound.ChoiceOfParameters
import New.Zeta.HeightUpperBound.Integers

/-!
# The upper bound for the height of a stack of windows

This is the main file of the upper bound for heights in step 7 of the overview, Castelnuovo–Severi
for primes (CS), over a Galois field `L ∋ √-1`; this head has the plan and the words of the folder.
The *stack* `w` of `n` *windows* `(l, q l]`, `a / l` equally spaced in `(1 / 2, 1]`, is one on the
digit `j` at `μ` if more than `j` windows contain `μ`: the trapezoid of CS in discrete form. Main
result (`exists_nearHeightLEOn_windowStack`, used in `New.Zeta.CastelnuovoSeveri`): for fixed
`q ≥ 3`, large `y`, `n ≥ exp y`, `a > 0`, `z = y n` and multiples `N` of some `m`, if `V ∈ (𝓞 L)^N`
has house at most `e ^ z` and full norm, its digit point `ζ_w(V)` has height at most
`N (z ∑ ∫ w dμ + C a n² log y)` up to a small distance. This plays `log |σ v| ≤ z` for an integer
`v`, against which `HeightLowerBound` sets a sum over primes. CS cancels the term in `z`, so its
constant `1` must be exact.

Why `z ∫ w dμ` (a heuristic). Modulo a large prime, a digit of `X + s Y` with the weight `w` is the
fibre at `s ∈ ℙ¹` of a filtration by subbundles of degree `d ≤ ∫ w dμ` (`Lift.Pencil.Pairs`). Write
an integer `V` of size `e ^ z` as `X + s Y` with small `X, Y` and `s` of height `z`. Given by forms
of degree `d` and small height, the fibre at `s` would have height about `d z`. But nothing bounds
the height of these forms. Heights are known for the points `𝓘(Z)` (at most zero) and pass to sums,
projections and Harder–Narasimhan fibres; so such points must imitate `ζ_w(V)`. In them `s` stays at
`√-1`, and `z` enters as the entropy of `X` and `Y`.

The chain of statements. A *tree* is a point made from the `𝓘(Z)` by `16 n` Harder–Narasimhan
fibres, with weights `r`, and `p` is an explicit profile that depends on the `r`. Up to small
errors:
* The height of the tree is at most the main term `z ∑ ∫ p dμ` (`heightLE_tree`).
* The tree is near the digit point `ζ_p` of a uniform integer vector (`dist_tree_le`), being at
  least `p` and of no more mass. So `p` obeys the bound over `ℤ`
  (`heightLEMainTerm_slope_smul_ofCount`).
* The bound passes to sums and cuts of profiles, hence to `w` over `ℤ`
  (`exists_heightLEMainTerm_windowStack_int`), and then to `𝓞 L`
  (`exists_heightLEMainTerm_windowStack`).

The first step, for one pair `X`, `Y`, shows why the constant is `1`. It creates a profile `μ T` on
one digit, of Lebesgue weight `r² log 2` (from the tents in 1), and costs the height `z r² log 2`
(from the radii `1 / 2` in 2). In more detail:
1. A *step* puts `r 𝓘(X), r 𝓘(X ± Y), r 𝓘(Y)` at `0, ± 1, ∞`, for uniform integer vectors of size
   `e ^ z`, plus halves of a previous point read on `X` or `Y` (so the coordinates double). It takes
   the fibre at `√-1`, less `2 r 𝓘(X, Y)`, and *creates digits*. The subbundle through a digit at
   `μ` of the `X + s Y` costs the degree `μ` and gains `min r μ` at each of the four points. For
   `2 r / 3 < μ < 2 r` its parabolic degree `4 min r μ - μ` exceeds the slope `2 r`, and its fibre
   at `√-1` is a digit of `X + √-1 Y`. With pull-backs of the subbundle the excess is `μ T (r / μ)`,
   for a chain of tents `T` with `∫ μ T (r / μ) dμ = r² log 2` (`Tree.Instability`). In one plane
   the quotient would lose what the line gains. Here no digit loses (`Tree.Defs`): the entropy that
   the integers `X ± Y` have above `X, Y` pays for the gain (`Tree.Step`).
2. The height of a step. With discs of radius `ρ` about the marked points, the fibre of points `y v`
   of height zero has the height at most `log (1 / ρ) ∑ ‖y v‖² / 2`, plus a term that is small here
   (`lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs`). For each pair of coordinates the four
   data are at the squared distance `r² z / 2` from `r 𝓘(X, Y) / 2`, which may be subtracted
   (`Tree.StepHeight`); so the bound is `4 · (r² z / 2) · log (1 / ρ) / 2`. Against `z r² log 2` the
   constant is `log (1 / ρ) / log 2`, and it tends to `1` as four quadrants that meet at `√-1` have
   radii near `1 / 2` (`QuadrantDiscs`).
3. Iterated steps give *trees* (weights are measured in the unit `ϖ`). A digit that has the weight
   `μ` gains no more (`Tree.Wall`), and the gain passes to the next digit. At `μ = r`, where
   `T = 1`, a step fills one more digit of `X + √-1 Y` up to `μ` and none of `Y`; after two steps
   the four coordinates have `2, 1, 1, 0` full digits. In general what is missing moves along the
   digits like a random walk of drift `T / 2`, whose spread is negligible (`Tree.Defs`). So the tree
   reaches `μ` on the digits of a uniform integer vector below its *level*, half the sum of the
   chains of tents of its steps (`Tree.FillsLevel`). It has nothing else (`Rigidity`), by a count of
   mass (`Tree.Mass`): these digits have the mass `∫ T (r / μ) dμ = r log 2` for each step and pair.
   A step adds more, nearly `r`, but a *clip* follows it, which drops the top digit in base `Q`, and
   on average over many steps at most `r log 2` is left.
4. The product formula at an auxiliary prime `Q` removes the part of a profile below or above a
   threshold for its values, together with its main term (`MainTerm`, `Cut`). The trapezoid is the
   maximum of boundedly many levels: cut off the small `μ` (a threshold for the value `μ / ϖ`), add,
   and cut the sum off at one. This is the bound over `ℤ` (`Tents`).
5. Interpolation passes to `𝓞 L` (`Jets`, `Integers`). An integral basis does not serve, as it
   spends `[L : ℚ]` rational integers on one integer of `L`. But the Taylor coefficients of an
   integer polynomial are rational integers at `-1, -2, …`, and at a generator of `L` those of low
   order are a triangular image of any short vector over `𝓞 L`.

After this head read the heads and definitions of `Charts` and `Parameters`, in which `Tree`
is stated; then `Tree` (order in `Tree.Defs`) with `QuadrantDiscs`, then `MainTerm`, `Rigidity`,
`Cut`, `Tents`, `Jets`, `Integers`. `ChoiceOfParameters` fixes the constants.

## Glossary

* `Q` is in this folder always the field `S.Q` of the constants `S` (`HeightBoundParameters`): a
  prime that grows with `y`, not the cut-off `Q` of CS; all sizes are powers of it. `S.n`, sixteen
  times the number of windows, bounds the digits and counts the steps of a tree. From here on in
  this list, and in the other files, `n` is `S.n`. `Q ^ R` with `R = S.w * n` is near `e ^ z`, and
  profiles vanish for `μ > ϖ`. A *cube* is `(ℤ / Q ^ (R + b n))^κ`, read by least residues, for a
  finite set `κ` of coordinates and a small integer `b`.
* *digit point* `ζ_a(V)` (`digitPoint`) of a random vector `V` over `𝓞 L`: it compares `E + V` with
  `E` for uniform residues `E` modulo powers of a prime `P → ∞`, and the *profile* `a` gives the
  digit `j` of `E` the weight `a j μ` at `μ > 0` (`PrimeSide.Defs`). Example: for `V` uniform
  in a cube of side `Q ^ R` and `a` one on `n` digits over an interval of ratio `Q ^ S.w`, it is
  `𝓘(V)`. *Full norm* (`HasFullNorm`): `‖ζ_a(V)‖² = ∑ ∫ a² dμ / μ`, the largest
  possible. The *Lebesgue weight* of `a` is `∑ ∫ a dμ` (`lebesgueWeight`), its *mass* `∑ ∫ a dμ / μ`
  (`profileMass`).
* *family* (`CenteredFamily`): a rule `D ↦ y D` from uniform variables to points. The family `1` is
  the information point `D ↦ 𝓘(D)`, and the *mass* of `y` is `⟪y, 1⟫`. Think of `y ≤ 𝓘` (`LeAlong`,
  in `ModP.Family.Order`) as a function of `(j, μ)` with values in `[0, 1]`, and of inner products
  as integrals for `dμ / μ`. The relation `≤` is not reflexive: `y ≤ y` says that `y` absorbs its
  own translations, and the picture fits such `y` only. It is a guide; no proof uses it.
* *chart* (`HasIsometricDigits`, in `Charts`; not a chart of step 8): a map `φ` to vectors
  such that `φ D` has full norm for the profiles in a box. *Missed mass* (`missedMass`): what an
  inner product with a digit point, after a random translation, lacks of its full value.
* *main term* (`heightMainTerm`): `R log Q` times the Lebesgue weight. `HeightLEMainTerm` (in
  `MainTerm`) is the bound by it, up to `C ℓ` and the distance `C e`, with `ℓ = ϖ · #κ · n² log Q`
  (`heightErrorTerm`) and `e = √(#κ · n / Q ^ S.w)` (`errorUnit`). It also asks that `a` be at most
  `C` times the *roof* `μ / ϖ` (`roof`): then the mass of `a` at `μ ≤ ϖ / Q` is at most `C n / Q`
  for each coordinate, so one period at `Q` sees nearly all of it.
-/

open Filter NumberField ModP DigitProfile FiltrationCone Set Real

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (X : FiltrationCone L)

variable [Fact (IsSquare (-1 : L))]

/-- **The height bound** in the Castelnuovo–Severi inequality. Let `L ∋ √-1` be Galois over `ℚ`, and
fix `q ≥ 3`. For some `C ≥ 0`, large `y`, all `n ≥ exp y` and `a > 0` there is `m > 0` as follows.
Let `w j` be the indicator of the `μ` in more than `j` of the `n` intervals `(l, q l]` with
`l = 2 n a / k`, `n < k ≤ 2 n` (`windowStack`). Let
`V ∈ (𝓞 L)^N`, `m ∣ N`, be random of house `≤ exp (y n)`. If its point `x` in the cone
(the digit point for the weights `w j`, see the head) has full norm (`HasFullNorm`), it has height
`≤ N (y n ∑ⱼ ∫ wⱼ dμ + C a n² log y)` up to the distance `√(N y n) / (y² exp (y / 64))`. Here `n`
counts windows, `a` is a scale, and `N` is `card γ`. In the proof `m` is `2 ^ (16 n)`, the number
of leaves of a tree, times a number of orders of Taylor coefficients (`Integers`). The distance is
exponentially small in `y` against the norm `√(N n log q)` of `x`. -/
theorem exists_nearHeightLEOn_windowStack {q : ℝ} (hq : 3 ≤ q) : ∃ C ≥ (0 : ℝ), ∀ᶠ y : ℝ in atTop,
    ∀ n : ℕ, exp y ≤ n → ∀ a > (0 : ℝ), ∃ m > 0, ∀ (γ : Type) [Fintype γ], m ∣ Fintype.card γ →
      letI w := windowStack q a n
      NearHeightLEOn X (√(Fintype.card γ * (y * n)) / y ^ 2 / exp (y / 64))
        (houseBall (exp (y * n))) (fun _ : γ => w)
        (Fintype.card γ * (y * n * lebesgueWeight w + C * (a * n ^ 2 * log y))) := by
  -- Apply `exists_heightLEMainTerm_windowStack` with parameters `S` of scale `ϖ = 2 q a`, with
  -- `16 n` digits and `log Q ≤ 2 log y`; the scale is free, so every `a` is reached. Its error term
  -- `ϖ (16 n)² log Q` for each coordinate gives the constant.
  obtain ⟨C, on_integers⟩ := exists_heightLEMainTerm_windowStack X hq
  refine ⟨C * (2 * q * (16 ^ 2 * 2)), by positivity, ?_⟩
  filter_upwards [on_integers, eventually_exists_heightBoundParameters L,
    eventually_ge_atTop (C : ℝ), eventually_ge_atTop 16] with y on_integers scales C_le le_y
  intro n le_n a ha
  have y_pos : 0 < y := by linarith
  obtain ⟨S, ϖ_eq : S.ϖ = 2 * q * a, n_eq : S.n = 16 * n, le_Q : y ≤ S.Q,
      log_le : log S.Q ≤ 2 * log y, price_le : S.R * log S.Q ≤ y * n,
      size_le : exp (y * n) ≤ S.cubeSide 2, errors : y ^ 3 * exp (y / 64) ≤ √(S.Q ^ S.w)⟩ :=
    scales n le_n (2 * q * a) (by positivity)
  obtain ⟨m, m_pos, on_stacks⟩ := on_integers S le_Q
  refine ⟨m, m_pos, fun γ _ dvd => ?_⟩
  set w := windowStack q a n
  have bound : S.HeightLEMainTerm X C (fun _ : γ => w) (houseBall (S.cubeSide 2)) :=
    on_stacks (by omega) ϖ_eq dvd
  -- Express the distance, the main term and the error term by `y` and `n`.
  set N := Fintype.card γ
  have n_le : (S.n : ℝ) ≤ y * n := by grw [← le_y, n_eq, Nat.cast_mul, Nat.cast_ofNat]
  have distance := calc C * S.errorUnit γ
    _ = C * (√(N * S.n) / √(S.Q ^ S.w)) := congrArg _ (sqrt_div (by positivity) _)
    _ ≤ y * (√(N * (y * n)) / (y ^ 3 * exp (y / 64))) := by gcongr
    _ = √(N * (y * n)) / y ^ 2 / exp (y / 64) := by field
  have nonneg : 0 ≤ lebesgueWeight w := by unfold lebesgueWeight; positivity
  have height := calc S.heightMainTerm (fun _ : γ => w) + C * S.heightErrorTerm γ
    _ ≤ S.R * log S.Q * (N * lebesgueWeight w) +
        C * (2 * q * a * (N * ((16 * n) ^ 2 * log S.Q))) := by
        grw [HeightBoundParameters.heightMainTerm_eq bound.le_support,
          HeightBoundParameters.heightErrorTerm, ϖ_eq]
        simp [n_eq, N]
    _ ≤ y * n * (N * lebesgueWeight w) +
        C * (2 * q * a * (N * ((16 * n) ^ 2 * (2 * log y)))) := by gcongr
    _ = N * (y * n * lebesgueWeight w + C * (2 * q * (16 ^ 2 * 2)) * (a * n ^ 2 * log y)) := by ring
  exact bound.nearHeightLEOn.mono distance (houseBall_subset size_le) height

end HeightUpperBound


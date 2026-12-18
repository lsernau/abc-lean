import New.Vojta.AuxiliaryPolynomial.Main

/-!
# The auxiliary polynomial for the abc inequality with slope one

This file constructs the substitute for `dx ^ D` times a polynomial of degree `M - D` that
`Abc.SlopeOne` uses, with `M / D` near `1`. Let `K` have characteristic `p`. A jet polynomial is a
polynomial over `K` in the coordinates `x₀, …, x_m` of a Witt vector `x`; `x_j` has weight `p ^ j`,
and degree is weight divided by `p ^ m`. Let `u`, `w` be Witt vector variables and `ū = u₀ ^ p ^ m`.
Along `x = c + u ^ k w` we have `dx = u ^ (k - 1) (k w du + u dw)`, so the form has the denominator
`u ^ a` with `a = D (1 - k)` for `k > 0` and `a = D (1 + |k|) + (M - D) |k|` for `k < 0`. Main
result (`exists_isAuxiliary_two_pow`): for `m = 2 ^ l` some `P ≠ 0` of degree at most `M` makes
`ū ^ a P(c + u ^ k w)` a jet polynomial for `c = 0, 1` and `0 < |k| < p`, with `D` growing like
`l` and `M - D` constant. In `Abc.Chart` the letters `u`, `a`, `M` are `U`, `ν`, `D + j`; in the
folder `Vojta.AuxiliaryPolynomial` the exponent `k` is `e`.

Example, `m = 1`. For `x = u ^ k w`, `k > 0`, the coordinate
`x₁ = k u₀ ^ (p (k - 1)) u₁ w₀ ^ p + u₀ ^ (p k) w₁` is divisible by `ū ^ (k - 1)`, like `dx`. At the
centre `1` this fails for `k ≥ 2` and `p > 2`, as `(1 + y)₁ = y₁ - y₀ - …`. The coordinate
`(x ^ 2 - x)₁` serves both centres, with `D = 1` and `M = 2`; but abc needs `M < 2 D`. Better ratios
come from a count of unknowns against linear conditions (`mul_meanDeficit_add_lt`).
-/

noncomputable section

open MvPolynomial WittJet JetCount Real

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m l A B D M : ℕ}

namespace Abc

variable (hm : m = 2 ^ l)
include hm

/-- **Unknowns outnumber conditions.** Let `m = 2 ^ l`, `A = p ^ m`, `B = 512 A`, `β = log 2 / B`,
`g = (l + 3) B`. Then `2 (E(g + 256 A + 1) + 4 B m exp (-β g)) < E(g + 2640 A)`. This is the
hypothesis of `WittJet.exists_isAuxiliary` for one vector and the two centres `0` and `1`, with `g`
the weight `D p ^ m` of `dx ^ D`. Draw a monomial in `x₁, …, x_m`, where `x_j` has the level
`j p ^ j`, with probability proportional to `2 ^ (-level / B)` (`gibbsMean`). Its weight `U` (not
the scale of a chart) is `l B + O(B)`. The mean `E(t)` of `(t - U)₊` (`meanDeficit`) counts the
monomials in `x₀, …, x_m` of weight below `t`, and is `O(B)` for `t = l B + O(B)`.

* Unknowns: the monomials of weight below `g + 2640 A`, counted by `E(g + 2640 A)`, about `7.3 B`.
* At each centre the terms of weight at most `g` plus the *margin* `256 A = B / 2` are set to zero:
  `E(g + 256 A + 1)` conditions, about `2.8 B`. Lower weights allow worse poles than `dx ^ D`.
* At each centre the poles of the other terms take at most `4 B / 2 ^ 3` conditions. The event
  `U ≥ g` has probability at most `m exp (-β g) = 1 / 2 ^ 3` (`tailBound`), and by the margin the
  geometric series over the weights sum to at most `4 B` over the exponents `k` (`tsum_poleFactor`).

In the inequality of counts above, unknowns on the right and conditions at two centres on the left,
all three terms are `O(B)` uniformly in `l`, so `M - D` stays bounded. The numerals `512`, `3` and
`2640` are one choice that works; `512` makes the rounding error `2 A` small against `B`. -/
theorem mul_meanDeficit_add_lt (A_eq : p ^ m = A) (B_eq : B = 512 * A) {g : ℕ}
    (hg : g = (l + 3) * B) :
    2 * (meanDeficit p m (log 2 / B) (g + 256 * A + 1) + 4 * B * tailBound m (log 2 / B) g) <
      meanDeficit p m (log 2 / B) (g + 2640 * A) := by
  have A_pos : 0 < A := (NeZero.pos _).trans_eq A_eq
  have hB : 0 < B := by omega
  have hβ : 0 < log 2 / B := by positivity
  set β := log 2 / B
  let E := meanDeficit p m β
  -- Lower tail: at `c = (l + 1) B - 2 A = g - 1026 A` the mean is at most `17 B / 16 = 544 A`.
  let c := l * B + 510 * A
  have deficit := calc E c
    _ ≤ .ofReal (17 / 32 * (2 ^ 1 * B)) :=
        meanDeficit_le_pow_mul (t := l + 1) hB (by lia) one_pos (by simp [hm, pow_succ'])
    _ ≤ (544 * A : ℕ) := ENNReal.ofReal_le_natCast.2 (le_of_eq (by push_cast [B_eq]; ring))
  -- `E` is convex, and `g + 256 A + 1` is at most the midpoint `g + 257 A` of `c` and `c'`.
  let c' := g + 1540 * A
  have convex : 2 * E (g + 256 * A + 1) ≤ E c' + E c := two_mul_meanDeficit_le (by lia)
  -- Upper tail: the poles take at most `B / 2 = 256 A` conditions at each centre.
  have poles := calc 4 * B * tailBound m β g
    _ ≤ 4 * B / 2 ^ 3 := by grw [tailBound_le_one_div_two_pow hm hB hg.ge, mul_one_div]
    _ ≤ (256 * A : ℕ) := ENNReal.div_le_of_le_mul (mod_cast by omega)
  -- As `c' ≥ (l + 6) B`, the function `E` grows at a rate of at least `63 / 64` from `c'` on. Over
  -- the next `64 * 17 A ≤ 1100 A` it gains `63 * 17 A = 1071 A`, more than `544 A + 512 A`.
  have finite : E c' < ⊤ := (meanDeficit_le_self hβ _).trans_lt (by finiteness)
  calc _ ≤ E c' + (E c + 2 * (4 * B * tailBound m β g)) := by grw [mul_add, convex, add_assoc]
    _ ≤ E c' + ((544 * A : ℕ) + 2 * (256 * A : ℕ)) := by gcongr
    _ < E c' + ((2 ^ 6 - 1) * (17 * A) : ℕ) :=
        ENNReal.add_lt_add_left finite.ne (mod_cast by omega)
    _ ≤ E (g + 2640 * A) := meanDeficit_add_le hm hB (by lia) (by omega)

/-- **The auxiliary polynomial.** Let `m = 2 ^ l`, `D = 512 (l + 3)` and `M = D + 2900`.
There is a nonzero polynomial `P` in the Witt coordinates `x₀, …, x_m` such that for `c = 0, 1` the
translate `P(c + x)` has degree at most `M`, and for `|k| < p` and `a = D - D k⁺ + M k⁻` the product
`u₀ ^ (a p ^ m) P(c + u ^ k w)` is a polynomial in the coordinates of `u` and `w` (`IsAuxiliary`).
In `poleOrder D D M` the arguments are the power of `dx`, the order of vanishing at the centres and
the degree. The ratio `M / D` tends to `1` as `l` grows. The numerals come from
`mul_meanDeficit_add_lt`: the unknowns have degree below `D + 2640`, a margin of `256` is also kept
below `M`, and `2640 + 256 < 2900`. -/
theorem exists_isAuxiliary_two_pow [CharP K p] (hD : D = 512 * (l + 3)) (hM : M = D + 2900) :
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p M (poleOrder D D M) (translate _ (fun _ ↦ (c.val : WittVector p K)) P) := by
  -- Take the unit of degree `512`, the margin `256` and unknowns of degree below `D + 2640`.
  -- Translations have degree one.
  have degree_lt (c : Fin 2) (j : Unit) :
      (D + 2640) * ∑ k, (C (c : WittVector p K) + X k).degreeOf j + 256 < M := by
    grw [Fintype.sum_subsingleton _ j, degreeOf_add_le, degreeOf_C, degreeOf_X_self]
    simp [hM]
  refine exists_isAuxiliary (B := 512 * p ^ m) (NeZero.pos _) (by simp [hm]) (margin := by omega)
    degree_lt (few := ?_)
  -- With `A = p ^ m`, `B = 512 A`, one vector and two centres, it remains to show the count
  -- `2 (E((D + 256) A + 1) + 4 B m exp (-β D A)) < E((D + 2640) A)`.
  simpa [add_mul, mul_add] using mul_meanDeficit_add_lt hm rfl rfl (g := D * p ^ m) (by grind)

end Abc

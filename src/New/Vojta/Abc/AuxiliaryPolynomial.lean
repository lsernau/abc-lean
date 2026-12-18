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

/-- Using the exact midpoint and rounding the required gain up gives a tighter count. -/
private theorem count_strict {d u g : ℕ} (hd : 0 < d) (A_eq : p ^ m = A) (hA : 512 ≤ A)
    (B_eq : B = 16 * d * A) (hg : g = (l + 3) * B)
    (room : (48 * d + 2) * A + 2 + 64 * (33 * d * A / 63 + 1) ≤ u * A) :
    2 * (meanDeficit p m (log 2 / B) (g + 8 * d * A + 1) +
      4 * B * tailBound m (log 2 / B) g) < meanDeficit p m (log 2 / B) (g + u * A) := by
  have hB : 0 < B := by rw [B_eq]; positivity
  have hβ : 0 < log 2 / B := by positivity
  set β := log 2 / B
  let E := meanDeficit p m β
  let c := (l + 1) * B - 2 * A
  have dA : A ≤ d * A := Nat.le_mul_of_pos_left A hd
  have hB' : B = 16 * (d * A) := by rw [B_eq, mul_assoc]
  have hc : c + 2 * p ^ m = (l + 1) * B := by
    rw [A_eq]
    exact Nat.sub_add_cancel (by rw [add_mul, one_mul]; omega)
  have deficit := calc E c
    _ ≤ .ofReal (17 / 32 * (2 ^ 1 * B)) :=
        meanDeficit_le_pow_mul (t := l + 1) hB hc.le one_pos (by simp [hm, pow_succ'])
    _ ≤ (17 * d * A : ℕ) := ENNReal.ofReal_le_natCast.2 (by push_cast [B_eq]; exact le_of_eq (by ring))
  let c' := g + (48 * d + 2) * A + 2
  have convex : 2 * E (g + 8 * d * A + 1) ≤ E c' + E c :=
    two_mul_meanDeficit_le (by dsimp [c']; rw [A_eq] at hc; nlinarith only [hc, hg, B_eq])
  have poles := calc 4 * B * tailBound m β g
    _ ≤ 4 * B / 2 ^ 3 := by grw [tailBound_le_one_div_two_pow hm hB hg.ge, mul_one_div]
    _ ≤ (8 * d * A : ℕ) := ENNReal.div_le_of_le_mul (mod_cast by rw [B_eq]; exact le_of_eq (by ring))
  have finite : E c' < ⊤ := (meanDeficit_le_self hβ _).trans_lt (by finiteness)
  let y := 33 * d * A / 63 + 1
  have gain : 17 * d * A + 2 * (8 * d * A) < (2 ^ 6 - 1) * y := by
    dsimp [y]
    simp only [mul_assoc]
    omega
  have start : (l + 6) * B ≤ c' := by dsimp [c']; nlinarith only [hg, B_eq, hA]
  calc _ ≤ E c' + (E c + 2 * (4 * B * tailBound m β g)) := by grw [mul_add, convex, add_assoc]
    _ ≤ E c' + ((17 * d * A : ℕ) + 2 * (8 * d * A : ℕ)) := by gcongr
    _ < E c' + ((2 ^ 6 - 1) * y : ℕ) := ENNReal.add_lt_add_left finite.ne (mod_cast gain)
    _ ≤ E (g + u * A) := meanDeficit_add_le hm hB start (by dsimp [c', y]; omega)

private theorem exists_aux [CharP K p] {d u : ℕ} (hd : 0 < d) (big : 512 ≤ p ^ m)
    (hD : D = 16 * d * (l + 3)) (hM : D + u + 8 * d < M)
    (room : ∀ A : ℕ, 512 ≤ A →
      (48 * d + 2) * A + 2 + 64 * (33 * d * A / 63 + 1) ≤ u * A) :
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p M (poleOrder D D M) (translate _ (fun _ ↦ (c.val : WittVector p K)) P) := by
  have degree_lt (c : Fin 2) (j : Unit) :
      (D + u) * ∑ k, (C (c : WittVector p K) + X k).degreeOf j + 8 * d < M := by
    grw [Fintype.sum_subsingleton _ j, degreeOf_add_le, degreeOf_C, degreeOf_X_self]
    simpa using hM
  refine exists_isAuxiliary (B := 16 * d * p ^ m) (by positivity) (by simp [hm])
    (margin := by exact le_of_eq (by ring)) degree_lt (few := ?_)
  simpa [add_mul, mul_add] using count_strict hm hd rfl big rfl (g := D * p ^ m)
      (by rw [hD]; ring) (room _ big)

/-- For large primes the refined count permits degree surplus 2868. -/
theorem exists_isAuxiliary_two_pow_of_large [CharP K p] (big : 512 ≤ p ^ m) (hD : D = 512 * (l + 3)) :
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p (D + 2868) (poleOrder D D (D + 2868))
        (translate _ (fun _ ↦ (c.val : WittVector p K)) P) :=
  exists_aux hm (d := 32) (u := 2611) (by decide) big hD (by omega) (by intro A h; omega)

end Abc

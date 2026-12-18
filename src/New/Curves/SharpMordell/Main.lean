import New.Curves.SharpMordell.Family.WeilHeight
import New.Curves.SharpMordell.Family.Complete
import New.Curves.SharpMordell.Pair.HeightBound

/-!
# The sharp Mordell inequality

This is the main file of the folder: the log Jacobian bound,
a form of Vojta's inequality, gives a bound of abc type for rational points on curves. A
*pair* consists of a smooth projective curve `C` of genus `g` over a number field `F`, a rational
point `x` and a reduced divisor `Δ` of degree `n` off `x`. It is *stable* if `2 g + n > 2`, that is,
if `ω(Δ)` is ample; the point `x` does not count. The *conductor* is
`(∑ log N l + log |discr F|) / [F : ℚ]`, summed over the primes `l` where `C` has no smooth proper
model on which `x + Δ` stays étale.

The *disc height* (`Pair.discHeight`) measures the cotangent line at `x`. Fix a uniformiser `t`.
For `g > 0` a *disc* at a place is a parameter `u = a t + ⋯` such that for each `k` from `2 g` to
`4 g` some function `u⁻ᵏ + ⋯` with no other pole has coefficients and values on `Δ` of size at most
one. The disc height is the infimum of the averages of `log |a|` over all places of a finite
extension, which by the product formula does not depend on `t`; `Pair.Disc` works out an elliptic
curve. On `ℙ¹` with `x = ∞` it is the height of the differences of the points of `Δ`.

**Main theorem** (`discHeight_le`): for a stable pair with `[F : ℚ] ≤ s` and `g + n ≤ s` the disc
height is at most `1 + 1 / (s + 1)` times the conductor, plus `ack 6 (s + 2)`. For nonzero coprime
integers `a + b = c` and `Δ = {0, a, c}` the height is `log max (|a|, |b|, |c|)` and the conductor
`log rad (a b c)`, which gives abc. For `Δ = ∅`, `g ≥ 2` it bounds the height of the points of
`C(F)` for the canonical class, so they are finitely many (Mordell).

Plan: the Weierstrass coefficients of the pair are a point of a variety, on which the cotangent line
is a divisor `ψ`. With the canonical class `K` and the locus `D` of bad reduction, `K + D - ψ` is
pseudo-effective, by an analogue of the Milnor–Wood inequality (`MilnorWood`,
`PointedCurve.Positive`). Vojta's inequality in the form above
bounds the height for `K + D` by the conductor, hence that for `ψ`
(`PointedCurve.HeightBound.Main`). `Ring` and `Pair` translate this to discs and `Family` to Weil
heights. In each family of stable curves the disc height is within `O(1)` of the Weil height of `x`
for `ω(Δ)` (`Family.WeilHeight`), so this height obeys the bound up to a constant of the family
(`exists_forall_weilHeight_le`). Finitely many families contain all stable pairs of given `g` and
`n` (`Family.Complete`). The results are stated in `Theorems.SharpMordell`.

Each predicate below bounds a degree of the cotangent line at `x` by a given number.
* `RadiiHeightLE`, for a vector of Weierstrass coefficients, by the factors that make them integral.
  It is bounded in `IsModuliPoint.radiiHeightLE`, the core, and then in
  `HasNormalForm.radiiHeightLE`.
* `Pair.DiscLe`, for a pair, by discs. It follows from `RadiiHeightLE` with a constant loss
  (`Split.discLe`) and is bounded in `discLe_conductor`. The infimum of its bounds is the disc
  height.
* `CanonicalLe`, by the values at `x` of `m`-fold differentials of norm at most one
  (`canonicalLe_conductor`). This height is only bounded, not compared with the others.

The proof needs only `2 g + n ≥ 2`, which says that `C` without `x + Δ` is hyperbolic. So it covers
an elliptic curve with its origin and `Δ = ∅`, the model case of `PointedCurve` and `Ring`, though
this pair is not stable. There the height is `h(j) / 12` up to a constant, and the bound is not
sharp: it gives `h(j) ≤ 12 (1 + ε) * conductor + O(1)`, where abc gives `6` for `12`.
-/

open SmoothCurve Module

namespace SharpMordell

section Pair

variable {F : Type} [Field F] [NumberField F] {P : Pair F} (stable : 2 < 2 * P.C.genus + P.degree)
include stable

/-- The disc height of a stable pair is a true infimum: it is the greatest lower bound of the
numbers `h` such that the pair has discs of height at most `h` (`Pair.DiscLe`). This set is nonempty
and bounded below, since the pair is a fibre of some family. -/
theorem isGLB_discHeight : IsGLB {h | P.DiscLe h} P.discHeight := by
  obtain ⟨N, Φ, covers⟩ := finite_weilFamilies_complete stable
  obtain ⟨i, w, hw⟩ := covers F P rfl rfl
  obtain ⟨c, compare⟩ := exists_weilHeight_le_and_discLe (Φ i) stable
  obtain ⟨lower, upper⟩ := compare rfl rfl hw
  exact isGLB_csInf ⟨w + c, upper⟩ ⟨w - c, lower⟩

/-- **The sharp Mordell inequality.** Let `P` be a pair over a number field `F`, of genus `g` and
with a divisor of degree `n`, where `2 g + n > 2`. If `g + n ≤ s` and `[F : ℚ] ≤ s`, then its disc
height is at most `(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2)`, where `ack` is Ackermann's
function. -/
theorem discHeight_le {s : ℕ} (hs : P.C.genus + P.degree ≤ s) (hF : finrank ℚ F ≤ s) :
    P.discHeight ≤ (1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2) :=
  (isGLB_discHeight stable).1 (discLe_conductor hs hF)

end Pair

variable (Φ : WeilFamily) {g n : ℕ} (stable : 2 < 2 * g + n)
include stable

/-- **The disc height is a Weil height.** Let `Φ` be a family of stable pointed curves with a Weil
height for the log dualising sheaf (`WeilFamily`), and let `2 g + n > 2`. Some `c` has
`|discHeight - w| ≤ c` for each pair of genus `g` with `deg Δ = n` that is a fibre of `Φ`, with `w`
the height of `x` for `ω(Δ)`. -/
theorem exists_forall_abs_discHeight_sub_le : ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
    (P : Pair F), P.C.genus = g → P.degree = n → ∀ w, Φ.IsHeight P w → |P.discHeight - w| ≤ c := by
  -- The disc height is the infimum of the `h` with `P.DiscLe h`. The number `w - c` is a lower
  -- bound of these, and `w + c` is one of them.
  obtain ⟨c, compare⟩ := exists_weilHeight_le_and_discLe Φ stable
  refine ⟨c, fun F _ _ P hg hn w hw ↦ ?_⟩
  obtain ⟨lower, upper⟩ := compare hg hn hw
  have isGLB : IsGLB _ P.discHeight := isGLB_csInf ⟨_, upper⟩ ⟨_, lower⟩
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · linarith [isGLB.1 upper]
  · linarith [isGLB.2 lower]

/-- **The sharp Mordell inequality for Weil heights.** On the pairs of genus `g` with `deg Δ = n`,
where `2 g + n > 2`, the Weil height in a family `Φ` is at most
`(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2) + c` if `g + n ≤ s` and `[F : ℚ] ≤ s`. Here `c`
depends on `Φ`, `g` and `n` but not on `s`. -/
theorem exists_forall_weilHeight_le : ∃ c : ℝ, ∀ s : ℕ, g + n ≤ s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ P : Pair F, P.C.genus = g → P.degree = n → ∀ w, Φ.IsHeight P w →
        w ≤ (1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2) + c := by
  obtain ⟨c, compare⟩ := exists_weilHeight_le_and_discLe Φ stable
  refine ⟨c, fun s hs F _ _ hF P hg hn w hw ↦ ?_⟩
  exact sub_le_iff_le_add.1 ((compare hg hn hw).1 (discLe_conductor (by omega) hF))

end SharpMordell

import Lib.Polynomial.Derivative.DualNumber
import New.Vojta.TangentVectors.Defs

/-!
# Logarithmic derivatives with a simple pole at a place

This folder proves the tangent lifting theorem (L, in step 9 of the overview), an implicit function
theorem to first order, with bounds at every place `w` of a number field. Let `y` be some
coordinates of a point `x`, and let `s` be the values of a few well chosen polynomials in `y`.
Then for each `w` a vector at `y` that
keeps the zeros among `s` extends to a vector, depending on `w`, tangent to the equations of `x` of
bounded degree and height. Modulo a simple pole its `x′ / x` are at most `exp (m w)` times the
`s′ / s` at `w`, where `m` has mean at most `n δ (h(x) + 1) + 2 ^ b` over the places; `n` is the
number of coordinates of `x` outside `y`, `δ > 0` is given, and `b`, the size of the polynomials,
does not depend on the point
(`exists_liftsTangentVectors`; users of the theorem need only this file and `Main`). This carries
the vectors of the short tangent theorem (`TangentVectors.Main`) over to algebraic functions;
`Foliation`, `ShortBasis` and `GeneralType.BigPairs` use it.
The model is a curve: logarithmic derivatives of functions have simple
poles, and this passes to roots of polynomials, as in `x′ / x = y′ / (2 y)` for `x ^ 2 = y`.

The idea, for one new variable: let it follow the polynomial with the shortest Newton step exactly.
Taylor's formula ties the other polynomials to this one by multilinear relations, and these may be
differentiated if the Plücker coordinates of the span of their products move slowly; few numbers
suffice to ensure that. The head of `OneVariable` runs this on `x ^ 2 = s`.
Read `Defs` (the local notions), the head of `OneVariable`, then `MovingSpaces` and `OneVariable`
(one more coordinate at one place), `SlowFamilies` and `ScalingFactors` (few numbers for all
places), and `Main` (all coordinates).

Let `w` be a place of a number field `F` and `π` a uniformiser; at infinity put `ord = 0` and
`π = 1`. On a curve `ds / s = ord(s) dπ / π + (regular)`. Let `c ∈ F` play the value of `dπ / π` on
a tangent vector. A dual number `s + ε s′` with `s ≠ 0` follows this model up to the error `r` if
`|s′ / s - c ord(s)| ≤ r`. If the pole is simple, `|π c| ≤ r`, this holds if and only if
`(a + ε c ord(a) a) (s + ε s′)` has `ε`-part at most `r` for all `a ∈ F` with `|a s| ≤ 1`
(`isSlow_singleton_iff`). This property makes sense for families of numbers, and it is the basic
notion of this folder (`IsSlow`): the theorem says that if the `s` are slow, so are the `x`.

## Glossary

* *position* `s` and *velocity* `s′` of a dual number `s + ε s′`; a tangent vector `z′` at `z` is
  the point `z + ε z′`. Numbers and polynomials over `F[ε]` *move*; modulo `ε` they are *at rest*.
* *pole* `c` and *error* `r`: `|s′ / s - c ord(s)| ≤ r`. The pole is the value of `dπ / π`, the rate
  at which the uniformiser moves, not an order of pole.
* *scaling factor* (`withLogDeriv`): a dual number `a + ε c ord(a) a`, of error zero.
* *slow* (`IsSlow`): scaled to positions at most one, the members of a set have velocities at most
  `r`. If `|π c| ≤ r` and `s ≠ 0`, then `s + ε s′` is slow if and only if it has the error `r`.
* *size `g`*: an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`.
* In `MovingSpaces`: `HasSlowEvaluation`, evaluation at a point can be changed by a multiple of `ε`
  so that products of bounded moving polynomials have small velocities.
* In `SlowFamilies`: `FollowsFromSlow`, a property holds at every place once the values of a few
  fixed polynomials are slow.
* In `ScalingFactors`: `IsAdmissibleHeightFraction`, the values allowed for `δ`.
* In `Main`: `LiftsTangentVectors`, the conclusion of the theorem.
-/

open NumberField Real LogTangent TrivSqZeroExt DualNumber

variable {F : Type} [Field F] [NumberField F] {w : Place F} {c a s s' : F} {r : ℝ}

/-- The absolute value of a place is unbounded. -/
theorem NumberField.Place.exists_lt_abs (w : Place F) (y : ℝ) : ∃ a, y < w.abs a := by
  obtain ⟨a, lt, -⟩ := w.exists_neg_log_abs_sub_mem_Ioc y
  exact ⟨a⁻¹, by grw [← log_le_self (w.abs.nonneg _), map_inv₀, log_inv, sub_pos.1 lt]⟩

namespace Vojta.TangentLift

/-! ### Dual numbers over the number field -/

variable (w c) in
/-- The dual number `a + ε c ord(a) a`: the number `a` moving with logarithmic derivative exactly
`c ord(a)`. It is multiplicative in `a`, since orders add, and serves to rescale dual numbers. -/
noncomputable def withLogDeriv : F →* F[ε] where
  toFun a := inl a + inr (c * w.ord a * a)
  map_one' := by simp
  map_mul' a b := by
    by_cases a = 0 <;> by_cases b = 0 <;> cases w <;> ext <;>
      simp [Place.ord, Valuation.ord_mul, *]
    ring

@[simp] theorem fst_withLogDeriv : (withLogDeriv w c a).fst = a := by simp [withLogDeriv]

@[simp] theorem snd_withLogDeriv : (withLogDeriv w c a).snd = c * w.ord a * a := by
  simp [withLogDeriv]

variable (w c r) in
/-- The set `Z` of dual numbers is *slow*: whenever `a` brings all positions to size at most one,
the products with `a + ε c ord(a) a` have velocity at most `r`. So the ratios of the members to the
largest one have small velocity: the point of projective space that they form moves slowly. For a
single number `s + ε s′` with `s ≠ 0` and `|π c| ≤ r` this says `|s′ / s - c ord(s)| ≤ r`
(`isSlow_singleton_iff`), which imitates `ds / s = ord(s) dπ / π` up to a regular form, at a prime
with uniformiser `π`. We call `c`, the value of `dπ / π`, the pole and `r` the error. The members
of a larger set need not be slow: for a prime `π`, `c = 0` and `r = 1` the set of `1` and
`π ^ 2 + ε` is slow. -/
def IsSlow (Z : Set F[ε]) : Prop :=
  ∀ a, (∀ z ∈ Z, w.abs (a * z.fst) ≤ 1) → ∀ z ∈ Z, w.abs (withLogDeriv w c a * z).snd ≤ r

theorem IsSlow.mono {Z : Set F[ε]} (slow : IsSlow w c r Z) {r' : ℝ} (le : r ≤ r') :
    IsSlow w c r' Z :=
  fun a bounded z hz ↦ (slow a bounded z hz).trans le

theorem IsSlow.nonneg {Z : Set F[ε]} (slow : IsSlow w c r Z) {z} (hz : z ∈ Z) : 0 ≤ r := by
  simpa using slow 0 (by simp) z hz

/-- If all positions are at most one, no scaling is needed: the velocities are at most `r`. -/
theorem IsSlow.abs_snd_le {Z : Set F[ε]} (slow : IsSlow w c r Z)
    (bounded : ∀ z ∈ Z, w.abs z.fst ≤ 1) {z} (hz : z ∈ Z) : w.abs z.snd ≤ r := by
  simpa using slow 1 (by simpa using bounded) z hz

/-- A slow number that is zero modulo `ε` is zero, as all multiples of its velocity are bounded. -/
theorem IsSlow.eq_zero (slow : IsSlow w c r {inl s + inr s'}) (zero : s = 0) : s' = 0 := by
  by_contra moves
  obtain ⟨b, lt⟩ := w.exists_lt_abs (r / w.abs s')
  exact ((div_lt_iff₀ (w.abs.pos moves)).1 lt).not_ge
    (by simpa [zero, mul_comm] using slow b (by simp [zero]) _ rfl)

/-- Scaled by `a + ε c ord(a) a`, the number `s + ε s′` has the position `a s`, and its logarithmic
derivative differs from `c ord(a s)` by the deviation `s′ / s - c ord(s)`. -/
theorem snd_withLogDeriv_mul (ne : s ≠ 0) : (withLogDeriv w c a * (inl s + inr s')).snd =
    a * s * (c * w.ord (a * s) + (s' / s - c * w.ord s)) := by
  have factor : inl s + inr s' = withLogDeriv w c s * (1 + inr (s' / s - c * w.ord s)) := by
    ext <;> simp [field]
  rw [factor, ← mul_assoc, ← map_mul]
  simp [-map_mul]
  ring

/-- The logarithmic derivative of a slow number `s + ε s′` is near the pole:
`|s′ / s - c ord(s)| ≤ r`. -/
theorem IsSlow.abs_div_sub_le (slow : IsSlow w c r {inl s + inr s'}) :
    w.abs (s' / s - c * w.ord s) ≤ r := by
  obtain rfl | ne := eq_or_ne s 0
  · simpa using slow.nonneg rfl
  -- Scale by `s⁻¹`.
  have scaled := slow s⁻¹ (by simp [ne]) _ rfl
  rw [snd_withLogDeriv_mul ne] at scaled
  simpa [ne] using scaled

/-- **A number is slow if and only if its logarithmic derivative is near the pole.** Let
`|π c| ≤ r` for a uniformiser `π` at `w` (`hc`: `exp w.valueGroupStep` is `|π|⁻¹`, and `1` at an
infinite place). Then `s + ε s′` is slow with the bound `r` if and only if `s = 0` implies `s′ = 0`,
and `|s′ / s - c ord(s)| ≤ r`. -/
theorem isSlow_singleton_iff (hc : w.abs c ≤ exp w.valueGroupStep * r) :
    IsSlow w c r {inl s + inr s'} ↔ (s = 0 → s' = 0) ∧ w.abs (s' / s - c * w.ord s) ≤ r := by
  refine ⟨fun slow ↦ ⟨slow.eq_zero, slow.abs_div_sub_le⟩, fun ⟨zero, near⟩ ↦ ?_⟩
  obtain rfl | ne := eq_or_ne s 0
  · simpa [IsSlow, zero rfl] using near
  -- Scale by an `a` with `|a s| ≤ 1`. The logarithmic derivative `ξ` has norm at most `r` as a log
  -- tangent vector at the point `a s` of the line, and a zero of `a s` cancels the pole of `c`.
  rintro a bounded _ rfl
  let ξ := c * w.ord (a * s) + (s' / s - c * w.ord s)
  calc w.abs (withLogDeriv w c a * (inl s + inr s')).snd
    _ = w.abs (a * s * ξ) := by rw [snd_withLogDeriv_mul ne]
    _ ≤ logTangentNorm (fun _ : Unit ↦ a * s) w fun _ ↦ ξ :=
        abs_mul_le_logTangentNorm (l := ()) (by simpa using bounded)
    _ ≤ r := logTangentNorm_le_iff.2 ⟨c, hc, by simpa [ξ] using near⟩

end Vojta.TangentLift

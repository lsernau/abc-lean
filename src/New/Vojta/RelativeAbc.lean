import Lib.NumberField.Discriminant.Bounds
import New.Vojta.Abc.Centre
import New.Vojta.RootVelocity.Main
import New.Vojta.TangentVectors.Main

/-!
# The abc inequality relative to a subfield

This file deduces a third abc inequality from the short tangent theorem. It gives
`Theorems.abc_numberField_relative` and `Theorems.abc_numberField`; Vojta's inequality
does not use it. Let `F / k` be number fields, `x ≠ 0, 1` in `F`, `h` its height, `rad` the sum of
`log N(w) / [F : ℚ]` over the primes `w` where `x` reduces to `0`, `1` or `∞`, and
`δ_F = log |D_F| / [F : ℚ]`. Then `h ≤ (1 + ε) (rad + δ_F) + error`, where the error depends only on
`ε`, `[F : k]`, `[k : ℚ]` and `δ_k` (`Abc.absLogHeight₁_le_relative`). In the folder `Abc` either
`δ_F` has a large factor, or both terms have `2 + ε`.

The argument is Mason's. Derivatives `aᵢ'` of the coefficients `aᵢ ∈ k` of the minimal polynomial
`μ` of `x` give `x' = -(∑ aᵢ' xⁱ) / μ'(x)`, which has deep poles where roots are close. For
`μ = X ^ 2 - 2 b X + c` and `d = b ^ 2 - c` it is `x' = b' + (d' / d) √d / 2`, so a bound for
`d' / d` repairs this. In general a tuple `z` over `k` lists the `aᵢ` and some sums of minors built
from the derivatives of `μ` (`derivativeMinor`, in `RootVelocity.Main`).
If `h` is large, some `u ≠ 0` over
`k` is tangent at `z` to its small equations, with `u / z` integral up to simple poles and small at
infinity (`exists_ne_zero_isShort`).
Then `x' / x` and `x' / (x - 1)`, times `[F : k]! ^ 2`, obey like bounds
(`isShortOver_arithmeticDerivation`). If `x' = 0`, all `aᵢ' = 0`, as `μ` is minimal, and `u = 0` by
the chain rule. So `x' ≠ 0`. The local bounds give it about the order of `dx`, of mean `h - rad`
(`Abc.Centre`), and the product formula ends the proof.
-/

open Module Real NumberField LogTangent Size Vojta
open scoped Nat

namespace Abc.Relative

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {x : F}

/-- **Mason's argument.** Let a number `x' ≠ 0` of `F` play the derivative of `x ≠ 0, 1`, hence also
of `x - 1`, and let the one vector `(x', x')` at the point `(x, x - 1)` be short over `k`, of length
`ℓ` (`IsShortOver`). So at a prime `w` above a prime `𝔮` of `k`, with uniformisers `π_w` and `π_𝔮`,
the quotients `x' / x` and `x' / (x - 1)` are at most `|1 / π_𝔮|_w`, and at most `|π_w / π_𝔮|_w` if
`x` and `x - 1` are units; at infinity they are at most `exp ℓ`. Then the height of `x` is at most
its logarithmic radical plus the logarithmic root discriminant of `F` plus `ℓ + 1`. -/
theorem absLogHeight₁_le_of_isShortOver {x' : F} {ℓ : ℝ}
    (h : IsShortOver k (fun _ : Unit ↦ ℓ) (fun c : Fin 2 ↦ x - c.val) fun _ _ ↦ x') (hx' : x' ≠ 0)
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) : absLogHeight₁ x ≤ logRadical x + log (rootDiscr F) + ℓ + 1 := by
  -- At each place `x'` has the order that `dx` would have (`differentialOrder`), up to the error
  -- `f`. To see this, divide by `x - c` for the nearer centre `c`.
  set y := fun c : Fin 2 ↦ x - c.val
  let f (w : Place F) := (w.under k).valueGroupStep - w.valueGroupStep + w.arch * ℓ
  have local_le (w : Place F) : w.abs x' ≤ exp (f w - differentialOrder (orderAtCentre x) w) := by
    obtain ⟨c, order_eq : _ = -log (w.abs (y c))⟩ := exists_orderAtCentre_eq x w
    have ne : y c ≠ 0 := by fin_cases c <;> simpa [y, sub_eq_zero]
    -- The quotient has two bounds: `exp f` times `exp |log |x - c||`, which is sharp for a unit,
    -- and `exp f` times a simple pole, as for `dx / (x - c)`.
    have quotient_le : w.abs (x' / y c) ≤ exp (min |orderAtCentre x w| w.valueGroupStep + f w) := by
      rw [← min_add_add_right, exp_monotone.map_min, order_eq, abs_neg]
      exact le_min (h.abs_div_le_exp_abs_log w () c)
        (by simpa [f, ← add_assoc] using h.abs_div_le w () c)
    grw [← div_mul_cancel₀ x' ne, map_mul, quotient_le, le_exp_log (w.abs (y c)), ← exp_add]
    exact exp_le_exp.2 (by linarith [differentialOrder.eq_1 (orderAtCentre x) w])
  -- Apply the product formula. The order of `dx` has the mean `h - rad - 1` or more, and by
  -- Dedekind's bound for the different the error has at most the mean `δ_F - δ_k + ℓ`.
  obtain ⟨finite, -, ram_le⟩ := isEffectiveOfDegreeLE_valueGroupStep_under_sub F k
  have nonneg :
      0 ≤ log (rootDiscr F) - log (rootDiscr k) + ℓ - (absLogHeight₁ x - logRadical x - 1) := by
    grw [placeAverage_nonneg_of_abs_le hx' local_le, placeAverage_sub, placeAverage_add, ram_le,
      placeAverage_arch_mul, le_placeAverage_differentialOrder hx₀ hx₁]
  linarith [log_rootDiscr_nonneg k]

/-- If `B > 0`, `g = derivativeMinorBound d` and `κ ≥ 2 ^ (2 ^ 160 B ^ 2 g ^ 13)`, then `B G ≤ κ`
for `G = velocityLoss d`, the log length lost at infinity in passing from the derivative minors to
a root of degree at most `d`. The bound for `κ` is the one in `exists_ne_zero_isShort`, for
relations of size `g` and heights at most `B ℓ`; only `κ ≥ 2 ^ (B + 2 g)` is needed here. That
theorem also asks for `B ℓ ≥ 2 ^ κ`, so `G` is at most the log length `ℓ` of its short vector. -/
theorem mul_velocityLoss_le {d B κ : ℕ} (hB : 0 < B)
    (hκ : 2 ^ (2 ^ 160 * B ^ 2 * derivativeMinorBound d ^ 13) ≤ κ) : B * velocityLoss d ≤ κ := by
  set g := derivativeMinorBound d
  have g_pos : 0 < g := derivativeMinorBound_pos
  have exponent_le : B + 2 * g ≤ 2 ^ 160 * B ^ 2 * g ^ 13 :=
    calc _ = B ^ 1 * g ^ 0 + 2 * (B ^ 0 * g ^ 1) := by ring
      _ ≤ B ^ 2 * g ^ 13 + 2 * (B ^ 2 * g ^ 13) := by gcongr <;> omega
      _ ≤ _ := by lia
  calc B * velocityLoss d ≤ 2 ^ B * 2 ^ (2 * g) := by
        grw [velocityLoss, ← B.lt_two_pow_self]
    _ ≤ κ := by grw [← pow_add, exponent_le, hκ]

/-- **A large height exceeds `rad + δ_F` by a small share of itself.** Let `x ≠ 0, 1` have height
`h` and logarithmic radical `rad`, and let `δ_F`, `δ_k` be the logarithmic root discriminants. If
`m ≥ 2` and `h ≥ 2 ^ κ ((1 + log [k : ℚ]) ^ κ + δ_k)`, then `m (h - (rad + δ_F)) ≤ h`. The bound
`hκ` for `κ` is the one that the short tangent theorem asks for (`exists_ne_zero_isShort`). In it
`derivativeMinorBound` bounds the number and the size of the polynomials in the coefficients of the
minimal polynomial of `x` to whose values that theorem is applied (`derivativeMinor`). -/
theorem mul_sub_logRadical_add_log_rootDiscr_le [WittVanishing.HasSmallInterpolants k] {m κ : ℕ}
    (hm : 1 < m) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
    (hκ : 2 ^ (2 ^ 160 * (derivativeMinorBound (finrank k F) * (2 * finrank k F + 1) ^ 2 * m) ^ 2 *
      derivativeMinorBound (finrank k F) ^ 13) ≤ κ)
    (large : 2 ^ κ * degreeDiscrError k κ ≤ absLogHeight₁ x) :
    m * (absLogHeight₁ x - (logRadical x + log (rootDiscr F))) ≤ absLogHeight₁ x := by
  -- Let `c = 2 [F : k] + 1` and `h = c m L`. The derivative minors `z`, of size `g`, have height at
  -- most `B L = g c h`, and one has height above `L`. So there is a tangent vector `u ≠ 0` of
  -- length `L` at `z`, and Mason's argument applies.
  let z := derivativeMinor (d := finrank k F) k x
  set g := derivativeMinorBound (finrank k F)
  set h := absLogHeight₁ x
  set c := 2 * finrank k F + 1
  set B := g * c ^ 2 * m
  let L := h / (c * m)
  have g_pos : 0 < g := derivativeMinorBound_pos
  have le_c : 3 ≤ c := Nat.succ_le_succ (Nat.mul_le_mul_left 2 finrank_pos)
  have B_pos : 0 < B := by positivity
  have height_eq : h = c * m * L := by simp [L, field]
  have mul_eq : B * L = g * c * h := by simp [B, height_eq, field]
  have height_pos : 1 ≤ h := by
    grw [← large, ← one_le_degreeDiscrError, ← one_le_pow₀ one_le_two, mul_one]
  have error_le : 2 ^ κ * degreeDiscrError k κ ≤ B * L := by
    grw [large, mul_eq, ← show 1 ≤ g from g_pos, ← show 1 ≤ c by omega]
    simp
  -- The passage to the root loses `G ≤ L`.
  let G := velocityLoss (finrank k F)
  have G_le : G ≤ L := le_of_mul_le_mul_left (a := (B : ℝ)) (a0 := by positivity) <|
    calc (B * G : ℝ) ≤ 2 ^ κ :=
          mod_cast (mul_velocityLoss_le B_pos hκ).trans κ.lt_two_pow_self.le
      _ ≤ B * L := by grw [← error_le, ← one_le_degreeDiscrError, mul_one]
  have one_le : 1 ≤ L := G_le.trans' (mod_cast Nat.one_le_two_pow)
  obtain ⟨l, high⟩ : ∃ l, L < absLogHeight₁ (z l) :=
    exists_lt_absLogHeight₁_derivativeMinor le_rfl one_le <|
      calc _ = c * 1 * L := by simp [c]
        _ < c * m * L := by gcongr; exact mod_cast hm
        _ = h := height_eq.symm
  have z_le (s) : absLogHeight₁ (z s) ≤ B * L :=
    mul_eq ▸ absLogHeight₁_derivativeMinor_le le_rfl le_rfl height_pos le_rfl s
  have card_le : Fintype.card (genericDerivativeMinors (finrank k F)) ≤ g :=
    (Fintype.card_coe _).trans_le card_genericDerivativeMinors_le
  obtain ⟨u, tangent, ne, short⟩ : ∃ u ∈ relationTangentSpace g z, u ≠ 0 ∧ IsShort z L u :=
    exists_ne_zero_isShort card_le hκ z_le error_le high
  -- Its derivation does not vanish at `x`, and is short at `x` and `x - 1`.
  have moves : arithmeticDerivation x u ≠ 0 :=
    mt (eq_zero_of_arithmeticDerivation_eq_zero tangent) ne
  have mason : h ≤ logRadical x + log (rootDiscr F) + (L + G) + 1 :=
    absLogHeight₁_le_of_isShortOver (isShortOver_arithmeticDerivation le_rfl (e := fun _ ↦ id)
      (fun _ ↦ rfl) id (fun _ ↦ tangent) fun _ ↦ short) moves hx₀ hx₁
  -- The error `L + G + 1` is at most `3 L`, and `3 ≤ c`.
  calc _ ≤ m * (3 * L) := by gcongr; linarith
    _ ≤ m * (c * L) := by gcongr; exact_mod_cast le_c
    _ = h := by rw [height_eq]; ring

end Abc.Relative

/-- We have `(2 (m + 1)) ^ m ≤ (m + 1)! ^ 2`: pair each factor `2, …, m + 1` of the factorial with
its mirror image. -/
theorem Nat.two_mul_pow_le_factorial_sq (m : ℕ) : (2 * (m + 1)) ^ m ≤ (m + 1)! ^ 2 :=
  have factorial_eq : ∏ i ∈ Finset.range m, (i + 2) = (m + 1)! := by
    simp [← Finset.prod_range_add_one_eq_factorial, Finset.prod_range_succ']
  calc (2 * (m + 1)) ^ m = ∏ _ ∈ Finset.range m, 2 * (m + 1) := by simp
    _ ≤ ∏ i ∈ Finset.range m, (i + 2) * (m - 1 - i + 2) := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
        lia
    _ = (m + 1)! ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_range_reflect (· + 2), factorial_eq, sq]

/-- The bound for the number and size of the polynomials `genericDerivativeMinors d` is at most
`(d + 3)! ^ 8`, a power of the factorial in the final constant. -/
theorem Abc.Relative.derivativeMinorBound_le_factorial_pow (d : ℕ) :
    derivativeMinorBound d ≤ (d + 3)! ^ 8 :=
  calc derivativeMinorBound d
    _ = ((2 * d + 4) ^ (d + 2)) ^ 4 := by rw [derivativeMinorBound, pow_mul']
    _ ≤ ((2 * (d + 3)) ^ (d + 2)) ^ 4 := by
        gcongr
        omega
    _ ≤ ((d + 3)! ^ 2) ^ 4 := by grw [Nat.two_mul_pow_le_factorial_sq]
    _ = (d + 3)! ^ 8 := by ring

open Abc.Relative in
/-- **The relative abc inequality.** For `x ≠ 0, 1` in `F` and `ε = 1 / (n + 1)`, the height of `x`
is at most `1 + ε` times the sum of its logarithmic radical and the logarithmic root discriminant of
`F`, plus `2 ^ κ η`. Here `η = degreeDiscrError k κ` is `(1 + log [k : ℚ]) ^ κ + δ_k`, for the
logarithmic root discriminant `δ_k` of `k`, and `log₂ κ = ([F : k] + 3)! ^ 160 (n + 2) ^ 2`. The
class `HasSmallInterpolants k` is the arithmetic input of the Witt vanishing theorem, used only to
find the short vector. It holds for every number field, with a shorter proof for `ℚ`. -/
theorem Abc.absLogHeight₁_le_relative (n : ℕ) (k : Type) {F : Type} [Field k] [NumberField k]
    [WittVanishing.HasSmallInterpolants k] [Field F] [NumberField F] [Algebra k F] {x : F}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logRadical x + log (rootDiscr F)) +
      2 ^ 2 ^ ((finrank k F + 3).factorial ^ 160 * (n + 2) ^ 2) *
        degreeDiscrError k (2 ^ ((finrank k F + 3).factorial ^ 160 * (n + 2) ^ 2)) := by
  -- Apply `mul_sub_logRadical_add_log_rootDiscr_le` with `m = n + 2`. For `d = [F : k]` and
  -- `f = (d + 3)! ≥ 24` the bound `g` there is at most `f ^ 8`, so the exponent `f ^ 160 m ^ 2` is
  -- large enough.
  have d_pos : 0 < finrank k F := finrank_pos
  set d := finrank k F
  set f := (d + 3)!
  have degree_le : 2 * d + 1 ≤ f :=
    calc _ ≤ (d + 3) * (d + 2) := by lia
      _ ≤ (d + 3) * (d + 2)! := by grw [← Nat.self_le_factorial]
  have two_pow_le : 2 ^ 40 ≤ f ^ 9 := by
    grw [← show 4 ! ≤ f from Nat.factorial_le (by omega)]
    norm_num [Nat.factorial]
  let g := derivativeMinorBound d
  have g_le : g ≤ f ^ 8 := derivativeMinorBound_le_factorial_pow d
  have exponent_le (m : ℕ) :
      2 ^ 160 * (g * (2 * d + 1) ^ 2 * m) ^ 2 * g ^ 13 ≤ f ^ 160 * m ^ 2 :=
    calc _ ≤ (f ^ 9) ^ 4 * (f ^ 8 * f ^ 2 * m) ^ 2 * (f ^ 8) ^ 13 := by
          grw [pow_mul 2 40 4, two_pow_le, degree_le, g_le]
      _ = f ^ 160 * m ^ 2 := by ring
  set κ := 2 ^ (f ^ 160 * (n + 2) ^ 2)
  set h := absLogHeight₁ x
  set R := logRadical x + log (rootDiscr F)
  obtain small | large := le_total h (2 ^ κ * degreeDiscrError k κ)
  · -- Below the error term there is nothing to prove.
    have R_nonneg : 0 ≤ R := add_nonneg (logRadical_nonneg x) (log_rootDiscr_nonneg F)
    exact le_add_of_nonneg_of_le (by positivity) small
  -- Above it `(n + 2) (h - R) ≤ h`, that is `(n + 1) h ≤ (n + 2) R`.
  have excess_le : (n + 2 : ℕ) * (h - R) ≤ h :=
    mul_sub_logRadical_add_log_rootDiscr_le (by omega) hx₀ hx₁
      (Nat.pow_le_pow_right two_pos (exponent_le _)) large
  have slope : h ≤ (1 + 1 / (n + 1)) * R := by
    push_cast at excess_le
    field_simp
    linarith
  exact le_add_of_le_of_nonneg slope (by grw [← one_le_degreeDiscrError]; positivity)

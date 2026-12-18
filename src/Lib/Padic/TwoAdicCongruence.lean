import Lib.Valuation.Congruence
import Lib.Valuation.NormedField

/-!
# Congruences in an ultrametric field of residue characteristic two

This file gives rules for computing with leading terms in an ultrametric normed field `Ω`. Two
elements are congruent at scale `r` (`TwoAdic.CongruentAtScale`) if they have norm at most `r` and
differ by less than `r`. Congruences at one scale can be added, and under products the scales
multiply. If `‖2‖ < 1`, then signs do not matter and squaring is additive
(`TwoAdic.CongruentAtScale.add_sq`), and an odd power keeps the distance of two elements of norm one
that differ by less than one (`TwoAdic.norm_pow_sub_pow_of_odd`). These rules are used for curves on
the Fermat surface of degree seven, in `New.Corollaries.FourTerm.FermatSeptic`.
-/

open IsLocalRing IsUltrametricDist

variable {Ω : Type*} [NormedField Ω]

theorem norm_mul_le_of_norm_le_one {a x : Ω} {e : ℝ} (ha : ‖a‖ ≤ 1) (hx : ‖x‖ ≤ e) :
    ‖a * x‖ ≤ e := by
  simpa using norm_mul_le_of_le ha hx

namespace TwoAdic

/-- If `‖2‖ < 1`, twice an element of norm at most `r > 0` has norm less than `r`. -/
theorem norm_two_mul_lt [two_lt : Fact (‖(2 : Ω)‖ < 1)] {z : Ω} {r : ℝ} (pos : 0 < r)
    (le : ‖z‖ ≤ r) : ‖2 * z‖ < r :=
  (norm_mul_le_of_le le_rfl le).trans_lt (mul_lt_of_lt_one_left pos two_lt.out)

/-! ### Congruences at a given scale -/

/-- The elements `a` and `b` are congruent at scale `r`: the norm of `b` is at most `r`, and they
differ by less than `r`. In an ultrametric field this says that both lie in the closed ball of
radius `r` and agree modulo the open ball. For `r = 1` they are integral with the same residue. -/
structure CongruentAtScale (r : ℝ) (a b : Ω) : Prop where
  norm_le : ‖b‖ ≤ r
  norm_sub_lt : ‖a - b‖ < r

namespace CongruentAtScale

variable {r s : ℝ} {a b a' b' : Ω}

theorem refl (pos : 0 < r) (le : ‖a‖ ≤ r) : CongruentAtScale r a a := ⟨le, by simpa⟩

theorem pos (h : CongruentAtScale r a b) : 0 < r := (norm_nonneg _).trans_lt h.norm_sub_lt

theorem mono (h : CongruentAtScale r a b) (le : r ≤ s) : CongruentAtScale s a b :=
  ⟨h.norm_le.trans le, h.norm_sub_lt.trans_le le⟩

/-- If `a` is congruent to `b` at the scale `‖b‖`, then `a / b` is congruent to `1` at scale `1`. -/
theorem div (h : CongruentAtScale ‖b‖ a b) : CongruentAtScale 1 (a / b) 1 :=
  ⟨by simp, by simpa [div_sub_one (norm_pos_iff.1 h.pos), div_lt_one h.pos] using h.norm_sub_lt⟩

variable [IsUltrametricDist Ω]

theorem symm (h : CongruentAtScale r a b) : CongruentAtScale r b a :=
  ⟨by simpa using norm_add_le_of_both_le h.norm_sub_lt.le h.norm_le,
    (norm_sub_rev ..).trans_lt h.norm_sub_lt⟩

theorem trans (h : CongruentAtScale r a b) (h' : CongruentAtScale r b b') :
    CongruentAtScale r a b' :=
  ⟨h'.norm_le, by simpa using norm_add_lt_of_both_lt h.norm_sub_lt h'.norm_sub_lt⟩

/-- If `a` and `b` are congruent at scale `r` and `b` has norm `r`, then so has `a`. -/
theorem norm_eq (h : CongruentAtScale r a b) (eq : ‖b‖ = r) : ‖a‖ = r :=
  (norm_eq_of_norm_sub_lt (h.norm_sub_lt.trans_eq eq.symm)).trans eq

/-- If `a` and `b` are congruent at scale `r` and `b` has norm less than `r`, then so has `a`. -/
theorem norm_lt (h : CongruentAtScale r a b) (lt : ‖b‖ < r) : ‖a‖ < r := by
  simpa using norm_add_lt_of_both_lt h.norm_sub_lt lt

theorem add (h : CongruentAtScale r a b) (h' : CongruentAtScale r a' b') :
    CongruentAtScale r (a + a') (b + b') :=
  ⟨norm_add_le_of_both_le h.norm_le h'.norm_le,
    by simpa only [add_sub_add_comm] using norm_add_lt_of_both_lt h.norm_sub_lt h'.norm_sub_lt⟩

/-- The product of congruences at scales `r` and `s` is a congruence at scale `r * s`. -/
theorem mul (h : CongruentAtScale r a b) (h' : CongruentAtScale s a' b') :
    CongruentAtScale (r * s) (a * a') (b * b') := by
  refine ⟨norm_mul_le_of_le h.norm_le h'.norm_le, ?_⟩
  rw [show a * a' - b * b' = (a - b) * a' + b * (a' - b') by ring]
  refine norm_add_lt_of_both_lt ?_ ?_
  · grw [norm_mul, h'.symm.norm_le]
    exact mul_lt_mul_of_pos_right h.norm_sub_lt h'.pos
  · grw [norm_mul, h.norm_le]
    exact mul_lt_mul_of_pos_left h'.norm_sub_lt h.pos

theorem pow (h : CongruentAtScale r a b) (n : ℕ) : CongruentAtScale (r ^ n) (a ^ n) (b ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- Multiplying a congruence at scale `r` by `z` gives one at every positive scale `s ≥ ‖z‖ * r`. -/
theorem const_mul (h : CongruentAtScale r a b) {z : Ω} (pos : 0 < s) (le : ‖z‖ * r ≤ s) :
    CongruentAtScale s (z * a) (z * b) := by
  simpa [h.pos.ne'] using (refl (div_pos pos h.pos) ((le_div_iff₀ h.pos).2 le)).mul h

variable [Fact (‖(2 : Ω)‖ < 1)]

/-- If `‖2‖ < 1`, a congruence at scale `r` persists when `2 z` with `‖z‖ ≤ r` is added to one
side. -/
theorem add_two_mul (h : CongruentAtScale r a b) {z : Ω} (le : ‖z‖ ≤ r) :
    CongruentAtScale r (a + 2 * z) b :=
  ⟨h.norm_le,
    add_sub_right_comm a _ b ▸ norm_add_lt_of_both_lt h.norm_sub_lt (norm_two_mul_lt h.pos le)⟩

/-- If `‖2‖ < 1`, a congruence persists when the sign of one side is changed. -/
theorem neg (h : CongruentAtScale r a b) : CongruentAtScale r (-a) b := by
  simpa [two_mul] using h.add_two_mul (z := -a) (by simpa using h.symm.norm_le)

/-- If `‖2‖ < 1`, squaring is additive on congruences: from `a ^ 2 ≡ b` and `a' ^ 2 ≡ b'` at scale
`r` follows `(a + a') ^ 2 ≡ b + b'` at scale `r`. -/
theorem add_sq (h : CongruentAtScale r (a ^ 2) b) (h' : CongruentAtScale r (a' ^ 2) b') :
    CongruentAtScale r ((a + a') ^ 2) (b + b') := by
  have le : ‖a * a'‖ ≤ r := by
    linarith [h.symm.norm_le, h'.symm.norm_le, norm_pow a 2, norm_pow a' 2, norm_mul a a',
      two_mul_le_add_sq ‖a‖ ‖a'‖]
  simpa only [add_sq', mul_assoc] using (h.add h').add_two_mul le

end CongruentAtScale

/-! ### The residue field and odd powers -/

open NormedField (unitBall) in
instance [IsUltrametricDist Ω] [two_lt : Fact (‖(2 : Ω)‖ < 1)] :
    CharP (ResidueField (unitBall Ω)) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero <|
    (map_ofNat _ 2).symm.trans ((NormedField.residue_eq_zero_iff (2 : unitBall Ω)).2 two_lt.out)

/-- If `‖2‖ < 1`, `n` is odd and `‖a - b‖ < ‖b‖`, then `aⁿ - bⁿ` has the norm of `(a - b) bⁿ⁻¹`. -/
theorem norm_pow_sub_pow_of_odd [IsUltrametricDist Ω] [two_lt : Fact (‖(2 : Ω)‖ < 1)] {a b : Ω}
    {n : ℕ} (odd : Odd n) (lt : ‖a - b‖ < ‖b‖) : ‖a ^ n - b ^ n‖ = ‖a - b‖ * ‖b‖ ^ (n - 1) := by
  -- An odd number has norm one. Read the norm as a valuation `v`.
  let v := NormedField.valuation (K := Ω)
  have unit : v n = 1 := (v.map_natCast_eq_one_iff Nat.prime_two two_lt.out).2 odd.not_two_dvd_nat
  have linear : v (a ^ n - b ^ n) = v n * v b ^ (n - 1) * v (a - b) :=
    v.map_pow_sub_pow (by rwa [unit, one_mul])
  rw [unit, one_mul, mul_comm] at linear
  exact congrArg NNReal.toReal linear

end TwoAdic

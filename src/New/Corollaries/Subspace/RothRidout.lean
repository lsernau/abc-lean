import Lib.Approximation.Liouville
import New.Corollaries.Subspace.BoxInequality

/-!
# The effective theorems of Roth and Ridout

This file deduces from the key inequality (`BoxInequality`; the comparison with the classical proof
is in `AuxiliaryParameters`), and so from the Witt vanishing theorem, an explicit lower bound for
the distance from a real algebraic number to a fraction. Let `α` be a real root of `f ∈ ℤ[X]`,
irreducible over `ℚ` of degree `d ≥ 2`, let `T = t + 1 ≥ 1` be an integer, let `r` be a fraction of
denominator at most `y`, and let `b ∣ den r` and `a ∣ num r`, `a > 0` (`a = 1` if `r = 0`).
Main result (`effective_roth_ridout`, at the end): `|α - r| > a b y ^ (-2 - 1 / T)` once `log y` is
at least `rothThreshold d t = 2 ^ (9 · 2 ^ 64 T ^ 4 (⌊log₂ (d T)⌋ + 2) ^ 3)` times
`1 + log L + log rad (a b)`, where `L = f.length` is the sum of the absolute values of the
coefficients and the radical `rad` is the product of the prime divisors. The case `a = b = 1` is
Roth's theorem (`effective_roth`); the parts of `num r` and `den r` at a finite set of primes give
Ridout's (`effective_ridout`).

If the bound fails, then `|f(r)| ≤ a b exp (-(h + J))` for the height `h` of `r`, where `J - h` is
about `(log y) / T`, a large number. This condition (`SmallValue`) is over `ℚ` and does not mention
`α`. Bounds for the forms `X₁ + α X₂, X₂` at the infinite place and `X₁, X₂` at the primes give a
box (`ApproximateRootBox`) of log volume `V = h + J`, in which `(-num r, den r) / (a b)` and
`(1, 0)` have log lengths `-J` and `0`. The gap `J` exceeds `V` plus the lengths by `J - h`. So by
the key inequality `h` is small against `J`. This alone is no contradiction: `y` only bounds
`den r`, so `h` may be far below `log y`. Liouville's inequality for `f(r)` excludes that case, as
it gives `J ≤ (d + 1) h`. Read by `Theorems.roth_effective` and `Theorems.ridout_effective`.
-/

open NumberField Real Matrix Polynomial UniqueFactorizationMonoid

noncomputable section

namespace Subspace

variable {f : ℤ[X]} {X a b : ℕ} {Λ J : ℝ} {r : ℚ}

/-- The logarithmic height of the fraction `r`. -/
local notation "h" => absLogHeight₁ r

/-- The scalar that makes `(-r c, c) = (-num r, den r) / (a b)`. -/
local notation "c" => ((Rat.den r : ℚ) / (a * b))

/-- The basis `(-r c, c)`, `(1, 0)` of `ℚ²`, one column for each vector. -/
local notation "Y" => !![-(r * c), 1; c, 0]

/-! ### A fraction at which `f` is small -/

variable (f a b Λ J r) in
/-- A small value of `f`: `|f(r)| ≤ a b exp (-(h + J))` at a bounded fraction `r` of height `h < J`,
with `a ∣ num r` and `b ∣ den r`. The exponent `2` would be `J = h`. The number `Λ` bounds the
logarithms of all constants. -/
private structure SmallValue : Prop where
  two_le : 2 ≤ f.natDegree
  irreducible : Irreducible (f.map (Int.castRingHom ℚ))
  /-- `Λ` bounds the loss in the geometry of numbers over `ℚ`, which is `8`. -/
  eight_le : 8 ≤ Λ
  /-- `Λ` bounds the logarithms of the coefficients of `f`. -/
  coeff_le : ∀ i, |(f.coeff i : ℝ)| ≤ exp Λ
  /-- The fraction is bounded. -/
  abs_le : |(r : ℝ)| ≤ exp Λ
  /-- `Λ` bounds the logarithm of the product of the primes of `a` and `b`. -/
  primes_le : log (radical (a * b) : ℕ) ≤ Λ
  /-- `a` is positive and at most the height of `r`; for `r ≠ 0` the upper bound follows from
  `dvd_num`. -/
  a_mem : a ∈ Set.Ioc 0 (max r.num.natAbs r.den)
  dvd_num : (a : ℤ) ∣ r.num
  dvd_den : b ∣ r.den
  height_lt : h < J
  /-- The value of `f` at the fraction is small. -/
  value_le : |((aeval r f : ℚ) : ℝ)| ≤ a * b * exp (-(h + J))

/-- A natural number that is at most `max |num r| (den r)` has logarithm at most `h`. -/
private theorem log_le_height {k : ℕ} (le : k ≤ max r.num.natAbs r.den) : log k ≤ h :=
  (log_natCast_le_log_natCast le).trans_eq (mod_cast (absLogHeight₁_ratCast (K := ℚ) r).symm)

private theorem log_den_le : log r.den ≤ h := log_le_height le_sup_right

namespace SmallValue

variable (small : SmallValue f a b Λ J r)
include small

private theorem b_pos : 0 < b := Nat.pos_of_dvd_of_pos small.dvd_den r.pos

/-- Both divisors are at most the height of the fraction. -/
private theorem log_mul_le : log (a * b) ≤ 2 * h := by
  have b_le : b ≤ max r.num.natAbs r.den := (Nat.le_of_dvd r.pos small.dvd_den).trans le_sup_right
  grw [log_mul (mod_cast small.a_mem.1.ne') (mod_cast small.b_pos.ne'),
    log_le_height small.a_mem.2, log_le_height b_le, two_mul]

/-- By Liouville's inequality `1 ≤ den(r) ^ d |f(r)|` we have `J ≤ (d + 1) h`, where `d = deg f`. -/
private theorem le_mul_absLogHeight₁ : J ≤ (f.natDegree + 1) * h := by
  have one_le :=
    calc 1 ≤ (r.den : ℝ) ^ f.natDegree * |((aeval r f : ℚ) : ℝ)| :=
          mod_cast one_le_den_pow_mul_abs_aeval small.irreducible small.two_le r
      _ ≤ exp h ^ f.natDegree * (exp (2 * h) * exp (-(h + J))) := by
          grw [small.value_le, le_exp_of_log_le log_den_le, le_exp_of_log_le small.log_mul_le]
  rw [← exp_nat_mul, ← exp_add, ← exp_add, one_le_exp_iff] at one_le
  linarith

/-- The box (`ApproximateRootBox`) to which the key inequality is applied: bounds, its sides, for
two linear forms at each place, chosen so that a multiple of `(-r, 1)` is very short. The forms are
the rows of `A + α E`, for the unit matrix `A` and a root `α` of `g = f`. There are two frames,
indexed by `Bool`, and `chart w` is the index of the frame used at `w`. The factor `chart.toNat` in
`E` and `β` is `1` for the frame `true` and `0` for `false`, and `h` is the height of `r`.
* At the infinite place (frame `true`, `w.arch = 1`) the forms are `X₁ + α X₂` and `X₂`, the
  approximation `β` to `α` is `r`, and the sides are `1` and `exp (h + J) / (a b)`.
* At a prime `v` (frame `false`, `w.arch = 0`) we have `E = 0`, the forms are `X₁` and `X₂`, and the
  sides are `|1 / b|_v` and `|1 / a|_v`.

The sides at the primes just hold `(-num r, den r) / (a b)`, whose entries have the denominators `b`
and `a`. With the second side at infinity both forms have the ratio of value to side at most
`exp (-J)` on this vector, where the first form is measured by `f(r) X₂` (`forms_mul`). The field
`side` holds the logarithms of the sides, in one formula for all places. The fields after it
are proofs. -/
private def box : ApproximateRootBox ℚ (Fin 2) Bool Λ :=
  have nonneg : 0 ≤ Λ := by linarith [small.eight_le]
  have one_mem := Subring.one_mem_logHouseBall (⊤ : Subring (𝓞 ℚ)) nonneg
  { A _ := 1
    E chart := !![0, chart.toNat; 0, 0]
    g := f.map (Int.castRingHom _)
    β chart := chart.toNat * r
    chart w := w.arch = 1
    side w := ![log⁺ (w.abs (b : ℚ)⁻¹),
      log⁺ (w.abs (a : ℚ)⁻¹) + w.arch * (h + J - log (a * b))]
    irreducible := by
      rw [Polynomial.map_map, RingHom.ext_int (.comp _ _) (Int.castRingHom ℚ)]
      exact small.irreducible
    det_ne := by simp
    det_eq := by simp [det_fin_two]
    A_mem := by simp [Fin.forall_fin_two, Subring.zero_mem_logHouseBall, one_mem]
    E_mem := by simp [Fin.forall_fin_two, Subring.zero_mem_logHouseBall, one_mem]
    coeff_mem i := ⟨trivial, by simpa using small.coeff_le i⟩
    abs_le := Place.rec (by simpa using small.abs_le) (by simp)
    side_nonneg w := Fin.forall_fin_two.2 ⟨posLog_nonneg,
      add_nonneg posLog_nonneg (mul_nonneg (by positivity)
        (by linarith [small.log_mul_le, small.height_lt]))⟩
    field_le := logDegreeRootDiscr_rat.trans_le small.eight_le
    primes_le := by
      -- The sides are `1` at the primes that do not divide `a b`.
      have ne : a * b ≠ 0 := by positivity [small.a_mem.1, small.b_pos]
      refine ⟨_, finite_setOf_p_dvd ne, small.primes_le.trans' ?_, fun v hv ↦ ?_⟩
      · exact truncatedCount_le_log_of_p_dvd radical_ne_zero fun v ↦
          (dvd_radical_iff_of_irreducible v.prime_p ne).2
      · simp [posLog_def, Place.log_abs_finite, v.ord_natCast_of_not_dvd,
          not_or.1 (v.prime_p.dvd_mul.not.1 hv)] }

/-- The log volume of the box, the mean over the places of the logarithm of the product of its
sides, is `h + J`: the primes contribute the heights of `1 / a` and `1 / b`. -/
private theorem logSize_box : logSize small.box.side = h + J := by
  have mean_eq (n : ℕ) : placeAverage (fun w ↦ log⁺ (w.abs (n : ℚ)⁻¹)) = log n := by
    rw [← absLogHeight₁_eq_placeAverage, absLogHeight₁_inv, absLogHeight₁_natCast]
  simp only [logSize, Fin.sum_univ_two, box, cons_val]
  rw [placeAverage_add, mean_eq, mean_eq, placeAverage_arch_mul,
    log_mul (mod_cast small.a_mem.1.ne') (mod_cast small.b_pos.ne')]
  ring

/-- The values of the forms on the basis `Y`, one column for each vector. Of the two Booleans,
`chart` selects the frame and `error` one of the two matrices of `forms`. For `error = false` the
root `α` is replaced by `r`, so at the infinite place (`chart = true`) the first form `X₁ + r X₂`
vanishes on the first vector. For `error = true` the forms are the rows of `f(r) E`, which measure
the error `(α - r) X₂` of this replacement. The only value that can be nonzero is then `f(r) c`, at
the infinite place. -/
private theorem forms_mul (chart error : Bool) :
    small.box.forms (algebraMap _ ℚ) chart (small.box.β chart) error * Y =
      if error then !![if chart then aeval r f * c else 0, 0; 0, 0]
      else !![if chart then 0 else -(r * c), 1; c, 0] := by
  -- Multiply out the four cases. The matrices of the forms are `A + β E = !![1, β; 0, 1]` and
  -- `g(β) E`, where `β = r` and `E = !![0, 1; 0, 0]` at infinity, and `β = 0` and `E = 0` at
  -- primes.
  have value : small.box.g.eval₂ (algebraMap _ ℚ) r = aeval r f := by
    rw [box, eval₂_map, aeval_def, RingHom.ext_int (.comp ..)]
  cases chart <;> cases error <;>
    simp [← value, box, ApproximateRootBox.forms, ← Matrix.ext_iff, Fin.forall_fin_two,
      Matrix.mul_apply]

/-- The vector `(-num r, den r) / (a b)` lies in the box dilated at infinity by `exp (-J)`, and
`(1, 0)` lies in the box itself. -/
private theorem isShort : small.box.IsShort ![-J, 0] Y := by
  -- At each place, row `i` of the matrices in `forms_mul` must be bounded by side `i` of the box.
  -- Two entries of the first column need a proof. The others are `0` or `1`, and all sides are at
  -- least `1`.
  have a_pos := small.a_mem.1
  have b_pos := small.b_pos
  rintro (w | v)
  · -- At the infinite place the entries are the error `f(r) c` and `c`.
    have chart : small.box.chart (.infinite w) = true := by simp [box]
    have sides : small.box.side (.infinite w) = ![0, h + J - log (a * b)] := by
      simp [box, posLog_eq_zero_iff, Nat.cast_inv_le_one]
    have c_le : |((c : ℚ) : ℝ)| ≤ exp h / (a * b) := by
      grw [← le_exp_of_log_le log_den_le]
      simp [abs_div]
    have top_le : |((aeval r f : ℚ) : ℝ)| * |((c : ℚ) : ℝ)| ≤ exp (-J) :=
      calc _ ≤ a * b * exp (-(h + J)) * (exp h / (a * b)) := by grw [small.value_le, c_le]
        _ = exp (-(h + J)) * exp h := by field
        _ = exp (-J) := by rw [← exp_add]; ring_nf
    have bottom_le : |((c : ℚ) : ℝ)| ≤ exp (h + J - log (a * b) + -J) :=
      calc _ ≤ exp (h - log (a * b)) := by rwa [exp_sub, exp_log (by positivity)]
        _ = _ := congrArg exp (by ring)
    simpa [forms_mul, chart, sides, Fin.forall_fin_two, exp_nonneg] using And.intro bottom_le top_le
  · -- At a prime the entries `r c` and `c` are integers divided by `b` and by `a`.
    let abs := (Place.finite v).abs
    have chart : small.box.chart (.finite v) = false := by simp [box]
    have sides : small.box.side (.finite v) = ![log⁺ (abs (b : ℚ)⁻¹), log⁺ (abs (a : ℚ)⁻¹)] := by
      simp [box, abs]
    have div_le (m : ℤ) (e : ℕ) : abs (m / e) ≤ exp (log⁺ (abs (e : ℚ)⁻¹)) := by
      grw [div_eq_mul_inv, map_mul, (Place.finite v).abs.intCast_le_pow_arch m, ← le_exp_posLog]
      simp
    obtain ⟨m, num_eq⟩ := small.dvd_num
    obtain ⟨k, den_eq⟩ := small.dvd_den
    have top_eq : r * c = m / b := by
      rw [← mul_div_assoc, r.mul_den_eq_num, num_eq]
      push_cast
      field
    have bottom_eq : c = k / a := by
      push_cast [den_eq]
      field
    have top_le : abs (r * c) ≤ exp (log⁺ (abs (b : ℚ)⁻¹)) := top_eq ▸ div_le m b
    have bottom_le : abs c ≤ exp (log⁺ (abs (a : ℚ)⁻¹)) := bottom_eq ▸ div_le k a
    simpa [forms_mul, chart, sides, Fin.forall_fin_two, exp_nonneg, posLog_nonneg, abs] using
      And.intro top_le bottom_le

/-- The entries of the basis `(-num r, den r) / (a b)`, `(1, 0)` have heights at most `4 h`. -/
private theorem absLogHeight₁_entry_le : ∀ l j, absLogHeight₁ (Y l j) ≤ 4 * h := by
  -- The entries are `-(r c)`, `c`, `1` and `0`; the last two have height zero.
  have nonneg := absLogHeight₁_nonneg r
  have c_le : absLogHeight₁ c ≤ 3 * h :=
    calc absLogHeight₁ c ≤ log r.den + log (a * b) := by
          grw [absLogHeight₁_div_le, ← Nat.cast_mul, absLogHeight₁_natCast,
            absLogHeight₁_natCast, Nat.cast_mul]
      _ ≤ _ := by linarith [log_den_le (r := r), small.log_mul_le]
  suffices absLogHeight₁ (r * c) ≤ 4 * h ∧ absLogHeight₁ c ≤ 4 * h by
    simpa [Fin.forall_fin_two, nonneg]
  constructor <;> linarith [absLogHeight₁_mul_le r c]

/-- Let `|f(r)| ≤ a b exp (-(h + J))` for the height `h` of `r`, with all constants below `exp Λ`.
Then `(d + 1) h < J` for `d = deg f`, if `J / Λ` meets the threshold of the key inequality
(`ApproximateRootBox.height_col_le_of_gap`) and `J - h` is at least the fraction `(4 + 1 / 8) / (X +
1)` of `J`. The box has `2` frames (pairs of forms).
The threshold is that for `2` variables, `2 d` frames of the auxiliary polynomial (modulo `p` each
frame of the box is counted once for every root of `f`) and the margin `1 / X`, `X ≥ 8`. -/
private theorem mul_absLogHeight₁_lt (eight_le : 8 ≤ X)
    (large : heightThreshold 2 (2 * f.natDegree) X 2 * Λ ≤ J)
    (share : (2 * 2 + 1 / 8) * J ≤ (X + 1) * (J - h)) :
    (f.natDegree + 1) * h < J := by
  -- The first vector of the basis `Y` has the slope `-r` and is shorter than the second by `J`. By
  -- the key inequality such a vector has height at most `J / (2 d X)`.
  let t := ![-J, 0]
  have ne_zero : c ≠ 0 := by positivity [small.a_mem.1, small.b_pos]
  have hY : (Y).det ≠ 0 := by simpa [det_fin_two] using ne_zero
  have gap : ∀ b ≠ 0, t 0 + J ≤ t b := by simp [Fin.forall_fin_two, t]
  -- The gap, less the log volume `h + J` and the sum `-J` of the lengths, is `J - h`; so `share`
  -- is the main condition `volume`.
  have excess : J - logSize small.box.side - ∑ j, t j = J - h := by
    simp [t, small.logSize_box, neg_add_eq_sub]
  have volume : (2 * Fintype.card (Fin 2) + 1 / 8) * J ≤
      (X + 1) * (J - logSize small.box.side - ∑ j, t j) := by
    simpa only [excess, Fintype.card_fin, Nat.cast_ofNat] using share
  -- The other conditions say that `J`, which exceeds `h ≥ 0`, bounds all sizes.
  have nonneg := absLogHeight₁_nonneg r
  have height_lt := small.height_lt
  have J_nonneg : 0 ≤ J := by linarith
  have β_le : ∀ chart, absLogHeight₁ (small.box.β chart) ≤ 8 * J := by
    simpa [box] using ⟨J_nonneg, by linarith⟩
  have t_le : ∀ j, |t j| ≤ J := by simp [t, Fin.forall_fin_two, abs_of_nonneg, J_nonneg]
  have Y_le (l j) : absLogHeight₁ (Y l j) ≤ 8 * J :=
    (small.absLogHeight₁_entry_le l j).trans (by linarith)
  have V_le : logSize small.box.side ≤ 2 * J := by linarith [small.logSize_box]
  have frames_le : Fintype.card Bool * small.box.g.natDegree ≤ 2 * f.natDegree := by
    simp [box, natDegree_map_le]
  have key : (2 * f.natDegree : ℕ) * X * absLogHeight ((Y).col 0) ≤ J :=
    small.box.height_col_le_of_gap frames_le hY β_le Y_le small.isShort
      (hd := by simpa using by linarith [small.two_le]) eight_le t_le J_nonneg gap large V_le
      volume
  -- The height of the vector bounds that of its slope, and `d ≥ 1`, `X ≥ 8`.
  have ratio_le : h ≤ absLogHeight ((Y).col 0) := by
    simpa [ne_zero, neg_div] using absLogHeight₁_div_le_absLogHeight ((Y).col 0) 0 1
  have mul_le : 8 * ((f.natDegree + 1) * h) ≤ J :=
    calc _ = (f.natDegree + 1 : ℕ) * (8 : ℕ) * h := by push_cast; ring
      _ ≤ (2 * f.natDegree : ℕ) * X * absLogHeight ((Y).col 0) := by
          gcongr
          linarith [small.two_le]
      _ ≤ J := key
  linarith

end SmallValue

/-! ### A fraction near a root -/

/-- The constant `2 ^ (9 · 2 ^ 64 T ^ 4 (⌊log₂ (d T)⌋ + 2) ^ 3)`, `T = t + 1`, of the effective
theorems of Roth and Ridout for the degree `d` and the exponent `2 + 1 / T`. -/
def rothThreshold (d t : ℕ) : ℕ :=
  2 ^ (9 * 2 ^ 64 * (t + 1) ^ 4 * (Nat.log 2 (d * (t + 1)) + 2) ^ 3)

/-- Let `d ≥ 2` and `T = t + 1`. Then `rothThreshold d t` is at least `16 d T`
times the threshold (`heightThreshold`) that `SmallValue.mul_absLogHeight₁_lt` asks for: `2`
variables, `2 d` frames of the auxiliary polynomial, the margin `1 / (8 T)` and `2` frames of the
box. This is bookkeeping and may be skipped. -/
private theorem mul_heightThreshold_le {d : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    16 * (d * (t + 1)) * heightThreshold 2 (2 * d) (8 * (t + 1)) 2 ≤ rothThreshold d t := by
  -- The threshold and the constant are powers of `2`, so compare exponents. If
  -- `⌊log₂ (d T)⌋ = l + 1`, the data have the binary length `l + 4`, and the factor `l + 6`.
  set T := t + 1
  have hT : 0 < T := t.succ_pos
  obtain ⟨l, hl⟩ : ∃ l : ℕ, Nat.log 2 (d * T) = l + 1 :=
    Nat.exists_eq_add_one.2 (Nat.log_pos one_lt_two (by nlinarith))
  have le_pow : 4 * (d * T + 1) ≤ 2 ^ (l + 4) := by
    have lt_pow := Nat.lt_pow_succ_log_self one_lt_two (d * T)
    rw [hl] at lt_pow
    lia
  have size_le : (max ((2 * d + 1) * 2) (8 * T)).size ≤ l + 4 :=
    Nat.size_le.2 (max_lt (by nlinarith) (by nlinarith))
  have factor_le : 16 * (d * T) ≤ 2 ^ (l + 6) := by lia
  -- The numerals of the threshold are `2 ^ 48 * 60 * 8 ^ 4 = 2 ^ 62 * 15`.
  have numeral_le : l + 6 + 15 * (l + 4) ^ 3 ≤ 36 * (l + 3) ^ 3 := by ring_nf; omega
  have exponent_le : l + 6 + 2 ^ 48 * (5 * (2 + 1) * 2 ^ 2) * (8 * T) ^ 4 * (l + 4) ^ 3 ≤
      9 * 2 ^ 64 * T ^ 4 * (l + 1 + 2) ^ 3 :=
    calc _ ≤ 2 ^ 62 * T ^ 4 * (l + 6 + 15 * (l + 4) ^ 3) := by nlinarith [pow_pos hT 4]
      _ ≤ 2 ^ 62 * T ^ 4 * (36 * (l + 3) ^ 3) := by gcongr
      _ = _ := by ring
  calc _ ≤ 2 ^ (l + 6) * 2 ^ (2 ^ 48 * (5 * (2 + 1) * 2 ^ 2) * (8 * T) ^ 4 * (l + 4) ^ 3) := by
        grw [heightThreshold, size_le, factor_le]
    _ ≤ 2 ^ (9 * 2 ^ 64 * T ^ 4 * (l + 1 + 2) ^ 3) := by grw [← pow_add, exponent_le]
    _ = _ := by rw [rothThreshold, hl]

/-- The multiplicative height of a fraction is `max |r| 1` times its denominator. -/
private theorem exp_height_eq : exp h = max |(r : ℝ)| 1 * r.den := by
  rw [show h = _ from absLogHeight₁_ratCast r, exp_log (by positivity)]
  simp [Rat.cast_def, abs_div, max_mul_of_nonneg]

/-- Let `a ≤ max |num r| (den r)` and `b ∣ den r`. If `den r ≤ y = exp (T η)` with `η ≥ 1`, then
`a b y ^ (-2 - 1 / T) ≤ max |r| 1 / 2`, because `a b ≤ max |r| 1 · y ^ 2`. -/
private theorem mul_exp_le_half {T η : ℝ} (hη : 1 ≤ η) (a_le : a ≤ max r.num.natAbs r.den)
    (dvd_den : b ∣ r.den) (den_le : r.den ≤ exp (T * η)) :
    a * b * exp (-(2 * T + 1) * η) ≤ max |(r : ℝ)| 1 / 2 := by
  have a_le_mul : a ≤ max |(r : ℝ)| 1 * r.den :=
    (le_exp_of_log_le (log_le_height a_le)).trans_eq exp_height_eq
  have b_le : b ≤ r.den := Nat.le_of_dvd r.pos dvd_den
  calc _ ≤ max |(r : ℝ)| 1 * exp (T * η) * exp (T * η) * exp (-(2 * T + 1) * η) := by
        grw [a_le_mul, b_le]
        gcongr
    _ = max |(r : ℝ)| 1 * exp (-η) := by
        simp only [mul_assoc, ← exp_add]
        ring_nf
    _ ≤ _ := by grw [← hη, exp_neg_one_lt_half, mul_one_div]

/-- **Effective theorem of Roth and Ridout.** Let `α` be a real root of `f ∈ ℤ[X]`, irreducible over
`ℚ` of degree `d ≥ 2`, let `L = f.length` be the sum of the absolute values of its
coefficients, and `t ∈ ℕ`. Let `a ∣ num r` and `b ∣ den r`, with `0 < a ≤ max |num r| (den r)`,
which matters only for `r = 0`. If `den r ≤ y` and `log y ≥ C (1 + log L + log rad (a b))`, with
the product `rad` of the prime divisors and `C = rothThreshold d t`, then
`|α - r| > a b y ^ (-2 - 1 / (t + 1))`. -/
theorem effective_roth_ridout (hd : 2 ≤ f.natDegree) (t : ℕ) {α y : ℝ}
    (irreducible : Irreducible (f.map (Int.castRingHom ℚ))) (root : aeval α f = 0)
    (a_mem : a ∈ Set.Ioc 0 (max r.num.natAbs r.den))
    (dvd_num : (a : ℤ) ∣ r.num) (dvd_den : b ∣ r.den) (den_le : r.den ≤ y)
    (large : rothThreshold f.natDegree t * (1 + log f.length + log (radical (a * b) : ℕ)) ≤ log y) :
    a * b * y ^ (-2 - 1 / (t + 1) : ℝ) < |α - r| := by
  -- Otherwise `f(r)` is small. The constants that come from `f` are at most
  -- `(2 L) ^ (2 d + 1) ≤ exp Λ`, and `Θ` is the threshold of the key inequality.
  by_contra! near
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt hd
  have one_le := one_le_length hf
  set L := f.length
  have log_nonneg := log_nonneg one_le
  set d := f.natDegree
  set Θ := heightThreshold 2 (2 * d) (8 * (t + 1)) 2 with hΘ
  have hC : 16 * (d * (t + 1)) * Θ ≤ rothThreshold d t := mul_heightThreshold_le hd t
  generalize rothThreshold d t = C at hC large
  set primes := log (radical (a * b) : ℕ)
  have primes_nonneg : 0 ≤ primes := log_natCast_nonneg _
  have two_le : (2 : ℝ) ≤ d := mod_cast hd
  let Λ := 8 * d * (1 + log L + primes)
  have le_Λ : 8 * (1 + log L + primes) ≤ Λ := by grw [show 8 ≤ 8 * (d : ℝ) by linarith]
  have pow_le : (2 * L) ^ (2 * d + 1) ≤ exp Λ := le_exp_of_log_le <| by
    grw [log_pow, log_mul two_ne_zero (by linarith), log_two_lt_d9]
    push_cast [Λ]
    nlinarith
  have le_exp : 2 * L ≤ exp Λ := (le_self_pow₀ (by linarith) (by lia)).trans pow_le
  -- Write `y = exp ((t + 1) η)`. Then `η / Λ` is at least `2 Θ`, and `Θ ≥ 128`.
  obtain ⟨η, rfl⟩ : ∃ η, y = exp ((t + 1) * η) := ⟨log y / (t + 1), by
    rw [mul_div_cancel₀ _ (by positivity), exp_log (den_le.trans_lt' (mod_cast r.pos))]⟩
  rw [← exp_mul, show (t + 1) * η * (-2 - 1 / (t + 1)) = -(2 * (t + 1) + 1) * η by field] at near
  have eight_le : 8 ≤ 8 * (t + 1) := by omega
  replace large : 2 * (Θ * Λ) ≤ η := by
    refine le_of_mul_le_mul_left ?_ t.cast_add_one_pos
    calc (t + 1) * (2 * (Θ * Λ)) = (16 * (d * (t + 1)) * Θ : ℕ) * (1 + log L + primes) := by
          push_cast [Λ]
          ring
      _ ≤ (t + 1) * η := by grw [hC, large, log_exp]
  have le_Θ : 128 ≤ Θ := by
    grw [hΘ, ← mul_le_heightThreshold le_rfl eight_le, ← eight_le, ← hd]
    norm_num
  have le_η : 256 * Λ ≤ η := by
    grw [← large, ← le_Θ]
    exact le_of_eq (by ring)
  -- The fraction is near `α`. So it is bounded, and `|f(r)|` is at most a constant times `|α - r|`.
  obtain ⟨max_le, aeval_le⟩ : max |(r : ℝ)| 1 ≤ 2 * L ∧
      |aeval (r : ℝ) f| ≤ (2 * L) ^ (2 * d + 1) * |α - r| :=
    max_abs_le_and_abs_aeval_le hf root
      (near.trans (mul_exp_le_half (by linarith) a_mem.2 dvd_den den_le))
  have height_le : h ≤ Λ + (t + 1) * η :=
    exp_le_exp.1 <| by grw [exp_height_eq, max_le, le_exp, den_le, exp_add]
  -- Passing from `y` to the height and from the distance to `f(r)` costs `3 Λ` of the gain `η`.
  let J := h + η - 3 * Λ
  have value_le : |((aeval r f : ℚ) : ℝ)| ≤ a * b * exp (-(h + J)) :=
    calc _ = |aeval (r : ℝ) f| := congrArg abs (aeval_algebraMap_apply ℝ r f).symm
      _ ≤ exp Λ * (a * b * exp (-(2 * (t + 1) + 1) * η)) := by grw [aeval_le, pow_le, near]
      _ ≤ _ := by
          rw [mul_left_comm, ← exp_add]
          gcongr
          linarith
  have small : SmallValue f a b Λ J r :=
    { irreducible, a_mem, dvd_num, dvd_den, value_le
      two_le := hd
      eight_le := by linarith
      coeff_le i := by linarith [f.abs_coeff_le_length i]
      abs_le := (le_max_left ..).trans (max_le.trans le_exp)
      primes_le := by linarith
      height_lt := by linarith }
  -- As `J - h` is nearly `η` and `J ≤ (t + 2) η`, the key inequality applies, against Liouville's.
  have share : (2 * 2 + 1 / 8) * J ≤ ((8 * (t + 1) : ℕ) + 1) * (J - h) := by
    push_cast
    nlinarith [t.cast_nonneg (α := ℝ)]
  have threshold_le : Θ * Λ ≤ J := by linarith [absLogHeight₁_nonneg r]
  exact (small.mul_absLogHeight₁_lt eight_le threshold_le share).not_ge small.le_mul_absLogHeight₁

/-- **Effective theorem of Roth.** The case `a = b = 1` of `effective_roth_ridout`: if `den r ≤ y`
and `log y ≥ C (1 + log L)`, then `|α - r| > 1 / y ^ (2 + 1 / (t + 1))`. -/
theorem effective_roth (hd : 2 ≤ f.natDegree) (t : ℕ) {α y : ℝ}
    (irreducible : Irreducible (f.map (Int.castRingHom ℚ))) (root : aeval α f = 0)
    (den_le : r.den ≤ y) (large : rothThreshold f.natDegree t * (1 + log f.length) ≤ log y) :
    1 / y ^ (2 + 1 / (t + 1) : ℝ) < |α - r| := by
  have bound := effective_roth_ridout (a := 1) (b := 1) hd t irreducible root
    ⟨one_pos, le_max_of_le_right r.pos⟩ (one_dvd _) (one_dvd _) den_le
    (by rwa [mul_one, radical_one, Nat.cast_one, log_one, add_zero])
  rwa [Nat.cast_one, one_mul, one_mul, ← neg_add', rpow_neg (r.den.cast_nonneg.trans den_le),
    ← one_div] at bound

/-- **Effective theorem of Ridout.** Let `S` be a finite set of primes and `r ≠ 0`. If `den r ≤ y`
and `log y ≥ C (1 + log L + ∑ log p)`, then
`|α - r| ∏ |num r|_p |den r|_p > 1 / y ^ (2 + 1 / (t + 1))`, with sum and product over `p ∈ S` and
the other letters as in `effective_roth_ridout`. -/
theorem effective_ridout (hd : 2 ≤ f.natDegree) (t : ℕ) {α y : ℝ}
    (irreducible : Irreducible (f.map (Int.castRingHom ℚ))) (root : aeval α f = 0)
    {S : Finset ℕ} (prime : ∀ p ∈ S, p.Prime) (hr : r ≠ 0) (den_le : r.den ≤ y)
    (large : rothThreshold f.natDegree t * (1 + log f.length + ∑ p ∈ S, log p) ≤ log y) :
    1 / y ^ (2 + 1 / (t + 1) : ℝ) <
      |α - r| * (∏ p ∈ S, padicNorm p r.num * padicNorm p r.den : ℚ) := by
  -- Take for `a` and `b` the `S`-parts of `num r` and `den r`, their largest divisors composed of
  -- primes in `S`. The product of the `p`-adic values is `1 / (a b)`.
  let part (n : ℤ) := ∏ p ∈ S, p ^ padicValInt p n
  have num_ne : r.num ≠ 0 := Rat.num_ne_zero.2 hr
  have prod_eq {x z : ℤ} (hx : x ≠ 0) (hz : z ≠ 0) :
      ((∏ p ∈ S, padicNorm p x * padicNorm p z : ℚ) : ℝ) = (part x * part z : ℝ)⁻¹ := by
    simp [part, Finset.prod_mul_distrib, hx, hz, mul_comm]
  have pos (n) : 0 < part n := Finset.prod_pos fun p hp ↦ pow_pos (prime p hp).pos _
  have dvd (n) : (part n : ℤ) ∣ n := by
    push_cast [part]
    refine Finset.prod_dvd_of_coprime (fun p hp q hq ne ↦ ?_) fun p _ ↦ padicValInt_dvd _
    exact ((Nat.coprime_primes (prime p hp) (prime q hq)).2 ne).isCoprime.pow
  have part_le : part r.num ≤ r.num.natAbs := Int.natAbs_le_of_dvd_ne_zero (dvd _) num_ne
  -- The primes of the two parts lie in `S`.
  have primes_le : log (radical (part r.num * part r.den) : ℕ) ≤ ∑ p ∈ S, log p := by
    simp only [part, ← Finset.prod_mul_distrib, ← pow_add]
    grw [Nat.le_of_dvd (by positivity) radical_prod_dvd, Nat.cast_prod, log_prod (by simp)]
    exact Finset.sum_le_sum fun p hp ↦ log_natCast_le_log_natCast <|
      Nat.le_of_dvd (prime p hp).pos (radical_pow_dvd.trans radical_dvd_self)
  have bound : part r.num * part r.den * y ^ (-2 - 1 / (t + 1) : ℝ) < |α - r| :=
    effective_roth_ridout hd t irreducible root ⟨pos _, le_max_of_le_left part_le⟩ (dvd _)
      (mod_cast dvd r.den) den_le (by grw [primes_le, large])
  rwa [← Int.cast_natCast r.den, prod_eq num_ne (mod_cast r.den_ne_zero),
    lt_mul_inv_iff₀' (by positivity [pos r.num, pos r.den]), one_div,
    ← rpow_neg (r.den.cast_nonneg.trans den_le), neg_add']

end Subspace

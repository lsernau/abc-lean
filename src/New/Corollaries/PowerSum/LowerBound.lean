import Lib.Elimination.Tactic
import Lib.Height.Lehmer
import Lib.NumberField.Place.TorusLocalHeight
import New.Corollaries.Subspace.Main

/-!
# Sums of powers do not cancel

This folder deduces from the effective subspace theorem (`Subspace.Main`, a corollary of the Witt
vanishing theorem) that sums of powers do not cancel. This file is its main
file and is read first. `InjectivePolynomial` applies it to `x ^ n + 3 y ^ n`, and `LargeIndex` to
polynomials in `n` as coefficients; on that rest the zeros (`Recurrence.Zeros`) and the signs
(`Recurrence.Sign`, `Tame`, `Dichotomy`) of recurrence sequences.

Let `K` be a number field of degree `d` and `h` the absolute logarithmic height. Take `r` nonzero
`bᵢ ∈ K`, no `bᵢ / bⱼ` (`i ≠ j`) a root of unity, a vector `a ≠ 0`, the sum `s = ∑ aᵢ bᵢ ^ n`, and
`e ≥ 1`. Let `n ≥ c (1 + h(1 : a) + log |disc K|)`, with `c` explicit in `r`, `d`, `e` and free of
the `bᵢ`. Main results, at the end of the file:
* `s ≠ 0` (`dotProduct_pow_ne_zero`);
* `|s|_v > exp (-ε n) |bₖ ^ n|_v` at all infinite places `v`, if `ε` is at least `(1 + ∑ h(bᵢ)) / e`
  and `aₖ ≠ 0` (`apply_pow_lt_exp_mul_apply_sum`).

With an ineffective bound for `n` such results are known (Evertse; van der Poorten and Schlickewei).
Cancellation in `s` makes the point `(bᵢ ^ n)` a solution of Schmidt's inequality, so the powers
satisfy a linear relation of small height (`exists_relation_pow`); a relation is a case of
cancellation among fewer powers, so by induction there is none. The set `S` of places holds the
primes of the `bᵢ`, so it varies with them. This is harmless: the threshold of the subspace theorem
is linear in `∑_{v ∈ S} log N v / d ≤ 2 ∑ h(bᵢ)`, while the cancellation is `n ε`, and the rate `ε`
is a share of `1 + ∑ h(bᵢ)`.

## Glossary

* `proximityOn S y`: the part of the height of `y` that comes from the places of `S`, often written
  `m_S(y)`.
* *Scale* `τ` (`GrowthScale`): fast growing bounds `τ.dim t ≤ τ t`, indexed by a *level* `t`. A sum,
  a product, or a power with an exponent up to `τ.dim t` raises the level by one, and the tactic
  `small` counts these steps. In this file `τ.dim t` bounds `r`, `τ t` bounds `d` and `e`, and `c`
  is the product of `2 ^ τ (t + 14)` and `τ (t + 7)`. On the scale `slowest.polySameDim (max d e)`
  and for `r ≤ 2 ^ (t + 1)`, this has `τ s = (max d e + 2) ^ 2 ^ (s (s + 1))`; so for fixed `r` the
  logarithm of `c` is polynomial in `d` and `e`.
* `WittVanishing.HasSmallInterpolants K`: a hypothesis of the subspace theorem on the integers of
  `K`. Every number field has an instance (`New.WittVanishing.Range`), so no result here is
  conditional.

The remaining words are used only in `LargeIndex` and `Recurrence`.

* *Small* power sum `∑ Qᵢ(m) βᵢ ^ m` (`IsSmallPowerSum`): real, no `βᵢ / βⱼ` (`i ≠ j`) a root of
  unity, with bounded order and data of bounded degree and height; its value is not bounded.
* *Class* (`IsClassForm`): a subsequence `m ↦ u (L m + r)` of an integer recurrence sequence `u`,
  written as `∑ Qᵢ(m) βᵢ ^ m` with polynomials `Qᵢ`.
* *Dominant part* `D(x, m)`: the real part of `∑ Qᵢ(x) βᵢ ^ m` over the `βᵢ` of largest modulus.
* *Tame* class (`IsTameClass`, see `Tame`): one of the kinds whose sign can be decided.
* `zeroThreshold`: an explicit index past which the zeros of a recurrence sequence are periodic.
-/

open NumberField Module Real Finset Subspace

namespace PowerSum

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {t n : ℕ} {a b x : ι → K} {k : ι}
  {S : Finset (Place K)} {A ε : ℝ} {τ : GrowthScale}

/-!
### Linear combinations of units

The subspace theorem is used in the following form (`FormSystem.exists_hyperplane`). At each place
`w` of a finite set take `r` independent linear forms `L_{w,i}` in `r` variables (a `FormSystem`).
The *proximity* of `x` to the hyperplane `L_{w,i} = 0` is `log⁺ (‖x‖_w / |L_{w,i} x|_w)`. Sum all
proximities with the weights `[K_w : ℚ_p] / [K : ℚ]` of the places (`placeAverage`); this is the
`logSize` of `FormSystem.proximity`. If it is at least `(r + ε) h(x)`, and also at least an explicit
threshold, then `x` satisfies a linear relation whose height is bounded in terms of `r` and the
heights of the forms. For a vector, `h(x)` is the projective height and `h(1 : x)` the affine one.
-/

section Units

/-- The *proximity function* `m_S(y)`: the sum of the `log⁺ |y|_w` over `w ∈ S`, with the weights
`[K_w : ℚ_p] / [K : ℚ]` of the height. For the quotient `y` of a term by a sum it measures the
cancellation. (If the sum is zero, then `y = 0` in Mathlib and `m_S(y) = 0`.) -/
noncomputable def proximityOn (S : Finset (Place K)) (y : K) : ℝ :=
  placeAverage (Set.indicator S fun w ↦ log⁺ (w.abs y))

theorem proximityOn_nonneg (y : K) : 0 ≤ proximityOn S y :=
  placeAverage_nonneg (Set.indicator_nonneg fun _ _ ↦ posLog_nonneg)

/-- The proximity function on a set that holds all places with `|y|_w > 1` is the height. -/
theorem proximityOn_eq_absLogHeight₁ {y : K} (le : ∀ w ∉ S, w.abs y ≤ 1) :
    proximityOn S y = absLogHeight₁ y := by
  rw [proximityOn, absLogHeight₁_eq_placeAverage, Set.indicator_eq_self.2]
  exact Function.support_subset_iff'.2 fun w hw ↦ by simpa [posLog_eq_zero_iff] using le w hw

/-- Each place has weight at least `1 / [K : ℚ]` in the proximity function. -/
theorem log_le_finrank_mul_proximityOn {w : Place K} (hw : w ∈ S) (y : K) :
    log (w.abs y) ≤ finrank ℚ K * proximityOn S y := by
  grw [proximityOn, ← le_finrank_mul_placeAverage (Set.indicator_nonneg fun _ _ ↦ posLog_nonneg) w]
  simp [hw, posLog_apply]

variable [DecidableEq ι]

variable (S x) in
open Classical in
/-- The two frames to which the subspace theorem is applied at the places of `S`: the coordinates
`Xᵢ`, and the same with `∑ aᵢ Xᵢ` in place of `Xₖ`, of determinant `aₖ ≠ 0`. The second is used
wherever the sum cancels, that is, has a nonzero value at `x` smaller than that of `Xₖ`. -/
noncomputable def sumSystem (ha : a k ≠ 0) : FormSystem K ι Bool where
  frame replace := if replace then .updateRow 1 k a else 1
  independent replace := Matrix.linearIndependent_rows_of_det_ne_zero <| by
    cases replace <;> simp [← Matrix.cramer_transpose_apply, ha]
  places := S
  chart w := 1 < w.abs (x k / a ⬝ᵥ x)

/-- The forms in the two frames of `sumSystem`. -/
theorem frame_sumSystem (ha : a k ≠ 0) (replace : Bool) (i : ι) :
    (sumSystem x S ha).frame replace i = if replace ∧ i = k then a else Pi.single i 1 := by
  ext j
  cases replace <;> simp [sumSystem, Matrix.updateRow_apply, Matrix.one_eq_pi_single, ite_apply]

/-- Let the `r` numbers `xᵢ` have absolute value `1` outside `S`, let `aₖ ≠ 0` and
`s = ∑ aᵢ xᵢ`. For the forms `L` of `sumSystem`, the proximities `log⁺ (‖x‖_w / |L_{w,i} x|_w)`,
summed over `i` and `w ∈ S` with the weights of the product formula, are at least
`r h(x) + m_S(xₖ / s)`, where `m_S = proximityOn S`. -/
theorem le_logSize_proximity (ha : a k ≠ 0) (unit : ∀ w ∉ S, ∀ i, w.abs (x i) = 1) :
    Fintype.card ι * absLogHeight x + proximityOn S (x k / a ⬝ᵥ x) ≤
      Subspace.logSize ((sumSystem x S ha).proximity x) := by
  -- Only the `k`-th form may differ from the coordinate. Its size is `min |s| |xₖ|` if `s ≠ 0`, so
  -- the product of the values is smaller than that of the `xᵢ` by `log⁺ |xₖ / s|`.
  let L := sumSystem x S ha
  have gain (w : Place K) : log⁺ (w.abs (x k / a ⬝ᵥ x)) =
      ∑ i, log (w.abs (x i)) - ∑ i, log (w.abs (L.value x w i)) := by
    have coordinate (i) (other : i ≠ k) : L.value x w i = x i := by
      simp [L, FormSystem.value, frame_sumSystem, other]
    rw [← sum_sub_distrib, Fintype.sum_eq_single k (by simp +contextual [coordinate]),
      FormSystem.value, frame_sumSystem]
    obtain lt | le := lt_or_ge 1 (w.abs (x k) / w.abs (a ⬝ᵥ x))
    · -- The form is the sum.
      obtain ⟨hx, ne⟩ := div_ne_zero_iff.1 (one_pos.trans lt).ne'
      simp [L, sumSystem, lt, log_div hx ne, posLog_eq_log (lt.le.trans (le_abs_self _))]
    · -- The form is `Xₖ`, and there is no gain.
      simp [L, sumSystem, le, le.not_gt, posLog_eq_zero_iff, abs_div]
  -- Add up the proximities at one place: this is the local form of the bound.
  have local_le (w : Place K) :
      Fintype.card ι * log (⨆ l, w.abs (x l)) - ∑ i, log (w.abs (x i)) +
        Set.indicator S (fun w ↦ log⁺ (w.abs (x k / a ⬝ᵥ x))) w ≤ ∑ i, L.proximity x w i := by
    by_cases hw : w ∈ S
    · grw [Set.indicator_of_mem (mem_coe.2 hw), gain, ← L.le_proximity x hw]
      simp
    · -- Outside `S` all terms vanish.
      have := Nonempty.intro k
      simp [L, sumSystem, FormSystem.proximity, hw, unit w hw]
  -- Average. By the product formula the `log |xᵢ|` contribute nothing.
  rw [Subspace.logSize, ← placeAverage_sum]
  grw [← placeAverage_mono local_le, placeAverage_add, placeAverage_sub,
    placeAverage_const_mul, placeAverage_sum]
  simp [absLogHeight_eq_placeAverage, proximityOn]

end Units

/-!
### Linear combinations of powers

From here on the degree of `K` is at most `τ t`, and `n ≥ 2 ^ τ (t + 14) A`, where `A` exceeds
`log |disc K|` and the heights of the coefficients. This bound is free of the `bᵢ`, since a nonzero
number that is not a root of unity has height at least `1 / τ (t + 6)` (the height gap).

To recover the statements of the head, take a scale and a level with `r ≤ τ.dim t` and `d, e ≤ τ t`,
and put `A = τ (t + 7) (1 + h(1 : a) + log |disc K|)`. Then `large` reads
`n ≥ c (1 + h(1 : a) + log |disc K|)` with `c = 2 ^ τ (t + 14) τ (t + 7)`. For `r = 2` one may take
`t = 0` and `τ s = (max d e + 2) ^ 2 ^ (s (s + 1))`. Letters differ from `Subspace.Main`: its number
`n` of variables is `r` here, and its `t` in the exponent `n + 1 / (t + 1)` is `τ (t + 7)`.
-/

/-- The places where nonzero numbers `bᵢ` are not all units. A finite set `S` holds the infinite
places and the zeros and poles of the `bᵢ`, and `∑ log N(v) / [K : ℚ]` over its primes is at most
`2 ∑ h(bᵢ)`. -/
theorem exists_places (hb : ∀ i, b i ≠ 0) : ∃ S : Finset (Place K), (∀ v, .infinite v ∈ S) ∧
    (∀ w ∉ S, ∀ i, w.abs (b i) = 1) ∧
      truncatedCount {v | .finite v ∈ S} ≤ 2 * ∑ i, absLogHeight₁ (b i) := by
  -- Outside a set `T` of primes of small count all orders vanish. Add the infinite places to `T`.
  classical
  obtain ⟨T, finite, count_le, ord_lt⟩ := exists_truncatedCount_le_natAbs_ord_lt b one_pos
  let S : Finset (Place K) := univ.image .infinite ∪ finite.toFinset.image .finite
  refine ⟨S, by simp [S], fun w hw i ↦ ?_, by simpa [S] using count_le⟩
  cases w with
  | infinite v => simp [S] at hw
  | finite v =>
    -- As `v ∉ T`, the order of `bᵢ` at `v` is zero.
    simpa [Place.abs_finite_eq_one_iff, v.valuation_eq_exp_neg_ord (hb i)] using
      ord_lt v (by simpa [S] using hw) i

/-- The constant of the subspace theorem for `r` variables, degree `d` and the exponent
`r + 1 / (τ (t + 7) + 1)`. The level `t + 7` leaves room for the weight `1 / d` of a single place
and for the height gap. The binary logarithm of the constant is at most a power with the exponent
`3 r + 37`, times a polynomial in the data. -/
theorem subspaceThreshold_le {r d : ℕ} (hr : r ≤ τ.dim t) (hd : d ≤ τ t) :
    subspaceThreshold r 2 d (τ (t + 7)) ≤ 2 ^ τ (t + 13) := by
  -- The exponent is a sum of dimensions, so it is a dimension.
  have exponent_le : 3 * r + 37 ≤ τ.dim (t + 8) := by
    rw [show 3 * r = r + r + r by ring]
    small
  -- Compare the binary logarithms. After `log₂ x ≤ x`, the left one is the product of
  -- `(16 (r + 3)) ^ τ.dim (t + 8) ≤ τ (t + 9)` and a polynomial in `d` and `τ (t + 7)`.
  grw [subspaceThreshold, Nat.log_le_self, exponent_le]
  exact Nat.pow_le_pow_right two_pos (by small)

variable [WittVanishing.HasSmallInterpolants K] (degree_le : finrank ℚ K ≤ τ t)
  (discr_le : log |(discr K : ℝ)| ≤ A) (large : 2 ^ τ (t + 14) * A ≤ n)
  (card_le : Fintype.card ι ≤ τ.dim t)
include degree_le discr_le large card_le

/-- **Cancellation in a sum of powers gives a relation.** The bounds `τ.dim t ≤ τ t` are terms of a
scale of fast growing sequences (`GrowthScale`). Let there be at most `τ.dim t` numbers
`bᵢ` in a field of degree at most `τ t`, let `A` bound `1 + h(1 : a)` and `log |disc K|`, and let
`n ≥ 2 ^ τ (t + 14) A`. Let the `bᵢ` be units outside a set `S` of places as in `exists_places`, let
`aₖ ≠ 0` and `s = ∑ aᵢ bᵢ ^ n`. Suppose that `s` cancels: `m_S(bₖ ^ n / s)` is at least
`n (1 + ∑ h(bᵢ)) / τ (t + 7)`. Then `∑ zᵢ bᵢ ^ n = 0` for some `z ≠ 0` with
`1 + h(z) ≤ τ (t + 5) (1 + h(1 : a))`. -/
theorem exists_relation_pow (unit : ∀ w ∉ S, ∀ i, w.abs (b i) = 1)
    (primes_le : truncatedCount {v | .finite v ∈ S} ≤ 2 * ∑ i, absLogHeight₁ (b i))
    (a_le : 1 + affineAbsLogHeight a ≤ A) (ha : a k ≠ 0)
    (cancels : n * (1 + ∑ i, absLogHeight₁ (b i)) ≤
      τ (t + 7) * proximityOn S (b k ^ n / a ⬝ᵥ b ^ n)) :
    ∃ z ≠ 0, z ⬝ᵥ b ^ n = 0 ∧ 1 + absLogHeight z ≤ τ (t + 5) * (1 + affineAbsLogHeight a) := by
  -- Apply the subspace theorem to the forms `L` of `sumSystem`. It needs the point to be near
  -- (`near`) and the proximity to be large (`threshold`); both follow from the cancellation `Λ`.
  classical
  let L := sumSystem (b ^ n) S ha
  -- Each form is `a` or a coordinate form, so its coefficients are among `0`, `1` and the `aᵢ`.
  have form_le (c i) : affineAbsLogHeight (L.frame c i) ≤ affineAbsLogHeight a :=
    absLogHeight_le_of_range_subset <| by
    rw [frame_sumSystem]
    split_ifs <;> simp [Option.forall, Option.exists, Pi.single_apply, ← or_assoc, em']
  -- The total proximity `M` exceeds `r h(b ^ n)` by `Λ`.
  set r := Fintype.card ι
  set e := τ (t + 7)
  set Λ := proximityOn S (b k ^ n / a ⬝ᵥ b ^ n)
  set M := Subspace.logSize (L.proximity (b ^ n))
  have le_total : r * absLogHeight (b ^ n) + Λ ≤ M :=
    le_logSize_proximity ha (by simp +contextual [unit])
  -- The height of the powers is at most `n B`, so `Λ` is a share of it.
  set B := ∑ i, absLogHeight₁ (b i)
  have B_nonneg : 0 ≤ B := sum_absLogHeight₁_nonneg b
  have height_le : absLogHeight (b ^ n) ≤ (e + 1) * Λ :=
    calc absLogHeight (b ^ n) = n * absLogHeight b := absLogHeight_pow b n
      _ ≤ n * B := by grw [absLogHeight_le_affineAbsLogHeight, affineAbsLogHeight_le_sum]
      _ ≤ e * Λ := by linarith [cancels]
      _ ≤ (e + 1) * Λ := by linarith [(proximityOn_nonneg .. : 0 ≤ Λ)]
  have share : absLogHeight (b ^ n) / (e + 1) ≤ Λ := (div_le_iff₀' e.cast_add_one_pos).2 height_le
  have near : (r + 1 / (e + 1)) * absLogHeight (b ^ n) ≤ M := by
    grw [← le_total, add_mul, one_div_mul_eq_div, share]
  -- The threshold is `c E`. The data `E` are at most `2 A (1 + B)`, and `n` is large against `A`.
  have a_nonneg := affineAbsLogHeight_nonneg a
  let c := subspaceThreshold r 2 (finrank ℚ K) e
  let E := 1 + affineAbsLogHeight a + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ S}
  have c_le : (c * (2 * e) : ℝ) ≤ 2 ^ τ (t + 14) :=
    mod_cast by small [subspaceThreshold_le card_le degree_le]
  have E_le : E ≤ 2 * A * (1 + B) :=
    calc E ≤ A + A + 2 * B := add_le_add_three a_le discr_le primes_le
      _ ≤ 2 * A * (1 + B) := by nlinarith
  have threshold : c * E ≤ M := by
    refine le_of_mul_le_mul_left ?_ (τ.cast_pos (t + 7))
    calc e * (c * E) ≤ c * (2 * e) * A * (1 + B) := by grw [E_le]; linarith
      _ ≤ 2 ^ τ (t + 14) * A * (1 + B) := by grw [c_le]; linarith
      _ ≤ n * (1 + B) := by grw [large]
      _ ≤ e * Λ := cancels
      _ ≤ e * M := by grw [← le_total, ← absLogHeight_nonneg, mul_zero, zero_add]
  have := Nonempty.intro k
  have frames_le : Fintype.card Bool ≤ 2 ^ r := Nat.le_self_pow Fintype.card_ne_zero 2
  obtain ⟨z, hz, relation, z_le⟩ : ∃ z ≠ 0, z ⬝ᵥ b ^ n = 0 ∧
      absLogHeight z ≤ 4 ^ r * (r + 1) ^ 2 * (1 + affineAbsLogHeight a) :=
    L.exists_hyperplane e frames_le form_le threshold near
  refine ⟨z, hz, relation, ?_⟩
  calc 1 + absLogHeight z ≤ (4 ^ r * (r + 1) ^ 2 + 1) * (1 + affineAbsLogHeight a) := by linarith
    _ ≤ τ (t + 5) * (1 + affineAbsLogHeight a) := by
      gcongr
      small

variable (hb : ∀ i, b i ≠ 0)
include hb

/-- **A sum of powers equal to `-1` gives a relation.** Let `∑ aᵢ bᵢ ^ n = -1`, with no `aᵢ` or `bᵢ`
zero and no `bᵢ` a root of unity. Let the scale `τ`, the number of terms, the degree, `A` and `n` be
as in `exists_relation_pow`. Then `∑ zᵢ bᵢ ^ n = 0` for some `z ≠ 0` with
`1 + h(z) ≤ τ (t + 5) (1 + h(1 : a))`. Take `bₖ` of largest height. As the sum `s` is `-1`, all
poles of `bₖ ^ n` cancel, those at primes too: `m_S(bₖ ^ n / s) = n h(bₖ)`. By the height gap
`h(bₖ)` is a share of `1 + ∑ h(bᵢ)`. -/
theorem exists_relation_pow_of_eq_neg_one (a_le : 1 + affineAbsLogHeight a ≤ A) (ha : ∀ i, a i ≠ 0)
    (infinite : ∀ i, ¬IsOfFinOrder (b i)) (eq : a ⬝ᵥ b ^ n = -1) :
    ∃ z ≠ 0, z ⬝ᵥ b ^ n = 0 ∧ 1 + absLogHeight z ≤ τ (t + 5) * (1 + affineAbsLogHeight a) := by
  -- The poles of the power of largest height cancel, and they make up its height.
  have ne : a ⬝ᵥ b ^ n ≠ 0 := by simp [eq]
  obtain ⟨k, -, largest⟩ := exists_max_image _ (absLogHeight₁ <| b ·) (nonempty_of_sum_ne_zero ne)
  have nonneg := absLogHeight₁_nonneg (b k)
  have gap : 1 ≤ τ (t + 6) * absLogHeight₁ (b k) :=
    (one_le_mul_absLogHeight₁ (hb k) (infinite k)).trans (by gcongr; small)
  have rate := calc 1 + ∑ i, absLogHeight₁ (b i)
    _ ≤ (τ (t + 6) + Fintype.card ι) * absLogHeight₁ (b k) := by
      grw [add_mul, ← gap, sum_le_card_nsmul _ _ _ largest, card_univ, nsmul_eq_mul]
    _ ≤ τ (t + 7) * absLogHeight₁ (b k) := by
      gcongr
      small
  obtain ⟨S, -, unit, primes_le⟩ := exists_places hb
  refine exists_relation_pow degree_le discr_le large card_le unit primes_le a_le (ha k) ?_
  calc _ ≤ τ (t + 7) * (n * absLogHeight₁ (b k)) := by grw [rate, mul_left_comm]
    _ = τ (t + 7) * absLogHeight₁ (b k ^ n / a ⬝ᵥ b ^ n) := by
      simp [eq, div_neg, absLogHeight₁_pow]
    _ = _ := by rw [proximityOn_eq_absLogHeight₁ (by simp +contextual [eq, unit])]

variable (nondegenerate : ∀ i j, IsOfFinOrder (b i / b j) → i = j)
include nondegenerate

/-- **Large powers are independent.** Let there be `r ≤ τ.dim t` nonzero bases in a field of degree
at most `τ t`, with no ratio `bᵢ / bⱼ`, `i ≠ j`, a root of unity. Let `a ≠ 0`, let `A` bound
`τ (t + 5) ^ r (1 + h(a))` and `log |disc K|`, and let `n ≥ 2 ^ τ (t + 14) A`. Then
`∑ aᵢ bᵢ ^ n ≠ 0`. The proof inducts on `r`: drop the zero terms of a relation and divide by one
term, so that the others add up to `-1`; they then satisfy a relation with fewer terms, and `1 + h`
has grown by a factor at most `τ (t + 5)`. -/
theorem dotProduct_pow_ne_zero (ha : a ≠ 0)
    (a_le : τ (t + 5) ^ Fintype.card ι * (1 + absLogHeight a) ≤ A) : a ⬝ᵥ b ^ n ≠ 0 := by
  classical
  induction card_eq : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ r ih
  -- Divide a relation by one of its terms. The other nonzero terms add up to `-1`.
  intro relation
  obtain ⟨j, hj : a j ≠ 0⟩ := Function.ne_iff.1 ha
  let others := {i ∈ univ.erase j | a i ≠ 0}
  let c (i : others) := a i / a j
  let β (i : others) := b i / b j
  have fewer : Fintype.card others < r :=
    card_eq ▸ Fintype.card_subtype_lt (x := j) (by simp [others])
  have rest : ∑ i ∈ others, a i * b i ^ n = -(a j * b j ^ n) := by
    rw [sum_filter_of_ne fun _ _ ↦ left_ne_zero_of_mul, sum_erase_eq_sub (mem_univ j)]
    simpa [dotProduct] using relation
  have sum_eq : c ⬝ᵥ β ^ n = -1 := by
    rw [← sum_coe_sort] at rest
    simp only [dotProduct, c, β, Pi.pow_apply, div_pow, div_mul_div_comm, ← sum_div, rest]
    simp [hj, hb]
  -- So the powers of the `β i`, which are not roots of unity, satisfy a shorter relation `z`.
  have a_nonneg := absLogHeight_nonneg a
  have β_ne (i) : β i ≠ 0 := div_ne_zero (hb i) (hb j)
  have c_le : affineAbsLogHeight c ≤ absLogHeight a := affineAbsLogHeight_div_le_absLogHeight a _ j
  obtain ⟨z, hz, shorter : z ⬝ᵥ β ^ n = 0, z_le : 1 + absLogHeight z ≤ τ (t + 5) * (1 + _)⟩ :=
    exists_relation_pow_of_eq_neg_one degree_le discr_le large (card_le := by omega) β_ne
      (a_le := by grw [c_le, ← a_le, ← one_le_pow₀ (τ.one_le_cast _), one_mul]) (ha := by grind)
      (infinite := fun i ↦ mt (nondegenerate i j) (by grind)) sum_eq
  -- Its height has used up one factor `τ (t + 5)`, and `β i / β k = b i / b k`. So the induction
  -- hypothesis excludes it.
  have room : τ (t + 5) ^ Fintype.card others * (1 + absLogHeight z) ≤ A := by
    grw [z_le, c_le, ← mul_assoc, ← pow_succ, pow_le_pow_right₀ (τ.one_le_cast _) fewer,
      ← card_eq, a_le]
  have β_nondegenerate (i k) (finite : IsOfFinOrder (β i / β k)) : i = k :=
    Subtype.ext (nondegenerate i k (by rwa [div_div_div_cancel_right₀ (hb j)] at finite))
  exact ih _ fewer (by omega) β_ne β_nondegenerate hz room rfl shorter

/-- **Lower bound for power sums.** Let there be at most `τ.dim t` nonzero bases in a field of
degree at most `τ t`, with no ratio `bᵢ / bⱼ`, `i ≠ j`, a root of unity. Let `A` bound
`τ (t + 7) (1 + h(1 : a))` and `log |disc K|`, let `n ≥ 2 ^ τ (t + 14) A` and
`1 + ∑ h(bᵢ) ≤ τ t · ε`. If `aₖ ≠ 0`, then `|bₖ ^ n|_v < exp (n ε) |∑ aᵢ bᵢ ^ n|_v` at every
infinite place `v`. Here `τ.dim t ≤ τ t` are fast growing bounds (`GrowthScale`), whose shifts come
from `exists_relation_pow`, and `h(1 : a)` is the affine height. -/
theorem apply_pow_lt_exp_mul_apply_sum (a_le : τ (t + 7) * (1 + affineAbsLogHeight a) ≤ A)
    (b_le : 1 + ∑ i, absLogHeight₁ (b i) ≤ τ t * ε) (v : InfinitePlace K) (hk : a k ≠ 0) :
    v (b k ^ n) < exp (n * ε) * v (a ⬝ᵥ b ^ n) := by
  -- The powers satisfy no relation of height near that of `a`. In particular the sum is not zero.
  have a_nonneg := affineAbsLogHeight_nonneg a
  have independent {z : ι → K} (hz : z ≠ 0)
      (z_le : 1 + absLogHeight z ≤ τ (t + 5) * (1 + affineAbsLogHeight a)) : z ⬝ᵥ b ^ n ≠ 0 :=
    dotProduct_pow_ne_zero degree_le discr_le large card_le hb nondegenerate hz <| by
      grw [z_le, ← mul_assoc, ← a_le]
      gcongr
      small
  have ne : a ⬝ᵥ b ^ n ≠ 0 := independent (Function.ne_iff.2 ⟨k, hk⟩)
    (by grw [absLogHeight_le_affineAbsLogHeight, ← τ.one_le_cast, one_mul])
  -- If the bound fails, the sum is small at the place `v`.
  by_contra! le
  obtain ⟨S, infinite, unit, primes_le⟩ := exists_places hb
  let Λ := proximityOn S (b k ^ n / a ⬝ᵥ b ^ n)
  have at_place := calc n * ε
    _ ≤ log (v (b k ^ n / a ⬝ᵥ b ^ n)) := by
      rwa [le_log_iff_exp_le (v.pos_iff.2 (by simp [ne, hb])), map_div₀,
        le_div_iff₀ (v.pos_iff.2 ne)]
    _ ≤ finrank ℚ K * Λ := log_le_finrank_mul_proximityOn (infinite v) _
  -- So it cancels, and the powers have a relation `z` after all.
  have Λ_nonneg : 0 ≤ Λ := proximityOn_nonneg ..
  have cancels := calc n * (1 + ∑ i, absLogHeight₁ (b i))
    _ ≤ τ t * (n * ε) := by grw [b_le, mul_left_comm]
    _ ≤ τ t * finrank ℚ K * Λ := by grw [at_place, mul_assoc]
    _ ≤ τ (t + 7) * Λ := by
      gcongr
      small
  obtain ⟨z, hz, relation : z ⬝ᵥ b ^ n = 0, z_le⟩ :=
    exists_relation_pow degree_le discr_le large card_le unit primes_le
      (a_le := by grw [← a_le, ← τ.one_le_cast, one_mul]) hk cancels
  exact independent hz z_le relation

end PowerSum

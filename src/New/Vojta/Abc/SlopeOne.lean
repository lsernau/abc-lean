import New.Vojta.Abc.WittVanishingOnLine
import New.Vojta.Abc.AuxiliaryPolynomial

/-!
# The abc inequality with slope one on the radical, in all degrees

This is the main file of the folder `Abc`: abc from the Witt vanishing theorem.
Let `x ≠ 0, 1` in a number field `F` of degree `d` have height `h`, and let `rad` be the sum of
`log N(v) / d` over the primes at which `x` reduces to `0`, `1` or `∞`. Then
`h ≤ (1 + ε) rad + C log |D_F| / d + C' (1 + log d) ^ C''`, with explicit constants that depend only
on `ε` (`abc_inequality_slope_one`). The *slope* is the coefficient of `rad`.

In Mason's proof over a function field, `dx` vanishes to order `k - 1` where `x` or `x - 1` vanishes
to order `k`, has a pole of order `k + 1` where `x` has one of order `k`, and has bounded degree; so
`h ≤ rad + O(1)`. Here the Witt coordinates `x₁, …, x_m` modulo a large prime play derivatives. A
count gives a polynomial `P ≠ 0` in them with at most the poles of `dx ^ r` times a polynomial of
degree `2900` (`Abc.AuxiliaryPolynomial`). The Witt vanishing theorem replaces the bound for the
degree (`FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add`, for `dx ^ D x ^ j` with `D = r`, `j =
2900`). Each `dx` gains `h - rad` and the extra degree costs `2900 h`, so `r (h - rad) < 3000 h`
with the errors, once `h` is large against the discriminant
(`SlopeOne.mul_absLogHeight₁_sub_logRadical_lt`; the argument itself is in `WittVanishingOnLine`,
from `clearsPoles` on). The prime `p` is not bounded, but the degrees of `P` and of the eliminant do
not depend on it, so it does not enter the constants. Witt vectors of length `m + 1 =
2 ^ l + 1` allow `r = 512 (l + 3)`, and `ε` is about `3000 / r`. `Theorems.abc_numberField_all_degrees` uses
this result. Over ℚ the larger chart bound in `RationalSlope` reduces the error further.

The folder takes from earlier parts the Witt vanishing theorem
(`Atlas.exists_vanishingChain`), elimination of the higher Witt coordinates
(`WittJet.jet_elimination`) and the count `WittJet.exists_isAuxiliary`. Read `Centre` (with the
glossary), `OrderApproximation` (not needed for `ℚ`), `Abc.AuxiliaryPolynomial`, `Chart`
(coordinates `x = c + U ^ k w` at each place), `WittVanishingOnLine` (the common step), then this
file and `SlopeTwo`, a variant with `2 + ε`. Letters: `h` height, `δ_F` log root discriminant, `D`,
`j` exponents of the form, `m` last Witt coordinate, `c` centre, `U` scale, `|k| ≤ r` its exponent.
-/

open WittJet Real Module NumberField WittVanishing OrderWithModulus

noncomputable section

namespace Abc

namespace SlopeOne

/-- The input of `FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add` for slope one. For `m = 2 ^ l`
and `r = 512 (l + 3)` the count of coefficients gives a polynomial in `x₀, …, x_m` with at most the
poles of `dx ^ r` times a polynomial of degree `2900` (`exists_isAuxiliary_two_pow`). The number `r`
also bounds the exponents `k` of the charts. With `e = 1` the scale `U` itself lies in the modulus
`I` of the subring `R ⊆ 𝓞 F` (`OrderWithModulus`), locally at the prime where it is used. -/
abbrev formBounds (l : ℕ) : FormBounds where
  m := 2 ^ l
  D := 512 * (l + 3)
  j := 2900
  r := 512 * (l + 3)
  e := 1
  e_pos := one_pos
  e_le := by omega

open MvPolynomial Valuation FormBounds in
/-- For every prime `p > r` there is a polynomial `P ≠ 0` in the Witt coordinates whose values are
**bounded like those of the form `dx ^ D x ^ j`** in every chart (`ImitatesDifferential`). The
polynomial of `exists_isAuxiliary_two_pow` has the poles of this form under the substitutions `x = c
+ U ^ k w`, as a polynomial in `U` and `w`. This bounds its values, because for `e = 1` the numbers
that a chart assumes to be integral (`Chart.localInteger`) include `U` and both summands of `w = a +
b`. -/
theorem exists_imitatesDifferential (l p : ℕ) [Fact p.Prime] (hp : (formBounds l).r < p) :
    ∃ P : JetRing 𝔽̄_[p] Unit _, (formBounds l).ImitatesDifferential P := by
  set B := formBounds l
  let K := 𝔽̄_[p]
  obtain ⟨P, ne, hP⟩ := exists_isAuxiliary_two_pow (p := p) (K := K) (m := B.m) (D := B.D)
    (M := B.D + B.j) rfl rfl rfl
  -- The translates `Q c = P(c + x)` have degree at most `D + j`, and `Q 0 = P`.
  let Q (c : Fin 2) := WittJet.translate _ (fun _ ↦ (c.val : WittVector p K)) P
  have degree (c) : Q c ∈ totalWeightLE p K _ ((B.D + B.j) * p ^ B.m) := by
    simpa using mem_totalWeightLE_of_multidegree_le (hP c).degree_le
  have Q_zero : Q 0 = P := by simp [Q, ← Pi.zero_def]
  refine ⟨P, ne, by simpa [Q_zero] using degree 0,
    fun f S _ _ _ v U a w s hs size ↦ ?_⟩
  -- As `e = 1`, the chart has `i = 0`. So `U` and `w = a + (w - a)` have size `s`.
  have integers : f.localInteger a U.val w = ![a, U.val, w - a, w - a] := by
    simp [Chart.localInteger]
  rw [integers] at size
  have hU : v.WittSizeLE K (B.m + 1) s U.val := size 1
  have hw : v.WittSizeLE K (B.m + 1) s w := by simpa using (size 0).add (size 2)
  -- The denominator `U ^ ν` of the chart clears the pole of the translate `P(c + x)`.
  let k (_ : Unit) : ℤ := f.k
  set ν := f.poleExponent B.D B.j
  have k_le (j) : (k j).natAbs ≤ B.r := by grind only [f.k.2, Set.mem_Icc]
  obtain ⟨R, clears⟩ : HasPoleOrderLE p ν k (Q f.c) := by
    by_cases zero : f.k.val = 0
    · -- The scale does not occur, and `ν = 0`.
      simpa [ν, k, Chart.poleExponent, poleOrder, zero] using! hasPoleOrderLE_zero
    have ν_eq : ν = poleOrder B.D B.D (B.D + B.j) k := by
      simp [ν, k, Chart.poleExponent, Nat.one_le_iff_ne_zero, zero]
    exact ν_eq ▸ (hP f.c).pole k fun j ↦ (k_le j).trans_lt hp
  -- The product `U₀ ^ (ν p ^ m) P(c + U ^ k w)` is the value of the polynomial `R` at
  -- `z = (U, w)`.
  let z (o : Option Unit) := o.elim U.val fun _ ↦ w
  have value_eq : WittVector.ghostComponent B.m (U ^ ν).val *
      WittJet.eval K _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P = WittJet.eval K _ z R := by
    simpa [Q, k, eval_translate] using clears U fun _ ↦ w
  -- The degree of `R` is at most `|ν| + (r + 1) (D + j) ≤ X ^ 2`, and `z` has size `s`.
  have R_mem : R ∈ totalWeightLE p K _ (B.bound ^ 2 * p ^ B.m) :=
    clears.mem_totalWeightLE k_le (degree f.c) (B.natAbs_poleExponent_add_le f)
  have value_mem : WittJet.eval K _ z R ∈ v.ball K ((B.bound ^ 2 * p ^ B.m) • s) :=
    eval_mem_nsmul_of_mem_totalWeightLE ball_mono hs (Option.rec hU fun _ ↦ hw) R_mem
  rw [value_eq]
  simpa [mul_right_comm] using value_mem

variable {F : Type} [Field F] [NumberField F] {l : ℕ} (hl : 9 ≤ l)
include hl

/-- **The height exceeds the radical by `O(h / r)`.** Let `r = 512 (l + 3)` with `l ≥ 9`. If the
height `h` of `x ≠ 0, 1` is at least the threshold of `formBounds`, and at least `r (2 ^ l + 1) ^ 2`
times the log root discriminant, then `r (h - rad) < 3000 h`. The degree `j` gives `2900`, the rest
is rounding. -/
theorem mul_absLogHeight₁_sub_logRadical_lt [HasSmallInterpolants F] {x : F}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (large : (formBounds l).threshold F ≤ absLogHeight₁ x)
    (discr_le : 512 * (l + 3) * (2 ^ l + 1) ^ 2 * log (rootDiscr F) ≤ absLogHeight₁ x) :
    512 * (l + 3) * (absLogHeight₁ x - logRadical x) < 3000 * absLogHeight₁ x := by
  -- Use a subring `R` whose modulus has a mean size `μ ≤ (2 ^ l + 1) ^ 2 δ_F ≤ h / r`.
  obtain ⟨R, size_le, supplied⟩ := HasSmallInterpolants.exists_order (F := F) (2 ^ l + 1)
  set h := absLogHeight₁ x
  set δ_F := log (rootDiscr F)
  set μ := placeAverage R.modulusSize
  set δ := placeAverage (differentialOrder R.modulusSize)
  set r : ℝ := 512 * (l + 3)
  rw [mul_assoc, ← le_div_iff₀' (by positivity)] at discr_le
  have μ_le : μ ≤ h / r := discr_le.trans' (mod_cast size_le)
  have δ_le : δ ≤ μ := placeAverage_mono (differentialOrder_le _)
  have small : δ_F ≤ h / r := discr_le.trans' <|
    le_mul_of_one_le_left (log_rootDiscr_nonneg F) (one_le_pow₀ (by simp))
  -- Apply the common step with `D = r`, `j = 2900` and `e = 1`; it has the error `96 h / r`.
  have add_le : δ_F + μ ≤ 3 * (h / r) := by linarith [log_rootDiscr_nonneg F]
  have lt : (r - 2900) * h < r * (logRadical x + δ + 96 * (h / r)) := by
    simpa using FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add (exists_imitatesDifferential l)
      (show 2900 < 512 * (l + 3) by omega) supplied hx₀ hx₁ large (by simpa using add_le)
  calc r * (h - logRadical x) < 2900 * h + r * (δ + 96 * (h / r)) := by linarith
    _ ≤ 2900 * h + r * (h / r + 96 * (h / r)) := by grw [δ_le, μ_le]
    _ = 2997 * h := by field
    _ ≤ 3000 * h := by linarith [absLogHeight₁_nonneg x]

/-- Let `l ≥ 9` and `l + 3 ≤ 47 (q + 1)`. The height from which the inequality holds
(`FormBounds.threshold`) is at most `2 ^ 2 ^ e (1 + log [F : ℚ]) ^ 2 ^ s`, for
`e ≥ 2 (l + q) + 64` and `s ≥ l + 22`; here `e` is not the field `e = 1` of `formBounds`. As
`q + 1 ≤ 2 ^ q`, the bound on `l` gives `l + 3 ≤ 47 * 2 ^ q`, so a factor `l + 3` costs about `q` in
`e`; the abc inequality takes `q` near `l / 47`. -/
theorem threshold_le {q e s : ℕ} (l_le : l + 3 ≤ 47 * (q + 1)) (he : 2 * (l + q) + 64 ≤ e)
    (hs : l + 22 ≤ s) :
    (formBounds l).threshold F ≤ 2 ^ 2 ^ e * (1 + log (finrank ℚ F)) ^ 2 ^ s := by
  -- By `FormBounds.threshold_le` the exponent of `2` is of order `(l + 18) (l + 3) 4 ^ l`, and
  -- `l + 18` and `l + 3` are at most `64 * 2 ^ q`.
  have l_lt := l.lt_two_pow_self
  have q_lt := q.lt_two_pow_self
  have bound_le : (formBounds l).bound ≤ 2 ^ (l + 18) := by
    change 64 * (512 * (l + 3) + 2 ^ l * 1 + (512 * (l + 3) + 2900)) ≤ _
    linarith [pow_add 2 l 18]
  have exponent_le : 2 ^ 41 * (l + 18) * (512 * (l + 3) * 1) * (2 ^ l + 4) ^ 2 ≤ 2 ^ e :=
    calc _ ≤ 2 ^ 41 * (2 ^ 6 * 2 ^ q) * (2 ^ 15 * 2 ^ q) * (2 * 2 ^ l) ^ 2 := by
          gcongr _ * ?_ * ?_ * ?_ ^ 2 <;> linarith
      _ = 2 ^ (2 * (l + q) + 64) := by ring
      _ ≤ 2 ^ e := Nat.pow_le_pow_right two_pos he
  have degree_le : 2 ^ 21 * (2 ^ l + 1) ≤ 2 ^ s := by
    grw [← Nat.pow_le_pow_right two_pos hs, pow_add]
    linarith
  exact (formBounds l).threshold_le F bound_le exponent_le degree_le

end SlopeOne

/-- **abc with slope one**, uniformly in the number field: the height of `x ≠ 0, 1` is at most
`1 + 1 / (t + 1)` times the logarithmic radical, plus `2 ^ (18 t + 40)` times the logarithmic root
discriminant, plus `2 ^ 2 ^ (12 t + 82) (1 + log [F : ℚ]) ^ 2 ^ (6 t + 31)`. So `ε = 1 / (t + 1)`.
The class `HasSmallInterpolants` holds for every number field (`WittVanishing.Range`), so it is no
assumption; as a hypothesis it lets `F = ℚ` use a shorter proof. -/
theorem abc_inequality_slope_one (t : ℕ) {F : Type} [Field F] [NumberField F]
    [HasSmallInterpolants F] {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / ((t : ℝ) + 1)) * logRadical x +
      2 ^ (18 * t + 40) * log (rootDiscr F) +
        2 ^ 2 ^ (12 * t + 82) * (1 + log (finrank ℚ F)) ^ 2 ^ (6 * t + 31) := by
  -- Apply `mul_absLogHeight₁_sub_logRadical_lt`. We need `3000 (t + 2) ≤ 512 (l + 3)`, and
  -- `3000 / 512 < 6 - 1 / 8`, which gives `l`.
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l + (t + 2) / 8 + 3 = 6 * (t + 2) := ⟨6 * t + 9 - (t + 2) / 8, by omega⟩
  have le_l : 9 ≤ l := by omega
  have le_r : (3000 * (1 * (t + 1) + 1) : ℝ) ≤ 512 * (l + 3) := mod_cast by omega
  have factor_le : 512 * (l + 3) * (2 ^ l + 1) ^ 2 ≤ 2 ^ (18 * t + 40) :=
    calc _ ≤ 512 * (4 * 2 ^ l) * (2 * 2 ^ l) ^ 2 := by gcongr <;> linarith [l.lt_two_pow_self]
      _ = 2 ^ (3 * l + 13) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  -- The two last terms `Δ` and `T` exceed the two heights from which that bound holds.
  set Δ := 2 ^ (18 * t + 40) * log (rootDiscr F)
  set T := 2 ^ 2 ^ (12 * t + 82) * (1 + log (finrank ℚ F)) ^ 2 ^ (6 * t + 31)
  have discr_nonneg := log_rootDiscr_nonneg F
  have le_Δ : 512 * (l + 3) * (2 ^ l + 1) ^ 2 * log (rootDiscr F) ≤ Δ :=
    mul_le_mul_of_nonneg_right (mod_cast factor_le) discr_nonneg
  have le_T : (SlopeOne.formBounds l).threshold F ≤ T :=
    SlopeOne.threshold_le le_l (q := (t + 2) / 8) (by omega) (by omega) (by omega)
  have excess_lt (large : Δ + T ≤ absLogHeight₁ x) :
      512 * (l + 3) * (absLogHeight₁ x - logRadical x) < 3000 * absLogHeight₁ x :=
    SlopeOne.mul_absLogHeight₁_sub_logRadical_lt le_l hx₀ hx₁
      ((le_add_of_nonneg_of_le (by positivity) le_T).trans large)
      ((le_add_of_le_of_nonneg le_Δ (by positivity)).trans large)
  -- Solve for `h`, with the slope `1`.
  rw [add_assoc]
  exact le_of_mul_sub_le t one_pos (logRadical_nonneg x) (by positivity) (by positivity) le_r
    fun large _ ↦ by simpa only [one_mul] using (excess_lt large).le

namespace RationalSlope

/-- Taking `r = 16 D` reduces the error from the chart bound to `6 h`. -/

abbrev formBounds (l : ℕ) : FormBounds where
  m := 2 ^ l
  D := 512 * (l + 3)
  j := 2868
  r := 8192 * (l + 3)
  e := 1
  e_pos := one_pos
  e_le := by omega

open MvPolynomial Valuation FormBounds in
theorem exists_imitatesDifferential (l p : ℕ) [Fact p.Prime] (hp : (formBounds l).r < p) :
    ∃ P : JetRing 𝔽̄_[p] Unit _, (formBounds l).ImitatesDifferential P := by
  set B := formBounds l
  let K := 𝔽̄_[p]
  have big : 512 ≤ p ^ B.m := by
    have hp' : 8192 * (l + 3) < p := hp
    exact (show 512 ≤ p by omega).trans (Nat.le_self_pow (by change 2 ^ l ≠ 0; positivity) p)
  obtain ⟨P, ne, hP⟩ := exists_isAuxiliary_two_pow_of_large (p := p) (K := K) (m := B.m) (l := l) (D := B.D) rfl big rfl
  -- The translates `Q c = P(c + x)` have degree at most `D + j`, and `Q 0 = P`.
  let Q (c : Fin 2) := WittJet.translate _ (fun _ ↦ (c.val : WittVector p K)) P
  have degree (c) : Q c ∈ totalWeightLE p K _ ((B.D + B.j) * p ^ B.m) := by
    simpa using mem_totalWeightLE_of_multidegree_le (hP c).degree_le
  have Q_zero : Q 0 = P := by simp [Q, ← Pi.zero_def]
  refine ⟨P, ne, by simpa [Q_zero] using degree 0,
    fun f S _ _ _ v U a w s hs size ↦ ?_⟩
  -- As `e = 1`, the chart has `i = 0`. So `U` and `w = a + (w - a)` have size `s`.
  have integers : f.localInteger a U.val w = ![a, U.val, w - a, w - a] := by
    simp [Chart.localInteger]
  rw [integers] at size
  have hU : v.WittSizeLE K (B.m + 1) s U.val := size 1
  have hw : v.WittSizeLE K (B.m + 1) s w := by simpa using (size 0).add (size 2)
  -- The denominator `U ^ ν` of the chart clears the pole of the translate `P(c + x)`.
  let k (_ : Unit) : ℤ := f.k
  set ν := f.poleExponent B.D B.j
  have k_le (j) : (k j).natAbs ≤ B.r := by grind only [f.k.2, Set.mem_Icc]
  obtain ⟨R, clears⟩ : HasPoleOrderLE p ν k (Q f.c) := by
    by_cases zero : f.k.val = 0
    · -- The scale does not occur, and `ν = 0`.
      simpa [ν, k, Chart.poleExponent, poleOrder, zero] using! hasPoleOrderLE_zero
    have ν_eq : ν = poleOrder B.D B.D (B.D + B.j) k := by
      simp [ν, k, Chart.poleExponent, Nat.one_le_iff_ne_zero, zero]
    exact ν_eq ▸ (hP f.c).pole k fun j ↦ (k_le j).trans_lt hp
  -- The product `U₀ ^ (ν p ^ m) P(c + U ^ k w)` is the value of the polynomial `R` at
  -- `z = (U, w)`.
  let z (o : Option Unit) := o.elim U.val fun _ ↦ w
  have value_eq : WittVector.ghostComponent B.m (U ^ ν).val *
      WittJet.eval K _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P = WittJet.eval K _ z R := by
    simpa [Q, k, eval_translate] using clears U fun _ ↦ w
  -- The degree of `R` is at most `|ν| + (r + 1) (D + j) ≤ X ^ 2`, and `z` has size `s`.
  have R_mem : R ∈ totalWeightLE p K _ (B.bound ^ 2 * p ^ B.m) :=
    clears.mem_totalWeightLE k_le (degree f.c) (B.natAbs_poleExponent_add_le f)
  have value_mem : WittJet.eval K _ z R ∈ v.ball K ((B.bound ^ 2 * p ^ B.m) • s) :=
    eval_mem_nsmul_of_mem_totalWeightLE ball_mono hs (Option.rec hU fun _ ↦ hw) R_mem
  rw [value_eq]
  simpa [mul_right_comm] using value_mem

theorem excess {l : ℕ} (hl : 9 ≤ l) {x : ℚ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
    (large : (formBounds l).threshold ℚ ≤ absLogHeight₁ x) :
    512 * (l + 3) * (absLogHeight₁ x - logRadical x) < 2874 * absLogHeight₁ x := by
  set h := absLogHeight₁ x
  set D : ℝ := 512 * (l + 3)
  have pos : 0 < D := by unfold D; positivity
  have h0 := absLogHeight₁_nonneg x
  have supplied : SmallInterpolantsAbove ((formBounds l).m + 1) 1 (top ℚ).toSubring :=
    smallInterpolantsAbove_rat
  have delta : placeAverage (differentialOrder (top ℚ).modulusSize) ≤ 0 := by
    simpa [modulusSize_top] using placeAverage_mono (differentialOrder_le (top ℚ).modulusSize)
  have d : (log (rootDiscr ℚ) + placeAverage (top ℚ).modulusSize) / (formBounds l).e ≤
      3 * (absLogHeight₁ x / (formBounds l).r) := by
    simp [log_rootDiscr_rat, modulusSize_top]
    positivity
  have lt := FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add (exists_imitatesDifferential l)
    (show 2868 < 512 * (l + 3) by omega) supplied hx₀ hx₁ large d
  have lt' : (D - 2868) * h < D * (logRadical x + 0 + 96 * (h / (16 * D))) := by
    grw [delta] at lt
    have r_eq : 16 * D = 8192 * (l + 3) := by unfold D; ring
    rw [r_eq]
    simpa [D] using lt
  have eq : D * (96 * (h / (16 * D))) = 6 * h := by field_simp; ring
  linarith

theorem threshold_le {l q e : ℕ} (hl : 9 ≤ l) (l_le : l + 3 ≤ 51 * (q + 1))
    (he : 2 * (l + q) + 66 ≤ e) :
    (formBounds l).threshold ℚ ≤ 2 ^ 2 ^ e := by
  have q_lt := q.lt_two_pow_self
  have bound_le : (formBounds l).bound ≤ 2 ^ (l + 18) := by
    change 64 * (8192 * (l + 3) + 2 ^ l * 1 + (512 * (l + 3) + 2868)) ≤ _
    have h : 2 ^ l = 4 * 2 ^ (l - 2) := by
      nth_rw 1 [show l = 2 + (l - 2) by omega, pow_add]
      rfl
    have u := (l - 2).lt_two_pow_self
    rw [pow_add]
    omega
  have t : 2 ^ l = 16 * 2 ^ (l - 4) := by
    nth_rw 1 [show l = 4 + (l - 4) by omega, pow_add]
    rfl
  have y : 4 ≤ 2 ^ (l - 4) := Nat.pow_le_pow_right (n := 2) two_pos (show 2 ≤ l - 4 by omega)
  have exponent_le : 2 ^ 41 * (l + 18) * (8192 * (l + 3) * 1) * (2 ^ l + 4) ^ 2 ≤ 2 ^ e :=
    calc _ ≤ 2 ^ 41 * (66 * 2 ^ q) * (8192 * (51 * 2 ^ q)) * (17 * 2 ^ (l - 4)) ^ 2 := by
          gcongr _ * ?_ * ?_ * ?_ ^ 2 <;> omega
      _ ≤ 2 ^ (2 * (l + q) + 66) := by
          rw [show 2 * (l + q) + 66 = 2 * (l - 4) + 2 * q + 74 by omega]
          rw [pow_add, pow_add, mul_comm 2 (l - 4), mul_comm 2 q, pow_mul, pow_mul]
          nlinarith only [show 0 ≤ (2 ^ (l - 4)) ^ 2 * (2 ^ q) ^ 2 by positivity]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right two_pos he
  simpa only [Module.finrank_self, Nat.cast_one, log_one, add_zero, one_pow, mul_one] using
    (formBounds l).threshold_le ℚ bound_le exponent_le le_rfl

end RationalSlope

/-- Over ℚ the discriminant term vanishes and the chart bound can be increased to `16 D`. -/
theorem absLogHeight₁_le_logRadical_rat (t : ℕ) (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (t + 1)) * logRadical x + 2 ^ 2 ^ (23 * t / 2 + 84) := by
  let l := (2874 * (t + 2) + 511) / 512 - 3
  have hl : 9 ≤ l := by omega
  have le_D : (2874 * (1 * (t + 1) + 1) : ℝ) ≤ 512 * (l + 3) := mod_cast by omega
  have he : 2 * (l + (t + 2) / 9) + 66 ≤ 23 * t / 2 + 84 := by
    by_cases ht : t ≤ 20
    · unfold l; interval_cases t <;> decide
    · omega
  have le_T := RationalSlope.threshold_le hl (q := (t + 2) / 9) (by omega) he
  exact le_of_mul_sub_le t one_pos (logRadical_nonneg x) (by positivity) (by positivity) le_D
    fun large _ ↦ by simpa only [one_mul] using (RationalSlope.excess hl hx₀ hx₁ (le_T.trans large)).le

end Abc

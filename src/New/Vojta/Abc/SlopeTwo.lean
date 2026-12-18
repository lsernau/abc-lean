import Lib.WittVector.SecondCoeff
import New.Vojta.Abc.WittVanishingOnLine
import New.Vojta.AuxiliaryPolynomial.Level

/-!
# The abc inequality with slope two on the radical and the discriminant

This file proves the second abc inequality of the folder, from the Witt vanishing theorem. It
has a worse factor on the radical than `SlopeOne`, and a far better one on the
discriminant. Let `F` be a number field of degree `d`, `δ_F = log |D_F| / d`, let `x ≠ 0, 1` in `F`
have absolute logarithmic height `h`, and let `rad` be the sum of `log N(v) / d` over the primes at
which `x` reduces to `0`, `1` or `∞`. Then `h ≤ (2 + ε) (rad + δ_F) + C (1 + log d) ^ (2 ^ 22)` with
an explicit `C` that depends only on `ε` (`abc_inequality_slope_two`). The result is used in
`Theorems.abc_numberField_all_degrees_two` and for Serre's uniformity question.

In a large characteristic `p` a count of coefficients gives a polynomial `P ≠ 0` in the first two
Witt coordinates `x₀, x₁` of `x` with at most the poles of the form `x (dx) ^ 2`
(`exists_imitatesDifferential`); `x₁` plays the part of `dx`, and the factor `x` counts only for its
pole at `∞`. From a polynomial in `x₀, x₁` with the poles of `x ^ j (dx) ^ D`,
`FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add` gives `(D - j) h < D (rad + δ_F)` up to a small
error, and here `D = 2`, `j = 1`. The term is `δ_F` because the modulus of the ring of critical
values of order two is the different times the ramified primes (`OrderApproximation`).
-/

noncomputable section

namespace Abc

namespace SlopeTwo

/-! ### Witt vectors of length two

At a valuation `v` trivial on `K`, `v.WittSizeLE K n s z` says `|z_j| ≤ exp (p ^ j s)` for `j < n`.
For `t ≥ 0`, `z.IsIsobaricWithPole (v.ball K) 2 s t` says `|z₀| ≤ exp s` and
`|z₁| ≤ exp (p (s + t))`: the derivative `z₁` of `z` has a pole of logarithmic size at most `t`. -/

section Roots

open Valuation WittVector Real

variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S] [Algebra K S]
  {v : Valuation S NNReal} [v.IsTrivialOn K] [CharP S p] {i : ℕ} {s : ℝ}

variable (not_dvd : ¬ p ∣ i + 1) (hs : 0 ≤ s) {d : ℝ} {u : (WittVector p S)ˣ}
  (eq : log (v (u.val.coeff 0)) = s - d) (hu : v.WittSizeLE K 2 s (u.val ^ (i + 1)))
include not_dvd hs eq hu

/-- **Leibniz's rule bounds the derivative of `b` by those of the forms in `u` and `b`.** Let `u`,
`b` be Witt vectors over `S`, `u` a unit, and write `|·|` for `v`. Let each `z` among `u ^ (i + 1)`,
`u ^ i b`, `b ^ (i + 1)` have `|z₀| ≤ exp s` and `|z₁| ≤ exp (p s)`, with `s ≥ 0` and `p ∤ i + 1`,
and define `d` by `log |u₀| = s - d`. Then `|b₀| ≤ exp s` and `|b₁| ≤ exp (p (s + τ))` for each
`τ ≥ i d`: the coordinate `b₁`, which plays `db`, exceeds the bound by the pole of `1 / u ^ i`. -/
theorem isIsobaricWithPole_of_pow_mul {b : WittVector p S}
    (hub : v.WittSizeLE K 2 s (u.val ^ i * b))
    (hb : v.WittSizeLE K 2 s (b ^ (i + 1))) {τ : ℝ} (le_τ : i * d ≤ τ) :
    b.IsIsobaricWithPole (v.ball K) 2 s τ := by
  refine isIsobaricWithPole_two.2 ⟨mem_ball.2 (le_exp_of_log_le (hb.log_le_of_pow hs)), ?_⟩
  -- Let `t` be the one of `u` and `b` with the larger first coordinate, and use
  -- `t ^ i db = d(t ^ i b) - b d(t ^ i)`.
  obtain ⟨t, ht, htb, u_le, b_le⟩ : ∃ t : WittVector p S,
      v.WittSizeLE K 2 s (t ^ (i + 1)) ∧ v.WittSizeLE K 2 s (t ^ i * b) ∧
      v (u.val.coeff 0) ≤ v (t.coeff 0) ∧ v (b.coeff 0) ≤ v (t.coeff 0) := by
    obtain le | le := le_total (v (b.coeff 0)) (v (u.val.coeff 0))
    · exact ⟨u, hu, hub, le_rfl, le⟩
    · exact ⟨b, hb, by rwa [← pow_succ], le, le_rfl⟩
  set σ := log (v (t.coeff 0))
  have u_pos : 0 < v (u.val.coeff 0) := (apply_coeff_zero_ne_zero_of_mul_eq_one u.mul_inv).pos
  have ne : v (t.coeff 0) ≠ 0 := (u_pos.trans_le u_le).ne'
  have le_σ : s - d ≤ σ := eq ▸ log_le_log u_pos u_le
  -- As `t` is a root of `t ^ (i + 1)`, the power `t ^ i` has the size `s - σ`; and `|b₀| ≤ exp σ`.
  have power : v.WittSizeLE K 2 (s - σ) (t ^ i) :=
    (ht.pow_of_pow not_dvd ne i).mono (by push_cast; linarith)
  have b_mem : b.coeff 0 ∈ v.ball K σ := (NNReal.coe_le_coe.2 b_le).trans (le_exp_log _)
  -- So both terms on the right of Leibniz's rule are at most `exp (p s)`. Divide by `t₀ ^ (i p)`.
  have leibniz : (t.coeff 0 ^ i) ^ p * b.coeff 1 =
      (t ^ i * b).coeff 1 - b.coeff 0 ^ p * (t ^ i).coeff 1 := by
    rw [mul_coeff_one, pow_coeff_zero]
    ring
  have product : (t.coeff 0 ^ i) ^ p * b.coeff 1 ∈ v.ball K (p * s) := by
    rw [leibniz]
    refine sub_mem (by simpa using htb 1 one_lt_two) ?_
    simpa [← mul_add] using mul_mem_ball (pow_mem_ball b_mem p) (power 1 one_lt_two)
  have quotient : b.coeff 1 ∈ v.ball K (p * (s - i * σ)) := by
    simpa [mul_mem_ball_iff, ne, σ, mul_sub] using product
  refine ball_mono ?_ quotient
  grw [nsmul_eq_mul, ← le_σ]
  gcongr
  linarith [show 0 ≤ i * s by positivity]

/-- **The derivative of `u ^ k w`.** Let `u`, `a`, `w` be Witt vectors over `S`, `u` a unit, put
`b = w - a`, and write `|·|` for `v`. Let each `z` among `a`, `u ^ (i + 1)`, `u ^ i b`,
`b ^ (i + 1)` have `|z₀| ≤ exp s` and `|z₁| ≤ exp (p s)`, with `s ≥ 0` and `p ∤ i + 1`, and let
`log |u₀| = s - d` with `d ≥ 0`. Then for each integer `k` the vector `t = u ^ k w` has
`|t₀| ≤ exp σ` and `|t₁| ≤ exp (p (σ + τ))`, where `σ = k (s - d) + s`, and `τ = (i + 1) d` if
`k ≠ 0`, `τ = i d` if `k = 0`. In use `t = x - c` in a change of coordinate (`Chart`). -/
theorem isIsobaricWithPole_zpow_mul (hd : 0 ≤ d) {a w : WittVector p S} (ha : v.WittSizeLE K 2 s a)
    (hub : v.WittSizeLE K 2 s (u.val ^ i * (w - a))) (hb : v.WittSizeLE K 2 s ((w - a) ^ (i + 1)))
    (k : ℤ) : ((u ^ k).val * w).IsIsobaricWithPole (v.ball K) 2 (k * (s - d) + s)
      (i * d + (min |k| 1 : ℤ) * d) := by
  -- The derivatives of `a`, `b` and `u ^ k` have at most this pole `τ`. Use Leibniz's rule.
  set τ := i * d + (min |k| 1 : ℤ) * d
  have hτ : 0 ≤ τ := by positivity
  have pole_b : (w - a).IsIsobaricWithPole (v.ball K) 2 s τ :=
    isIsobaricWithPole_of_pow_mul not_dvd hs eq hu hub hb (le_add_of_nonneg_right (by positivity))
  have pole_w : w.IsIsobaricWithPole (v.ball K) 2 s τ := by
    -- Here `w = a + (w - a)`.
    simpa using (ha.withPole ball_mono hτ).add ball_mono hτ pole_b
  obtain rfl | ne := eq_or_ne k 0
  · simpa using pole_w
  -- For `k ≠ 0` read `u` as a root of `u ^ (i + 1)`, as in
  -- `(i + 1) d(u ^ k) / u ^ k = k d(u ^ (i + 1)) / u ^ (i + 1)`. This costs the excess of `s` over
  -- `log |u₀ ^ (i + 1)|`, which is at most `τ = (i + 1) d`.
  have excess_le : s - (i + 1) * (s - d) ≤ τ := by
    simp only [τ, min_eq_right (Int.one_le_abs ne), Int.cast_one]
    linarith [show 0 ≤ i * s by positivity]
  have root : v.WittSizeLE K 2 (k * (s - d) + τ) (u ^ k).val :=
    (hu.zpow_of_pow not_dvd k).mono (by simpa [eq] using excess_le)
  -- This bounds the derivative of `u ^ k`. The first coordinate is `u₀ ^ k`, without loss.
  have pole_u : (u ^ k).val.IsIsobaricWithPole (v.ball K) 2 (k * (s - d)) τ := by
    refine isIsobaricWithPole_two.2 ⟨?_, by simpa using root 1 one_lt_two⟩
    exact mem_ball.2 (le_exp_of_log_le (by rw [log_coeff_zero_zpow, eq]))
  exact pole_u.mul ball_mono hτ pole_w

end Roots

/-! ### The cubic -/

section Form

open MvPolynomial WittJet

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

open Finset in
/-- The monomial `x₀ ^ i x₁ ^ j` has the level `j p` and the weight `i + j p`. So the number of
monomials of level at most `2 p` and weight below `n` is `∑ j < 3, (n - j p)₊`. -/
theorem encard_monomialWeight_lt (n : ℕ) :
    {α : WittIndex Unit 2 →₀ ℕ |
      α.weight (levelWeight p 2) ≤ 2 * p ∧ monomialWeight p α < n}.encard =
      (∑ j ∈ range 3, (n - j * p) : ℕ) := by
  -- List the monomials by the pairs `(j, i)`.
  let pairs := (range 3).sigma fun j ↦ range (n - j * p)
  let exponent (a : Σ _ : ℕ, ℕ) : WittIndex Unit 2 →₀ ℕ :=
    .single ⟨(), 0⟩ a.2 + .single ⟨(), 1⟩ a.1
  have bijective : exponent.Bijective := Function.bijective_iff_has_inverse.2
    ⟨fun α ↦ ⟨α ⟨(), 1⟩, α ⟨(), 0⟩⟩, fun _ ↦ by simp [exponent],
      fun _ ↦ by simp [exponent, Finsupp.ext_iff, Sigma.forall]⟩
  calc _ = (pairs : Set (Σ _ : ℕ, ℕ)).encard := by
        rw [← Set.encard_preimage_of_bijective bijective]
        congr 1
        ext
        simp [pairs, exponent, Finsupp.weight_single, coordWeight, levelWeight, NeZero.pos,
          Nat.lt_sub_iff_add_lt, Nat.lt_succ_iff]
    _ = _ := by simp only [Set.encard_coe_eq_coe_finsetCard, pairs, card_sigma, card_range]

/-- **The auxiliary cubic.** Give `x₁` and `x₀ ^ p` the degree one. There is a polynomial `P ≠ 0` in
the Witt coordinates `x₀, x₁`, of degree at most three, with double zeros at `0` and `1`, and at
most quadratic in `x₁`: for `c = 0, 1` the terms of `P(c + x)` have degrees between two and three
and at most two factors `x₁`, that is, a level of at most `2 p`. -/
theorem exists_cubic [CharP K p] : ∃ P : JetRing K Unit 2, P ≠ 0 ∧
    P ∈ totalWeightLE p K _ (3 * p) ∧ ∀ c : Fin 2,
      ∀ α ∈ (WittJet.translate 2 (fun _ ↦ (c : WittVector p K)) P).support,
        monomialWeight p α ∈ Set.Icc (2 * p) (3 * p) ∧ α.weight (levelWeight p 2) ≤ 2 * p := by
  -- There are `6 p + 3` monomials of degree at most three with at most two factors `x₁`. At each of
  -- `0` and `1` forbid the `3 p` of degree below two.
  let below (n : ℕ) :=
    {α : WittIndex Unit 2 →₀ ℕ | α.weight (levelWeight p 2) ≤ 2 * p ∧ monomialWeight p α < n}
  have fewer : 2 * (below (2 * p)).encard < (below (3 * p + 1)).encard := by
    simp only [below, encard_monomialWeight_lt, Finset.sum_range_succ, Finset.sum_range_zero]
    exact mod_cast by omega
  let shift (c : Fin 2) := WittJet.translate (K := K) 2 fun _ : Unit ↦ (c : WittVector p K)
  let condition (c : Fin 2 × below (2 * p)) := lcoeff K c.2.1 ∘ₗ (shift c.1).toLinearMap
  obtain ⟨P, mem, ne_zero, solves⟩ := exists_ne_zero_forall_eq_zero_of_card_lt condition
    (S := below (3 * p + 1)) (by simpa using fewer)
  have degree : P ∈ totalWeightLE p K _ (3 * p) := fun α hα ↦ Nat.le_of_lt_succ (mem hα).2
  refine ⟨P, ne_zero, degree, fun c α hα ↦ ?_⟩
  -- A translation raises neither the level nor the degree.
  have level : α.weight (levelWeight p 2) ≤ 2 * p :=
    pullback_mem_weightLE_levelWeight _ (fun _ hβ ↦ (mem hβ).1) hα
  have lower : ¬ monomialWeight p α < 2 * p :=
    fun lt ↦ mem_support_iff.1 hα (solves (c, ⟨α, level, lt⟩))
  exact ⟨⟨not_lt.1 lower, translate_mem_weightLE bot_le _ degree hα⟩, level⟩

end Form

/-! ### The bound for the height -/

open Module Real NumberField WittVanishing OrderWithModulus WittJet

variable {r : ℕ} (hr : 2 ^ 9 ≤ r)
include hr

/-- The parameters (`FormBounds`) for the form `x (dx) ^ 2`, the input of
`FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add`: the exponents `D = 2` and `j = 1`, Witt
vectors of length `m + 1 = 2`, and one free number `r`, whose inverse measures the error in the
inequality. The changes of coordinate `x = c + U ^ k w` (`Chart`) have `|k| ≤ r`, and the
denominators `U ^ i` allowed for `dU` and `dw` at ramified primes have `i < e = r`. So large an `e`
can be taken because the polynomial of `exists_cubic` involves only `x₀` and `x₁` and is at most
quadratic in `x₁`. The definition needs only `r > 0`; `r ≥ 2 ^ 9` serves `threshold_le`. -/
abbrev formBounds : FormBounds where
  m := 1
  D := 2
  j := 1
  r := r
  e := r
  e_pos := by omega
  e_le := le_rfl

open MvPolynomial Valuation FormBounds in
/-- For every prime `p > r` the values of the cubic of `exists_cubic` are **bounded like those of
the form `x (dx) ^ 2`** in every chart (`ImitatesDifferential`). Under `x = c + U ^ k w` the
coordinate `x₁` has the poles of `dx` (`IsIsobaricWithPole`), and each term of the cubic has at most
two factors `x₁` and a degree between two and three. -/
theorem exists_imitatesDifferential (p : ℕ) [Fact p.Prime] (hp : r < p) :
    ∃ P : JetRing 𝔽̄_[p] Unit 2, (formBounds hr).ImitatesDifferential P := by
  let K := 𝔽̄_[p]
  obtain ⟨P, ne_zero, degree, terms⟩ := exists_cubic (p := p) (K := K)
  refine ⟨P, ne_zero, by simpa using degree, fun f S _ _ _ v U a w s hs size ↦ ?_⟩
  -- Put `log |U₀| = s - d`. By `size` the vectors `a`, `U ^ (i + 1)`, `U ^ i b`, `b ^ (i + 1)` have
  -- the size `s`. So `U ^ k w` has the size `σ`, and its derivative a pole of size at most `τ`.
  obtain ⟨d, log_eq⟩ : ∃ d, log (v (U.val.coeff 0)) = s - d := ⟨_, (sub_sub_cancel ..).symm⟩
  have hd : 0 ≤ d := by linarith [(size 1).log_le_of_pow hs]
  have not_dvd : ¬ p ∣ f.i + 1 := Nat.not_dvd_of_pos_of_lt f.i.val.succ_pos (hp.trans_le' f.i.2)
  set k := f.k.val
  let τ := f.i * d + (min |k| 1 : ℤ) * d
  let σ := k * (s - d) + s
  have product : ((U ^ k).val * w).IsIsobaricWithPole (v.ball K) 2 σ τ :=
    isIsobaricWithPole_zpow_mul not_dvd hs log_eq (hu := size 1) hd (ha := size 0) (hub := size 2)
      (hb := size 3) k
  -- Evaluate the translate of `P` at `U ^ k w`, and divide the claim by `U₀ ^ (ν p)`.
  let ν := f.poleExponent 2 1
  let X : ℝ := (formBounds hr).bound
  suffices value : WittJet.eval K 2 (fun _ ↦ (U ^ k).val * w) (WittJet.translate 2
      (fun _ ↦ (f.c : WittVector p K)) P) ∈ v.ball K (X ^ 2 * s * p - ν * (s - d) * p) by
    simpa [ghostComponent_zpow_mul_mem_ball_iff, log_eq, eval_translate] using value
  -- A term of weight `D` and level `L ≤ 2 p` has the log size `D σ + L τ`.
  refine eval_mem_of_isIsobaricWithPole ball_mono (fun _ ↦ product) fun α hα ↦ ?_
  set D := monomialWeight p α
  set L := α.weight (levelWeight p 2)
  obtain ⟨⟨lower, upper⟩, level⟩ : (2 * p ≤ D ∧ D ≤ 3 * p) ∧ L ≤ 2 * p := terms f.c α hα
  -- As its degree lies between two and three, its order in `U` is at least `o`.
  let o := min (2 * k) (3 * k)
  have le_order : p * o ≤ D * k := by
    obtain neg | pos := le_total k 0
    · nlinarith [min_le_right (2 * k) (3 * k)]
    · nlinarith [min_le_left (2 * k) (3 * k)]
  -- Its degree in `U` and `w`, after multiplication by `U ^ ν`, is at most `X ^ 2`.
  have degree_le : (D * (k + 1) + p * ν : ℝ) ≤ p * X ^ 2 := by
    grw [show k ≤ r from f.k.2.2, upper, ← (formBounds hr).poleExponent_add_le f]
    exact le_of_eq (by push_cast; ring)
  -- The exponent `ν` is the pole of two factors `x₁`, less the order `o`.
  have τ_eq : 2 * τ = (ν + o) * d := by
    simp [τ, ν, o, k, Chart.poleExponent, poleOrder]
    ring
  rify at le_order
  -- Compare the coefficients of `s`, and those of `d`.
  calc D • σ + L • τ ≤ D * σ + p * (2 * τ) := by
        grw [nsmul_eq_mul, nsmul_eq_mul, level, Nat.cast_mul, Nat.cast_ofNat, mul_comm 2, mul_assoc]
    _ = (D * (k + 1) + p * ν) * s + (p * o - D * k) * d - ν * (s - d) * p := by
        rw [τ_eq]
        ring
    _ ≤ X ^ 2 * s * p - ν * (s - d) * p := by linear_combination s * degree_le + d * le_order

variable {F : Type} [Field F] [NumberField F]

/-- The height from which the inequality holds (`FormBounds.threshold`) is at most
`2 ^ (r ^ 9) (1 + log [F : ℚ]) ^ (2 ^ 22)`. -/
theorem threshold_le :
    (formBounds hr).threshold F ≤ 2 ^ r ^ 9 * (1 + log (finrank ℚ F)) ^ 2 ^ 22 := by
  have bound_le : (formBounds hr).bound ≤ 2 ^ (r * 2) :=
    calc 64 * (r + 1 * r + 3) ≤ r ^ 2 := by nlinarith only [hr]
      _ ≤ _ := by grw [pow_mul, ← r.lt_two_pow_self]
  have exponent_le : 2 ^ 41 * (r * 2) * (r * r) * (1 + 4) ^ 2 ≤ r ^ 9 :=
    calc _ ≤ (2 ^ 9) ^ 6 * r ^ 3 := by linarith [(r ^ 3).zero_le]
      _ ≤ r ^ 9 := by grw [hr, ← pow_add]
  exact (formBounds hr).threshold_le F bound_le exponent_le (by norm_num)

end SlopeTwo

open Module Real NumberField WittVanishing OrderWithModulus

/-- **abc with slope two.** In every number field `F` the height of `x ≠ 0, 1` is at most
`2 + 1 / (t + 1)` times the sum of the logarithmic radical and the logarithmic root discriminant,
plus `2 ^ ((4096 (t + 1)) ^ 9) (1 + log [F : ℚ]) ^ (2 ^ 22)`. The last term bounds the height from
which `FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add` holds at `r = 4096 (t + 1)`. -/
theorem abc_inequality_slope_two (t : ℕ) {F : Type} [Field F] [NumberField F] {x : F}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (2 + 1 / ((t : ℝ) + 1)) * (logRadical x + log (rootDiscr F)) +
      2 ^ (4096 * (t + 1)) ^ 9 * (1 + log (finrank ℚ F)) ^ 2 ^ 22 := by
  obtain ⟨r, hr⟩ : ∃ r, r = 4096 * (t + 1) := ⟨_, rfl⟩
  have le_r : 2 ^ 9 ≤ r := by omega
  rw [← hr]
  set h := absLogHeight₁ x
  set δ_F := log (rootDiscr F)
  set R := logRadical x + δ_F
  have R_nonneg : 0 ≤ R := add_nonneg (logRadical_nonneg x) (log_rootDiscr_nonneg F)
  -- As `r` is large against `t`, it is enough to bound `r (h - 2 R)` at large heights.
  have share : (192 * (2 * (t + 1) + 1) : ℝ) ≤ r := mod_cast by omega
  refine le_of_mul_sub_le t two_pos R_nonneg (by positivity) (by positivity) share
    fun large (R_le : 2 * R ≤ h) ↦ (?_ : r * (h - 2 * R) ≤ 192 * h)
  -- The mean size of the modulus is at most `4 δ_F ≤ 2 h`.
  set size := (criticalValues F 2).modulusSize
  have size_le : placeAverage size ≤ 2 ^ 2 * δ_F := placeAverage_modulusSize_criticalValues_le F 2
  have discr_le : (δ_F + placeAverage size) / r ≤ 3 * (h / r) := by
    rw [mul_div_assoc']
    gcongr
    linarith [logRadical_nonneg x]
  have lt : (2 - 1) * h <
      2 * (logRadical x + placeAverage (differentialOrder size) + 96 * (h / r)) :=
    (SlopeTwo.formBounds le_r).mul_absLogHeight₁_lt_mul_logRadical_add
      (SlopeTwo.exists_imitatesDifferential le_r) one_lt_two
      (smallInterpolantsAbove_criticalValues F 2) hx₀ hx₁ ((SlopeTwo.threshold_le le_r).trans large)
      discr_le
  -- The middle term is at most the mean size of the different.
  have order_le : placeAverage (differentialOrder size) ≤ δ_F :=
    (placeAverage_mono differentialOrder_modulusSize_criticalValues_two_le).trans_eq
      placeAverage_differentSize
  calc r * (h - 2 * R) ≤ r * (192 * (h / r)) := by
        gcongr
        linarith [lt, order_le]
    _ = 192 * h := by field

end Abc

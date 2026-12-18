import Lib.Complex.Plurisubharmonic.Average
import Lib.Modular.Hecke.Expander
import Lib.Modular.Functions.Basic

/-!
# Supremum against mean on `X(p)`

This file bounds each sheet of a modular form of prime level `p` by the geometric mean of all
sheets; from this `Serre.HeckeDivisorBounds` gets the size, at the complex places, of the auxiliary
function for Serre uniformity. A form of weight `k` on `X(p)` is a family of *sheets* `φ g` on
`ℍ`, `g ∈ SL₂(𝔽_p)`, with `φ (γ g) (γ τ) = (c τ + d) ^ k φ g τ` for `γ ∈ SL₂(ℤ)`. Let it have no
poles at the cusps, and let `k > 0`. If the mean of the `log |φ g|` is at most `B` on
`Im z ≥ 1 / 2`, then there each of them is at most `B + O(k log⁵ p)`
(`norm_le_exp_of_prod_norm_le`). The factor `log⁵ p` becomes a term of the reference height `H`,
which may be as small as `p ^ (1 / 8)`; so a loss `k p` would be useless.

Idea: let `φ g` take the largest value at `u`. As it is holomorphic, it is nearly as large on most
of a disc about `u`, so at two points `w` and `w + 1`. Hence the sheets `g` and `T g` are large at
one point, for the translation `T`. The same holds for `S g` and `T S g` near `S u = -1 / u`. The
matrices `T` and `S⁻¹ T S` generate `SL₂(𝔽_p)` with diameter `D = O(log² p)`. The product of two
translates `g ↦ φ g * φ (g γ)` is a form of weight `2 k`, so the step can be repeated, and each
doubling loses `exp O(k)` per factor. It averages the distribution of the factors with a translate,
like a step of a random walk, so after `O(D² log p)` doublings all sheets occur about equally often
(`pow_mul_le_of_prod_le`).
-/

open UpperHalfPlane ModularGroup MeasureTheory Metric Real Finset LaurentSeries
open Matrix.SpecialLinearGroup (translation)
open scoped MatrixGroups Manifold NNReal Pointwise

namespace Modular

/-- **Two large values at distance one.** Let `Φ` be holomorphic with `|Φ| ≤ M` on `Im w ≥ 1 / 20`,
and let `|Φ u| ≥ exp (-ℓ) M` at a point with `Im u ≥ 3 / 4`, where `ℓ > 0`. Then `|Φ w|` and
`|Φ (w + 1)|` are both at least `exp (-100 ℓ) M` for some `w` with `Im w ≥ 1 / 2`. The disc of
radius `7 / 10` about `u` lies above the height `1 / 20`, and contains the discs of radius `1 / 5`
about `u ± 1 / 2`. -/
theorem exists_le_min_norm_T_smul {Φ : ℍ → ℂ} (hΦ : MDiff Φ) {u : ℍ} (hu : 3 / 4 ≤ u.im) {ℓ M : ℝ}
    (pos : 0 < ℓ) (le : ∀ w : ℍ, 1 / 20 ≤ w.im → ‖Φ w‖ ≤ M) (centre : exp (-ℓ) * M ≤ ‖Φ u‖) :
    ∃ w : ℍ, 1 / 2 ≤ w.im ∧ exp (-(100 * ℓ)) * M ≤ min ‖Φ w‖ ‖Φ (T • w)‖ := by
  by_contra! none
  have M_pos : 0 < M := (mul_pos_iff_of_pos_left (exp_pos _)).1 <|
    (none u (by linarith)).trans_le' (by positivity)
  have high {c w : ℂ} {r} (hc : c.im = u.im) (hw : w ∈ ball c r) : 3 / 4 - r < w.im := by
    linarith [(Complex.im_le_norm (c - w)).trans_lt (mem_ball_iff_norm'.1 hw), c.sub_im w]
  -- The part `V` of the large disc `U` where `f = Φ / M` is small has a small area.
  let f (w) := Φ (ofComplex w) / M
  have norm_f (w : ℍ) : ‖f w‖ = ‖Φ w‖ / M := by simp [f, abs_of_pos M_pos]
  let U := ball (u : ℂ) (7 / 10)
  let V := {w | ‖f w‖ < exp (-(100 * ℓ))} ∩ U
  have holo : DifferentiableOn ℂ f U := ((UpperHalfPlane.mdifferentiable_iff.1 hΦ).div_const _).mono
    fun w hw ↦ by grind [high rfl hw]
  have le_one (w) (hw : w ∈ U) : ‖f w‖ ≤ 1 := by
    lift w to ℍ using by linarith [high rfl hw]
    grw [norm_f, le w (by linarith [high rfl hw, w.coe_im]), div_self M_pos.ne']
  have small : volume V ≤ .ofReal (2 / 100) * volume U := SeveralVariables.volume_norm_lt_le
    holo le_one pos (by norm_num) (by rwa [norm_f, le_div_iff₀ M_pos])
  -- But `V` and `V - 1` cover the small disc `D` about `u - 1 / 2`.
  let D := ball (u - 1 / 2 : ℂ) (1 / 5)
  have cover : D ⊆ V ∪ (1 + ·) ⁻¹' V := fun w hw ↦ by
    have im_ge : 1 / 2 ≤ w.im := by linarith [high (by simp) hw]
    lift w to ℍ using by linarith
    obtain lt | lt := min_lt_iff.1 (none w im_ge) <;> rw [← div_lt_iff₀ M_pos, ← norm_f] at lt
    · exact .inl ⟨lt, ball_subset_ball' (by norm_num) hw⟩
    · refine .inr ⟨by simpa [modular_T_smul, -sl_moeb] using lt, ?_⟩
      rw [← Set.mem_preimage, preimage_add_left_ball]
      exact ball_subset_ball' (by norm_num [dist_eq_norm, sub_sub, ← add_assoc]) hw
  have area : volume D ≤ 2 * (.ofReal (2 / 100) * volume U) := by
    grw [cover, measure_union_le, measure_preimage_add, small, two_mul]
  -- This says that `(1 / 5) ^ 2 ≤ (7 / 10) ^ 2 / 25`, which is false.
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] at area
  norm_num [U, D] at area
  linarith [pi_pos]

variable {p k : ℕ} [Fact p.Prime] {φ : SL(2, ZMod p) → QSeriesFunction p}
  (hφ : φ ∈ forms p SL(2, ZMod p) k) (no_pole : ∀ g, 0 ≤ (φ g).series.orderTop)
include no_pole

/-- **Maximum principle.** Let the functions `φ g` on `ℍ`, `g ∈ SL₂(𝔽_p)`, have `q`-expansions
without poles. On a half-plane `Im w ≥ y > 0` they have a largest absolute value, at a point `u`
with `Im u = y`. -/
theorem exists_isMax_norm {y : ℝ} (pos : 0 < y) :
    ∃ g, ∃ u : ℍ, u.im = y ∧ ∀ h (w : ℍ), y ≤ w.im → ‖φ h w‖ ≤ ‖φ g u‖ := by
  have maximum (g) : ∃ u : ℍ, u.im = y ∧ ∀ w : ℍ, y ≤ w.im → ‖φ g w‖ ≤ ‖φ g u‖ :=
    (φ g).hasQExpansion.exists_norm_le (no_pole g) ⟨⟨0, y⟩, pos⟩
  choose u im_eq le using maximum
  obtain ⟨g, largest⟩ := Finite.exists_max fun g ↦ ‖φ g (u g)‖
  exact ⟨g, u g, im_eq g, fun h w hw ↦ (le h w hw).trans (largest h)⟩

variable (hk : 0 < k)
include hφ hk

/-- **Two sheets that are large at one point.** Let the functions `φ g` on `ℍ`, `g ∈ SL₂(𝔽_p)`, be
the sheets of a holomorphic form of weight `k > 0` on `X(p)`. Call a number large if it is at least
`exp (-600 k) |φ h z|` for all `h` and all `z` with `Im z ≥ 1 / 2`. There is `g` such that `|φ g|`
and `|φ (T g)|` are both large at one point of this half-plane, and so are `|φ (S g)|` and
`|φ (T S g)|`. Here `T τ = τ + 1` and `S τ = -1 / τ`. -/
theorem exists_two_sheets_large : ∃ g, ∀ δ ∈ ({1, S} : Set SL(2, ℤ)), ∃ w : ℍ, 1 / 2 ≤ w.im ∧
    ∀ h (z : ℍ), 1 / 2 ≤ z.im →
      exp (-600) ^ k * ‖φ h z‖ ≤ min ‖φ (δ * g) w‖ ‖φ (T * (δ * g)) w‖ := by
  -- Above the height `1 / 20` a change of coordinates lowers a form of weight `k` at most by the
  -- factor `20 ^ k ≤ exp (3 k)`.
  have law (δ : SL(2, ℤ)) (g) {w : ℍ} (hw : 1 / 20 ≤ w.im) :
      ‖φ g w‖ ≤ exp (3 * k) * ‖φ (δ * g) (δ • w)‖ := by
    have le_denom : 1 / 20 ≤ ‖denom δ w‖ :=
      le_norm_intCast_mul_add (denom_ne_zero δ w) (by norm_num) hw
    have transform : ‖φ (δ * g) (δ • w)‖ = ‖denom δ w‖ ^ k * ‖φ g w‖ := by
      simpa [-sl_moeb] using congrArg norm (hφ δ g w)
    calc ‖φ g w‖ = 20 ^ k * ((1 / 20) ^ k * ‖φ g w‖) := by simp
      _ ≤ exp 3 ^ k * (‖denom δ w‖ ^ k * ‖φ g w‖) := by grw [twenty_le_exp_three, le_denom]
      _ = _ := by rw [transform, exp_mul, rpow_natCast]
  -- Let `φ g u` be the largest value above the height `3 / 4`. Every orbit reaches this height, so
  -- each sheet `γ g` is large at `γ u`: two changes of coordinates compare it with all values.
  obtain ⟨g, u, im_eq, largest⟩ := exists_isMax_norm no_pole (y := 3 / 4) (by norm_num)
  have dominated (γ : SL(2, ℤ)) (h) (w : ℍ) (hw : 1 / 20 ≤ w.im) :
      ‖φ h w‖ ≤ exp (6 * k) * ‖φ (γ * g) (γ • u)‖ := by
    obtain ⟨δ, high⟩ := exists_three_div_four_le_im_smul w
    calc ‖φ h w‖ ≤ exp (3 * k) * ‖φ (δ * h) (δ • w)‖ := law δ h hw
      _ ≤ exp (3 * k) * ‖φ g u‖ := by grw [largest _ _ high]
      _ ≤ exp (3 * k) * (exp (3 * k) * ‖φ (γ * g) (γ • u)‖) := by grw [← law γ g (by linarith)]
      _ = _ := by
        rw [← mul_assoc, ← exp_add]
        ring_nf
  -- Take `γ = δ t` for a translation `t` that moves `u` into the unit disc. Then `γ u` is at least
  -- as high as `u`.
  let t := T ^ (-round u.re)
  have inside : Complex.normSq (t • u : ℍ) < 1 := by
    rw [Complex.normSq_apply, coe_re, coe_im, re_T_zpow_smul, im_T_zpow_smul, Int.cast_neg]
    nlinarith [abs_le.1 (abs_sub_round u.re)]
  refine ⟨t * g, fun δ hδ ↦ ?_⟩
  have high : 3 / 4 ≤ ((δ * t) • u).im := by
    obtain rfl | rfl := hδ
    · rw [one_mul, im_T_zpow_smul, im_eq]
    · grw [mul_smul, ← im_lt_im_S_smul inside, im_T_zpow_smul, im_eq]
  -- So it is large at two points `w` and `w + 1`. Its value at `w` is that of `T γ g` at `w + 1`.
  rw [← mul_assoc _ _ g, ← map_mul]
  set γ := δ * t
  -- The loss `exp (-6 k)` at `γ u` becomes `exp (-600 k)` at `w` and `w + 1`.
  obtain ⟨w, hw, large⟩ := exists_le_min_norm_T_smul (ℓ := 6 * k) (φ (γ * g)).mdifferentiable high
    (by positivity) (dominated γ _) (by simp [exp_neg])
  have shifted : φ (T * (γ * g)) (T • w) = φ (γ * g) w := by
    simpa [denom_apply, coe_T, -sl_moeb] using hφ T (γ * g) w
  refine ⟨T • w, by rwa [im_T_smul], fun h z hz ↦ ?_⟩
  grw [shifted, min_comm, ← large, dominated γ h z (by linarith), ← exp_nat_mul]
  exact le_of_eq (by ring_nf)

/-- **Pairs of large sheets generate the group.** Let the functions `φ g` on `ℍ`, `g ∈ SL₂(𝔽_p)`, be
the sheets (components) of a holomorphic form of weight `k > 0` on `X(p)`, and fix a value `φ h z`
with `Im z ≥ 1 / 2`. Consider the `γ` such that `|φ g w|` and `|φ (g γ) w|` are both at least
`exp (-600 k) |φ h z|`, for some `g` and some `w` with `Im w ≥ 1 / 2`. Every element of `SL₂(𝔽_p)`
is a product of `D` of them, if `D ≥ 660 (1 + log p) ^ 2`. -/
theorem two_sheets_large_pow_eq_univ (h) {z : ℍ} (hz : 1 / 2 ≤ z.im) {D : ℕ}
    (hD : 660 * (1 + log p) ^ 2 ≤ D) :
    {γ | ∃ g, ∃ w : ℍ, 1 / 2 ≤ w.im ∧
      exp (-600) ^ k * ‖φ h z‖ ≤ min ‖φ g w‖ ‖φ (g * γ) w‖} ^ D = Set.univ := by
  -- Let `A` be this set. The large sheets `δ g` and `T δ g` of the last theorem differ by `g⁻¹ γ g`
  -- for `γ = δ⁻¹ T δ`. So these `γ` lie in the conjugate `B` of `A`.
  set A := {γ | ∃ g, ∃ w : ℍ, 1 / 2 ≤ w.im ∧ _ ≤ min ‖φ g w‖ ‖φ (g * γ) w‖}
  obtain ⟨g, large⟩ := exists_two_sheets_large hφ no_pole hk
  let B := MulAut.conj g⁻¹ ⁻¹' A
  have mem (δ : SL(2, ℤ)) (hδ : δ ∈ ({1, S} : Set _)) {γ : SL(2, ZMod p)} (eq : δ * γ = T * δ) :
      γ ∈ B :=
    have ⟨w, hw, le⟩ := large δ hδ
    ⟨δ * g, w, hw, by simpa [← mul_assoc, eq] using le h z hz⟩
  -- The set `B` contains `1`. It is symmetric, as the two sheets can be exchanged.
  have one_mem : 1 ∈ B :=
    ⟨h, z, hz, by simpa using mul_le_of_le_one_left (norm_nonneg _) (by bound)⟩
  have inv_mem : B⁻¹ ⊆ B := fun γ ⟨g', w, hw, le⟩ ↦
    ⟨g' * MulAut.conj g⁻¹ γ⁻¹, w, hw, by simpa [mul_assoc, and_comm] using le⟩
  -- The cases `δ = 1` and `δ = S` give the standard generators.
  have upper : translation 1 ∈ B :=
    mem 1 (by simp) (by simp [Matrix.SpecialLinearGroup.ext_iff, coe_T])
  have lower : (translation 1).transpose⁻¹ ∈ B := mem S (by simp) <| by
    simp [Matrix.SpecialLinearGroup.ext_iff, coe_T, coe_S, Matrix.adjugate_fin_two,
      Matrix.mul_apply]
  -- So a power of `B` is the whole group, and it lies in the conjugate of the same power of `A`.
  have all : Set.univ ⊆ MulAut.conj g⁻¹ ⁻¹' A ^ D := by
    grw [← Set.preimage_pow_subset,
      pow_eq_univ_of_translation_mem one_mem upper (inv_mem lower) inv_mem hD]
  exact Set.eq_univ_of_forall ((MulAut.conj g⁻¹).surjective.forall.2 fun γ ↦ all trivial)

/-- **The doubling step.** This is `two_sheets_large_pow_eq_univ` for the product of translates
`F g = ∏ h, φ (g h) ^ e h` with exponents `e h` of sum `n > 0`, a form of weight `k n` without
poles. Fix a value `F δ z` on any sheet `δ`, with `Im z ≥ 1 / 2`. Consider the `γ` such that
`|F g w|` and `|F (g γ) w|` are both at least `exp (-600 k n) |F δ z|`, for some `g` and some `w`
with `Im w ≥ 1 / 2`. Every element of `SL₂(𝔽_p)` is a product of `D` of them, if
`D ≥ 660 (1 + log p) ^ 2`. So the loss is `exp (-600 k)` for each of the `n` factors. -/
theorem two_products_large_pow_eq_univ {e : SL(2, ZMod p) → ℕ} (he : 0 < ∑ h, e h) (δ) {z : ℍ}
    (hz : 1 / 2 ≤ z.im) {D : ℕ} (hD : 660 * (1 + log p) ^ 2 ≤ D) :
    {γ | ∃ g, ∃ w : ℍ, 1 / 2 ≤ w.im ∧ (exp (-600) ^ k) ^ (∑ h, e h) * ∏ h, ‖φ (δ * h) z‖ ^ e h ≤
      min (∏ h, ‖φ (g * h) w‖ ^ e h) (∏ h, ‖φ (g * (γ * h)) w‖ ^ e h)} ^ D = Set.univ := by
  let F := ∏ h, (fun g ↦ φ (g * h)) ^ e h
  have translate (h) : (fun g ↦ φ (g * h)) ∈ forms p SL(2, ZMod p) k := fun γ g ↦ by
    simpa only [smul_eq_mul, mul_assoc] using hφ γ (g * h)
  have form : F ∈ forms p SL(2, ZMod p) (k * ∑ h, e h : ℕ) := by
    simpa [mul_sum, mul_comm] using
      SetLike.prod_pow_mem_graded (forms p SL(2, ZMod p)) _ _ (F := univ) e fun h _ ↦ translate h
  have F_no_pole (g) : 0 ≤ (F g).series.orderTop := by
    simpa [F] using le_orderTop_prod (s := univ) (n := 0)
      (fun h _ ↦ le_orderTop_pow (no_pole (g * h)) (e h) le_rfl) (by simp)
  simpa [F, mul_assoc, pow_mul (exp _), -le_inf_iff] using
    two_sheets_large_pow_eq_univ form F_no_pole (by positivity) δ hz hD

/-- **Supremum against mean.** Let a holomorphic form of weight `k > 0` on `X(p)` have the sheets
`φ g`, `g ∈ SL₂(𝔽_p)`. If the geometric mean of the `|φ g|` is at most `exp B` on `Im z ≥ 1 / 2`,
then there each of them is at most `exp (B + 10 ^ 12 k (1 + log p) ^ 5)`. -/
theorem norm_le_exp_of_prod_norm_le {B : ℝ}
    (prod_le : ∀ z : ℍ, 1 / 2 ≤ z.im → ∏ g, ‖φ g z‖ ≤ exp B ^ Fintype.card SL(2, ZMod p))
    (g : SL(2, ZMod p)) {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖φ g z‖ ≤ exp (B + k * (10 ^ 12 * (1 + log p) ^ 5)) := by
  -- Start from the largest value and double the number of factors of a product of sheets again and
  -- again, at the loss `ε` for each factor. A point `x` of `X(p)` is given by the index of a sheet
  -- and a point of the half-plane, and `ν x h` is the size of the `h`-th translate of the form at
  -- `x`.
  let ν (x : SL(2, ZMod p) × {w : ℍ // 1 / 2 ≤ w.im}) (h) := ‖φ (x.1 * h) x.2‖₊
  let ε : ℝ≥0 := .mk (exp (-600)) (exp_nonneg _) ^ k
  set l := 1 + log p
  let D := ⌈660 * l ^ 2⌉₊
  obtain ⟨g₀, u, im_eq, largest⟩ := exists_isMax_norm no_pole one_half_pos
  have le_max (x h) : ν x h ≤ ν (1, ⟨u, im_eq.ge⟩) g₀ := by
    obtain ⟨δ, w, hw⟩ := x
    simpa only [ν, one_mul] using! largest (δ * h) w hw
  -- At every point the geometric mean of the translates is at most `exp B`.
  set n := Fintype.card SL(2, ZMod p)
  have mean (x) : ∏ h, ν x h ≤ .mk (exp B) (exp_nonneg _) ^ n := by
    obtain ⟨δ, w, hw⟩ := x
    simpa [← NNReal.coe_le_coe, ν, (Group.mulLeft_bijective δ).prod_comp fun h ↦ ‖φ h w‖] using
      prod_le w hw
  -- By the doubling step, after `r = O(D² log n)` doublings the exponents are spread evenly over
  -- the group of order `n`. So every value is at most `exp B`, up to the loss `ε ^ (2 r)`.
  let r := ⌈2 * (2 * D) ^ 2 * log (2 * n)⌉₊
  have root : ε ^ (2 * r) * ‖φ g z‖ ≤ exp B := by
    rw [← one_mul g]
    refine NNReal.coe_le_coe.2 <| pow_mul_le_of_prod_le (D := D) (by positivity) le_max
      (fun e he ⟨g, z, hz⟩ ↦ ?_) (Nat.le_ceil _) mean (1, ⟨z, hz⟩) g
    simpa [← NNReal.coe_le_coe, ν, ε, -le_inf_iff] using
      two_products_large_pow_eq_univ hφ no_pole hk he g hz (Nat.le_ceil _)
  -- The loss `ε ^ (2 r)` is `exp (-1200 k r)`, and `r = O(log⁵ p)` as `D = O(log² p)`.
  have one_le : 1 ≤ l := by linarith [log_natCast_nonneg p]
  have D_le : D ≤ 661 * l ^ 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 660 * l ^ 2 by positivity), one_le_pow₀ (n := 2) one_le]
  have loss_le : 1200 * r ≤ 10 ^ 12 * l ^ 5 := by
    unfold r
    grw [log_two_mul_card_le, D_le, show log p ≤ l by simp [l], Nat.ceil_lt_add_one (by positivity)]
    linarith [one_le_pow₀ (n := 5) one_le]
  have loss_eq : ε ^ (2 * r) = exp (-(k * (1200 * r))) := by
    push_cast [ε, ← exp_nat_mul]
    ring_nf
  rw [loss_eq, exp_neg, inv_mul_le_iff₀' (exp_pos _), ← exp_add] at root
  grw [root, loss_le]

end Modular

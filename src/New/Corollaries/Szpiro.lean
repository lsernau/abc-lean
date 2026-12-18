import Lib.Elliptic.Area
import Lib.Elliptic.Szpiro.Rational
import New.Vojta.Abc.Rational
import New.Vojta.RelativeAbc

/-!
# Szpiro's inequality with explicit constants

This file deduces Szpiro's inequality from the `abc` inequality. Let `W` be an elliptic curve over a
number field of degree `d` and discriminant `D`, and let `N` be the norm of its tame conductor. The
naive height of `W` is at most `(6 + 1 / (m + 1)) (log N + log |D|) / d + C(d, m)`
(`naiveHeight_le`). Over `ℚ` the invariants `c₄`, `c₆` and `Δ` of a globally minimal equation are
bounded with a smaller constant (`max_le_tameConductor_rpow`), and they bound the Faltings height.

By `naiveHeight_le_of_abc`, the slope `1 + ε` in `abc` gives the slope `6 (1 + ε) / (1 - 5 ε)`. The
proofs insert `Abc.absLogHeight₁_le_relative` or `Abc.absLogHeight₁_le_logRadical_rat`, choose `ε`
and round the constants. The results are read by `Theorems.Szpiro`.
-/

open NumberField Module WeierstrassCurve Real

namespace Szpiro

/-- Let `W` be an elliptic curve over a number field of degree `d` and discriminant `D`, and let `N`
be the norm of its tame conductor. The naive height of `W` is at most
`(6 + 1 / (m + 1)) (log N + log |D|) / d + 7 * 2 ^ 2 ^ ((d + 3)! ^ 160 (36 m + 42) ^ 2)`. -/
theorem naiveHeight_le (m : ℕ) {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    [W.IsElliptic] :
    naiveHeight W ≤
      (6 + 1 / (m + 1)) * ((log W.tameConductor.absNorm + log |(discr F : ℝ)|) / finrank ℚ F) +
        7 * 2 ^ 2 ^ ((finrank ℚ F + 3).factorial ^ 160 * (36 * m + 42) ^ 2) := by
  -- With `ε = 1 / (36 m + 41)` the slope `6 (1 + ε) / (1 - 5 ε)` is `6 + 1 / (m + 1)`. If `C` is
  -- the constant of `abc`, that of Szpiro's inequality is `6 / (1 - 5 ε) ≤ 41 / 6` times
  -- `C + 10000`, which is at most `7 C` since `C` is large.
  have abc (x : F) := Abc.absLogHeight₁_le_relative (36 * m + 40) ℚ (x := x)
  simp only [degreeDiscrError_rat, mul_one] at abc
  have large : (2 : ℝ) ^ 32 ≤ 2 ^ 2 ^ ((finrank ℚ F + 3).factorial ^ 160 * (36 * m + 42) ^ 2) := by
    refine pow_le_pow_right₀ one_le_two (le_trans ?_ Nat.lt_two_pow_self.le)
    exact le_mul_of_one_le_of_le (Nat.one_le_pow _ _ (Nat.factorial_pos _))
      (le_trans (by omega) (Nat.le_self_pow two_ne_zero _))
  generalize (2 : ℝ) ^ 2 ^ ((finrank ℚ F + 3).factorial ^ 160 * (36 * m + 42) ^ 2) = C
    at abc large ⊢
  rw [add_div, ← log_rootDiscr]
  set ε : ℝ := 1 / ((36 * m + 40 : ℕ) + 1) with ε_def
  set s : ℝ := 6 + 1 / (m + 1)
  set N := log W.tameConductor.absNorm / finrank ℚ F
  set δ := log (rootDiscr F)
  have δ_nonneg : 0 ≤ δ := log_rootDiscr_nonneg F
  have C_nonneg : 0 ≤ C := by linarith
  have hε : ε ≤ 1 / 41 := one_div_le_one_div_of_le (by norm_num) (mod_cast (by omega))
  have slope_eq : 6 / (1 - 5 * ε) * (1 + ε) = s := by
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith), ε_def]
    push_cast [s]
    field
  calc naiveHeight W
      ≤ 6 / (1 - 5 * ε) * ((1 + ε) * N + ((1 + ε) * δ + C) + 10000) := by
        refine naiveHeight_le_of_abc (by positivity) (by linarith)
          (by positivity) fun x hx₀ hx₁ => ?_
        rw [← add_assoc, ← mul_add]
        exact abc x hx₀ hx₁
    _ = s * (N + δ) + 6 / (1 - 5 * ε) * (C + 10000) := by
        rw [← slope_eq]
        ring
    _ ≤ s * (N + δ) + 6 / (1 - 5 * (1 / 41)) * (C + 10000) := by gcongr
    _ ≤ s * (N + δ) + 7 * C := by linarith

/-- Let `W` be a globally minimal equation with `Δ ≠ 0`, and let `N` be the norm of the tame
conductor. Then `|c₄| ^ 3`, `c₆ ^ 2` and `1728 |Δ|` are at most
`2 ^ 2 ^ 2 ^ (12 n + 150) * N ^ (6 + 36 / (n + 1))`. -/
theorem max_le_tameConductor_rpow (n : ℕ) {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (minimal : ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) :
    (max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) ≤ (2 : ℝ) ^ 2 ^ 2 ^ (12 * n + 150) *
      (W.baseChange ℚ).tameConductor.absNorm ^ (6 + 36 / (n + 1) : ℝ) := by
  -- With `ε = 1 / (n + 6)` the slope `6 (1 + ε) / (1 - 5 ε)` is `6 + 36 / (n + 1)`. If `C` is the
  -- constant of `abc`, that of Szpiro's inequality for the naive height is `6 / (1 - 5 ε) ≤ 36`
  -- times `C + 10000`, and the logarithm of the constant claimed is `C ^ 2 log 2`.
  have := isElliptic_baseChange hΔ
  obtain ⟨C, hC⟩ : ∃ C : ℕ, 2 ^ 2 ^ (12 * n + 149) = C := exists_eq'
  have large : (2 : ℝ) ^ 16 ≤ C := by
    rw [← hC, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_right₀ one_le_two (le_trans (by omega) Nat.lt_two_pow_self.le)
  have tower_eq : 2 ^ 2 ^ (12 * n + 150) = C ^ 2 := by rw [← hC, ← pow_mul, ← pow_succ]
  set ε : ℝ := 1 / ((n + 5 : ℕ) + 1) with ε_def
  have abc (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) : absLogHeight₁ x ≤ (1 + ε) * logRadical x + C := by
    rw [← hC, Nat.cast_pow, Nat.cast_two]
    refine (Abc.absLogHeight₁_le_logRadical_rat (n + 5) x hx₀ hx₁).trans ?_
    exact add_le_add le_rfl (pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right two_pos (by omega)))
  rw [tower_eq]
  set s : ℝ := 6 + 36 / (n + 1)
  set N := (W.baseChange ℚ).tameConductor.absNorm
  have N_pos : 0 < N := absNorm_tameConductor_pos
  have hε : ε ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (mod_cast (by omega))
  have slope_eq : 6 / (1 - 5 * ε) * (1 + ε) = s := by
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith), ε_def]
    push_cast [s]
    field
  have height_le : naiveHeight (W.baseChange ℚ) ≤ 36 * (C + 10000) + log N * s :=
    calc _ ≤ 6 / (1 - 5 * ε) * ((1 + ε) * log N + C + 10000) := by
          simpa using naiveHeight_le_of_abc (W := W.baseChange ℚ) (by positivity) (by linarith)
            C.cast_nonneg abc
      _ = 6 / (1 - 5 * ε) * (C + 10000) + log N * s := by
          rw [← slope_eq]
          ring
      _ ≤ 6 / (1 - 5 * (1 / 6)) * (C + 10000) + log N * s := by gcongr
      _ = _ := by norm_num
  have constant_le : 1729 * exp (36 * (C + 10000)) ≤ 2 ^ C ^ 2 := by
    grw [show (1729 : ℝ) = 1728 + 1 by norm_num, add_one_le_exp, ← exp_add]
    refine exp_le_two_pow ?_
    push_cast
    nlinarith [large]
  grw [max_le_exp_naiveHeight minimal, height_le, exp_add, ← mul_assoc, constant_le,
    rpow_def_of_pos (mod_cast N_pos)]

/-- The Faltings height of a globally minimal equation is at most
`(1 / 2 + 3 / (n + 1)) log N + 2 ^ 2 ^ (12 n + 150) / 12`, where `N` is the tame conductor. -/
theorem faltingsHeight_le_log_tameConductor (n : ℕ) {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (minimal : ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) :
    W.faltingsHeight ≤ (1 / 2 + 3 / (n + 1)) * log (W.baseChange ℚ).tameConductor.absNorm +
      2 ^ 2 ^ (12 * n + 150) / 12 := by
  -- Let `b` be the right side. The bound of `max_le_tameConductor_rpow` is at most `exp b ^ 12`.
  have := isElliptic_baseChange hΔ
  have bound := max_le_tameConductor_rpow n hΔ minimal
  generalize 2 ^ (12 * n + 150) = e at bound ⊢
  set N := (W.baseChange ℚ).tameConductor.absNorm
  have N_pos : 0 < N := absNorm_tameConductor_pos
  set b := (1 / 2 + 3 / (n + 1)) * log N + 2 ^ e / 12 with hb
  have le_exp : (2 : ℝ) ^ 2 ^ e * N ^ (6 + 36 / (n + 1) : ℝ) ≤ exp b ^ 12 := by
    grw [← one_add_one_eq_two (R := ℝ), add_one_le_exp, ← exp_nat_mul, ← exp_nat_mul,
      rpow_def_of_pos (mod_cast N_pos), ← exp_add, hb]
    push_cast
    ring_nf
    rfl
  obtain ⟨c₄_le, c₆_le, -⟩ : |(W.c₄ : ℝ)| ^ 3 ≤ exp b ^ 12 ∧ (W.c₆ : ℝ) ^ 2 ≤ exp b ^ 12 ∧
      1728 * |(W.Δ : ℝ)| ≤ exp b ^ 12 := by simpa using bound.trans le_exp
  simpa using faltingsHeight_le (one_le_exp (by positivity)) c₄_le c₆_le

end Szpiro

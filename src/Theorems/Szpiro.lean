import Theorems.Bridge.CubeSubSquare
import Lib.Elliptic.GlobalMinimal
import Lib.Elliptic.Tamagawa
import New.Corollaries.Szpiro

/-!
# Szpiro's conjecture

The minimal discriminant of an elliptic curve over a number field is at most a constant times the
power `6 + ε` of its conductor. The theorems are stated with the *tame* conductor, whose exponents
are `0`, `1` and `2` at the primes of good, multiplicative and additive reduction. Classically
it divides the conductor, so the bounds hold a fortiori for the conductor; Mathlib has no conductor,
and this step is not formalised here.

Over `ℚ` a curve is given by a globally minimal equation: it has integer coefficients and `Δ ≠ 0`,
and is minimal over `ℤ_[p]` for every prime `p`. Every elliptic curve over `ℚ` has such an equation
(`exists_globallyMinimal`). The conductor also bounds the Faltings height and the Tamagawa product.
That the area integral converges and that the Tamagawa numbers are finite indices is classical and
not part of the statements.
-/

open UniqueFactorizationMonoid WeierstrassCurve NumberField Module Real

namespace Theorems

/-! ### The rational numbers -/

/-- **Szpiro's conjecture** (early 1980s), in the generalized form with `c₄`. For a globally minimal
Weierstrass equation, `|Δ|` and `|c₄| ^ 3` are at most `C * N ^ (6 + ε)`, where `N` is the tame
conductor and `C` depends on `ε` only. Classically `N` divides the conductor and differs from it at
most at `2` and `3`. -/
theorem szpiro {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) →
      (max |W.Δ| (|W.c₄| ^ 3) : ℤ) ≤ C * (W.baseChange ℚ).tameConductor.absNorm ^ (6 + ε) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 36 by positivity)
  have bound := @Szpiro.max_le_tameConductor_rpow n
  generalize 2 ^ 2 ^ (12 * n + 150) = e at bound
  refine ⟨2 ^ e, fun W hΔ minimal ↦ ?_⟩
  have := isElliptic_baseChange hΔ
  have Δ_nonneg := abs_nonneg W.Δ
  refine le_trans (Int.cast_le.2 (by omega)) ((bound hΔ minimal).trans ?_)
  gcongr
  · exact Nat.one_le_cast.2 absNorm_tameConductor_pos
  · linarith [div_eq_mul_one_div (36 : ℝ) (n + 1)]

/-- **Szpiro's conjecture with an explicit constant**, in the modified form of Oesterlé (1988). For
a globally minimal Weierstrass equation, `|c₄| ^ 3`, `c₆ ^ 2` and `1728 |Δ|` are at most
`K * N ^ (6 + ε)`, where `N` is the tame conductor, `ε = 36 / (n + 1)` and
`K = 2 ^ 2 ^ 2 ^ (12 n + 150)`. -/
theorem szpiro_explicit (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (minimal : ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) :
    (max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) ≤ (2 : ℝ) ^ 2 ^ 2 ^ (12 * n + 150) *
      (W.baseChange ℚ).tameConductor.absNorm ^ (6 + 36 / (n + 1) : ℝ) :=
  Szpiro.max_le_tameConductor_rpow n hΔ minimal

/-- **Szpiro's conjecture for semistable curves.** If `c₄` and `Δ ≠ 0` are coprime, then `|Δ|` and
`|c₄| ^ 3` are at most `C * rad Δ ^ (6 + ε)`. Classically such an equation is minimal and
semistable, with the conductor `rad Δ`; the statement does not include this. -/
theorem szpiro_semistable {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
      (max |W.Δ| (|W.c₄| ^ 3) : ℤ) ≤ C * (radical W.Δ : ℤ) ^ (6 + ε) := by
  -- Apply `abc` to `c₄ ^ 3 - c₆ ^ 2 = 1728 Δ`, where the gcd of the terms divides `1728`.
  obtain ⟨C, C_pos, hC⟩ := Bridge.cube_le_radical_cube_sub_sq (G := 1728) (by norm_num) hε
  refine ⟨C * 1728 ^ (6 + ε), fun W hΔ coprime ↦ ?_⟩
  have gcd_dvd : ((W.c₄ ^ 3).gcd (W.c₆ ^ 2) : ℤ) ∣ 1728 := by
    refine (coprime.pow_left.of_isCoprime_of_dvd_left (Int.gcd_dvd_left ..)).dvd_of_dvd_mul_right ?_
    rw [W.c_relation]
    exact dvd_sub (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  have radical_le : radical (1728 * W.Δ) ≤ 1728 * radical W.Δ :=
    Int.le_of_dvd (by positivity [Int.radical_pos W.Δ])
      (radical_mul_dvd.trans (mul_dvd_mul_right radical_dvd_self _))
  have Δ_le : |W.Δ| ≤ |1728 * W.Δ| := by
    simpa [abs_mul] using le_mul_of_one_le_left (abs_nonneg W.Δ) (show 1 ≤ 1728 by norm_num)
  calc ((max |W.Δ| (|W.c₄| ^ 3) : ℤ) : ℝ) ≤ (max |1728 * W.Δ| (|W.c₄| ^ 3) : ℤ) :=
        Int.cast_le.2 (max_le_max_right _ Δ_le)
    _ ≤ C * (radical (1728 * W.Δ) : ℤ) ^ (6 + ε) :=
        hC W.c₄ W.c₆ _ (by omega) W.c_relation.symm
          (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.1 gcd_dvd))
    _ ≤ C * (1728 * (radical W.Δ : ℤ)) ^ (6 + ε) := by
        gcongr
        · exact mod_cast (Int.radical_pos _).le
        · exact mod_cast radical_le
    _ = C * 1728 ^ (6 + ε) * (radical W.Δ : ℤ) ^ (6 + ε) := by
        rw [Real.mul_rpow (by norm_num) (mod_cast (Int.radical_pos _).le), mul_assoc]

/-- **Frey's height conjecture** (1989) over `ℚ`, in the sharp form. The Faltings height of an
elliptic curve, computed from a globally minimal equation, is at most `(1 / 2 + ε) log N + C`,
where `N` is the tame conductor and `C` depends on `ε` alone. -/
theorem szpiro_faltingsHeight {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) →
      W.faltingsHeight ≤ (1 / 2 + ε) * log (W.baseChange ℚ).tameConductor.absNorm + C := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  refine ⟨_, fun W hΔ minimal ↦
    (Szpiro.faltingsHeight_le_log_tameConductor n hΔ minimal).trans (add_le_add_left ?_ _)⟩
  gcongr
  linarith [div_eq_mul_one_div (3 : ℝ) (n + 1)]

/-- **Frey's height conjecture with an explicit constant**: for `ε = 3 / (n + 1)` the bound of
`szpiro_faltingsHeight` holds with `C = 2 ^ 2 ^ (12 n + 150) / 12`. -/
theorem szpiro_faltingsHeight_explicit (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (minimal : ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) :
    W.faltingsHeight ≤ (1 / 2 + 3 / (n + 1)) * log (W.baseChange ℚ).tameConductor.absNorm +
      2 ^ 2 ^ (12 * n + 150) / 12 :=
  Szpiro.faltingsHeight_le_log_tameConductor n hΔ minimal

/-- **The Tamagawa product is `O(N ^ ε)`**, as de Weger (1998) deduced from Szpiro's conjecture. For
a globally minimal equation the product of the Tamagawa numbers is at most `C * N ^ ε`, where `N` is
the tame conductor and `C` depends on `ε` alone. -/
theorem szpiro_tamagawaProduct {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) →
      W.tamagawaProduct ≤ C * (W.baseChange ℚ).tameConductor.absNorm ^ ε := by
  -- By `szpiro` we have `|Δ| ≤ K N ^ 7`, and the product is `O(|Δ| ^ (1 / k))` for every `k`.
  obtain ⟨K, hK⟩ := szpiro one_pos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 7 by positivity)
  refine ⟨(k + 1 : ℕ) ^ 2 ^ (k + 1) * |K| ^ (1 / (k + 1 : ℕ) : ℝ), fun W hΔ minimal ↦ ?_⟩
  have := isElliptic_baseChange hΔ
  have Δ_le : |(W.Δ : ℝ)| ≤ |K| * (W.baseChange ℚ).tameConductor.absNorm ^ (6 + 1 : ℝ) := by
    grw [← le_abs_self K, ← hK W hΔ minimal, ← le_max_left, Int.cast_abs]
  grw [tamagawaProduct_le hΔ minimal k.succ_pos, Δ_le, mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity), mul_assoc]
  gcongr
  · exact Nat.one_le_cast.2 absNorm_tameConductor_pos
  · push_cast
    linarith

/-- **The Tamagawa product, with an explicit constant.** For every `k ≥ 1` it is at most `k ^ 2 ^ k`
times the `k`-th root of the bound of `szpiro_explicit`. So the tame conductor has the exponent
`(6 + 36 / (n + 1)) / k`, which tends to `0` as `k` grows. -/
theorem szpiro_tamagawaProduct_explicit (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (minimal : ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) :
    W.tamagawaProduct ≤ k ^ 2 ^ k * ((2 : ℝ) ^ 2 ^ 2 ^ (12 * n + 150) *
      (W.baseChange ℚ).tameConductor.absNorm ^ (6 + 36 / (n + 1) : ℝ)) ^ (1 / k : ℝ) := by
  have Δ_nonneg := abs_nonneg W.Δ
  grw [tamagawaProduct_le hΔ minimal hk, ← szpiro_explicit n W hΔ minimal, ← Int.cast_abs]
  gcongr
  omega

/-- Every elliptic curve over `ℚ` has a globally minimal equation, so the theorems above for such
equations apply to it. This is classical. -/
theorem exists_globallyMinimal (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ), W.baseChange ℚ = C • E ∧ W.Δ ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p] :=
  E.exists_forall_isMinimal

/-! ### Number fields -/

/-- **Szpiro's conjecture over a number field.** The norm of the minimal discriminant of an elliptic
curve over `F` is at most `C * N ^ (6 + ε)`, where `N` is the norm of the tame conductor and `C`
depends on `F` and `ε`. -/
theorem szpiro_numberField (F : Type) [Field F] [NumberField F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (E : WeierstrassCurve F) [E.IsElliptic],
      E.minimalDiscriminant.absNorm ≤ C * E.tameConductor.absNorm ^ (6 + ε) := by
  -- Drop the archimedean part of the naive height and exponentiate.
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, bound⟩ : ∃ c : ℝ, ∀ (E : WeierstrassCurve F) [E.IsElliptic], E.naiveHeight ≤
      (6 + 1 / (m + 1)) * ((log E.tameConductor.absNorm + log |(discr F : ℝ)|) / finrank ℚ F) + c :=
    ⟨_, fun E _ ↦ Szpiro.naiveHeight_le m E⟩
  refine ⟨exp ((6 + 1 / (m + 1)) * log |(discr F : ℝ)| + c * finrank ℚ F), fun E _ ↦ ?_⟩
  have d_pos : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  have archimedean : 0 ≤ ∑ σ : F →+* ℂ, log⁺ ‖σ E.j‖ := Finset.sum_nonneg fun _ _ ↦ posLog_nonneg
  have log_nonneg : 0 ≤ log E.tameConductor.absNorm := log_natCast_nonneg _
  specialize bound E
  rw [naiveHeight, ← mul_div_assoc, div_add' _ _ _ d_pos.ne', div_le_div_iff_of_pos_right d_pos]
    at bound
  rw [rpow_def_of_pos (mod_cast absNorm_tameConductor_pos), ← exp_add,
    ← log_le_iff_le_exp (mod_cast absNorm_minimalDiscriminant_pos)]
  linarith [mul_le_mul_of_nonneg_left hm.le log_nonneg]

/-- **The generalized Szpiro conjecture over a number field, with an explicit constant.** Let `F`
have the degree `d` and the discriminant `D`. The left side is the naive height of the curve: the
logarithm of the norm of the minimal discriminant plus the sum of `log⁺ |j|` over the complex
embeddings, divided by `d`; over `ℚ` it is `log (max |Δ| (|c₄| ^ 3))` for a globally minimal
equation. It is at most `(6 + ε) (log N + log |D|) / d + C`, where `N` is the norm of the tame
conductor, `ε = 1 / (m + 1)` and `C = 7 * 2 ^ 2 ^ ((d + 3)! ^ 160 (36 m + 42) ^ 2)`. A constant that
does not depend on `d` is not claimed. -/
theorem szpiro_numberField_explicit (m : ℕ) {F : Type} [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (E : WeierstrassCurve F) [E.IsElliptic] :
    (log E.minimalDiscriminant.absNorm + ∑ σ : F →+* ℂ, log⁺ ‖σ E.j‖) / d ≤
      (6 + 1 / (m + 1)) * ((log E.tameConductor.absNorm + log |(discr F : ℝ)|) / d) +
        7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) := by
  subst hd
  exact Szpiro.naiveHeight_le m E

/-- **The height of the `j`-invariant.** The bound of `szpiro_numberField_explicit` also holds for
the absolute logarithmic height of `j`. -/
theorem szpiro_height_j (m : ℕ) {F : Type} [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (E : WeierstrassCurve F) [E.IsElliptic] :
    absLogHeight₁ E.j ≤
      (6 + 1 / (m + 1)) * ((log E.tameConductor.absNorm + log |(discr F : ℝ)|) / d) +
        7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) := by
  subst hd
  exact absLogHeight₁_j_le.trans (Szpiro.naiveHeight_le m E)

end Theorems

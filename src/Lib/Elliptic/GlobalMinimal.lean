import Lib.Elliptic.Coefficients

/-!
# Globally minimal equations over `ℚ`

Every elliptic curve over `ℚ` has a Weierstrass equation over `ℤ` that is minimal over `ℤ_[p]` for
every prime `p` (`exists_forall_isMinimal`). Take an integral equation of least `|Δ|`. It is locally
minimal at each prime (`IsLocallyMinimal`: no change of variables over `ℤ_[p]` makes each `aᵢ`
divisible by `p ^ i`), since `ℤ` is dense in `ℤ_[p]`; and a locally minimal equation is minimal. The
result is read by `Theorems.exists_globallyMinimal`.

Reference: Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009, VIII.8.3.
-/

open WeierstrassCurve

variable {p : ℕ} [hp : Fact p.Prime]

theorem PadicInt.p_dvd_intCast_iff {z : ℤ} : (p : ℤ_[p]) ∣ z ↔ (p : ℤ) ∣ z := by
  simpa using PadicInt.pow_p_dvd_int_iff 1 z

namespace Tate

variable {W V : WeierstrassCurve ℤ_[p]}

/-- If a change of variables `(u, r, s, t)` over `ℚ_[p]` leads from a locally minimal equation to
an integral one, then `u⁻¹` is integral. -/
theorem IsLocallyMinimal.norm_inv_le_one (minimal : IsLocallyMinimal W) {C : VariableChange ℚ_[p]}
    (hC : C • W.baseChange ℚ_[p] = V.baseChange ℚ_[p]) : ‖(C.u : ℚ_[p])⁻¹‖ ≤ 1 := by
  -- Otherwise `p` divides `u`. The translate of `W` by `r`, `s`, `t` has the coefficients
  -- `u ^ i aᵢ`, with `aᵢ` those of `V`, so `r`, `s`, `t` are integral, against minimality.
  refine (norm_inv _).trans_le (inv_le_one_of_one_le₀ (le_of_not_gt fun norm_lt => ?_))
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p], (u : ℚ_[p]) = C.u := ⟨⟨_, norm_lt.le⟩, rfl⟩
  have p_dvd : (p : ℤ_[p]) ∣ u := u.norm_lt_one_iff_dvd.1 (by rwa [PadicInt.norm_def, hu])
  let U : WeierstrassCurve ℤ_[p] :=
    ⟨u ^ 1 * V.a₁, u ^ 2 * V.a₂, u ^ 3 * V.a₃, u ^ 4 * V.a₄, u ^ 6 * V.a₆⟩
  have translate : (⟨1, C.r, C.s, C.t⟩ : VariableChange ℚ_[p]) • W.baseChange ℚ_[p] =
      U.baseChange ℚ_[p] := by
    simp only [WeierstrassCurve.ext_iff, variableChange_def] at hC ⊢
    simpa [U, baseChange, hu, inv_mul_eq_iff_eq_mul₀] using hC
  have integral (W : WeierstrassCurve ℤ_[p]) : (W.baseChange ℚ_[p]).IsIntegral ℤ_[p] := ⟨W, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : VariableChange ℤ_[p], D.baseChange ℚ_[p] = ⟨1, C.r, C.s, C.t⟩ :=
    variableChange_integral_of_u_integral (u := 1) translate (by simp)
  have descends : D • W = U :=
    map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]) <|
      (W.map_variableChange D _).symm.trans ((congrArg (· • _) hD).trans translate)
  have dvd (i : ℕ) (a : ℤ_[p]) : (p : ℤ_[p]) ^ i ∣ u ^ i * a :=
    (pow_dvd_pow_of_dvd p_dvd i).mul_right a
  exact minimal D (by simp only [descends, HasCoefficientOrders, U, dvd, and_self])

open IsDedekindDomain.HeightOneSpectrum in
/-- A locally minimal equation is minimal. -/
theorem IsLocallyMinimal.isMinimal (minimal : IsLocallyMinimal W) :
    (W.baseChange ℚ_[p]).IsMinimal ℤ_[p] := by
  -- A change of variables to an integral equation multiplies `Δ` by the integer `u⁻¹²`.
  have integral : (W.baseChange ℚ_[p]).IsIntegral ℤ_[p] := ⟨W, rfl⟩
  refine ⟨by simpa, fun C hC _ => ?_⟩
  obtain ⟨V, hV⟩ := id hC
  obtain ⟨v, hv⟩ : ∃ v : ℤ_[p], v = (C.u : ℚ_[p])⁻¹ := ⟨⟨_, minimal.norm_inv_le_one hV⟩, rfl⟩
  simp only [one_smul]
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, ← hv]
  exact mul_le_of_le_one_left' (pow_le_one' (valuation_le_one _ v) _)

variable (p) in
/-- An equation over `ℤ` with the least `|Δ| ≠ 0` among the integral equations of the curve is
locally minimal at every prime. -/
theorem IsLocallyMinimal.of_abs_Δ_le {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (hW : ∀ (C : VariableChange ℚ) (V : WeierstrassCurve ℤ),
      V.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |V.Δ|) :
    IsLocallyMinimal (W.baseChange ℤ_[p]) := by
  -- Let `p ^ i ∣ aᵢ` after a change of variables over `ℤ_[p]`. Divisibility is an open condition
  -- and `ℤ` is dense, so we may take the translation over `ℤ`.
  rintro ⟨u, r, s, t⟩
  have isOpen (i : ℕ) {f : ℤ_[p] × ℤ_[p] × ℤ_[p] → ℤ_[p]} (hf : Continuous f) :
      IsOpen {x | (p : ℤ_[p]) ^ i ∣ f x} := by
    simp only [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    exact isOpen_lt hf.norm continuous_const
  induction r, s, t using PadicInt.denseRange_intCast.induction_on₃ with
  | hp =>
    simp only [← Set.compl_ofPred, isClosed_compl_iff, HasCoefficientOrders, variableChange_def]
    apply_rules [IsOpen.and, isOpen] <;> fun_prop
  | h r s t => ?_
  -- The unit `u` does not matter.
  intro orders
  let U := (⟨1, r, s, t⟩ : VariableChange ℤ) • W
  obtain ⟨⟨α₁, h₁⟩, ⟨α₂, h₂⟩, ⟨α₃, h₃⟩, ⟨α₄, h₄⟩, α₆, h₆⟩ : (p : ℤ) ^ 1 ∣ U.a₁ ∧
      (p : ℤ) ^ 2 ∣ U.a₂ ∧ (p : ℤ) ^ 3 ∣ U.a₃ ∧ (p : ℤ) ^ 4 ∣ U.a₄ ∧ (p : ℤ) ^ 6 ∣ U.a₆ := by
    simpa [HasCoefficientOrders, variableChange_def, (u⁻¹.isUnit.pow _).dvd_mul_left, U,
      baseChange, ← PadicInt.pow_p_dvd_int_iff, ← PadicInt.p_dvd_intCast_iff] using orders
  -- The same translation with `u = p` leads to the integral equation `V` of the `αᵢ = aᵢ / p ^ i`.
  let C : VariableChange ℚ := ⟨.mk0 p (mod_cast hp.out.ne_zero), r, s, t⟩
  let V : WeierstrassCurve ℤ := ⟨α₁, α₂, α₃, α₄, α₆⟩
  have scaling : V.baseChange ℚ = C • W.baseChange ℚ := by
    -- The coefficients on the right are those of `U`, divided by `p ^ i`.
    simp only [U, variableChange_def, inv_one, Units.val_one, one_pow, one_mul] at h₁ h₂ h₃ h₄ h₆
    ext <;> simp [V, C, variableChange_def, baseChange, eq_inv_mul_iff_mul_eq₀, hp.out.ne_zero] <;>
      norm_cast <;> grind
  have Δ_eq : (V.Δ : ℚ) = W.Δ / p ^ 12 := by
    simpa [variableChange_Δ, baseChange, C, div_eq_inv_mul] using congrArg Δ scaling
  have minimal : |(W.Δ : ℚ)| ≤ |(V.Δ : ℚ)| := mod_cast hW _ V scaling
  rw [Δ_eq, abs_div, abs_pow, Nat.abs_cast] at minimal
  exact minimal.not_gt (div_lt_self (by simpa) (one_lt_pow₀ (mod_cast hp.out.one_lt) (by simp)))

end Tate

/-- Every elliptic curve over `ℚ` has an equation over `ℤ` that is minimal at every prime. -/
theorem WeierstrassCurve.exists_forall_isMinimal (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ), W.baseChange ℚ = C • E ∧ W.Δ ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p] := by
  -- Scaling by a common denominator gives an integral equation. Take one of least `|Δ|`.
  have nonempty : ∃ W : WeierstrassCurve ℤ, ∃ C : VariableChange ℚ, W.baseChange ℚ = C • E := by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
      ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆]
    choose a ha using hb
    have b_ne : ((b : ℤ) : ℚ) ≠ 0 := mod_cast nonZeroDivisors.coe_ne_zero b
    refine ⟨⟨a 0, b * a 1, b ^ 2 * a 2, b ^ 3 * a 3, b ^ 5 * a 4⟩,
      ⟨(Units.mk0 _ b_ne)⁻¹, 0, 0, 0⟩, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at ha
    ext <;> simp [baseChange, variableChange_def, ha] <;> ring
  obtain ⟨W, ⟨C, hC⟩, least⟩ :=
    exists_minimalFor_of_wellFoundedLT _ (fun W : WeierstrassCurve ℤ ↦ W.Δ.natAbs) nonempty
  have hΔ : W.Δ ≠ 0 := by
    simpa [baseChange, variableChange_Δ, E.isUnit_Δ.ne_zero] using congrArg (Δ · ≠ 0) hC
  refine ⟨C, W, hC, hΔ, fun p _ ↦
    (Tate.IsLocallyMinimal.of_abs_Δ_le p hΔ fun D V hV ↦ ?_).isMinimal⟩
  have le_of_ge : V.Δ.natAbs ≤ W.Δ.natAbs → W.Δ.natAbs ≤ V.Δ.natAbs :=
    least ⟨D * C, by rw [hV, hC, mul_smul]⟩
  simp only [Int.abs_eq_natAbs]
  omega

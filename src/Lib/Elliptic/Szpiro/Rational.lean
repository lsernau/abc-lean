import Lib.Elliptic.Coefficients
import Lib.Elliptic.Szpiro.Field

/-!
# The naive height of an elliptic curve over `ℚ`

Let `W` be a Weierstrass equation over `ℤ` with `Δ ≠ 0` that is minimal over `ℤ_[p]` for every prime
`p`. Then `Δ` has the order of the minimal discriminant at each prime
(`minimalDiscriminantExponent_eq`), so the naive height of the curve is `log (max |Δ| |c₄ ^ 3|)`
(`naiveHeight_eq_log_max`). Hence `|c₄| ^ 3`, `c₆ ^ 2` and `1728 |Δ|` are bounded in terms of the
naive height (`max_le_exp_naiveHeight`). This turns Szpiro's inequality for the naive height into
the modified Szpiro inequality of `New.Corollaries.Szpiro`.

Reference: Oesterlé, Nouvelles approches du « théorème » de Fermat, Sém. Bourbaki 694, 1988;
Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009, VIII.11.
-/

open WeierstrassCurve NumberField IsDedekindDomain Real

namespace WeierstrassCurve

variable {W : WeierstrassCurve ℤ} {v : HeightOneSpectrum (𝓞 ℚ)}

/-- A rational number is integral at the prime `v` above `p` if and only if it lies in `ℤ_[p]`. -/
theorem ord_nonneg_iff_norm_le {x : ℚ} : 0 ≤ v.ord x ↔ ‖(x : ℚ_[v.p])‖ ≤ 1 := by
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast, v.ord_eq_padicValRat]

/-- An equation over `ℤ` with nonzero discriminant defines an elliptic curve over `ℚ`. -/
theorem isElliptic_baseChange (hΔ : W.Δ ≠ 0) : (W.baseChange ℚ).IsElliptic :=
  ⟨by simpa [baseChange]⟩

variable [(W.baseChange ℚ).IsElliptic]
  (hW : ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p])
include hW

/-- A globally minimal equation has the minimal discriminant at each prime. -/
theorem minimalDiscriminantExponent_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    (W.baseChange ℚ).minimalDiscriminantExponent v = v.ord (W.baseChange ℚ).Δ := by
  -- A minimal model `C • W` at `v` is defined over `ℤ_[p]`, where `W` is minimal; so the
  -- discriminant of `W` divides that of `C • W` in `ℤ_[p]`.
  set E := W.baseChange ℚ
  have integral : ((1 : VariableChange ℚ) • E).IsIntegral (v.valuation ℚ).integer :=
    ⟨W.baseChange _, one_smul ..⟩
  refine le_antisymm (by simpa using minimalDiscriminantExponent_le integral) ?_
  obtain ⟨C, ⟨V, hV⟩, ord_eq⟩ := E.exists_ord_Δ_eq_minimalDiscriminantExponent v
  let p := v.p
  let lift (x : (v.valuation ℚ).integer) : ℤ_[p] :=
    ⟨(x : ℚ), ord_nonneg_iff_norm_le.1 (v.ord_nonneg_iff.2 x.2)⟩
  let U : WeierstrassCurve ℤ_[p] := ⟨lift V.a₁, lift V.a₂, lift V.a₃, lift V.a₄, lift V.a₆⟩
  have U_eq : U.baseChange ℚ_[p] = (C • E).baseChange ℚ_[p] := hV ▸ rfl
  obtain ⟨z, hz⟩ : (W.baseChange ℤ_[p]).Δ ∣ U.Δ :=
    (hW p).Δ_dvd (u := C.baseChange ℚ_[p]) (U_eq.trans (map_variableChange E C _).symm)
  have quotient : (((C • E).Δ / E.Δ : ℚ) : ℚ_[p]) = z := by
    rw [Rat.cast_div, div_eq_iff (mod_cast E.isUnit_Δ.ne_zero), mul_comm]
    simpa [hz, E, baseChange] using congr(($U_eq).Δ).symm
  have nonneg : 0 ≤ v.ord ((C • E).Δ / E.Δ) := ord_nonneg_iff_norm_le.2 (quotient ▸ z.2)
  simpa [← ord_eq, Valuation.ord_div, (C • E).isUnit_Δ.ne_zero, E.isUnit_Δ.ne_zero] using nonneg

/-- Over `ℚ` the naive height is `log (max |Δ| |c₄ ^ 3|)` for a globally minimal equation. -/
theorem naiveHeight_eq_log_max :
    naiveHeight (W.baseChange ℚ) = log (max |W.Δ| (|W.c₄| ^ 3) : ℤ) := by
  have pos : 0 < |(W.Δ : ℝ)| := by simpa [baseChange] using (W.baseChange ℚ).isUnit_Δ
  have disc : log (W.baseChange ℚ).minimalDiscriminant.absNorm = log |(W.Δ : ℝ)| :=
    calc _ = primeAverage (K := ℚ) fun v => v.ord (W.baseChange ℚ).Δ := by
          simp [← minimalDiscriminantExponent_eq hW, ← log_absNorm_minimalDiscriminant]
      _ = _ := by simp [primeAverage_ord, normalizedLogAbsNorm, baseChange]
  calc naiveHeight (W.baseChange ℚ)
      = log |(W.Δ : ℝ)| + log (max 1 (|(W.c₄ : ℝ)| ^ 3 / |(W.Δ : ℝ)|)) := by
        rw [naiveHeight, disc, j_eq_div, ← posLog_eq_log_max_one (by positivity)]
        simp [baseChange, Embeddings.card]
    _ = _ := by
        push_cast
        rw [← log_mul pos.ne' (by positivity), mul_max_of_nonneg _ _ pos.le, mul_one,
          mul_div_cancel₀ _ pos.ne']

/-- For a globally minimal equation of naive height `H`, the numbers `|c₄| ^ 3`, `c₆ ^ 2` and
`1728 |Δ|` are at most `1729 exp H`, because `c₆ ^ 2 = c₄ ^ 3 - 1728 Δ`. -/
theorem max_le_exp_naiveHeight : (max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) ≤
    1729 * exp (naiveHeight (W.baseChange ℚ)) := by
  have hΔ : W.Δ ≠ 0 := by simpa [baseChange] using (W.baseChange ℚ).isUnit_Δ
  rw [naiveHeight_eq_log_max hW, exp_log (by positivity)]
  norm_cast
  grind [W.c_relation, abs_pow W.c₄ 3]

end WeierstrassCurve

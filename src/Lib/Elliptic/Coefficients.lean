import Mathlib

/-!
# Orders of Weierstrass coefficients and minimal equations

This file prepares the local study of an elliptic curve: it estimates the `p`-adic order of the
discriminant and describes minimal equations. Here `W` is a Weierstrass equation over `ℤ_[p]`
with the usual quantities `aᵢ`, `bᵢ` and `Δ`, and `HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆` says that
`p ^ i₁ ∣ a₁`, …, `p ^ i₆ ∣ a₆`.

Lower bounds for the orders of the `aᵢ` give lower bounds for those of the `bᵢ` (`pow_dvd_b`), and
these give one for the order of `Δ` (`pow_dvd_Δ`). An equation is *locally minimal* if no change of
variables over `ℤ_[p]` makes each `aᵢ` divisible by `p ^ i`. A minimal equation with `Δ ≠ 0`
is locally minimal (`IsLocallyMinimal.of_isMinimal`), since its discriminant divides that of every
integral equation of the curve (`IsMinimal.Δ_dvd`). These facts are used in the bounds for minimal
discriminants and Tamagawa numbers.
-/

open WeierstrassCurve

open IsDedekindDomain.HeightOneSpectrum in
/-- The discriminant of a minimal equation divides that of every integral equation of the curve. -/
theorem WeierstrassCurve.IsMinimal.Δ_dvd {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {W W' : WeierstrassCurve R} {u : VariableChange K}
    (minimal : (W.baseChange K).IsMinimal R) (hu : W'.baseChange K = u • W.baseChange K) :
    W.Δ ∣ W'.Δ := by
  have integral : (u • W.baseChange K).IsIntegral R := ⟨W', hu.symm⟩
  have aux_le : valuation_Δ_aux R (u • W.baseChange K) ≤ valuation_Δ_aux R (W.baseChange K) := by
    simpa using minimal.val_Δ_maximal.le integral
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    ← hu] at aux_le
  have integers : (valuation K (IsDiscreteValuationRing.maximalIdeal R)).Integers R :=
    ⟨IsFractionRing.injective R K, valuation_le_one _,
      fun _ ↦ IsDiscreteValuationRing.exists_lift_of_le_one⟩
  exact integers.dvd_of_le (by simpa [baseChange] using aux_le)

/-! ### Orders of the coefficients at a prime -/

variable {p : ℕ} [Fact p.Prime]

theorem PadicInt.pow_p_dvd_iff_le_valuation {z : ℤ_[p]} (hz : z ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ z ↔ n ≤ z.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation z hz, Ideal.mem_span_singleton]

namespace Tate

/-- If `x ^ i ∣ a`, `x ^ j ∣ b` and `n ≤ i + j`, then `x ^ n ∣ a * b`. -/
theorem pow_dvd_mul_of_le {M : Type*} [CommMonoid M] {x a b : M} {i j n : ℕ} (ha : x ^ i ∣ a)
    (hb : x ^ j ∣ b) (hn : n ≤ i + j := by omega) : x ^ n ∣ a * b :=
  (pow_dvd_pow x hn).trans (by simpa only [pow_add] using mul_dvd_mul ha hb)

/-- If `x ^ i ∣ a` and `n ≤ 2 * i`, then `x ^ n ∣ a ^ 2`. -/
theorem pow_dvd_sq_of_le {M : Type*} [CommMonoid M] {x a : M} {i n : ℕ} (ha : x ^ i ∣ a)
    (hn : n ≤ 2 * i := by omega) : x ^ n ∣ a ^ 2 := by
  simpa only [sq] using pow_dvd_mul_of_le ha ha

/-- The coefficient `a₁` of `W` has order at least `i₁` at `p`, and so on up to `a₆` and `i₆`. -/
def HasCoefficientOrders (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

variable {W : WeierstrassCurve ℤ_[p]}

/-- Lower bounds for the orders of the `aᵢ` give lower bounds for those of `b₂ = a₁² + 4 a₂`,
`b₄ = 2 a₄ + a₁ a₃`, `b₆ = a₃² + 4 a₆` and `b₈ = a₁² a₆ + 4 a₂ a₆ - a₁ a₃ a₄ + a₂ a₃² - a₄²`: in
each case the least of the bounds for the terms. -/
theorem pow_dvd_b {i₁ i₂ i₃ i₄ i₆ : ℕ} (hW : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) :
    (p : ℤ_[p]) ^ (2 * i₁ ⊓ i₂) ∣ W.b₂ ∧ (p : ℤ_[p]) ^ (i₄ ⊓ (i₁ + i₃)) ∣ W.b₄ ∧
      (p : ℤ_[p]) ^ (2 * i₃ ⊓ i₆) ∣ W.b₆ ∧
      (p : ℤ_[p]) ^ ((2 * i₁ ⊓ i₂ + i₆) ⊓ (i₁ + i₃ + i₄) ⊓ (i₂ + 2 * i₃) ⊓ (2 * i₄)) ∣ W.b₈ := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := hW
  have hb₂ := min_pow_dvd_add (pow_dvd_sq_of_le ha₁ le_rfl) (ha₂.mul_left 4)
  have ha₁₃ := pow_dvd_mul_of_le ha₁ ha₃ le_rfl
  have ha₃₃ := pow_dvd_sq_of_le ha₃ le_rfl
  refine ⟨hb₂, min_pow_dvd_add (ha₄.mul_left 2) ha₁₃, min_pow_dvd_add ha₃₃ (ha₆.mul_left 4), ?_⟩
  rw [b₈, ← add_mul]
  exact (((pow_dvd_mul_of_le hb₂ ha₆).sub (pow_dvd_mul_of_le ha₁₃ ha₄)).add
    (pow_dvd_mul_of_le ha₂ ha₃₃)).sub (pow_dvd_sq_of_le ha₄)

/-- If `b₂`, `b₄`, `b₆`, `b₈` have orders at least `j₂`, `j₄`, `j₆`, `j₈`, then the order of
`Δ = b₂ b₄ b₆ + 32 b₄ b₈ - b₂² b₈ - 27 b₆²` is at least the least of the resulting bounds for its
four terms. -/
theorem pow_dvd_Δ {j₂ j₄ j₆ j₈ n : ℕ} (hW : (p : ℤ_[p]) ^ j₂ ∣ W.b₂ ∧ (p : ℤ_[p]) ^ j₄ ∣ W.b₄ ∧
      (p : ℤ_[p]) ^ j₆ ∣ W.b₆ ∧ (p : ℤ_[p]) ^ j₈ ∣ W.b₈)
    (hn : n ≤ (j₂ + j₄ + j₆) ⊓ (j₄ + j₈) ⊓ (2 * j₂ + j₈) ⊓ (2 * j₆) := by omega) :
    (p : ℤ_[p]) ^ n ∣ W.Δ := by
  obtain ⟨h₂, h₄, h₆, h₈⟩ := hW
  have Δ_eq : W.Δ = W.b₂ * W.b₄ * W.b₆ + 32 * W.b₄ * W.b₈ - W.b₂ ^ 2 * W.b₈ - 27 * W.b₆ ^ 2 := by
    rw [WeierstrassCurve.Δ]
    linear_combination -8 * W.b₄ * W.b_relation
  rw [Δ_eq]
  refine ((dvd_add ?_ ?_).sub ?_).sub (.mul_left (pow_dvd_sq_of_le h₆) 27)
  · exact pow_dvd_mul_of_le (pow_dvd_mul_of_le h₂ h₄ le_rfl) h₆
  · exact pow_dvd_mul_of_le (h₄.mul_left 32) h₈
  · exact pow_dvd_mul_of_le (pow_dvd_sq_of_le h₂ le_rfl) h₈

/-! ### Minimal equations -/

/-- The equation is minimal over `ℤ_[p]`: no change of variables over `ℤ_[p]` gives `p ^ i ∣ aᵢ` for
all `i`. Otherwise, dividing each `aᵢ` by `p ^ i` would give an integral equation with a
discriminant of smaller order; this is the last step of Tate's algorithm. -/
def IsLocallyMinimal (W : WeierstrassCurve ℤ_[p]) : Prop :=
  ∀ C : VariableChange ℤ_[p], ¬HasCoefficientOrders (C • W) 1 2 3 4 6

/-- An equation with `Δ ≠ 0` whose discriminant has the least order among the integral equations of
the curve is locally minimal. -/
theorem IsLocallyMinimal.of_isMinimal (hΔ : W.Δ ≠ 0)
    (minimal : (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) : IsLocallyMinimal W := by
  -- If `p ^ i` divides each `aᵢ`, scaling by `p` leads to the integral equation `V` of the
  -- `αᵢ = aᵢ / p ^ i`, whose discriminant has a smaller order.
  rintro C ⟨⟨α₁, h₁⟩, ⟨α₂, h₂⟩, ⟨α₃, h₃⟩, ⟨α₄, h₄⟩, α₆, h₆⟩
  have p_ne : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  let V : WeierstrassCurve ℤ_[p] := ⟨α₁, α₂, α₃, α₄, α₆⟩
  let D : VariableChange ℚ_[p] := ⟨.mk0 p p_ne, 0, 0, 0⟩ * C.baseChange ℚ_[p]
  have scaling : D • W.baseChange ℚ_[p] = V.baseChange ℚ_[p] := by
    rw [mul_smul, show C.baseChange ℚ_[p] • W.baseChange ℚ_[p] = (C • W).baseChange ℚ_[p] from
      W.map_variableChange C _]
    generalize C • W = U at *
    ext <;> simp [V, variableChange_def, baseChange, *]
  have Δ_eq : W.Δ = (p * C.u) ^ 12 * V.Δ := by
    have map_eq : (V.Δ : ℚ_[p]) = (D.u⁻¹ : ℚ_[p]ˣ) ^ 12 * W.Δ := by
      simpa [variableChange_Δ, baseChange] using congr(($scaling).Δ).symm
    have u_eq : (D.u : ℚ_[p]) = p * (C.u : ℤ_[p]) := rfl
    exact PadicInt.ext (by simp [map_eq, ← u_eq])
  have unit : (p * C.u : ℤ_[p]) ^ 12 ∣ 1 := by
    have V_ne : V.Δ ≠ 0 := right_ne_zero_of_mul (Δ_eq ▸ hΔ)
    rw [← mul_dvd_mul_iff_right V_ne, ← Δ_eq, one_mul]
    exact minimal.Δ_dvd scaling.symm
  exact PadicInt.prime_p.not_dvd_one (((dvd_mul_right ..).pow (by simp)).trans unit)

end Tate

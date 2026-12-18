import Lib.Modular.Expansions.Holomorphic

/-!
# The `q`-expansions of `E₄`, `E₆` and `Δ`

This file gives the expansions in `q = exp (2 π i τ)` of the Eisenstein series `E₄`, `E₆` and the
discriminant `Δ`, and the bounds on the upper half-plane that follow from them. One has
`E₄ = 1 + 240 ∑ σ₃(n) qⁿ`, `E₆ = 1 - 504 ∑ σ₅(n) qⁿ` and `Δ = q ∏ (1 - qⁿ) ^ 24`. So each monomial
`E₄ ^ a E₆ ^ b Δ ^ n` with `a, b ∈ ℕ` and `n ∈ ℤ` has an expansion `qⁿ + ⋯`
(`startsWith_levelOneMonomial`) with integer coefficients (`levelOneMonomial_mem_coeffSubring`). For
use at level `N` it is written in `q_N = exp (2 π i τ / N)`. Comparison with a binomial series
bounds `E₄`, `E₆` and `Δ` on `Im τ ≥ 1 / 2` (`norm_E₄_le`, `norm_E₆_le`, `norm_discriminant_mem`).
`Lib.Modular.Expansions.JInvariant` deduces the expansion and
the size of `j`.

Reference: Serre, A Course in Arithmetic, 1973, ch. VII §4.
-/

open UpperHalfPlane ModularForm Derivative Real LaurentSeries
open Function.Periodic (qParam)
open scoped PowerSeries MatrixGroups ArithmeticFunction.sigma

namespace Modular

/-! ### Expansions -/

/-- A modular form of level one is the sum of its `q`-expansion at every point of `ℍ`. -/
theorem hasQExpansion_modularForm {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    HasQExpansion 1 F (qExpansion 1 F) :=
  hasQExpansion_ofPowerSeries_iff.2 fun τ => by
    simpa using ModularForm.hasSum_qExpansion F one_pos one_mem_strictPeriods_SL τ

theorem qExpansion_E₄_coeff (n : ℕ) :
    (qExpansion 1 E₄).coeff n = if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
  norm_num [E₄, EisensteinSeries.E_qExpansion_coeff _ (show Even 4 by decide),
    show bernoulli 4 = -1 / 30 by decide +kernel]

theorem qExpansion_E₆_coeff (n : ℕ) :
    (qExpansion 1 E₆).coeff n = if n = 0 then 1 else -504 * (σ 5 n : ℂ) := by
  norm_num [E₆, EisensteinSeries.E_qExpansion_coeff _ (show Even 6 by decide),
    show bernoulli 6 = 1 / 42 by decide +kernel]

/-- Euler's pentagonal series is the expansion of `∏ (1 - q ^ n)`. -/
theorem hasQExpansion_eulerFunction : HasQExpansion 1 (fun τ => eulerFunction (qParam 1 τ))
    (HahnSeries.ofPowerSeries ℤ ℂ (.pentagonalSeries ℂ)) :=
  hasQExpansion_ofPowerSeries_iff.2 fun τ => by
    simpa using hasSum_eulerFunction_pentagonalSeries (norm_qParam_lt_one 1 τ)

theorem discriminant_eq_mul_eulerFunction (τ : ℍ) :
    discriminant τ = qParam 1 τ * eulerFunction (qParam 1 τ) ^ 24 := by
  simpa [discriminant_eq_q_prod, eta_q, Function.Periodic.qParam_ne_zero] using
    ((hasProd_eulerFunction (norm_qParam_lt_one 1 τ)).pow 24).tprod_eq

theorem hasQExpansion_discriminant : HasQExpansion 1 discriminant (qExpansion 1 discriminant) :=
  hasQExpansion_modularForm (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

/-- The expansion of `Δ` is `q ∏ (1 - qⁿ) ^ 24`. -/
theorem qExpansion_discriminant : (qExpansion 1 discriminant : ℂ⸨X⸩) =
    .single 1 1 * (PowerSeries.pentagonalSeries ℂ : ℂ⸨X⸩) ^ 24 :=
  hasQExpansion_discriminant.unique <| by
    simpa [Pi.mul_def, ← discriminant_eq_mul_eulerFunction] using
      (hasQExpansion_single 1 1).mul (hasQExpansion_eulerFunction.pow 24)

theorem coeff_zero_pentagonalSeries : (PowerSeries.pentagonalSeries ℂ).coeff 0 = 1 := by
  simpa [pentagonal] using PowerSeries.coeff_pentagonalSeries_pentagonal ℂ 0

/-- The expansion of `Δ` has the leading term `q`. -/
theorem startsWith_discriminant : StartsWith (qExpansion 1 discriminant : ℂ⸨X⸩) 1 1 := by
  rw [qExpansion_discriminant]
  generalize 24 = k
  simpa [↓coeff_zero_pentagonalSeries] using
    (startsWith_single 1 1).mul ((startsWith_ofPowerSeries (.pentagonalSeries ℂ)).pow k)

variable (N : ℕ) [NeZero N] (a b : ℕ) (n : ℤ)

/-- The expansion of `E₄ ^ a E₆ ^ b Δ ^ n` in `q_N` is the corresponding product of the expansions
in `q`, with `q_N ^ N` substituted for `q`. -/
theorem hasQExpansion_monomial : HasQExpansion N (⇑E₄ ^ a * ⇑E₆ ^ b * discriminant ^ n)
    (substXPow N
      (qExpansion 1 E₄ ^ a * qExpansion 1 E₆ ^ b * qExpansion 1 discriminant ^ n)) := by
  have product :=
    (((hasQExpansion_modularForm E₄).pow a).mul ((hasQExpansion_modularForm E₆).pow b)).mul
    (hasQExpansion_discriminant.zpow discriminant_ne_zero n)
  exact (hasQExpansion_substXPow_iff (one_mul N)).2 product

/-- The weakly holomorphic modular form `E₄ ^ a E₆ ^ b Δ ^ n` of level one, for an integer `n`,
together with its Laurent expansion in `q_N = exp (2 π i τ / N)`. -/
noncomputable def levelOneMonomial : QSeriesFunction N :=
  (hasQExpansion_monomial N a b n).toQSeriesFunction

@[simp] theorem levelOneMonomial_apply (τ : ℍ) :
    levelOneMonomial N a b n τ = E₄ τ ^ a * E₆ τ ^ b * discriminant τ ^ n := (rfl)

/-- The leading term of `E₄ ^ a E₆ ^ b Δ ^ n` is `q ^ n = q_N ^ (N n)`. -/
theorem startsWith_levelOneMonomial : StartsWith (levelOneMonomial N a b n).series (N * n) 1 := by
  have numerator := ((startsWith_ofPowerSeries (qExpansion 1 E₄)).pow a).mul
    ((startsWith_ofPowerSeries (qExpansion 1 E₆)).pow b)
  rw [qExpansion_E₄_coeff, qExpansion_E₆_coeff] at numerator
  simpa [levelOneMonomial] using (numerator.mul (startsWith_discriminant.zpow n)).substXPow N

variable {N a b n} in
/-- The expansion of `E₄ ^ a E₆ ^ b Δ ^ n` has integer coefficients, so they lie in every subring
`S` of `ℂ`. -/
theorem levelOneMonomial_mem_coeffSubring (S : Subring ℂ) :
    (levelOneMonomial N a b n).series ∈ coeffSubring S := by
  have h₄ : ↑(qExpansion 1 E₄) ∈ coeffSubring S :=
    ofPowerSeries_mem_coeffSubring fun n => by simp [qExpansion_E₄_coeff, ite_mem, mul_mem]
  have h₆ : ↑(qExpansion 1 E₆) ∈ coeffSubring S :=
    ofPowerSeries_mem_coeffSubring fun n => by simp [qExpansion_E₆_coeff, ite_mem, mul_mem]
  have euler : HahnSeries.ofPowerSeries ℤ ℂ (.pentagonalSeries ℂ) ∈ coeffSubring S :=
    ofPowerSeries_mem_coeffSubring fun n => by
      simp only [PowerSeries.pentagonalSeries, PowerSeries.coeff_mk]
      split_ifs <;> simp [pow_mem]
  have hΔ : ↑(qExpansion 1 discriminant) ∈ coeffSubring S := by
    rw [qExpansion_discriminant]
    generalize 24 = k
    exact mul_mem (single_mem_coeffSubring 1 S.one_mem) (pow_mem euler k)
  exact substXPow_mem_coeffSubring N (mul_mem (mul_mem (pow_mem h₄ a) (pow_mem h₆ b))
    (startsWith_discriminant.zpow_mem_coeffSubring hΔ n))

/-- Every endomorphism `e` of `ℂ` fixes the expansion of `E₄ ^ a E₆ ^ b Δ ^ n`, since the
coefficients lie in the subring fixed by `e`. -/
theorem mapRingHom_levelOneMonomial (e : ℂ →+* ℂ) :
    mapRingHom e (levelOneMonomial N a b n).series = (levelOneMonomial N a b n).series := by
  ext m
  exact levelOneMonomial_mem_coeffSubring (e.eqLocus (.id ℂ)) m

/-! ### Bounds -/

variable {τ : ℍ}

/-- If `f = 1 + ∑ aₙ qⁿ` with `|aₙ| ≤ C nᵏ`, then `|f τ - 1| ≤ C k! |q| / (1 - 1 / 20) ^ (k + 1)`
for `Im τ ≥ 1 / 2`, where `|q| ≤ 1 / 20`. -/
theorem HasQExpansion.norm_sub_one_le {f : ℍ → ℂ} {P : ℂ⟦X⟧} {C : ℝ} {k : ℕ}
    (hf : HasQExpansion 1 f (HahnSeries.ofPowerSeries ℤ ℂ P)) (zero : P.coeff 0 = 1)
    (growth : ∀ n : ℕ, ‖P.coeff (n + 1)‖ ≤ C * ((n + 1) ^ k : ℕ)) (hτ : 1 / 2 ≤ τ.im) :
    ‖f τ - 1‖ ≤ C * k.factorial * ‖qParam 1 τ‖ / (1 - 1 / 20) ^ (k + 1) := by
  -- Compare with the binomial series, as `(n + 1) ^ k ≤ k! (n + k).choose k`.
  set q := qParam 1 τ
  have C_nonneg : 0 ≤ C := by simpa using (norm_nonneg _).trans (growth 0)
  have tail : HasSum (fun n : ℕ => P.coeff (n + 1) * q ^ (n + 1)) (f τ - 1) := by
    simpa [zero, -PowerSeries.coeff_zero_eq_constantCoeff] using
      (hasSum_nat_add_iff' 1).2 (hasQExpansion_ofPowerSeries_iff.1 hf τ)
  have binomial := (hasSum_choose_mul_geometric_of_norm_lt_one k (r := (1 / 20 : ℝ))
    (by norm_num)).mul_left (C * k.factorial * ‖q‖)
  refine (tail.norm_le_of_bounded binomial fun n : ℕ => ?_).trans_eq (by ring)
  grw [norm_mul, norm_pow, growth, Nat.pow_succ_le_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, ← Complex.norm_qParam_le hτ]
  exact le_of_eq (by push_cast; ring)

/-- A modular form `F = 1 + c ∑ σₖ(n) qⁿ` satisfies
`|F τ - 1| ≤ |c| (k + 1)! |q| / (1 - 1 / 20) ^ (k + 2)` for `Im τ ≥ 1 / 2`, since
`σₖ(n) ≤ n ^ (k + 1)`. -/
theorem norm_eisenstein_sub_one_le {w : ℤ} {F : ModularForm 𝒮ℒ w} {c : ℂ} {k : ℕ}
    (coeff_eq : ∀ n : ℕ, (qExpansion 1 F).coeff n = if n = 0 then 1 else c * (σ k n : ℂ))
    (hτ : 1 / 2 ≤ τ.im) :
    ‖F τ - 1‖ ≤ ‖c‖ * (k + 1).factorial * ‖qParam 1 τ‖ / (1 - 1 / 20) ^ (k + 2) := by
  refine (hasQExpansion_modularForm F).norm_sub_one_le (coeff_eq 0) (fun n : ℕ => ?_) hτ
  grw [coeff_eq, ite_eq_right n.succ_ne_zero, norm_mul, Complex.norm_natCast,
    ArithmeticFunction.sigma_le_pow_succ]

/-- For `Im τ ≥ 1 / 2` one has `|E₄ τ| ≤ e ^ 9`. The constant is not sharp. -/
theorem norm_E₄_le (hτ : 1 / 2 ≤ τ.im) : ‖E₄ τ‖ ≤ exp 3 ^ 3 := by
  grw [norm_le_norm_sub_add (E₄ τ) 1, norm_eisenstein_sub_one_le qExpansion_E₄_coeff hτ,
    Complex.norm_qParam_le hτ, ← twenty_le_exp_three]
  norm_num [Nat.factorial]

/-- For `Im τ ≥ 1 / 2` one has `|E₆ τ| ≤ e ^ 12`. The constant is not sharp. -/
theorem norm_E₆_le (hτ : 1 / 2 ≤ τ.im) : ‖E₆ τ‖ ≤ exp 3 ^ 4 := by
  grw [norm_le_norm_sub_add (E₆ τ) 1, norm_eisenstein_sub_one_le qExpansion_E₆_coeff hτ,
    Complex.norm_qParam_le hτ, ← twenty_le_exp_three]
  norm_num [Nat.factorial]

/-- For `Im τ ≥ 1 / 2` one has `|q| / 20 ≤ |Δ τ| ≤ 1`. -/
theorem norm_discriminant_mem (hτ : 1 / 2 ≤ τ.im) :
    ‖discriminant τ‖ ∈ Set.Icc (‖qParam 1 τ‖ / 20) 1 := by
  -- `|Δ| = |q| x ^ 24`, where `x = |∏ (1 - q ^ n)|` is within `1 / 10` of `1`.
  have close : ‖eulerFunction (qParam 1 τ) - 1‖ ≤ 1 / 10 := by
    grw [hasQExpansion_eulerFunction.norm_sub_one_le
      (C := 1) (k := 0) coeff_zero_pentagonalSeries (fun n => ?_) hτ,
      Complex.norm_qParam_le hτ]
    · norm_num
    · simp only [PowerSeries.pentagonalSeries, PowerSeries.coeff_mk]
      split_ifs <;> simp
  obtain ⟨lower, upper⟩ : ‖eulerFunction (qParam 1 τ)‖ ∈ Set.Icc (9 / 10) (11 / 10) := by
    grind [abs_norm_sub_norm_le (eulerFunction (qParam 1 τ)) 1, norm_one]
  rw [discriminant_eq_mul_eulerFunction, norm_mul, norm_pow]
  constructor
  · grw [← lower, div_eq_mul_inv]
    gcongr
    norm_num
  · grw [upper, Complex.norm_qParam_le hτ]
    norm_num

end Modular

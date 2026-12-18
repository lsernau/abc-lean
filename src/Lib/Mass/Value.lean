import Lib.Analysis.Integral.Poles
import Lib.Complex.Variety.Domination
import Lib.Curve.CanonicalNorm.Basic
import Lib.Mass.Disc

/-!
# Comparison of the mass of a form with its values

This file compares the mass `∫ |ω|^(2/n)` of a form `ω = φ (dx)ⁿ` on a complex curve, and the mass
quasinorm `‖ω‖ = (2 mass)^(n/2)`, with the values of `φ`. Let `F` be the function field, let the
`b i` be distinct numbers that include the finite branch values of `x` (`IsBranchSet`), and let `ρ`
be the distance from the value of `x` to the nearest `b i`. If `|φ| ρ^(n-1) ≤ A` and
`|φ| ρ^(n+1) ≤ A`, then `‖ω‖` is at most an explicit multiple of `A`
(`WeightedValuesLE.massQuasinorm_le`), because `|φ|^(2/n)` has integrable poles at the `b i` and
decays fast at infinity. Conversely, a regular form satisfies `|φ| ρⁿ ≤ ‖ω‖`
(`IsBranchSet.weightedValuesLE_massQuasinorm`), by the sub-mean value inequality above a disc of
radius `ρ`. For a suitable power of a regular form such bounds `A` exist, as the curve is compact
(`eventually_exists_norm_le_of_no_common_pole`), so regular forms have finite mass. The weighted
values at points are linear forms that separate them, so a basis has a positive wedge norm
(`wedgeNorm_massQuasinorm_pos`): the infimum of `∏ ‖ωᵢ‖` over the families obtained from it by a
matrix of determinant one.

The results are used in `Lib.Mass.WedgeNorm` and `New.Curves.CanonicalClass.Cover.Volume`.
-/

open Filter IntermediateField MeasureTheory Module Polynomial NormedLattice Real
open scoped ENNReal

noncomputable section

theorem Real.rpow_two_div_mul_sq_rpow {a t : ℝ} {n : ℕ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hn : 0 < n) :
    (a ^ (2 / n : ℝ) * t ^ 2) ^ (n / 2 : ℝ) = a * t ^ n := by
  rw [mul_rpow (by positivity) (sq_nonneg t), ← rpow_mul ha, ← rpow_natCast_mul ht]
  simp [hn.ne', mul_div_cancel₀]

namespace Curve

open NormedField (toAbsoluteValue)

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {x φ : F}
  {σ : Type*} [Fintype σ] {b : σ → ℂ} {n : ℕ} {A : ℝ}

/-! ### The values bound the mass -/

/-- The `n D`-fold differential `(φ (dx)ⁿ)^D` has the same mass as `φ (dx)ⁿ`. -/
theorem mass_pow {D : ℕ} (hD : 0 < D) : mass x (n * D) (φ ^ D) = mass x n φ := by
  refine lintegral_congr_ae ((ae_forall_valuation_le_one x φ).mono fun T regular ↦ tsum_congr ?_)
  rintro ⟨Q, hQ⟩
  rw [Q.value_pow Q.deg_eq_one (regular Q hQ), eNorm_pow, Nat.cast_mul, ← div_div,
    ENNReal.pow_rpow_div_natCast hD.ne']

/-- The mass quasinorm of `(φ (dx)ⁿ)^D` is the `D`-th power of that of `φ (dx)ⁿ`. -/
theorem massQuasinorm_pow {D : ℕ} (hD : 0 < D) :
    massQuasinorm x (n * D) (φ ^ D) = massQuasinorm x n φ ^ D := by
  rw [massQuasinorm, mass_pow hD, massQuasinorm, ← rpow_mul_natCast (by positivity),
    Nat.cast_mul, mul_div_right_comm]

section Decay

variable [Nonempty σ] (near : WeightedValuesLE (toAbsoluteValue ℂ) x b (n - 1) φ A)
  (far : WeightedValuesLE (toAbsoluteValue ℂ) x b (n + 1) φ A) (hn : 0 < n)
  (hx : Transcendental ℂ x) (hA : 0 ≤ A)
include near far hn hx hA

/-- **The values bound the mass.** Let `φ (dx)ⁿ` be a form on a complex curve, where `x` has degree
`d`. Let `|φ| ρ^(n-1) ≤ A` and `|φ| ρ^(n+1) ≤ A` (`WeightedValuesLE`) at each place where `x` is
finite and at distance `ρ > 0` from the nearest of the `r` numbers `b i`. Then the mass
`∫ |φ (dx)ⁿ|^(2/n)` is at most `2 π n d r A^(2/n)`. -/
theorem WeightedValuesLE.mass_le : mass x n φ ≤
    .ofReal (A ^ (2 / n : ℝ) * (2 * π * (n * finrank ℂ⟮x⟯ F * Fintype.card σ : ℕ))) := by
  -- Raise a bound `|φ| ρ^m ≤ A` to the power `e = 2 / n` and sum it over a fibre of `x`.
  set e : ℝ := 2 / n
  have fibre_le {m : ℕ} (bound : WeightedValuesLE (toAbsoluteValue ℂ) x b m φ A) {T : ℂ}
      (hT : T ∉ Set.range b) {i} (nearest : ∀ j, ‖T - b i‖ ≤ ‖T - b j‖) :
      ∑' P : fibre ℂ x T, ‖P.1.value φ‖ₑ ^ e ≤
        .ofReal (finrank ℂ⟮x⟯ F * A ^ e * ‖T - b i‖ ^ (-(m * e))) := by
    let ρ := ‖T - b i‖
    have pos : 0 < ρ := norm_sub_pos_iff.2 fun eq ↦ hT ⟨i, eq.symm⟩
    have raise (P : fibre ℂ x T) : ‖P.1.value φ‖ₑ ^ e ≤ .ofReal (A ^ e * ρ ^ (-(m * e))) := by
      have le : ‖P.1.value φ‖ * ρ ^ m ≤ A := bound.le_of_nearest hT P.2 nearest
      grw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
        (le_div_iff₀ (by positivity)).2 le, div_rpow hA (by positivity), rpow_neg pos.le,
        rpow_natCast_mul pos.le, div_eq_mul_inv]
    -- A fibre has at most `d` places.
    grw [tsum_le_tsum raise, ENNReal.tsum_set_const, encard_fibre_le hx T]
    simp [ρ, ENNReal.ofReal_mul, mul_assoc]
  refine (Complex.lintegral_le_of_le_nearest (ε := e) (A := finrank ℂ⟮x⟯ F * A ^ e) (by positivity)
    one_pos (by positivity) b fun T hT i nearest ↦ ⟨?_, ?_⟩).trans_eq ?_
  · -- The exponent `m = n - 1` gives `ρ^(e - 2)`.
    convert fibre_le near hT nearest
    · simp
    · simp [e, Nat.cast_pred hn, field]
  · -- The exponent `m = n + 1` gives `ρ^(-e - 2)`.
    convert fibre_le far hT nearest
    · simp
    · simp [e, field, sub_eq_add_neg]
  · congr 1
    simp only [e, Nat.cast_mul]
    field

/-- **The values bound the mass quasinorm.** Let `|φ| ρ^(n-1) ≤ A` and `|φ| ρ^(n+1) ≤ A`, where `ρ`
is the distance from `x` to the nearest of the `r` numbers `b i`, and let `x` have degree `d`. Then
the quasinorm `(2 mass)^(n/2)` of the form `φ (dx)ⁿ` on the complex curve is at most
`(4 n d r)ⁿ A`: raise `mass_le` to the power `n / 2` and use `π ≤ 4`. -/
theorem WeightedValuesLE.massQuasinorm_le :
    massQuasinorm x n φ ≤ ((4 * (n * finrank ℂ⟮x⟯ F * Fintype.card σ)) ^ n : ℕ) * A := by
  set N := n * finrank ℂ⟮x⟯ F * Fintype.card σ
  have mass_le : 2 * (mass x n φ).toReal ≤ A ^ (2 / n : ℝ) * (4 * N) ^ 2 :=
    calc _ ≤ 2 * (A ^ (2 / n : ℝ) * (2 * π * N)) := by
          grw [ENNReal.toReal_le_of_le_ofReal (by positivity) (near.mass_le far hn hx hA)]
      _ = A ^ (2 / n : ℝ) * (4 * π * N) := by ring
      _ ≤ _ := by grw [pi_le_four, mul_pow, ← Nat.cast_pow, ← Nat.le_self_pow two_ne_zero, sq]
  -- Raise this to the power `n / 2`.
  grw [massQuasinorm, mass_le, rpow_two_div_mul_sq_rpow hA (by positivity) hn, mul_comm]
  norm_cast

end Decay

/-- **Functions without a common pole are never all large.** If at each place one of the finitely
many functions `ψ i` is regular, then every large number `A` is such that, wherever all `ψ i`
have values, one of them is at most `A`. This expresses that the curve is compact. -/
theorem eventually_exists_norm_le_of_no_common_pole {ψ : σ → F}
    (no_common_pole : ∀ P : Place ℂ F, ∃ i, ψ i ∈ P.ring) :
    ∀ᶠ A in atTop, ∀ Q (w : σ → ℂ), (∀ i, Q ∈ fibre ℂ (ψ i) (w i)) → ∃ i, ‖w i‖ ≤ A := by
  -- The `1 / ψ i` have no common zero, so their values stay at a distance `δ > 0` from zero.
  by_cases! ne : ∃ i, ψ i = 0
  · filter_upwards [eventually_ge_atTop 0] with A nonneg Q w value
    exact ne.imp fun i zero ↦ by simpa [← fibre.value_eq (value i), zero]
  have dominated : IsValuativelyDominated ℂ 1 ψ⁻¹ := fun U constants ↦ by
    obtain ⟨P, le⟩ := exists_place_ring_le_valuationSubring U constants
    exact (no_common_pole P).imp fun i mem ↦ by
      simpa [one_le_inv₀, zero_lt_iff, ne, U.valuation_le_one_iff] using le mem
  obtain ⟨δ, pos, away⟩ := dominated.exists_pos_le_norm one_ne_zero
  -- If all values `w i` were larger than `1 / δ`, then `1 / w` would be too small.
  filter_upwards [eventually_ge_atTop δ⁻¹] with A le Q w value
  by_contra! large
  replace large (i) : δ⁻¹ < ‖w i‖ := le.trans_lt (large i)
  have inverse (i) : Q ∈ fibre ℂ (ψ⁻¹ i / 1) (w⁻¹ i) := by
    simpa using inv_mem_fibre (value i) (norm_pos_iff.1 ((inv_pos.2 pos).trans (large i)))
  have small : ‖w⁻¹‖ < δ :=
    (pi_norm_lt_iff pos).2 fun i ↦ by simpa using inv_lt_of_inv_lt₀ pos (large i)
  exact small.not_ge (away _ (Q.specializesOver_of_mem_fibre inverse))

/-- A regular `n`-canonical form `φ (dx)ⁿ`, with `x` nonconstant and `n > 0`, has finite mass. -/
theorem mass_lt_top_of_mem_pluricanonical (hx : Transcendental ℂ x) (hn : 0 < n)
    (hφ : φ ∈ pluricanonical ℂ x n) :
    mass x n φ < ⊤ := by
  -- Pass to the power `φ ^ d`, with `d` the degree of `x`. It gives a regular `N`-canonical form
  -- with `N ≥ d`, so `|φ ^ d| ρ ^ (N - 1)` and `|φ ^ d| ρ ^ (N + 1)` are bounded.
  obtain ⟨s, b, hb, -⟩ := exists_isBranchSet hx
  have := finiteDimensional_adjoin hx
  let d := finrank ℂ⟮x⟯ F
  let N := n * d
  have power : φ ^ d ∈ pluricanonical ℂ x N := pow_mem_pluricanonical hφ d
  have bounded (m : ℕ) (hm : |(N - m : ℤ)| ≤ 1) :
      ∀ᶠ A in atTop, WeightedValuesLE (toAbsoluteValue ℂ) x b m (φ ^ d) A := by
    -- The functions `φ ^ d (x - b i) ^ m` have no common pole.
    filter_upwards [eventually_exists_norm_le_of_no_common_pole <| hb.exists_mul_pow_mem_ring power
      (m := m) (by grw [hm]; exact_mod_cast Nat.mul_le_mul_right d hn)] with A le z off Q above
    simpa using le Q _ fun i ↦ hb.mem_fibre_mul_pow power off above (b i) m
  have near := bounded (N - 1) (abs_le.2 (by omega))
  have far := bounded (N + 1) (by simp)
  obtain ⟨A, near, far, nonneg⟩ := (near.and (far.and (eventually_ge_atTop 0))).exists
  calc mass x n φ = mass x N (φ ^ d) := (mass_pow finrank_pos).symm
    _ ≤ .ofReal _ := near.mass_le far (mul_pos hn finrank_pos) hx nonneg
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### The mass bounds the values -/

/-- **The mass quasinorm bounds the values.** Let the `b i` include the finite branch values of `x`,
and let `φ (dx)ⁿ` be regular. At each place where `x` is finite and at distance `ρ > 0` from the
nearest `b i`, the product `|φ| ρⁿ` is at most the mass quasinorm of the form. -/
theorem IsBranchSet.weightedValuesLE_massQuasinorm [Nonempty σ] (hb : IsBranchSet x b) (hn : 0 < n)
    (hφ : φ ∈ pluricanonical ℂ x n) :
    WeightedValuesLE (toAbsoluteValue ℂ) x b n φ (massQuasinorm x n φ) := by
  -- Apply the sub-mean value inequality above the largest disc about `z` without any `b i`.
  intro z off Q above
  obtain ⟨i, nearest⟩ := Finite.exists_min fun i ↦ ‖z - b i‖
  refine ⟨i, ?_⟩
  set ρ := ‖z - b i‖
  have no_pole (w) (near : w ∈ Metric.ball z ρ) (P) : P ∈ fibre ℂ x w → P.1 φ ≤ 1 :=
    hb.valuation_le_one_of_mem_fibre hφ
      fun ⟨j, eq⟩ ↦ (nearest j).not_gt (by simpa only [eq] using mem_ball_iff_norm'.1 near)
  let r : ℝ := 2 / n
  have le_mass : ‖Q.value φ‖ₑ ^ r * .ofReal ρ ^ 2 ≤ mass x n φ :=
    (eNorm_value_rpow_mul_sq_le hb.transcendental above
      (norm_sub_pos_iff.2 fun eq ↦ off ⟨i, eq.symm⟩) (by positivity) no_pole).trans
      (setLIntegral_le_lintegral ..)
  have finite : mass x n φ < ⊤ := mass_lt_top_of_mem_pluricanonical hb.transcendental hn hφ
  have real_le : ‖Q.value φ‖ ^ r * ρ ^ 2 ≤ (mass x n φ).toReal := by
    simpa [← ENNReal.toReal_rpow, ρ] using ENNReal.toReal_mono finite.ne le_mass
  -- Raise this to the power `n / 2`.
  grw [massQuasinorm, ← real_le, ← one_le_two (α := ℝ), one_mul]
  exact (rpow_two_div_mul_sq_rpow (norm_nonneg _) (norm_nonneg _) hn).ge

/-! ### Positivity -/

/-- **Bounded linear forms separate the forms.** For `φ ≠ 0` some linear form `ξ` with `ξ φ ≠ 0` is
bounded by the mass quasinorm on the regular forms of weight `n > 0`. -/
theorem exists_linearForm_le_massQuasinorm (hx : Transcendental ℂ x) (hn : 0 < n) (ne : φ ≠ 0) :
    ∃ ξ : F →ₗ[ℂ] ℂ, ξ φ ≠ 0 ∧ ∀ ψ ∈ pluricanonical ℂ x n, ‖ξ ψ‖ ≤ massQuasinorm x n ψ := by
  -- At all but finitely many places `Q`, the value of `x` is finite and none of the `b i`, and that
  -- of `φ` is not zero. Let `ξ` be the weighted value at such a place.
  obtain ⟨_, b, hb, -⟩ := exists_isBranchSet hx
  have off (i) : ∀ᶠ Q : Place ℂ F in .cofinite, Q.value x - b i ≠ 0 := by
    simpa using eventually_value_ne_zero ℂ (sub_algebraMap_ne_zero_of_transcendental hx (b i))
  obtain ⟨Q, finite, off, value_ne⟩ := ((eventually_valuation_le_one ℂ x).and
    ((eventually_all.2 off).and (eventually_value_ne_zero ℂ ne))).exists
  obtain ⟨i, nearest⟩ := Finite.exists_min fun i ↦ ‖Q.value x - b i‖
  refine ⟨(Q.value x - b i) ^ n • Q.value, by simp [value_ne, off i], fun ψ hψ ↦ ?_⟩
  have bound : ‖Q.value ψ‖ * ‖Q.value x - b i‖ ^ n ≤ massQuasinorm x n ψ :=
    (hb.weightedValuesLE_massQuasinorm hn hψ).le_of_nearest
      (fun ⟨j, eq⟩ ↦ off j (by simp [eq])) (Q.mem_fibre_value Q.deg_eq_one finite) nearest
  simpa [mul_comm] using bound

/-- A nonzero regular form has positive mass. -/
theorem mass_pos (hx : Transcendental ℂ x) (hn : 0 < n) (hφ : φ ∈ pluricanonical ℂ x n)
    (ne : φ ≠ 0) : 0 < mass x n φ := by
  obtain ⟨ξ, ξ_ne, le⟩ := exists_linearForm_le_massQuasinorm hx hn ne
  have pos : 0 < massQuasinorm x n φ := (norm_pos_iff.2 ξ_ne).trans_le (le φ hφ)
  exact pos_iff_ne_zero.2 fun zero ↦ by simp [massQuasinorm, zero, hn.ne'] at pos

/-- A basis `e a (dx)ⁿ` of the regular `n`-canonical forms has a positive wedge norm for the mass
quasinorm. -/
theorem wedgeNorm_massQuasinorm_pos {r : ℕ} {e : Fin r → F} (hx : Transcendental ℂ x) (hn : 0 < n)
    (basis : IsPluricanonicalBasis ℂ x n e) : 0 < wedgeNorm ℂ (massQuasinorm x n) e :=
  wedgeNorm_pos_of_separates (v := toAbsoluteValue ℂ) basis.mem basis.linearIndependent
    fun _ _ ↦ exists_linearForm_le_massQuasinorm hx hn

end Curve

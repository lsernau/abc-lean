import Lib.Curve.Weierstrass.Equation
import Lib.NumberField.Place.LogBound
import Lib.PowerSeries.Majorant

/-!
# Bounds for the Laurent series that solves a Weierstrass equation

This file bounds the Laurent coefficients of a function on a curve in terms of the coefficients of
its equation. The equation is `f ^ q + ∑ c (i, j) f ^ i y ^ j = y ^ k` over a field `E`, summed over
`i k + j q < k q`. If `q ≠ 0` in `E`, then for `y = X ^ (-q)` it has exactly one solution
`f = X ^ (-k) + ⋯`.

For an absolute value with `|q| = q`, as on `ℂ` or at an infinite place, if `9 ∑ |c| ≤ 1`, the
coefficients have modulus at most one (`norm_coeff_root_le_one`); the proof is Cauchy's method of
majorants. For `k ≤ q`, at any place of a number field, if the `|c|` are below an explicit bound,
all coefficients have absolute value at most `1` (`abs_coeff_root_le_one`); at a finite place this
is Hensel's lemma. Also, small equations over `ℂ` have simple roots over `|y| > 1`
(`notMem_criticalPoints`). The first bound is used in `Lib.Complex.Uniformization.Parametrization`,
the others in `New.Curves.SharpMordell`.
-/

open Finset LaurentSeries NumberField PowerSeries

namespace Weierstrass

variable {𝕜 : Type*} [NormedField 𝕜] {q k : ℕ} {c : Term q k → 𝕜} (hq : 0 < q)
include hq

/-- **Cauchy's majorants.** Let `f = X ^ (-k) + ⋯` solve the Weierstrass equation
`f ^ q + ∑ c (i, j) f ^ i y ^ j = y ^ k` for `y = X ^ (-q)`, over a normed field in which
`|q| = q`, such as `ℂ`. If `9 ∑ |c| ≤ 1`, then its coefficients have modulus at most one. -/
theorem norm_coeff_root_le_one (norm_q : ‖(q : 𝕜)‖ = q) (small : 9 * ∑ p, ‖c p‖ ≤ 1) {f : 𝕜⸨X⸩}
    (monic : StartsWith f (-k) 1) (solves : IsRoot c (.single (-q : ℤ) 1) f) (m : ℤ) :
    ‖f.coeff m‖ ≤ 1 := by
  -- Write the solution as `X ^ (-k) s` with `s = 1 + X t`. Let `N m` add the moduli of the first
  -- `m` coefficients. If the powers of `s` are near `1` for `N m`, the equation bounds `N m t`, so
  -- they are near `1` for `N (m + 1)`.
  obtain ⟨s, rfl⟩ := exists_eq_single_mul_coe monic.1
  have one : constantCoeff s = 1 := by
    simpa [HahnSeries.coeff_single_mul, coeff_coe] using monic.2
  obtain ⟨t, s_eq⟩ : X ∣ s - 1 := X_dvd_iff.2 (by simp [one])
  have pow_eq (l : ℕ) : s ^ l - 1 = X * (t * ∑ j ∈ range l, s ^ j) := by
    rw [← mul_assoc, ← s_eq, mul_geom_sum]
  have recursion : C (q : 𝕜) * t =
      -(t * ∑ j ∈ range q, (s ^ j - 1) + ∑ p, C (c p) * X ^ (p.weight - 1) * s ^ (p.1.1 : ℕ)) := by
    refine X_mul_cancel ?_
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, map_natCast]
    linear_combination isRoot_single_mul_coe_iff.1 solves - pow_eq q
  let N := majorant (R := 𝕜) 1
  have monomial (m l a) : N m (C a * X ^ l) ≤ ‖a‖ := by simpa using sizeLE_monomial (r := 1) l a m
  have near (m : ℕ) : ∀ l ≤ q, N m (s ^ l - 1) ≤ 1 / 2 := by
    induction m with
    | zero => simp [N, majorant_apply]
    | succ m near =>
      have pow_le {l : ℕ} (hl : l ≤ q) : N m (s ^ l) ≤ 3 / 2 := by
        have one_le : N m 1 ≤ 1 := sizeLE_one m
        linarith [le_map_add_map_sub (N m) (s ^ l) 1, near l hl]
      -- Bound the two sums in the recursion, and move the first to the left side.
      have sum_near : N m (∑ j ∈ range q, (s ^ j - 1)) ≤ q / 2 := by
        grw [map_sum_le_sum, sum_le_sum fun j hj ↦ near j (mem_range_le hj)]
        simp [div_eq_mul_inv]
      have terms_le : N m (∑ p, C (c p) * X ^ (p.weight - 1) * s ^ (p.1.1 : ℕ)) ≤
          (∑ p, ‖c p‖) * (3 / 2) := by
        grw [map_sum_le_sum, sum_mul, map_mul_le_mul, monomial, pow_le Fin.is_le']
      have t_le : q * N m t ≤ 1 / 3 := by
        have bound := calc q * N m t
          _ = N m (C (q : 𝕜) * t) := by simp [N, majorant_apply, mul_sum, norm_q, -map_natCast]
          _ ≤ N m t * (q / 2) + (∑ p, ‖c p‖) * (3 / 2) := by
            grw [recursion, map_neg_eq_map, map_add_le_add, map_mul_le_mul, sum_near, terms_le]
        linarith
      intro l hl
      have geometric_le : N m (∑ j ∈ range l, s ^ j) ≤ q * (3 / 2) := by
        grw [map_sum_le_sum, sum_le_sum fun _ hj ↦ pow_le ((mem_range_le hj).trans hl)]
        simpa using hl
      calc N (m + 1) (s ^ l - 1) = N m (t * ∑ j ∈ range l, s ^ j) := by
            simp [N, pow_eq l, majorant_succ_X_mul]
        _ ≤ N m t * (q * (3 / 2)) := by grw [map_mul_le_mul, geometric_le]
        _ ≤ 1 / 2 := by linarith [t_le]
  have coeff_le (j : ℕ) : ‖coeff j s‖ ≤ 1 := by
    obtain rfl | hj := eq_or_ne j 0
    · simp [one]
    simpa [coeff_one, hj] using! (SizeLE.coeff_le (near · 1 hq) j).trans (half_le_self zero_le_one)
  rw [HahnSeries.coeff_single_mul, one_mul, coeff_coe]
  split_ifs <;> simp [coeff_le]

/-- If the coefficients of a Weierstrass equation are small, it has no critical point `(y, f)` with
`|y| > 1`, because the leading terms dominate. -/
theorem notMem_criticalPoints {c : Term q k → ℂ} (small : 9 * ∑ p, ‖c p‖ ≤ 1) {y f : ℂ}
    (large : 1 < ‖y‖) : (y, f) ∉ criticalPoints c := by
  -- Each monomial is at most the larger leading term `M`. So the moduli of the lower terms `T p`
  -- have a sum `R ≤ M / 9`.
  let T (p : Term q k) := c p * p.monomial y f
  rintro ⟨root : f ^ q + ∑ p, T p = y ^ k, zero : different c y f = 0⟩
  let M := max (‖f‖ ^ q) (‖y‖ ^ k)
  let R := ∑ p, ‖T p‖
  have one_le : 1 ≤ M := le_max_of_le_right (one_le_pow₀ large.le)
  have term_le (p : Term q k) : ‖T p‖ ≤ ‖c p‖ * M :=
    norm_mul_le_of_le le_rfl (p.map_monomial_lt (v := normHom) norm_nonneg large f).le
  have lower : 9 * R ≤ M := by
    unfold R
    grw [term_le, ← sum_mul, ← mul_assoc, small, one_mul]
  -- As the different vanishes, `q f ^ q` is a sum of the `T p` with factors at most `q`.
  have cancel : q * f ^ q = -∑ p, p.1.1 * T p := by
    simpa [T, zero, eq_neg_iff_add_eq_zero, mul_left_comm] using (mul_different (c := c) y f).symm
  have f_le : ‖f‖ ^ q ≤ R := by
    have bound : ‖(q : ℂ) * f ^ q‖ ≤ q * R := by
      grw [cancel, norm_neg, norm_sum_le, mul_sum]
      gcongr with p
      grw [norm_mul, Complex.norm_natCast, Fin.is_le']
    simpa [hq] using bound
  -- By the equation `y ^ k` is at most `2 R`. So `M ≤ 2 M / 9`.
  have y_le : ‖y‖ ^ k ≤ R + R := by
    grw [← norm_pow, ← root, norm_add_le, norm_pow, f_le, norm_sum_le]
  obtain eq | eq : M = ‖f‖ ^ q ∨ M = ‖y‖ ^ k := max_choice ..
  all_goals linarith

variable (hk : k ≤ q)
include hk

/-- For `k ≤ q` the equation has at most `q ^ 2` coefficients. So if each has modulus at most
`1 / (9 q ^ 2)`, these moduli have a sum of at most `1 / 9`. -/
theorem mul_sum_le_one (small : ∀ p, ‖c p‖ ≤ 1 / (9 * q ^ 2 : ℕ)) : 9 * ∑ p, ‖c p‖ ≤ 1 := by
  have card_le : Fintype.card (Term q k) ≤ q * q := by grw [Term.card_le, hk]
  grw [small, sum_const, card_univ, card_le]
  simp [field]

/-- Let `k ≤ q` and `N = 9 q ^ 2`. At a place of a number field, if the coefficients of the equation
have absolute value at most `min |N| |N|⁻¹`, then those of the solution `f` have absolute value at
most `1`. -/
theorem abs_coeff_root_le_one {E : Type*} [Field E] [NumberField E] {c : Term q k → E} {f : E⸨X⸩}
    (monic : StartsWith f (-k) 1) (solves : IsRoot c (.single (-q : ℤ) 1) f) {w : Place E}
    (small : ∀ p, w.abs (c p) ≤ 1 / Real.exp |Real.log (w.abs (9 * q ^ 2 : ℕ))|) (m : ℤ) :
    w.abs (f.coeff m) ≤ 1 := by
  have ne_zero : (q : E) ≠ 0 := mod_cast hq.ne'
  cases w with
  | infinite v =>
    -- The absolute value `v` makes `E` a normed field with `‖q‖ = q`.
    let := v.1.toNormedField
    have sum_le : 9 * ∑ p, ‖c p‖ ≤ 1 := mul_sum_le_one hq hk fun p ↦ (small p).trans <| by
      grw [← Place.pow_arch_le_exp_abs_log_abs]
      simp
    exact norm_coeff_root_le_one hq (v.map_natCast q) sum_le monic solves m
  | finite v =>
    -- The `c / q ^ 2` lie in the valuation ring `O`, so the solution descends to `O`.
    let O := (v.valuation E).integer
    have integral (p) : c p / q ^ 2 ∈ O := (Place.abs_finite_le_one_iff v).1 <| by
      grw [map_div₀, small, ← Place.pow_arch_div_le_exp_abs_log_abs _ (by positivity) dvd_rfl] <;>
        simp [ne_zero]
    obtain ⟨a, rfl⟩ : ∃ a : Term q k → O, c = O.subtype ∘ fun p ↦ q ^ 2 * a p :=
      ⟨fun p ↦ ⟨_, integral p⟩, funext fun p ↦ by simp [field]⟩
    obtain ⟨s, -, -, rfl⟩ :=
      solves.exists_mapRingHom_eq monic ne_zero.isUnit fun _ ↦ dvd_mul_right ..
    exact (Place.abs_finite_le_one_iff v).2 (s.coeff m).2

end Weierstrass

import Lib.Complex.Variety.Point
import Lib.Derivation.ComplexFlow
import Lib.Polynomial.Divisibility.Relations

/-!
# Cauchy's estimate along a derivation

This file bounds the derivative of a function on an affine variety by the function. Let `B` be an
algebra over a field `k` that is finite over `k[s]` for a finite family `s`, and let `D` be a
derivation. For a complex point `y : B → ℂ` write `‖y ∘ s‖` for the largest `|y (s p)|`.

Let `|D s| ≤ V` and `|a| ≤ M` on the set `‖s‖ ≤ R`. A flow line of `D` of radius `r` from a point
that lies `V r` below `R` stays in this set, so `|D a| ≤ M / r` by Cauchy's estimate. At first the
flow is known only for a short time that depends on generators of `B`. But `n` such estimates in a
row bound `Dⁿ a` so well that the Lie series converge at the radius `r` at a point that lies `3 V r`
below `R` (`Derivation.mem_convergentAt_of_speed_le`). So `|D a| ≤ 3 V M / η` at a point that lies
`η` below `R` (`Derivation.norm_apply_le_div`). This gives the archimedean case of Bernstein's
inequality in `New.Period.Translates.AuxiliaryForms.SchwarzAllPlaces`.
-/

open Filter Metric PowerSeries Set
open scoped NNReal

variable {k B σ : Type} [CommRing B] [Fintype σ] {s : σ → B}

namespace Derivation

variable [Field k] [Algebra k B] {D : Derivation k B B}

section Flow

variable [Algebra k ℂ] {R V : ℝ} {r : ℝ≥0} {φ : B →ₐ[k] ℂ} (V_pos : 0 < V) (pos : 0 < r)
  (speed : ∀ y : B →ₐ[k] ℂ, ‖y ∘ s‖ ≤ R → ∀ p, ‖y (D (s p))‖ ≤ V)
include V_pos pos speed

/-- **Cauchy's estimate on a flow line.** Let `|D (s p)| ≤ V` and `|a| ≤ M` on the set `‖s‖ ≤ R`.
Let the Lie series at a point `φ` with `‖s‖ + V r ≤ R` converge absolutely at the radius `r`. Then
`|D a| ≤ M / r` at `φ`. -/
theorem norm_apply_le_div_of_mem_convergentAt
    (converges : ∀ b, D.taylorSeries φ b ∈ convergentAt r)
    (room : ‖φ ∘ s‖ + V * r ≤ R) {a : B} {M : ℝ}
    (bound : ∀ y : B →ₐ[k] ℂ, ‖y ∘ s‖ ≤ R → ‖y a‖ ≤ M) : ‖φ (D a)‖ ≤ M / r := by
  -- The flow line stays in the set: at the times `τ t`, `0 ≤ τ ≤ 1`, the norm of `s` cannot
  -- overtake `‖φ ∘ s‖ + τ V r`, as it is slower.
  have stays (t) (ht : t ∈ ball (0 : ℂ) r) : ‖D.flow φ t ∘ s‖ ≤ R := by
    let y (τ : ℝ) := D.flow φ (τ * t)
    have velocity (τ) (hτ : τ ∈ Icc 0 1) : HasDerivAt (y · ∘ s) (t • y τ ∘ D ∘ s) τ :=
      have mem : τ * t ∈ ball 0 r := (convex_ball 0 _).smul_mem_of_zero_mem (by simpa) ht hτ
      hasDerivAt_pi.2 fun p ↦ ((hasDerivAt_flow converges mem).scomp (τ : ℂ) (h := (· * t))
        (hasDerivAt_mul_const t)).comp_ofReal
    have slower (τ) (hτ : τ ∈ Ico 0 1) (eq : ‖y τ ∘ s‖ = ‖φ ∘ s‖ + τ * (V * r)) :
        ‖t • y τ ∘ D ∘ s‖ < V * r := by
      have inside : ‖y τ ∘ s‖ ≤ R := by grw [eq, hτ.2, one_mul, room]
      have slow : ‖y τ ∘ D ∘ s‖ ≤ V := (pi_norm_le_iff_of_nonneg V_pos.le).2 (speed _ inside)
      grw [norm_smul, slow, mul_comm]
      simpa [V_pos] using ht
    have fence : ‖y 1 ∘ s‖ ≤ ‖φ ∘ s‖ + 1 * (V * r) :=
      image_norm_le_of_norm_deriv_right_lt_deriv_boundary (HasDerivAt.continuousOn velocity)
        (fun τ hτ ↦ (velocity τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) (by simp [y])
        (fun _ ↦ (hasDerivAt_mul_const _).const_add _) slower (by simp)
    exact room.trans' (by simpa [y] using fence)
  -- So `a` is at most `M` on the flow line.
  have cauchy : ‖fderiv ℂ (D.flow φ · a) 0‖ ≤ M / r :=
    SeveralVariables.norm_fderiv_le_of_forall_mem_ball_norm_le pos
      (fun t ht ↦ (hasDerivAt_flow converges ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ bound _ (stays t ht)
  simpa [← norm_deriv_eq_norm_fderiv, (hasDerivAt_flow converges (mem_ball_self pos)).deriv]
    using cauchy

variable [Module.Finite (Algebra.adjoin k (range s)) B]

/-- **The flow exists for a long time.** Let `|D (s p)| ≤ V` on the set `‖s‖ ≤ R`. At a point `φ`
with `‖s‖ + 3 V r ≤ R` all Lie series converge absolutely at the radius `r`. The number `3` is
larger than `e`. -/
theorem mem_convergentAt_of_speed_le (room : ‖φ ∘ s‖ + V * (3 * r) ≤ R) (b) :
    D.taylorSeries φ b ∈ convergentAt r := by
  -- All functions are bounded on the set: each is at most `T ^ N` where `‖s‖ ≤ T` and `2 ≤ T`.
  have bounded (b) : ∃ C, ∀ y : B →ₐ[k] ℂ, ‖y ∘ s‖ ≤ R → ‖y b‖ ≤ C :=
    have ⟨_, le⟩ := (ComplexPoint.isPolyBounded_apply_of_isIntegralElem
      (isIntegral_adjoin_range_iff_isIntegralElem.1
        (Algebra.IsIntegral.isIntegral b))).exists_le_pow
    ⟨_, fun y hy ↦ le y _ (le_max_left 2 R) (le_max_of_le_right hy)⟩
  obtain ⟨M, le_M⟩ := bounded b
  -- So the flow exists for all short times `δ`. Apply Cauchy's estimate `n` times, each time
  -- on a set that is smaller by `V δ`.
  have : Algebra.FiniteType k B :=
    .trans (S := Algebra.adjoin k (range s)) inferInstance inferInstance
  obtain ⟨C, sizes⟩ := D.exists_forall_sizeLE (K := {y | ‖y ∘ s‖ ≤ R}) bounded
  have iterate : ∀ᶠ δ : ℝ≥0 in nhds 0, 0 < δ → ∀ (n : ℕ) (y : B →ₐ[k] ℂ),
      ‖y ∘ s‖ ≤ R - n * (V * δ) → ‖y (D^[n] b)‖ ≤ M / δ ^ n := by
    filter_upwards [sizes] with δ size δ_pos n
    induction n with
    | zero => simpa
    | succ n ih =>
      intro y hy
      have inside {m : ℕ} : R - m * (V * δ) ≤ R := sub_le_self R (by positivity)
      have deep : ‖y ∘ s‖ + V * δ ≤ R - n * (V * δ) := by grind
      rw [Function.iterate_succ_apply', pow_succ, ← div_div]
      exact norm_apply_le_div_of_mem_convergentAt V_pos δ_pos (speed · <| ·.trans inside)
        (⟨_, size y (hy.trans inside) ·⟩) deep ih
  -- With `δ = 3 r / n` the terms are at most `M (n ^ n / n!) / 3 ^ n ≤ M (e / 3) ^ n`.
  have terms : ∀ᶠ n : ℕ in atTop,
      ‖‖(D.taylorSeries φ b).coeff n‖ * r ^ n‖ ≤ |M| * (Real.exp 1 / 3) ^ n := by
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat (3 * r)).eventually iterate] with n n_pos cauchy
    have deep : ‖φ ∘ s‖ ≤ R - n * (V * (3 * r / n)) := by
      field_simp
      linarith
    calc _ = ‖φ (D^[n] b)‖ / n.factorial * r ^ n := by simp [coeff_taylorSeries]
      _ ≤ |M| * (n ^ n / n.factorial / 3 ^ n) := by
          grw [cauchy (by positivity) n φ deep, le_abs_self M]
          simp [div_pow, mul_pow, field]
      _ ≤ _ := by grw [Real.pow_div_factorial_le_exp _ n.cast_nonneg, div_pow, Real.exp_one_pow]
  have geometric : Summable fun n : ℕ ↦ (Real.exp 1 / 3) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by linarith [Real.exp_one_lt_three])
  exact mem_convergentAt_of_summable
    ((geometric.mul_left |M|).of_norm_bounded_eventually_nat terms)

end Flow

/-- **Cauchy's estimate for a derivation.** Let `B` be finite over `k[s]`. Let `|D (s p)| ≤ V` and
`|a| ≤ M` at all complex points with `‖s‖ ≤ R`. At a point `ψ` with `‖s‖ + η ≤ R` one has
`|D a| ≤ 3 V M / η`. -/
theorem norm_apply_le_div [Module.Finite (Algebra.adjoin k (range s)) B] {a : B} {R V M η : ℝ}
    (V_pos : 0 < V) (η_pos : 0 < η)
    (speed : ∀ y : B →+* ℂ, ‖y ∘ s‖ ≤ R → ∀ p, ‖y (D (s p))‖ ≤ V)
    (bound : ∀ y : B →+* ℂ, ‖y ∘ s‖ ≤ R → ‖y a‖ ≤ M) {ψ : B →+* ℂ} (room : ‖ψ ∘ s‖ + η ≤ R) :
    ‖ψ (D a)‖ ≤ 3 * V * M / η := by
  -- Let `k` act through `ψ`, and let `η = 3 V r`. The flow from `ψ` exists for the time `r`.
  let _ : Algebra k ℂ := (ψ.comp (algebraMap k B)).toAlgebra
  let φ : B →ₐ[k] ℂ := { ψ with commutes' _ := rfl }
  obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, η = 3 * V * r :=
    ⟨⟨η / (3 * V), by positivity⟩, (mul_div_cancel₀ η (by positivity)).symm⟩
  have pos : 0 < r := by simpa [V_pos] using η_pos
  have long : ‖ψ ∘ s‖ + V * (3 * r) ≤ R := by linarith
  have converges := mem_convergentAt_of_speed_le (φ := φ) V_pos pos (speed ·) long
  have short : ‖ψ ∘ s‖ + V * r ≤ R := by linarith
  rw [mul_div_mul_left _ _ (by positivity)]
  exact norm_apply_le_div_of_mem_convergentAt (s := s) V_pos pos (speed ·) converges short (bound ·)

end Derivation

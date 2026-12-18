import Lib.Analysis.PolyBounded
import Lib.Complex.Holomorphic.Cauchy

/-!
# Exhaustion functions on the complement of a hypersurface

This file gives two proper functions on the complement `U` of a hypersurface in affine space, in a
finite set `σ` of `n` variables. Growth on the complement of `Δ = 0` in `ℂⁿ` is measured against
`2 + ‖ξ‖ + |Δ(ξ)|⁻¹` (`MvPolynomial.exhaustion`). On the complement of `h = 0` in `𝕜ⁿ`, where `𝕜`
is `ℝ` or `ℂ`, there is also `|h(ξ)|⁻² + ∑ᵢ |ξᵢ|²` (`MvPolynomial.smoothExhaustion`).

The first at most doubles on a ball whose radius is a negative power of its value at the centre
(`exhaustion_le_two_mul`), and a power of `Δ` clears the poles of what it bounds
(`exists_isPolyBounded_mul_pow`). The second is smooth on `U` (`contDiffOn_smoothExhaustion`) and
its sublevel sets in `U` are compact (`isCompact_smoothExhaustion_le`), because it tends to infinity
both near the hypersurface and at infinity. The deformation lemma is applied to it on `U`, and the
mountain pass lemma on covers of `U` (`Lib.Elimination.ComplexPoints.SmallBall`,
`New.Shimura.GaloisOrbit.Families.NearlySuperharmonic`).
-/

open Metric Set

namespace MvPolynomial

/-- The complement of a hypersurface is open. -/
theorem isOpen_eval_ne_zero {𝕜 σ : Type*} [RCLike 𝕜] (h : MvPolynomial σ 𝕜) :
    IsOpen {ξ | eval ξ h ≠ 0} :=
  isOpen_ne_fun (continuous_eval h) continuous_const

/-! ### The exhaustion that measures growth -/

section

variable {k σ : Type*} [CommRing k] [Algebra k ℂ] [Fintype σ] (Δ : MvPolynomial σ k) (ξ : σ → ℂ)

/-- The exhaustion function `2 + ‖ξ‖ + |Δ(ξ)|⁻¹` of the complement of the hypersurface `Δ = 0` in
`ℂ^σ`, for a polynomial `Δ` with coefficients in a ring `k` that maps to `ℂ`. Growth is measured
against it. It is at least `2`, and tends to infinity as `ξ` approaches infinity or the
hypersurface. -/
noncomputable def exhaustion : ℝ := 2 + ‖ξ‖ + ‖aeval ξ Δ‖⁻¹

theorem two_le_exhaustion : 2 ≤ Δ.exhaustion ξ := by
  rw [exhaustion, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

theorem one_le_exhaustion : 1 ≤ Δ.exhaustion ξ := one_le_two.trans (Δ.two_le_exhaustion ξ)

theorem exhaustion_pos : 0 < Δ.exhaustion ξ := one_pos.trans_le (Δ.one_le_exhaustion ξ)

theorem one_add_norm_le_exhaustion : 1 + ‖ξ‖ ≤ Δ.exhaustion ξ :=
  le_add_of_le_of_nonneg (by linarith) (by positivity)

theorem inv_norm_aeval_le_exhaustion : ‖aeval ξ Δ‖⁻¹ ≤ Δ.exhaustion ξ :=
  le_add_of_nonneg_left (by positivity)

/-- A map `g` to `ℂ^σ` is bounded by a power of the exhaustion at `g`. -/
theorem isPolyBounded_exhaustion {X : Type*} {l : Filter X} (g : X → σ → ℂ) :
    IsPolyBounded l g fun x ↦ Δ.exhaustion (g x) :=
  isPolyBounded_self.of_le <| .of_forall fun x ↦ by linarith [Δ.one_add_norm_le_exhaustion (g x)]

/-- Let `f` be bounded by a power of the exhaustion `2 + ‖ξ‖ + |Δ(ξ)|⁻¹` at `ξ = g x`. Then a power
of `Δ` clears the poles of `f`: for some `N` the product `‖f x‖ |Δ(ξ)| ^ N` is bounded by a power of
`1 + ‖ξ‖`. -/
theorem exists_isPolyBounded_mul_pow {X V : Type*} [SeminormedAddCommGroup V] {g : X → σ → ℂ}
    {f : X → V} (hf : IsPolyBounded ⊤ f (Δ.exhaustion <| g ·)) :
    ∃ N : ℕ, IsPolyBounded ⊤ (fun x ↦ ‖f x‖ * ‖aeval (g x) Δ‖ ^ N) g := by
  -- The product of the exhaustion and `|Δ|` has no pole.
  obtain ⟨N, f_le⟩ := hf.exists_le_pow
  have cleared : IsPolyBounded ⊤ (fun x ↦ (2 + ‖g x‖) * ‖aeval (g x) Δ‖ + 1) g :=
    (((isPolyBounded_const 2).add isPolyBounded_self.norm).mul
      (isPolyBounded_self.aeval_mvPolynomial _).norm).add (isPolyBounded_const 1)
  refine ⟨N, (cleared.pow N).of_le (.of_forall fun x ↦ ?_)⟩
  have pos := Δ.exhaustion_pos (g x)
  calc _ ≤ (Δ.exhaustion (g x) * ‖aeval (g x) Δ‖) ^ N := by
        grw [Real.norm_of_nonneg (by positivity), mul_pow,
          f_le x _ (Δ.two_le_exhaustion _) (abs_of_pos pos).le]
    _ ≤ _ := by grw [exhaustion, add_mul, inv_mul_le_one]

variable {Δ ξ} in
/-- **The exhaustion varies slowly.** Let `Δ(ξ) ≠ 0`, let the exhaustion at `ξ` be at most `ρ`, and
let `|Δ| ≤ ρ ^ a` at the points of norm at most `ρ`. Then `Δ` has no zero on the open ball of radius
`ρ ^ (-a - 3)` about `ξ`, and the exhaustion is at most `2 ρ` there. -/
theorem exhaustion_le_two_mul {ρ : ℝ} {a : ℕ} (ne : aeval ξ Δ ≠ 0) (ρ_ge : Δ.exhaustion ξ ≤ ρ)
    (growth : ∀ ζ : σ → ℂ, ‖ζ‖ ≤ ρ → ‖aeval ζ Δ‖ ≤ ρ ^ a)
    {η : σ → ℂ} (hη : η ∈ ball ξ (ρ ^ (a + 3))⁻¹) : aeval η Δ ≠ 0 ∧ Δ.exhaustion η ≤ 2 * ρ := by
  -- Bound `Δ` on the unit ball about `ξ`. By Schwarz's lemma `|Δ|` at most halves near `ξ`.
  have Δ_pos := norm_pos_iff.2 ne
  have ξ_le : 1 + ‖ξ‖ ≤ ρ := (Δ.one_add_norm_le_exhaustion ξ).trans ρ_ge
  have two_le : 2 ≤ ρ := (Δ.two_le_exhaustion ξ).trans ρ_ge
  have inv_le : ρ⁻¹ ≤ ‖aeval ξ Δ‖ :=
    inv_le_of_inv_le₀ Δ_pos ((Δ.inv_norm_aeval_le_exhaustion ξ).trans ρ_ge)
  have bound (ζ) (hζ : ζ ∈ ball ξ 1) : ‖aeval ζ Δ‖ ≤ ρ ^ a :=
    growth ζ (by linarith [norm_lt_of_mem_ball hζ])
  have near : 4 * ρ ^ a * ‖η - ξ‖ ≤ ‖aeval ξ Δ‖ := by
    grw [show 4 ≤ ρ ^ 2 by nlinarith, mem_ball_iff_norm.1 hη, ← inv_le]
    exact le_of_eq (by field)
  have mem : η ∈ ball ξ 1 :=
    ball_subset_ball (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) hη
  have analytic : AnalyticOnNhd ℂ (aeval · Δ) (ball ξ 1) :=
    .aeval_mvPolynomial (analyticOnNhd_pi_iff.1 analyticOnNhd_id) Δ
  have schwarz : ‖aeval η Δ - aeval ξ Δ‖ ≤ 2 * ρ ^ a / 1 * ‖η - ξ‖ :=
    SeveralVariables.norm_sub_le_of_forall_mem_ball_norm_le analytic.differentiableOn bound mem
  have half_le : ‖aeval ξ Δ‖ / 2 ≤ ‖aeval η Δ‖ := by
    linarith [norm_le_insert (aeval η Δ) (aeval ξ Δ)]
  have doubles : ‖aeval η Δ‖⁻¹ ≤ 2 * ‖aeval ξ Δ‖⁻¹ := by grw [← half_le, inv_div, div_eq_mul_inv]
  unfold exhaustion at ρ_ge ⊢
  exact ⟨norm_pos_iff.1 (by linarith), by linarith [norm_lt_of_mem_ball mem, norm_nonneg ξ]⟩

/-- For a polynomial `Δ` there is `c` with the following property. Let `Δ(ξ) ≠ 0`, and let the
exhaustion be at most `ρ` at `ξ`. Then `Δ` has no zero on the open ball of radius `ρ⁻ᶜ` about `ξ`,
and the exhaustion is at most `2 ρ` there. -/
theorem exists_exhaustion_le_two_mul : ∃ c : ℕ, ∀ {ξ} {ρ : ℝ}, aeval ξ Δ ≠ 0 → Δ.exhaustion ξ ≤ ρ →
    ∀ η ∈ ball ξ (ρ ^ c)⁻¹, aeval η Δ ≠ 0 ∧ Δ.exhaustion η ≤ 2 * ρ := by
  have growth : IsPolyBounded ⊤ (aeval · Δ) id := isPolyBounded_self.aeval_mvPolynomial Δ
  obtain ⟨a, le⟩ := growth.exists_le_pow
  exact ⟨a + 3, fun ne ρ_ge _ ↦
    exhaustion_le_two_mul ne ρ_ge (le · _ ((Δ.two_le_exhaustion _).trans ρ_ge))⟩

end

/-! ### The smooth exhaustion -/

variable {𝕜 σ : Type*} [RCLike 𝕜] [Fintype σ] {h : MvPolynomial σ 𝕜} {ξ : σ → 𝕜} {R : ℝ}

/-- The exhaustion function `|h(ξ)|⁻² + ∑ᵢ |ξᵢ|²`, smooth and proper on the complement of the
hypersurface `h = 0`. On the hypersurface itself the first term is `0` by convention. -/
noncomputable def smoothExhaustion (h : MvPolynomial σ 𝕜) (ξ : σ → 𝕜) : ℝ :=
  ‖(eval ξ h)⁻¹‖ ^ 2 + ∑ i, ‖ξ i‖ ^ 2

/-- In `n` complex variables the smooth exhaustion is at most `n + 1` times the square of the
exhaustion `2 + ‖ξ‖ + |Δ(ξ)|⁻¹`. -/
theorem smoothExhaustion_le (Δ : MvPolynomial σ ℂ) (ξ : σ → ℂ) :
    Δ.smoothExhaustion ξ ≤ (Fintype.card σ + 1) * Δ.exhaustion ξ ^ 2 := by
  grw [smoothExhaustion, norm_inv, ← aeval_eq_eval, inv_norm_aeval_le_exhaustion,
    Finset.sum_le_card_nsmul _ _ (Δ.exhaustion ξ ^ 2) fun i _ ↦ by
      grw [norm_le_pi_norm, ← one_add_norm_le_exhaustion, ← zero_le_one, zero_add]]
  simp [add_mul, add_comm]

/-- If the exhaustion function at `ξ` is at most `R ≥ 1`, then so are `|h(ξ)|⁻¹` and the sup norm
of `ξ`. -/
theorem norm_le_of_smoothExhaustion_le (one_le : 1 ≤ R) (le : h.smoothExhaustion ξ ≤ R) :
    ‖eval ξ h‖⁻¹ ≤ R ∧ ‖ξ‖ ≤ R := by
  -- Each of these numbers `a` has a square that is a term of the sum, so `a² ≤ R ≤ R²`.
  have of_sq {a : ℝ} (sq_le : a ^ 2 ≤ h.smoothExhaustion ξ) : a ≤ R := by nlinarith
  refine ⟨norm_inv (eval ξ h) ▸ of_sq (le_add_of_nonneg_right (by positivity)),
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ of_sq ?_⟩
  exact le_add_of_nonneg_of_le (by positivity)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ξ j‖) (Finset.mem_univ i))

variable (h) in
/-- The exhaustion function is smooth, in the real sense, on the complement of `h = 0`. -/
theorem contDiffOn_smoothExhaustion {n : WithTop ℕ∞} :
    ContDiffOn ℝ n h.smoothExhaustion {ξ | eval ξ h ≠ 0} := by
  have smooth : ContDiff ℝ n (eval · h) :=
    ((AnalyticOnNhd.eval_mvPolynomial h).contDiff (n := n)).restrict_scalars ℝ
  exact ((smooth.contDiffOn.inv fun _ ↦ id).norm_sq 𝕜).add
    (ContDiff.sum fun i _ ↦ .norm_sq 𝕜 (by fun_prop)).contDiffOn

variable (h R) in
/-- The set of `ξ` with `h(ξ) ≠ 0` at which the exhaustion function is at most `R` is compact. -/
theorem isCompact_smoothExhaustion_le :
    IsCompact {ξ ∈ {ξ | eval ξ h ≠ 0} | h.smoothExhaustion ξ ≤ R} := by
  -- The set is bounded. It is closed, as one sees by clearing the denominator.
  have eq : {ξ ∈ {ξ | eval ξ h ≠ 0} | h.smoothExhaustion ξ ≤ R} =
      {ξ | 1 ≤ (R - ∑ i, ‖ξ i‖ ^ 2) * ‖eval ξ h‖ ^ 2} := by
    ext ξ
    obtain zero | ne := eq_or_ne (eval ξ h) 0
    · simp [zero]
    · have pos : 0 < ‖eval ξ h‖ ^ 2 := by positivity
      simp [smoothExhaustion, ne, ← le_sub_iff_add_le, inv_le_iff_one_le_mul₀ pos]
  refine isCompact_of_isClosed_isBounded ?_ (isBounded_iff_forall_norm_le.2 ⟨max 1 R, fun ξ hξ ↦
    (norm_le_of_smoothExhaustion_le (le_max_left ..) (le_max_of_le_right hξ.2)).2⟩)
  have continuous := continuous_eval h
  rw [eq]
  exact isClosed_le continuous_const (by fun_prop)

end MvPolynomial

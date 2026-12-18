import Lib.Automorphic.Holomorphic.Slash
import Lib.Hermitian.Thick.Schwarz

/-!
# Cauchy's inequality for Wronskians

This file bounds the Wronskian of holomorphic functions on a hermitian symmetric domain in terms of
bounds for the functions. The domain `D.domain` has dimension `N = D.dim` and belongs to a Lie
algebra of dimension `n`. The *Wronskian* of `N + 1` functions is the determinant of their values
and first partial derivatives in one chosen Harish-Chandra chart (`fixedChart`). The *Petersson
norm* in weight `k` is the pointwise norm of a `k`-canonical form in the invariant metric
(`peterssonNorm`).

If the functions have Petersson norms at most `M` on the domain, then their Wronskian has Petersson
norm at most `C M ^ (N + 1)` there, with an explicit `C` depending on `n`, `N` and `k`
(`peterssonNorm_wronskian_le`). So the Wronskian of bounded automorphic forms, such as cusp forms,
is again bounded (`wronskian_mem_boundedForms`); `Lib.Automorphic.Series.SlowWronskian` uses this
file. For the proof, move a point to the origin of the chart by an automorphism, which commutes
with taking Wronskians, and apply Cauchy's estimate on a small ball, where absolute values and
Petersson norms are comparable.
-/

open Matrix Complex Metric

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {k : ℕ} {y : Fin n → ℝ} {v : Fin D.dim → ℂ}
  {f : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ} {g : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
  {Γ : Subgroup D.aut}

/-- A vector of supremum norm less than `1 / (3 N + 1)` is the coordinate, in the fixed chart, of a
point of the domain whose Hodge norm agrees with that of the base point up to the factor `2`. The
radius makes `N ‖v‖`, a bound for the spectral norm of `v`, at most `1 / 3`. -/
theorem hodgeNormsComparable_point_of_mem_ball (hv : v ∈ ball 0 (3 * D.dim + 1 : ℝ)⁻¹) :
    v ∈ D.fixedChart.target ∧ D.HodgeNormsComparable 2 D.base (D.fixedChart.point v) := by
  -- The spectral norm is at most `N ‖v‖ ≤ 1 / 3`.
  refine D.fixedChart.hodgeNormsComparable_point (by norm_num) <|
    (spectralNorm_fixedChart_le v).trans ?_
  rw [mem_ball_zero_iff, ← mul_one _⁻¹, lt_inv_mul_iff₀ (by positivity)] at hv
  linarith [norm_nonneg v]

/-- A holomorphic function, read in the fixed chart, is differentiable on this ball. -/
theorem IsHolomorphic.differentiableOn_ball {u} (hu : D.IsHolomorphic u) :
    DifferentiableOn ℂ (u ∘ D.fixedChart.point) (ball 0 (3 * D.dim + 1)⁻¹) :=
  (D.fixedChart.isHolomorphic_iff.1 hu).differentiableOn.mono fun _ hv ↦
    (hodgeNormsComparable_point_of_mem_ball hv).1

/-- Let `g` be an automorphism of the real Lie algebra that preserves the domain, and `y₀` the base
point, the origin of the chart `c`. The Petersson norm at `g y₀`, in weight `(N + 1) k + 1`, of the
Wronskian of holomorphic functions `f i` is the absolute value at the origin of the Wronskian of
their translates by `g` in weight `k`. -/
theorem IsRealAut.peterssonNorm_wronskian (hg : D.IsRealAut g) (c : D.Chart)
    (hf : ∀ i, D.IsHolomorphic (f i)) :
    D.peterssonNorm (D.wronskianDegree k) (c.wronskian f) (g *ᵥ D.base) =
      ‖wronskianAt (fun i ↦ D.slash k g (f i) ∘ c.point) 0‖ := by
  -- Move `g y₀` to `y₀`, where the metric is `1`. The slash commutes with taking Wronskians.
  calc _ = ‖D.slash (D.wronskianDegree k) g (c.wronskian f) D.base‖ := by
        rw [← peterssonNorm_slash hg base_mem_domain]
        simp [peterssonNorm, kernelMetric_base]
    _ = ‖c.wronskian (D.slash k g ∘ f) D.base‖ :=
        congrArg _ (c.wronskian_slash hf hg base_mem_domain).symm
    _ = _ := by simp [c.wronskian_eq_wronskianAt base_mem_domain]

/-- **Cauchy's inequality for Wronskians.** Let `N + 1` holomorphic functions have Petersson norms
in weight `k` at most `M` on the domain. Then the Petersson norm of their Wronskian, in weight
`(N + 1) k + 1`, is at most `(N + 1)! (2 ^ (n k) M (3 N + 2)) ^ (N + 1)`. Here `1 / (3 N + 1)`
is the radius of the ball used in Cauchy's estimate, and `2 ^ (n k)` compares absolute values with
Petersson norms on that ball. -/
theorem peterssonNorm_wronskian_le (hf : ∀ i, D.IsHolomorphic (f i))
    (le : ∀ i, ∀ x ∈ D.domain, D.peterssonNorm k (f i) x ≤ M) (hy : y ∈ D.domain) :
    D.peterssonNorm (D.wronskianDegree k) (D.fixedChart.wronskian f) y ≤
      (D.dim + 1).factorial * (2 ^ (n * k) * M * (1 + (3 * D.dim + 1))) ^ (D.dim + 1) := by
  -- Let `y = g y₀`. The translates `F i` by `g`, in the chart, are at most `2 ^ (n k) M` on a ball.
  obtain ⟨g, hg, -, rfl⟩ := exists_isRealAut_mulVec_eq base_mem_domain hy
  set c := D.fixedChart
  let F (i) := D.slash k g (f i) ∘ c.point
  have F_le (i v) (hv : v ∈ ball 0 (3 * D.dim + 1 : ℝ)⁻¹) : ‖F i v‖ ≤ 2 ^ (n * k) * M :=
    have near := (hodgeNormsComparable_point_of_mem_ball hv).2
    (hg.norm_slash_le near _).trans (by grw [le i _ (hg.mapsTo near.mem_right)])
  have cauchy : ‖wronskianAt F 0‖ ≤
      (D.dim + 1).factorial * (2 ^ (n * k) * M * (1 + (3 * D.dim + 1 : ℝ)⁻¹⁻¹)) ^ (D.dim + 1) :=
    norm_wronskianAt_le (by positivity) (fun i ↦ ((hf i).slash hg).differentiableOn_ball) F_le
  rwa [inv_inv, ← hg.peterssonNorm_wronskian c hf] at cauchy

/-- Let `Γ` be a group of automorphisms of `D`. The Wronskian of `N + 1` forms of weight `k` for `Γ`
with bounded Petersson norm is a form of weight `(N + 1) k + 1` with bounded Petersson norm. For
arithmetic `Γ` and `k > 0` these are the cusp forms. -/
theorem wronskian_mem_boundedForms (hf : ∀ i, f i ∈ D.boundedForms Γ k) :
    D.fixedChart.wronskian f ∈ D.boundedForms Γ (D.wronskianDegree k) := by
  choose holomorphic weight M le_M using hf
  refine ⟨D.fixedChart.isHolomorphic_wronskian holomorphic, fun γ hγ y hy ↦ ?_, _, fun _ ↦
    peterssonNorm_wronskian_le holomorphic fun i y hy ↦ (le_M i y hy).trans (Finite.le_ciSup M i)⟩
  -- The slash of the Wronskian by `γ` is the Wronskian of the slashes `f_i ∣ γ = f_i`.
  rw [← D.fixedChart.wronskian_slash holomorphic (isRealAut_coe γ) hy]
  exact D.fixedChart.wronskian_congr (weight · γ hγ) hy

end HermitianDatum

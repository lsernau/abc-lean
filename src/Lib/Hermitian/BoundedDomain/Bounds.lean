import Lib.Complex.Holomorphic.Cauchy
import Lib.Elimination.Root.Bound
import Lib.Hermitian.BoundedDomain.Kernel
import Lib.Hermitian.SymmetricSpace.HodgeBound

/-!
# Bounds near the boundary of the bounded domain

This file estimates how a point `y` of a hermitian symmetric domain approaches the boundary of the
Harish-Chandra realisation as its norm `‖y‖` in the real Lie algebra `ℝⁿ` grows. The distance from
the coordinate of `y` to the boundary is `(1 + ‖y‖)⁻¹` up to constant factors, and the kernel
`k(y, y)`, which is `(1 - |z|²)²` on the unit disc, lies between constant multiples of two negative
powers of `1 + ‖y‖`.
Both follow by comparing the Hodge norms at `y` and at the base point. The constants are terms `σ s`
of a fast growing sequence (`GrowthScale`), a fixed number of steps beyond a step `s` at which `σ s`
bounds the structure constants of the Lie algebra and the norm of the base point, and `σ.dim s`
bounds the rank `n`.

This gives Cauchy's estimate in a chart, on segments between points of bounded norm
(`Chart.exists_norm_fderiv_le`): the derivatives of a holomorphic function bounded by a polynomial
in `‖y‖` are again bounded by such a polynomial. The growth conditions on automorphic forms use
these bounds.
-/

open Matrix Complex

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ}
  {σ : GrowthScale} {s : ℕ}

/-! ### Explicit bounds -/

/-- A vector of spectral norm at most `(κ - 1) / (κ + 1)` is the coordinate of a point whose Hodge
norms agree with those of the base point up to the factor `κ`. The boundary is at spectral
norm `1`. -/
theorem Chart.hodgeNormsComparable_point (c : D.Chart) {v : Fin D.dim → ℂ} {κ : ℝ} (hκ : 1 ≤ κ)
    (le : c.spectralNorm v ≤ (κ - 1) / (κ + 1)) :
    v ∈ c.target ∧ D.HodgeNormsComparable κ D.base (c.point v) := by
  have hv := c.mem_target_iff.2 (le.trans_lt (by bound))
  rwa [and_iff_right hv, c.hodgeNormsComparable_base_iff (c.point_mem hv) hκ, c.coord_point hv]

/-- **A small ball about a segment stays away from the boundary.** Let the Hodge norms at `y` and at
`x` agree with those at the base point up to the factor `κ`, let `z` lie between their coordinates,
and let `v - z` have spectral norm at most `1 / (2 κ)`. Then `v` is the coordinate of a point for
which the factor is `4 κ`. -/
theorem Chart.hodgeNormsComparable_point_of_mem_segment (c : D.Chart) {x z v} {κ : ℝ}
    (hy : D.HodgeNormsComparable κ D.base y) (hx : D.HodgeNormsComparable κ D.base x)
    (between : z ∈ segment ℝ (c.coord y) (c.coord x)) (near : c.spectralNorm (v - z) ≤ (2 * κ)⁻¹) :
    v ∈ c.target ∧ D.HodgeNormsComparable (4 * κ) D.base (c.point v) := by
  -- Both ends are at distance at least `1 / κ` from the boundary. By convexity so is `z`.
  have one_le := hy.one_le
  have hz : c.spectralNorm z ≤ (κ - 1) / (κ + 1) :=
    (c.spectralNorm.convexOn.le_on_segment trivial trivial between).trans <| max_le
      ((c.hodgeNormsComparable_base_iff hy.mem_right one_le).1 hy)
      ((c.hodgeNormsComparable_base_iff hx.mem_right one_le).1 hx)
  have inside := calc c.spectralNorm v
    _ ≤ c.spectralNorm z + c.spectralNorm (v - z) := le_map_add_map_sub ..
    _ ≤ (κ - 1) / κ + (2 * κ)⁻¹ := by grw [hz, near, ← le_add_of_nonneg_right zero_le_one]
    _ = (4 * κ - 1 - 1) / (4 * κ - 1 + 1) := by field
  exact (c.hodgeNormsComparable_point (by linarith) inside).imp_right (·.mono (by simp))

section Small

variable (size : D.toLieLattice.SizeIn σ s) (base : ‖D.base‖ ≤ σ s)
include size base

/-- The Hodge norms at `y` and at the base point agree up to the factor `σ (s + 14) (1 + ‖y‖)`. -/
theorem hodgeNormsComparable_base (hy : y ∈ D.domain) :
    D.HodgeNormsComparable (σ (s + 14) * (1 + ‖y‖)) D.base y :=
  (hodgeNormsComparable_mul_one_add_norm size base_mem_domain hy).mono (by gcongr; small)

/-- Conversely, if the Hodge norms at `y` and at the base point agree up to the factor `κ`, then
`1 + ‖y‖` is at most `σ (s + 14) κ`. -/
theorem HodgeNormsComparable.one_add_norm_le {κ : ℝ} (near : D.HodgeNormsComparable κ D.base y) :
    1 + ‖y‖ ≤ σ (s + 14) * κ :=
  have one_le := near.one_le
  calc 1 + ‖y‖ ≤ (1 + σ (s + 9) * (1 + ‖D.base‖)) * κ := by
        linarith [near.norm_right_le_mul_one_add_norm_left size]
    _ ≤ σ (s + 14) * κ := by
        gcongr
        small

/-- **The kernel decays with the norm.** The root `√k(y, y)` of the canonical kernel, which is
`1 - |z|²` on the unit disc, is at most `σ (s + 20) / (1 + ‖y‖)`. -/
theorem kernelMetric_mul_le (hy : y ∈ D.domain) :
    D.kernelMetric y * (1 + ‖y‖) ≤ σ (s + 20) := by
  -- The Hodge norms at `y` and at the base point agree up to `4 / p`, where `p = √k(y, y)`.
  set p := (D.kernelMetric y : ℝ)
  have pos : 0 < p := kernelMetric_pos hy
  calc p * (1 + ‖y‖) ≤ p * (σ (s + 14) * (4 / p)) := by
        grw [(hodgeNormsComparable_div_kernelMetric hy).one_add_norm_le size base]
    _ = 4 * σ (s + 14) := by field
    _ ≤ σ (s + 20) := by small

/-- The kernel decays at most polynomially: at a point `y` of the domain, `√k(y, y)`
(`kernelMetric`) is at least `1 / (σ (s + 20) (1 + ‖y‖) ^ n)`. Here `σ s` bounds the structure
constants and the norm of the base point, and `σ.dim s` bounds the rank `n`. -/
theorem one_le_mul_kernelMetric (hy : y ∈ D.domain) :
    1 ≤ σ (s + 20) * (1 + ‖y‖) ^ n * D.kernelMetric y := by
  have rank_le := size.rank_le
  calc 1 ≤ (σ (s + 14) : ℝ) ^ n * (1 + ‖y‖) ^ n * D.kernelMetric y := by
        simpa only [mul_pow] using
          (hodgeNormsComparable_base size base hy).one_le_pow_mul_kernelMetric
    _ ≤ σ (s + 20) * (1 + ‖y‖) ^ n * D.kernelMetric y := by
        gcongr
        small

end Small

/-! ### Bounds with unspecified constants -/

/-- Some scale `σ` and step `s` satisfy the hypotheses of the estimates above: `σ.dim s` bounds
the rank, and `σ s` bounds the structure constants and the norm of the base point. -/
theorem exists_sizeIn_and_norm_base_le (D : HermitianDatum n) :
    ∃ σ s, D.toLieLattice.SizeIn σ s ∧ ‖D.base‖ ≤ σ s :=
  let σ := GrowthScale.slowest
  have ⟨s, size, base⟩ := ((D.eventually_sizeLE σ).and (σ.eventually_le ‖D.base‖)).exists
  ⟨σ, s, size.sizeIn, base⟩

/-- The product `√k(y, y) (1 + ‖y‖)` is bounded on the domain. -/
theorem exists_kernelMetric_mul_le (D : HermitianDatum n) :
    ∃ b, ∀ y ∈ D.domain, D.kernelMetric y * (1 + ‖y‖) ≤ b :=
  have ⟨_, _, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  ⟨_, fun _ => kernelMetric_mul_le size base⟩

/-- The kernel decays at most polynomially: on the domain `√k(y, y)` is at least
`1 / (C (1 + ‖y‖) ^ n)` for some `C > 0`. -/
theorem exists_one_le_mul_kernelMetric (D : HermitianDatum n) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ D.domain, 1 ≤ C * (1 + ‖y‖) ^ n * D.kernelMetric y :=
  have ⟨σ, _, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  ⟨_, σ.cast_pos _, fun _ => one_le_mul_kernelMetric size base⟩

/-! ### Functions of moderate growth -/

/-- **Cauchy's estimate.** If a holomorphic function is `O((1 + ‖y‖) ^ k)` on the domain, then its
derivative in a chart is `O((1 + r) ^ (k + 1))` on each segment between points of norm at most
`r`. -/
theorem Chart.exists_norm_fderiv_le (c : D.Chart) {f : (Fin n → ℝ) → ℂ} {k : ℕ}
    (hf : f ∈ D.growthLE k) : ∃ C : ℝ, ∀ r, ∀ y ∈ D.domainNormLE r, ∀ x ∈ D.domainNormLE r,
      ∀ z ∈ segment ℝ (c.coord y) (c.coord x), ‖fderiv ℂ (f ∘ c.point) z‖ ≤
        C * (1 + r) ^ (k + 1) := by
  obtain ⟨A, hA, growth⟩ := exists_nonneg_norm_le_of_mem_growthLE hf
  obtain ⟨σ, s, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  let N := c.spectralNorm
  -- A seminorm is convex, so continuous in finite dimension.
  obtain ⟨M, hM, basis⟩ : ∃ M > 0, ∀ v, c.spectralNorm v ≤ M * ‖v‖ :=
    N.bound_of_continuous_normedSpace N.convexOn.locallyLipschitz.continuous
  refine ⟨2 * M * A * (σ (s + 14) * 4) ^ k * σ (s + 14) ^ (k + 1), fun r y hy x hx z between => ?_⟩
  -- Both ends are within a factor `κ` of the base point, for a `κ` of the size of `1 + r`.
  let κ := σ (s + 14) * (1 + r)
  have ends {x} (hx : x ∈ D.domainNormLE r) : D.HodgeNormsComparable κ D.base x :=
    (hodgeNormsComparable_base size base hx.1).mono (by grw [hx.2])
  have pos := (ends hy).pos
  -- So the ball of radius `1 / (2 M κ)` about `z` consists of points of norm `O(κ)`.
  have near (v) (hv : v ∈ Metric.ball z ((2 * κ)⁻¹ / M)) :
      v ∈ c.target ∧ 1 + ‖c.point v‖ ≤ σ (s + 14) * (4 * κ) :=
    .imp_right (·.one_add_norm_le size base) <|
      c.hodgeNormsComparable_point_of_mem_segment (ends hy) (ends hx) between <| by
        grw [basis, (mem_ball_iff_norm.1 hv).le, mul_div_cancel₀ _ hM.ne']
  calc _ ≤ A * (σ (s + 14) * (4 * κ)) ^ k / ((2 * κ)⁻¹ / M) :=
        SeveralVariables.norm_fderiv_le_of_forall_mem_ball_norm_le (by positivity)
          ((c.isHolomorphic_iff.1 hf.1).differentiableOn.mono fun v hv => (near v hv).1)
          fun v hv => (growth _ (c.point_mem (near v hv).1)).trans (by grw [(near v hv).2])
    _ = _ := by
        simp only [κ, mul_pow, pow_succ]
        field

/-- For a real automorphism `g`, the reciprocal of the automorphy factor is holomorphic and bounded
in `y`, since `j(g, y)⁻¹ = j(g⁻¹, g y)` by the cocycle relation. -/
theorem IsRealAut.inv_automorphyFactor_mem_growthLE (hg : D.IsRealAut g) :
    (fun y => (D.automorphyFactor (g.map ofReal) y)⁻¹) ∈ D.growthLE 0 := by
  refine mem_growthLE_of_eqOn
    (hg.comp_mem_growthLE (automorphyFactor_mem_growthLE (g⁻¹.map ofReal))) fun y hy => ?_
  have cocycle : D.automorphyFactor (g⁻¹.map ofReal) (g *ᵥ y) *
      D.automorphyFactor (g.map ofReal) y = 1 := by
    simp [← hg.automorphyFactor_mul hy, hg.inv_mul_cancel, automorphyFactor_one hy]
  exact eq_inv_of_mul_eq_one_left cocycle

end HermitianDatum


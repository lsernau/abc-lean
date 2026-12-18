import Lib.Hermitian.Slice.SpecialPoint
import Lib.Hermitian.Thick.ShortBasis
import Lib.Lie.Automorphism.Centralizer

/-!
# Real approximation with a bound for the denominators

This file proves that the translates of a point of a hermitian symmetric domain by rational
automorphisms are dense (`denseRange_ratAct`), and bounds the denominator needed for a
given accuracy (`exists_isHecke_mulVec_near`). The domain lies in `𝔤_ℝ`,
for a Lie algebra `𝔤` over `ℤ` of rank `n`. A point `y` has a Cartan involution `θ_y`, the geodesic
symmetry about `y`, and a Hodge norm `|v|_y² = -B(v, θ_y v)`, with `B` the Killing form. Bounds are
terms `σ s` of a fast growing sequence (`GrowthScale`), in which a step `s ↦ s + 1` allows a bounded
power.

To move `x` near `y`, approximate the symmetry `exp (π ad m)` about their midpoint `m`. Rounding a
large multiple of `m` gives a regular integral element, which fixes a point `p` nearby. The torus
that it defines contains a rational map of bounded denominator close to `θ_p`
(`IsTorusAt.exists_isHecke_eq_innerAut_mul_cartanInvolution`). It differs from the symmetry by two
short flows. Density is the limit case.

Reference: Milne, Introduction to Shimura varieties, 2017, Thm 5.4 (Deligne, Travaux de Shimura,
1971, 0.4); rates for a fixed group: Ghosh–Gorodnik–Nevo, Diophantine approximation and automorphic
spectrum, 2013.
-/

open Matrix Real

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s : ℕ} {x y : Fin n → ℝ}

variable (size : D.SizeIn σ s) (hσ : σ.DimAbsorbs (2 ^ ·)) (hy : y ∈ D.domainNormLE (σ s))
include size hσ hy

/-- **A rational map near the Cartan involution** `θ_y` of the point `y`. Let the rank be at most
`σ.dim s`, and the structure constants and the norm of `y` at most `σ s`. Then some product
`exp (ad a) exp (ad b) θ_y` with `|a|_y, |b|_y ≤ 1 / σ s` is rational, of denominator at most
`σ (s + 175)`. The scale `σ` is assumed to satisfy `2 ^ σ.dim s ≤ σ.dim (s + 1)` for all `s`. -/
theorem exists_isHecke_near_cartanInvolution : ∃ α ∈ D.autDenLE (σ (s + 175)),
    ∃ a b, α.1.map (↑) = D.innerAut ℝ a * D.innerAut ℝ b * D.cartanInvolution y ∧
      D.hodgeNormSq y a ≤ (σ s : ℝ)⁻¹ ^ 2 ∧ D.hodgeNormSq y b ≤ (σ s : ℝ)⁻¹ ^ 2 := by
  -- Take a point `p` within `r` of `y` on a small maximal torus `C`.
  let r := (σ (s + 5) : ℝ)⁻¹
  obtain ⟨p, -, near, C, torus : D.IsTorusAt C p, cartan : D.IsCartanIn ⊤ C,
      small : C.SpanSizeLE (σ (s + 61))⟩ :=
    (isNormalisedSubalgebra_top hy.1).exists_isTorusAt (size.mono (s.le_add_right 5))
      Submodule.spanSizeLE_top
  replace near : D.HodgeNormsComparable (1 + r) y p := (near (by small [hy.2])).symm
  -- The torus is maximal, so it contains `p` and has a rational point near `θ_p`.
  have p_mem : p ∈ C.realSpan := torus.mem_realSpan cartan (by simp)
  have den : D.den C.centralizer ≤ σ (s + 80) := (size.mono le_self_add).den_centralizer_le small
  obtain ⟨α, hα, c, eq, short : D.hodgeNormSq p c ≤ (σ (s + 80) : ℝ)⁻¹ ^ 2⟩ :=
    torus.exists_isHecke_eq_innerAut_mul_cartanInvolution hσ ((size.discrLE hσ).mono (by omega))
      den p_mem
  -- If `p = exp (ad H) y`, then `θ_p = exp (2 ad H) θ_y`.
  obtain ⟨H, hH, p_eq, H_le⟩ := near.exists_eq_innerAut_mulVec
  refine ⟨α, hα, c, (2 : ℝ) • H, ?product, ?first, ?second⟩
  case product =>
    rw [eq, p_eq, D.cartanInvolution_innerAut_mulVec (mem_periodPoints hy.1) hH, mul_assoc]
  case first =>
    calc _ ≤ ((1 + 1) * (σ (s + 80) : ℝ)⁻¹) ^ 2 := by
          grw [near.le, short, mul_pow, show r ≤ 1 from σ.inv_le_one _]
      _ ≤ _ := by grw [σ.mul_inv_le_inv (s := s) (by small)]
  case second =>
    calc _ ≤ (2 * n * r) ^ 2 := by
          grw [hodgeNormSq_smul_eq, H_le, add_sub_cancel_left, mul_pow, mul_pow, mul_assoc,
            ← Nat.cast_pow, ← Nat.le_self_pow two_ne_zero]
      _ ≤ _ := by grw [σ.mul_inv_le_inv (s := s) (by small [size.rank_le])]

/-- **Real approximation**, with a bound. Let the rank be at most `σ.dim s`, and the structure
constants and the norms of the points `x` and `y` at most `σ s`. Then a rational automorphism `α` of
denominator at most `σ (s + 190)` moves `x` near `y`: the Hodge norms at `α x` and `y` agree up to
the factor `1 + 1 / σ s`. The scale `σ` is assumed to satisfy `2 ^ σ.dim s ≤ σ.dim (s + 1)` for all
`s`. -/
theorem exists_isHecke_mulVec_near (hx : x ∈ D.domainNormLE (σ s)) :
    ∃ α ∈ D.autDenLE (σ (s + 190)), D.HodgeNormsComparable (1 + (σ s : ℝ)⁻¹) (α • x) y := by
  -- Take `α` near the Cartan involution of the midpoint `m`, which has a small norm too.
  obtain ⟨m, hm, rfl⟩ := exists_midpoint hy.1 hx.1
  have far : D.HodgeNormsComparable (σ (s + 12)) y (D.cartanInvolution m *ᵥ y) :=
    (hodgeNormsComparable_mul_one_add_norm size hy.1 hx.1).mono (by small [hx.2, hy.2])
  have half : D.HodgeNormsComparable (σ (s + 12)) y m :=
    (far.half hm rfl).mono (sqrt_le_self_iff.2 (.inr far.one_le))
  have m_le : ‖m‖ ≤ σ (s + 15) :=
    (half.norm_right_le_mul_one_add_norm_left size).trans (by small [hy.2])
  obtain ⟨α, hα, a, b, eq, a_le, b_le⟩ :=
    exists_isHecke_near_cartanInvolution (size.mono le_self_add) hσ ⟨hm, m_le⟩
  -- Then `α x = exp (ad a) exp (ad b) y`, and each flow moves `y` by at most `exp ε`.
  let ε := σ (s + 12) * (σ (s + 15) : ℝ)⁻¹
  have moves {v} (le : D.hodgeNormSq m v ≤ (σ (s + 15) : ℝ)⁻¹ ^ 2) :
      D.HodgeNormsComparable ε.exp y (D.innerAut ℝ v *ᵥ y) :=
    hodgeNormsComparable_innerAut_of_hodgeNormSq_le hy.1 (by positivity)
      (by grw [half.le, le, mul_pow])
  have both : D.HodgeNormsComparable (ε.exp * ε.exp) y (D.innerAut ℝ a *ᵥ D.innerAut ℝ b *ᵥ y) :=
    (moves a_le).trans ((moves b_le).mulVec (isRealAut_innerAut a))
  have tiny : 2 * |ε + ε| ≤ (σ s : ℝ)⁻¹ := by
    grw [abs_of_nonneg (by positivity), ← add_mul, ← mul_assoc,
      σ.mul_inv_le_inv (s := s) (by small)]
  have exp_le : |(ε + ε).exp - 1| ≤ 2 * |ε + ε| :=
    abs_exp_sub_one_le (by linarith [σ.inv_le_one s, abs_nonneg (ε + ε)])
  refine ⟨α, hα, ?_⟩
  rw [rat_smul_def, eq, ← mulVec_mulVec, ← mulVec_mulVec,
    D.cartanInvolution_mulVec_mulVec (mem_periodPoints hm)]
  exact both.symm.mono (by linarith [le_of_abs_le exp_le, exp_add ε ε])

omit size hσ hy in
open Filter Topology in
/-- **Real approximation**, in its form for orbits. The translates of a point `y` by rational
automorphisms are dense in the domain. -/
theorem denseRange_ratAct (y : D.domain) :
    DenseRange fun g : D.rationalGroup ↦ (⟨g.1 • y, g.2.mapsTo y.2⟩ : D.domain) := by
  -- As `exp (ad H) x → x` for `H → 0`, it suffices to find for each `ε` a translate `exp (ad H) x`
  -- with `‖H‖ ≤ ε`.
  obtain ⟨y, hy⟩ := y
  refine Subtype.dense_iff.2 fun x hx ↦ ?_
  have limit : Tendsto (D.innerAut ℝ · *ᵥ x) (𝓝 0) (𝓝 x) :=
    (D.continuous_innerAut.matrix_mulVec continuous_const).tendsto' _ _ (by simp [D.innerAut_zero])
  refine mem_closure_of_frequently_of_tendsto
    (Metric.nhds_basis_closedBall.frequently_iff.2 fun ε pos ↦ ?_) limit
  -- Take `s` so large that `σ s` bounds all the data, and `g y = exp (ad H) x` very near `x`.
  let σ := Size.𝒮
  obtain ⟨s, ⟨size, inv_le : ε⁻¹ ≤ σ s⟩, x_le : ‖x‖ ≤ σ s, y_le : ‖y‖ ≤ σ s⟩ :=
    (((D.eventually_sizeLE σ).and (σ.eventually_le _)).and
      ((σ.eventually_le _).and (σ.eventually_le _))).exists
  obtain ⟨g, ⟨rational, -⟩, near : D.HodgeNormsComparable (1 + (σ (s + 12) : ℝ)⁻¹) (g • y) x⟩ :=
    exists_isHecke_mulVec_near (size.sizeIn.mono le_self_add)
      Size.absorbs_ack.dimAbsorbs.two_pow_of_ack ⟨hx, x_le.trans (by small)⟩
      ⟨hy, y_le.trans (by small)⟩
  obtain ⟨H, -, eq, H_le⟩ := near.symm.exists_eq_innerAut_mulVec
  refine ⟨H, mem_closedBall_zero_iff.2 ?_, _, ⟨⟨g, rational⟩, rfl⟩, eq⟩
  -- The Hodge norm at `x` bounds the norm of the coordinates.
  calc ‖H‖ ≤ σ (s + 9) * (1 + ‖x‖) * (σ (s + 12) : ℝ)⁻¹ :=
        norm_le_of_hodgeNormSq_le size.sizeIn hx (by positivity) (by simpa using H_le)
    _ ≤ (σ s : ℝ)⁻¹ := σ.mul_inv_le_inv (by small)
    _ ≤ ε := inv_le_of_inv_le₀ pos inv_le

end HermitianDatum

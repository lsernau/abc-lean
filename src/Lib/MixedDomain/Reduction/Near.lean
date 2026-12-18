import Lib.MixedDomain.Slice.Ideal

/-!
# Points of bounded norm in a mixed domain

This file compares the norm of a point of a mixed domain with that of its holomorphic coordinates.
Let `M` be a mixed Shimura datum and `p = (y, v, s)` a point of its domain `X × V_ℝ × W_ℂ`. The
Harish-Chandra chart centred at `o ∈ X` gives `p` three holomorphic coordinates: that of `y`, an
abelian one `ζ` (`Point.abelianFibreCoord`) and a toric one (`Point.centralCoord`). Bounds are
values `σ s` of a growth scale, in which a step in `s` allows raising a bound to the power
`σ.dim s`. In the bounds below `M` has size at most `σ.dim s` (`SizeLE`, which also bounds the norm
of the base point of `X`); the upper bounds for the chart at `o` assume `‖o‖ ≤ σ s` as well.

A bound for `‖p‖` gives one for its coordinate (`SizeLE.norm_coord_le`) and for its size along the
fibres (`SizeLE.fibreSize_le`), a fixed number of steps higher. Conversely, bounds for `‖y‖` and for
the coordinate give one for `‖p‖` (`SizeLE.norm_le_of_norm_coord_le`), and the size along the fibres
bounds the imaginary parts of the coordinate centred at the base point from above
(`SizeLE.im_coord_le`). The reason is that the Harish-Chandra image of `X` is bounded, so the
projection that takes `v` to `ζ` is bounded (`SizeLE.norm_abelianFibreProj_mulVec_le`), and that the
toric coordinate differs from that of `p` in `W_ℂ` by half the bracket of `v` and `ζ`. The converse
bounds also use `v = Re ζ - 2 ρ(y) Im ζ` and a bound for `ζ` by a multiple of the root of the size
along the fibres (`SizeLE.norm_abelianFibreCoord_le`). The growth
estimates for period maps (`Lib.MixedDomain.Monodromy`) and for projective models of mixed Shimura
varieties (`Lib.MixedDomain.Model`, `New.Mixed.ThetaModel`) use these bounds.
-/

open Matrix Complex

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {p : M.Point} {σ : GrowthScale} {s : ℕ}

/-- For a natural number `B`, the coordinate of `p` in the chart centred at `(o, 0, 0)` has norm at
most `B` if and only if each of its components in `𝔢`, `V` and `W` does. -/
theorem Point.norm_coord_le_iff {o} (ho : o ∈ M.pure.domain) (mem : p ∈ M.domain) {B : ℕ} :
    ‖(mk o 0 0).coord p‖ ≤ B ↔ ‖M.pure.harishChandraCoord o p.y‖ ≤ B ∧
      ‖p.abelianFibreCoord o‖ ≤ B ∧ ‖p.centralCoord o‖ ≤ B := by
  simp [coord_mk_zero ho mem, pi_norm_le_iff_of_nonneg B.cast_nonneg, LieAlg.mk]

private theorem norm_half_le (σ : GrowthScale) (s : ℕ) : ‖(1 / 2 : ℂ)‖ ≤ σ s :=
  le_trans (by norm_num) (σ.one_le_cast s)

variable {o : Fin n → ℝ} (size : M.SizeLE (σ.dim s))
include size

/-- If `‖o‖ ≤ σ s`, the Harish-Chandra image of the pure domain in the chart at `o` lies in the ball
of radius `σ (s + 14)`. -/
theorem SizeLE.norm_harishChandraCoord_le {y} (hy : y ∈ M.pure.domain) (ho : o ∈ M.pure.domain)
    (o_le : ‖o‖ ≤ σ s) : ‖M.pure.harishChandraCoord o y‖ ≤ σ (s + 14) :=
  (HermitianDatum.norm_harishChandraCoord_le size.pure.sizeIn hy ho).trans (by small)

open scoped Matrix.Norms.Operator in
/-- **The projection along `F⁰ V` is bounded.** If `‖o‖ ≤ σ s`, the projection of `V_ℂ` onto
`V^{-1}` at `o` along `F⁰ V` at `y` stretches vectors by at most `σ (s + 19)`, for all `y` in the
pure domain. -/
theorem SizeLE.norm_abelianFibreProj_mulVec_le {y} (hy : y ∈ M.pure.domain) (ho : o ∈ M.pure.domain)
    (o_le : ‖o‖ ≤ σ s) (w) : ‖M.abelianFibreProj o y *ᵥ w‖ ≤ σ (s + 19) * ‖w‖ := by
  -- The projection is `1 / 2 - ρ(ν)`, and `ν` is small because the pure coordinate is bounded.
  have pure_le := size.norm_harishChandraCoord_le hy ho o_le
  have entry_le (i j) : ‖M.abelianFibreProj o y i j‖ ≤ σ (s + 18) := by
    rw [abelianFibreProj, HermitianDatum.hodgeCocharacter_apply, rep_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;>
      small [norm_half_le σ s, norm_I.trans_le (σ.one_le_cast s), size.pure.dim_le, size.ρ]
  grw [linfty_opNorm_mulVec, linfty_opNorm_le_card_mul (by positivity) entry_le]
  gcongr
  small [size.card_sum]

variable (mem : p ∈ M.domain)
include mem

/-- **Small points have small coordinates.** If `‖o‖` and `‖p‖` are at most `σ s`, the coordinate of
`p` in the Harish-Chandra chart centred at `(o, 0, 0)` has norm at most `σ (s + 26)`. Here `σ` is a
rapidly growing sequence (`GrowthScale`), and `σ.dim s` bounds the dimensions and structure
constants of the datum. -/
theorem SizeLE.norm_coord_le (ho : o ∈ M.pure.domain) (o_le : ‖o‖ ≤ σ s) (p_le : ‖p‖ ≤ σ s) :
    ‖(Point.mk o 0 0).coord p‖ ≤ σ (s + 26) := by
  -- The pure coordinate and the projection that takes `v` to `ζ` are bounded.
  obtain ⟨-, v_le, s_le⟩ := Point.norm_le_iff.1 p_le
  have pure_le := size.norm_harishChandraCoord_le mem ho o_le
  have fibre_le : ‖p.abelianFibreCoord o‖ ≤ σ (s + 20) :=
    (size.norm_abelianFibreProj_mulVec_le mem ho o_le _).trans (by small)
  have central_le : ‖p.centralCoord o‖ ≤ σ (s + 26) := by
    rw [Point.centralCoord, funext (M.pairing_apply _ _)]
    small [norm_half_le σ s, size.card_α, size.natAbs_ψ_le]
  exact (Point.norm_coord_le_iff ho mem).2 ⟨by small, by small, central_le⟩

/-- **Small coordinates give small points.** If `‖p.y‖` and the norm of the coordinate of `p` in
the chart centred at some `(o, 0, 0)` are at most `σ s`, then `‖p‖ ≤ σ (s + 15)`. -/
theorem SizeLE.norm_le_of_norm_coord_le (ho : o ∈ M.pure.domain) (y_le : ‖p.y‖ ≤ σ s)
    (coord_le : ‖(Point.mk o 0 0).coord p‖ ≤ σ s) : ‖p‖ ≤ σ (s + 15) := by
  -- For the coordinates `ζ` and `η` we have `v = Re ζ - 2 ρ(y) Im ζ` and `s = η - ψ(v, ζ) / 2`.
  let ζ := p.abelianFibreCoord o
  obtain ⟨-, ζ_le : ‖ζ‖ ≤ σ s, η_le : ‖p.centralCoord o‖ ≤ σ s⟩ :=
    (Point.norm_coord_le_iff ho mem).1 coord_le
  have v_le : ‖p.v‖ ≤ σ (s + 8) := by
    have re_le (i) : |(re ∘ ζ) i| ≤ σ s := (abs_re_le_norm _).trans (by small)
    have im_le (i) : |(im ∘ ζ) i| ≤ σ s := (abs_im_le_norm _).trans (by small)
    rw [Point.v_eq_re_sub_im ho mem]
    generalize re ∘ ζ = a, im ∘ ζ = b at re_le im_le
    small [size.card_α, size.abs_rep_real_le y_le]
  have s_le : ‖p.s‖ ≤ σ (s + 15) := by
    rw [show p.s = p.centralCoord o - (1 / 2 : ℂ) • M.pairing ℂ (ofReal ∘ p.v) ζ from
      eq_sub_of_add_eq rfl, funext (M.pairing_apply _ _)]
    small [norm_half_le σ s, size.card_α, size.natAbs_ψ_le]
  exact Point.norm_le_iff.2 ⟨by small, by small, s_le⟩

/-! ### The size along the fibres -/

/-- **Small points are not far out in the fibres.** Let the term `σ s` of a growth scale bound the
norm of `p = (y, v, s)`, and let `σ.dim s` bound the size of the datum. Then
`fibreSize p = Re logFactor p + ‖Im s‖ + 1` is at most `σ (s + 33)`. -/
theorem SizeLE.fibreSize_le (p_le : ‖p‖ ≤ σ s) : p.fibreSize ≤ σ (s + 33) := by
  obtain ⟨-, v_le, s_le⟩ := Point.norm_le_iff.1 p_le
  have ζ_le : ‖p.abelianFibreCoord M.pure.base‖ ≤ σ (s + 20) :=
    (size.norm_abelianFibreProj_mulVec_le mem M.pure.base_mem_domain size.norm_base_le _).trans
      (by small)
  have factor_le := calc (M.logFactor p).re
    _ ≤ 4 * ‖bilinForm (-J _ ℤ) (ofReal ∘ p.v) (p.abelianFibreCoord M.pure.base)‖ := by
      grw [re_le_norm, ← Real.pi_le_four]
      simp [logFactor, abs_of_pos Real.pi_pos]
    _ ≤ σ (s + 31) := by
      rw [bilinForm_neg_J]
      small [size.genus_le]
  have im_le : ‖im ∘ p.s‖ ≤ σ s := (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun i => (abs_im_le_norm _).trans ((norm_le_pi_norm _ i).trans s_le)
  unfold Point.fibreSize
  small

/-- The holomorphic coordinate `ζ = abelianFibreCoord` of `p` along the abelian fibre, in the chart
at the base point, is at most `σ (s + 14) √λ` for `λ = fibreSize p`. Here `σ` is a growth scale, and
`σ.dim s` bounds the size of the datum. -/
theorem SizeLE.norm_abelianFibreCoord_le :
    ‖p.abelianFibreCoord M.pure.base‖ ≤ σ (s + 14) * √p.fibreSize := by
  -- Its real part `t` is short for the Hodge form of the base point `b`, and its imaginary part is
  -- `2 ρ(b) t`.
  have hb := M.pure.base_mem_domain
  have base := size.norm_base_le
  set r := √p.fibreSize
  let t := re ∘ p.abelianFibreCoord M.pure.base
  have t_le (i) : |t i| ≤ σ (s + 6) * r := by
    grw [Real.abs_le_sqrt ((size.isComparable_fibreHodgeForm_one hb base).sq_apply_le t i),
      M.fibreHodgeForm_le_re_logFactor mem rfl, p.re_logFactor_le_fibreSize,
      Real.sqrt_mul (by positivity), Real.sqrt_le_self_iff.2 (.inr (σ.one_le_cast _))]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖p.abelianFibreCoord M.pure.base i‖
    _ ≤ |t i| + |(im ∘ p.abelianFibreCoord M.pure.base) i| := norm_le_abs_re_add_abs_im _
    _ = |t i| + 2 * |M.rep ℝ M.pure.base i ⬝ᵥ t| := by
      rw [Point.im_abelianFibreCoord hb mem]
      simp [t, abs_mul, mulVec]
    _ ≤ (σ (s + 6) + 2 * (Fintype.card (α ⊕ α) * (σ (s + 2) * σ (s + 6)))) * r := by
      grw [abs_dotProduct_le_card_mul (size.abs_rep_real_le base i) t_le, t_le]
      exact le_of_eq (by ring)
    _ ≤ σ (s + 14) * r := by
      gcongr
      small [size.card_sum]

/-- **A majorant of `fibreSize` majorises the chart.** Each entry of the coordinate of `p` in the
chart centred at the base point has imaginary part at most `σ (s + 14) λ`, for `λ = fibreSize p`.
Here `σ` is a growth scale, and `σ.dim s` bounds the size of the datum. There is no such bound for
the real parts, as `λ` does not see `Re s`. -/
theorem SizeLE.im_coord_le (i) :
    ((Point.mk M.pure.base 0 0).coord p i).im ≤ σ (s + 14) * p.fibreSize := by
  -- The pure part is bounded, the abelian part grows like the root of the size `λ ≥ 1`, and the
  -- imaginary part of the toric one is at most `λ`.
  have hb := M.pure.base_mem_domain
  have one_le := Point.one_le_fibreSize mem
  have pure_le : ‖M.pure.harishChandraCoord M.pure.base p.y‖ ≤ σ (s + 14) * p.fibreSize := by
    grw [size.norm_harishChandraCoord_le mem hb size.norm_base_le, ← one_le, mul_one]
  have fibre_le : ‖p.abelianFibreCoord M.pure.base‖ ≤ σ (s + 14) * p.fibreSize := by
    grw [size.norm_abelianFibreCoord_le mem, Real.sqrt_le_self_iff.2 (.inr one_le)]
  rw [Point.coord_mk_zero hb mem]
  obtain _ | i | i | i := i
  · simpa [LieAlg.mk] using by positivity
  · exact (im_le_norm _).trans ((norm_le_pi_norm _ i).trans pure_le)
  · exact (im_le_norm _).trans ((norm_le_pi_norm _ i).trans fibre_le)
  · exact (Point.im_centralCoord_le mem i).trans
      (le_mul_of_one_le_left (by positivity) (σ.one_le_cast _))

end PolarizedMixedDatum

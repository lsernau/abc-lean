import Lib.Complex.Holomorphic.LogDerivBound
import New.Mixed.ThetaModel.Moderate
import Lib.Theta.Identities.Degeneration

/-!
# Growth along a disc in a theta model

The dichotomy (a point has bounded height or a Galois degeneration) compares metrics along
holomorphic discs in the model, and needs these discs to be bounded in the domain; this file proves
that they are. Here `M` is a mixed datum, with points `p = (y, v, s)` in `X × V_ℝ × W_ℂ`. The norm
`‖p‖` is the largest of `‖y‖`, `‖v‖`, `‖s‖`, and `‖y‖` tends to infinity at the boundary of `X`. The
theta tower `𝒯` embeds the quotient by `Γ` in projective space, and its constants are at most
`σ.dim s` (`ConstantsLE`), for a scale of bounds `σ` (`GrowthScale`). *Small* means at most
`σ (s + c)` for a numeral `c`; this `s` is not the coordinate of `p`.

Main result (`ConstantsLE.exists_forall_norm_smul_le`): if the image of a holomorphic disc has
affine coordinates at most `exp (σ s)` in each chart that contains its centre, then a `Γ`-translate
of the disc has small norm on `|z| ≤ 1 / 2`. The disc is far from the boundary; take a translate
that is small at the centre. The logarithm of the modulus of a theta function is harmonic and, up to
a constant, majorises `fibreSize p = ϱ(p) + ‖Im s‖ + 1`, where `ϱ`, the real part of `logFactor`, is
a quadratic form in `v`. So Harnack's inequality bounds `fibreSize` on `|z| < 3 / 4`. Then the
Schwarz–Pick lemma bounds `y`, and the Borel–Carathéodory inequality `v` and `s`. Used in
`New.Mixed.Dichotomy.LevelLattice`.
-/

open Matrix Metric Set Complex
open scoped Real

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {σ : GrowthScale} {s : ℕ} {p : M.Point}
  {f : ℂ → M.Point}

/-- The theta coordinates are bounded at small points: if `‖p‖ ≤ σ s`, then each entry of
`thetaCoord p` has modulus at most `exp (σ (s + 36))`. Here `σ.dim s` bounds the size of the
datum. -/
theorem SizeLE.norm_thetaCoord_le (size : M.SizeLE (σ.dim s)) (mem : p ∈ M.domain)
    (norm_le : ‖p‖ ≤ σ s) (c) : ‖M.thetaCoord p c‖ ≤ Real.exp (σ (s + 36)) := by
  have size_le : p.fibreSize ≤ σ (s + 33) := size.fibreSize_le mem norm_le
  have theta_le : (M.τ p.y).thetaMax ≤ σ (s + 25) := by
    grw [(M.τ p.y).thetaMax_le_mul_one_add_pow zero_le_one
      (by simpa using size.abs_complexStructure_le mem (Point.norm_le_iff.1 norm_le).1)]
    small [size.genus_le]
  calc _ ≤ Real.exp (9 * σ (s + 33)) * Real.exp (σ (s + 25)) := by
        grw [M.norm_thetaCoord_le mem, theta_le, size_le, ← Real.add_one_le_exp (σ (s + 25)),
          ← le_add_of_nonneg_right zero_le_one]
    _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        small

variable (hf : M.IsHolomorphicMap f (ball 0 1))
include hf

/-- A holomorphic disc `f` in the mixed domain that is small at the centre and not far out in the
fibres is small half way out: if `‖f 0‖ ≤ σ s`, and `fibreSize (f w) ≤ σ s` for `|w| < 3 / 4`, then
`‖f z‖ ≤ σ (s + 55)` for `|z| ≤ 1 / 2`. Here `σ.dim s` bounds the size of the datum. -/
theorem SizeLE.norm_le_of_fibreSize_le (size : M.SizeLE (σ.dim s)) (f_le : ‖f 0‖ ≤ σ s)
    (size_le : ∀ w ∈ ball (0 : ℂ) (3 / 4), (f w).fibreSize ≤ σ s) {z : ℂ}
    (hz : z ∈ closedBall 0 2⁻¹) : ‖f z‖ ≤ σ (s + 55) := by
  -- The Schwarz–Pick lemma bounds the pure point.
  have z_mem : z ∈ ball 0 (3 / 4) := closedBall_subset_ball (by norm_num) hz
  have inside : ball (0 : ℂ) (3 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have half : ‖z‖ ≤ 2⁻¹ := mem_closedBall_zero_iff.1 hz
  have near : M.pure.HodgeNormsComparable (2 ^ 4) (f 0).y (f z).y :=
    (hf.pure.hodgeNormsComparable_exp hz).mono (by bound)
  have y_le : ‖(f z).y‖ ≤ σ (s + 40) :=
    (near.norm_right_le_mul_one_add_norm_left size.pure.sizeIn).trans
      (by small [(Point.norm_le_iff.1 f_le).1])
  -- The coordinate `Z` in the chart at the base point is small at the centre, and its entries have
  -- small imaginary parts. So the Borel–Carathéodory inequality bounds them.
  have base := M.pure.base_mem_domain
  let Z (w) := (Point.mk M.pure.base 0 0).coord (f w)
  have start : ‖Z 0‖ ≤ σ (s + 26) :=
    size.norm_coord_le (hf.mapsTo (by simp)) base size.norm_base_le f_le
  have Z_le : ‖Z z‖ ≤ σ (s + 40) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
    have entry := (M.periodDomain.isHolomorphic_coord (o := .mk _ 0 0) base).linear_comp
      (.proj i)
    have holomorphic : DifferentiableOn ℂ (Z · i) (ball 0 (3 / 4)) :=
      (entry.analyticOnNhd_comp hf).differentiableOn.mono inside
    have im_le (w) (hw : w ∈ ball 0 (3 / 4)) : (Z w i).im ≤ σ (s + 26) := by
      grw [size.im_coord_le (hf.mapsTo (inside hw)) i, size_le w hw]
      small
    have centre : ‖-I * Z 0 i‖ ≤ σ (s + 26) := by simpa using (norm_le_pi_norm _ i).trans start
    calc ‖Z z i‖ = ‖-I * Z z i‖ := by simp
      _ ≤ 2 * σ (s + 26) * 2⁻¹ / (3 / 4 - 2⁻¹) + σ (s + 26) * (3 / 4 + 2⁻¹) / (3 / 4 - 2⁻¹) :=
          (borelCaratheodory (σ.cast_pos _) (holomorphic.const_mul _)
            (fun w hw ↦ by simpa using im_le w hw) (by norm_num) z_mem).trans (by gcongr)
      _ = 9 * σ (s + 26) := by ring
      _ ≤ _ := by small
  have datum : M.SizeLE (σ.dim (s + 40)) := size.mono (by small)
  exact datum.norm_le_of_norm_coord_le (hf.mapsTo (inside z_mem)) base y_le Z_le

namespace ThetaTower

/-- **Growth on a disc.** Let `σ.dim s` bound the constants of `𝒯`, and let `f` be a holomorphic map
from the unit disc to the mixed domain. For each coordinate `θ_j` that is not zero at the centre,
let all ratios `θ_i / θ_j` have modulus at most `exp (σ s)` on the disc. Then one `a ∈ Γ` has
`‖a • f z‖ ≤ σ (s + 155)` for all `|z| ≤ 1 / 2`. -/
theorem ConstantsLE.exists_forall_norm_smul_le (bounded : 𝒯.ConstantsLE (σ.dim s))
    (far : ∀ j, 𝒯.θ (f 0) j ≠ 0 →
      ∀ w ∈ ball (0 : ℂ) 1, InChart (𝒯.θ (f w)) j (closedBall 0 (Real.exp (σ s)))) :
    ∃ a ∈ 𝒯.Γ, ∀ z ∈ closedBall (0 : ℂ) 2⁻¹, ‖a • f z‖ ≤ σ (s + 155) := by
  -- Take a boundary monomial `B` that is not zero at the centre. The disc lies in the charts of its
  -- variables, so it is far from the boundary. Take a translate that is small at the centre.
  obtain ⟨B, hB, off⟩ := 𝒯.isBoundary.isOffZeroLocus _ (hf.mapsTo (mem_ball_self one_pos))
  obtain ⟨i₀, hi₀⟩ := 𝒯.isBoundary.nonempty B hB
  obtain ⟨a, ha, start : ‖a • f 0‖ ≤ σ (s + 45)⟩ := IsFarFromBoundary.exists_norm_smul_le
    bounded ⟨B, hB, fun j hj ↦ far j (off j hj).1 0 (by simp)⟩ (hf.mapsTo (by simp))
  have moved := hf.smul a
  have chart (w hw) : ∀ j ∈ B, InChart (𝒯.θ (a • f w)) j (closedBall 0 (Real.exp (σ s))) :=
    fun j hj ↦ (far j (off j hj).1 w hw).of_proportional (proportional_θ_smul ha (hf.mapsTo hw))
  -- The theta factor `c` of the chart has no zero. So `log |c|` plus a constant is a harmonic
  -- majorant `u` of `fibreSize`, which is small at the centre.
  let c (w : ℂ) := M.thetaCoord (a • f w) i₀.1
  have ne (w hw) : c w ≠ 0 := left_ne_zero_of_mul (chart w hw i₀ hi₀).1
  let u (w) := Real.log ‖c w‖ + σ (s + 20)
  have harmonic : InnerProductSpace.HarmonicOnNhd u (ball 0 1) := fun w hw ↦
    have analytic := (M.isHolomorphic_coord i₀.1).analyticOnNhd_comp moved w hw
    (analytic.harmonicAt_log_norm (ne w hw)).add (InnerProductSpace.harmonicAt_const _)
  have majorant (w) (hw : w ∈ ball 0 1) : (a • f w).fibreSize ≤ u w := by
    grw [IsFarFromBoundary.fibreSize_le ⟨B, hB, chart w hw⟩ (chart w hw i₀ hi₀), add_assoc]
    exact add_le_add le_rfl (by small [bounded.datum.genus_le])
  have pos (w) (hw : w ∈ ball 0 1) : 0 < u w := by
    linarith [Point.one_le_fibreSize (moved.mapsTo hw), majorant w hw]
  have centre : Real.log ‖c 0‖ ≤ σ (s + 81) := (Real.log_le_iff_le_exp (by simp [ne])).2
    ((bounded.datum.mono (by small)).norm_thetaCoord_le (moved.mapsTo (by simp)) start _)
  -- By Harnack's inequality `fibreSize` is small on a smaller disc.
  have size_le (w) (hw : w ∈ ball (0 : ℂ) (3 / 4)) : (a • f w).fibreSize ≤ σ (s + 100) :=
    have mem : w ∈ ball 0 1 := ball_subset_ball (by norm_num) hw
    calc _ ≤ u w := majorant w mem
      _ ≤ (1 + ‖w‖) / (1 - ‖w‖) * u 0 := harmonic.harnack_inequality pos mem
      _ ≤ (1 + 3 / 4) / (1 - 3 / 4) * u 0 := by
        have radius := (mem_ball_zero_iff.1 hw).le
        have nonneg := (pos 0 (by simp)).le
        gcongr
      _ ≤ 7 * (σ (s + 81) + σ (s + 20)) := by linarith [centre]
      _ ≤ _ := by small
  exact ⟨a, ha, fun z ↦ (bounded.datum.mono (by small)).norm_le_of_fibreSize_le moved
    (start.trans (by small)) size_le⟩

end ThetaTower

end PolarizedMixedDatum


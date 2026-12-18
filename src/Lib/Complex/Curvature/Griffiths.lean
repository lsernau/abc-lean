import Lib.InnerProduct.GramDet
import Lib.InnerProduct.FrobeniusNorm
import Lib.Complex.Holomorphic.LeftInverse
import Lib.Complex.Plurisubharmonic.Basic

/-!
# Griffiths' curvature inequality

This file proves that curvature decreases in holomorphic subbundles, as a lower bound for the
Laplacian of the logarithm of a Gram determinant. Let `y a` be holomorphic homomorphisms between two
Hermitian bundles of the same rank over a disc about `0 ∈ ℂ`, given by frames that are orthonormal
to first order at `0` (`IsNormalFrame`). Let the curvature `-Q(e)` of the bundle of homomorphisms be
at most zero on the span of the `y a 0`. Then `∂∂̄ log det ⟪y a, y b⟫ ≥ Q(u) / ‖u‖²` at `0` for
every `u` in that span (`IsNormalFrame.laplacianGE_log_gramDet`). The proof pairs the `y a` with
holomorphic sections of the dual bundle that are orthonormal at `0`.

No smoothness is assumed: the inequalities hold in the viscosity sense (`LaplacianGE`). They come
from functions `|m t|² exp (|t|² q t)`, with `m` holomorphic, that touch from below at `0`
(`LaplacianGE.add_log_of_minorant`).

The result is applied to Hodge metrics and to the Bergman metric of Siegel space.

Reference: Griffiths, Periods of integrals on algebraic manifolds III, 1970, §4, Lemma 4.13; cf.
Griffiths, Schmid, Locally homogeneous complex manifolds, 1969.
-/

open Filter Topology Submodule Matrix Real InnerProductSpace SeveralVariables
open scoped InnerProductSpace ComplexOrder Matrix.Norms.Frobenius

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  {A G : ℂ → Matrix n n ℂ} {κ μ : Matrix n n ℂ}

/-- A normal frame `G` of a Hermitian bundle on a disc, with the curvature `κ` at the centre. The
frame consists of the columns of `G t`, in orthonormal coordinates of the fibre that need not be
continuous in `t`. It is orthonormal to first order at `0`: its Gram matrix is `1 - |t|² k(t)`,
where `k` is continuous at `0` with the value `κ`. -/
inductive IsNormalFrame (G : ℂ → Matrix n n ℂ) (κ : Matrix n n ℂ) : Prop
  | intro {k : ℂ → Matrix n n ℂ} (zero : G 0 = 1) (hk : ContinuousAt k 0) (centre : k 0 = κ)
    (gram : ∀ᶠ t in 𝓝 0, (G t)ᴴ * G t = 1 - (‖t‖ ^ 2 : ℝ) • k t)

namespace IsNormalFrame

/-- The dual basis of a normal frame is a normal frame with the opposite curvature. -/
theorem inv (hG : IsNormalFrame G κ) : IsNormalFrame (fun t ↦ (G t)⁻¹ᴴ) (-κ) := by
  -- Its Gram matrix is the inverse of `H = 1 - |t|² k`, and `H⁻¹ = 1 + |t|² H⁻¹ k`.
  obtain @⟨k, zero, hk, rfl, gram⟩ := hG
  let H (t : ℂ) := 1 - (‖t‖ ^ 2 : ℝ) • k t
  have hH : ContinuousAt H 0 := by fun_prop
  obtain ⟨unit, inverse⟩ := hH.matrix_inv (by simp [H])
  refine ⟨by simp [zero], (inverse.mul hk).neg, by simp [H], ?_⟩
  filter_upwards [gram, unit] with t gram ne
  calc _ = ((G t)ᴴ * G t)⁻¹ := by simp [Matrix.mul_inv_rev, conjTranspose_nonsing_inv]
    _ = (H t)⁻¹ * (H t + (‖t‖ ^ 2 : ℝ) • k t) := by simp [gram, H]
    _ = _ := by simp [mul_add, ne]

/-- Let `δ` be a section of the determinant of a bundle that is holomorphic in a normal frame `G`
with the curvature `κ`. Then adding `log |δ|²` to a function lowers a bound for its `∂∂̄` at `0` by
at most `tr κ`. -/
theorem laplacianGE_add_log_norm_sq (hG : IsNormalFrame G κ) {δ : ℂ → ℂ}
    (hδ : AnalyticAt ℂ (fun t ↦ (G t)⁻¹.det * δ t) 0) {u c} (hu : LaplacianGE u c) :
    LaplacianGE (fun t ↦ u t + ENNReal.log ‖‖δ t‖ ^ 2‖ₑ) (c - κ.trace.re) := by
  -- Bound the determinant of the Gram matrix `1 - |t|² l` of the dual frame by its trace.
  obtain @⟨l, zero, hl, centre, gram⟩ := hG.inv
  have continuous : ContinuousAt (fun t ↦ (l t).trace.re) 0 := by fun_prop
  have below : ∀ᶠ t in 𝓝 0,
      ‖((G t)⁻¹.det * δ t) ^ 2‖ ≤ exp (-(‖t‖ ^ 2 * (l t).trace.re)) * ‖δ t‖ ^ 2 := by
    filter_upwards [gram] with t gram
    set A := (G t)⁻¹
    calc _ = ‖(Aᴴᴴ * Aᴴ).det‖ * ‖δ t‖ ^ 2 := by simp [mul_pow, ← sq]
      _ ≤ exp ((Aᴴᴴ * Aᴴ).trace.re - Fintype.card n) * ‖δ t‖ ^ 2 := by
          grw [(posSemidef_conjTranspose_mul_self Aᴴ).norm_det_le_exp_trace_sub_card]
      _ = _ := by
          rw [gram]
          simp [-Complex.ofReal_pow]
  exact (hu.add_log_of_minorant (hδ.pow 2) continuous
    (by simp [conjTranspose_eq_one.1 zero, -det_nonsing_inv]) below).mono
    (by simp [centre, sub_eq_add_neg])

/-- **Griffiths' inequality**: curvature decreases in holomorphic subbundles. The matrices `y b t`
are homomorphisms between two Hermitian bundles of the same rank on a disc, in orthonormal
coordinates. The columns of `G` are a normal frame of the source, the rows of `A` are a normal frame
of the dual of the target, and the `y b` are holomorphic in these frames. If the frames have the
curvatures `κ` and `μ`, the bundle of homomorphisms has the curvature `-Q(e)` on `e`, where
`Q(e) = ⟪e, μ e + e κ⟫`. Let `Q ≥ 0` on the span of the `y b 0`. Then the Gram determinant of `y`
has `∂∂̄ log ≥ Q(u) / ‖u‖²` at `0` for every `u` in this span. -/
theorem laplacianGE_log_gramDet (hG : IsNormalFrame G κ) (hA : IsNormalFrame (fun t ↦ (A t)ᴴ) μ)
    {y : ι → ℂ → Matrix n n ℂ} (hy : ∀ b, AnalyticAt ℂ (fun t ↦ A t * y b t * G t) 0)
    (curvature : ∀ e ∈ span ℂ (Set.range (y · 0)), 0 ≤ (⟪e, μ * e + e * κ⟫_ℂ).re)
    {u} (hu : u ∈ span ℂ (Set.range (y · 0))) :
    LaplacianGE (fun t ↦ ENNReal.log ‖gramDet (y · t)‖ₑ)
      ((⟪u, μ * u + u * κ⟫_ℂ).re / ‖u‖ ^ 2) := by
  obtain @⟨k, G_zero, hk, rfl, source⟩ := hG
  obtain @⟨l, A_zero, hl, rfl, target⟩ := hA
  obtain zero | pos := (gramDet_nonneg (y · 0)).eq_or_lt
  · exact .of_eq_bot (by simp [← zero])
  -- An orthonormal family `e` in the span, through `u / ‖u‖`, extends to sections `ζ` of the dual
  -- bundle that are constant in the frames. Their squared lengths are `1 - |t|² r`, and
  -- `r a 0 = Q (e a)`.
  obtain ⟨e, he, mem, through⟩ := exists_orthonormal_mem_span (gramDet_pos_iff.1 pos) hu
  let ζ (a t) := (A t)ᴴ * e a * (G t)ᴴ
  let r (a t) := (⟪e a, l t * e a + e a * k t - (‖t‖ ^ 2 : ℝ) • (l t * e a * k t)⟫_ℂ).re
  have continuous (a) : ContinuousAt (r a) 0 :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.inner (by fun_prop))
  have length : ∀ᶠ t in 𝓝 0, ∀ a, ‖ζ a t‖ ^ 2 = 1 - ‖t‖ ^ 2 * r a t := by
    filter_upwards [target, source] with t target source a
    calc ‖ζ a t‖ ^ 2 = (⟪e a, (A t)ᴴᴴ * (A t)ᴴ * e a * ((G t)ᴴ * G t)⟫_ℂ).re := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_mul_mul]
          simp [ζ, mul_assoc]
      _ = _ := by
          rw [source, target]
          simp [r, mul_sub, sub_mul, he.norm_eq_one, -Complex.ofReal_pow]
          ring
  -- Let `m` be the determinant of the pairings, which are holomorphic.
  let m (t : ℂ) := (of fun a b ↦ ⟪ζ a t, y b t⟫_ℂ).det
  have pairing (a b) : AnalyticAt ℂ (fun t ↦ ⟪ζ a t, y b t⟫_ℂ) 0 := by
    simp only [ζ, ← inner_mul_mul]
    exact ((innerSL ℂ (e a)).analyticAt _).comp (hy b)
  have touches : ‖m 0‖ ^ 2 = gramDet (y · 0) := by
    simpa [m, ζ, A_zero, G_zero, gramDet, gram_eq_one_iff_orthonormal.2 he] using
      norm_det_inner_sq_eq_of_mem_span mem
  have below : ∀ᶠ t in 𝓝 0, ‖m t‖ ^ 2 ≤ exp (-(‖t‖ ^ 2 * ∑ a, r a t)) * gramDet (y · t) :=
    length.mono fun t length ↦ (norm_det_inner_sq_le ..).trans_eq (by simp [length, Finset.mul_sum])
  -- The trace of `Q` on the span is at least its term `Q (u / ‖u‖)`.
  have trace : (⟪u, l 0 * u + u * k 0⟫_ℂ).re / ‖u‖ ^ 2 ≤ ∑ a, r a 0 := by
    have terms (a) (_ : a ∈ Finset.univ) : 0 ≤ r a 0 := by
      simpa [r] using curvature _ (mem a)
    obtain rfl | ne := eq_or_ne u 0
    · simpa using Finset.sum_nonneg terms
    obtain ⟨a, eq⟩ := through ne
    grw [← Finset.single_le_sum terms (Finset.mem_univ a)]
    simp [r, eq, ← Complex.ofReal_inv, field]
  refine .mono ?_ trace
  simpa only [zero_add] using (laplacianGE_const 0).add_log_of_minorant (m := m ^ 2)
    ((analyticAt_det pairing).pow 2) (tendsto_finsetSum _ fun a _ ↦ continuous a)
    (by simpa) (by simpa)

end IsNormalFrame

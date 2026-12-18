import Lib.Complex.Curvature.Griffiths
import Lib.Complex.RiemannDomain.Plurisubharmonic
import Lib.Theta.SiegelSpace.Bergman

/-!
# Curvature of the Bergman metric

This file proves that the Bergman metric of Siegel space of genus `g` is negatively curved, in the
following form. Let `τ` be a holomorphic map from a domain over `ℂ^σ` to Siegel space, and `G` the
Gram determinant of its partial derivatives for the Bergman metric. Then the logarithm of the
density `G^g (det Im τ)²` (`bergmanDensity`) is plurisubharmonic
(`plurisubharmonic_log_bergmanDensity`). This is used for the weight in Arakelov's inequality
(`Lib.Theta.NullCone.Frame`).

The proof bounds Levi forms `∂∂̄ log f` from below at the centre of a disc, in the viscosity sense
(`LaplacianGE`). Let `2i c` be the velocity of the disc in orthonormal coordinates. The holomorphic
one-forms on the tori are a bundle with the metric `Im τ` and the curvature `c* c`. So the Levi form
of `log det Im τ` is at least `-‖c‖²`. Tangent vectors are homomorphisms from this bundle to its
dual. By Griffiths' inequality the Levi form of `log G` is at least `2 ‖c c*‖² / ‖c‖²`, which is at
least `2 ‖c‖² / g` by Cauchy–Schwarz.

Reference: Cadorel, Subvarieties of quotients of bounded symmetric domains, 2022, Prop. 2.4 (arXiv
numbering); Rousseau, Hyperbolicity, automorphic forms and Siegel modular varieties, 2016.
-/

open Complex Matrix Filter Topology Submodule SeveralVariables
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- Griffiths' inequality for bilinear forms `y s` on a Hermitian bundle on a disc. Let them be
holomorphic in a normal frame `F` with the curvature `c* c`, where `c` is symmetric and lies in the
span of the `y s 0`. Then their Gram determinant `G` has `g ∂∂̄ log G ≥ 2 ‖c‖²` at `0`, where `g`
is the rank of the bundle. -/
theorem IsNormalFrame.laplacianGE_log_gramDet_of_isSymm {F : ℂ → Matrix ι ι ℂ} {c : Matrix ι ι ℂ}
    (frame : IsNormalFrame F (cᴴ * c)) {y : σ → ℂ → Matrix ι ι ℂ}
    (hy : ∀ s, AnalyticAt ℂ (fun t ↦ (F t)ᵀ * y s t * F t) 0) (symm : c.IsSymm)
    (mem : c ∈ span ℂ (Set.range (y · 0))) :
    LaplacianGE (fun t ↦ Fintype.card ι * ENNReal.log ‖gramDet (y · t)‖ₑ) (2 * ‖c‖ ^ 2) := by
  -- The forms map the bundle to its dual. The rows of `Fᵀ` are a normal frame of the dual of this
  -- target, with the curvature `(c* c)ᵀ = c c*`.
  have swap : (cᴴ * c)ᵀ = c * cᴴ := by rw [transpose_mul, symm.eq, symm.conjTranspose.eq]
  have conjugate : IsNormalFrame (fun t ↦ (F t)ᵀᴴ) (c * cᴴ) := by
    -- The Gram matrix of the conjugate frame is the transpose of `F* F = 1 - |t|² k`.
    obtain @⟨k, start, hk, centre, gram⟩ := frame
    refine .intro (k := fun t ↦ (k t)ᵀ) (by simp [start]) (by fun_prop) (by rw [centre, swap]) ?_
    filter_upwards [gram] with t gram
    simpa using! congr($gramᵀ)
  -- So the bundle of homomorphisms has the curvature `-Q`, where `Q` is a sum of two squares.
  let Q (e) := (⟪e, c * cᴴ * e + e * (cᴴ * c)⟫_ℂ).re
  have Q_eq (e) : Q e = ‖cᴴ * e‖ ^ 2 + ‖e * cᴴ‖ ^ 2 := by
    simp [Q, frobenius_norm_sq_eq_trace, inner_eq_trace, mul_assoc, trace_mul_comm c]
  have griffiths : LaplacianGE (fun t ↦ ENNReal.log ‖gramDet (y · t)‖ₑ) (Q c / ‖c‖ ^ 2) :=
    frame.laplacianGE_log_gramDet conjugate hy (fun e _ ↦ (Q_eq e).ge.trans' (by positivity)) mem
  -- Both squares in `Q c` are `‖c c*‖²`, and `‖c‖⁴ ≤ g ‖c c*‖²` by Cauchy–Schwarz.
  have le : 2 * ‖c‖ ^ 2 ≤ Fintype.card ι * (Q c / ‖c‖ ^ 2) := by
    rw [Q_eq, ← frobenius_norm_transpose (cᴴ * c), swap]
    linear_combination 2 * norm_sq_le_card_mul_norm_mul_conjTranspose c
  exact (griffiths.const_mul (Fintype.card ι).cast_nonneg).mono le

/-- Let a frame `ρ` with `ρ 0 = 1` have the Gram matrix `1 + W* + W`, where `W` vanishes at `0` and
has the derivative `c` there. Then `ρ (1 + W)⁻¹` is a normal frame with the curvature `c* c`. -/
theorem IsNormalFrame.mul_inv_one_add {ρ W : ℂ → Matrix ι ι ℂ} {c} (start : ρ 0 = 1)
    (zero : W 0 = 0) (hW : HasDerivAt W c 0) (gram : ∀ t, (ρ t)ᴴ * ρ t = 1 + (W t)ᴴ + W t) :
    IsNormalFrame (fun t ↦ ρ t * (1 + W t)⁻¹) (cᴴ * c) := by
  -- For `Λ = 1 + W` we have `ρ* ρ = Λ* Λ - W* W`, and `W Λ⁻¹ = t u` with `u` continuous at `0`.
  let Λ (t) := 1 + W t
  let u (t) := dslope W 0 t * (Λ t)⁻¹
  have hΛ : ContinuousAt Λ 0 := hW.continuousAt.const_add 1
  obtain ⟨unit : ∀ᶠ t in 𝓝 0, (Λ t).det ≠ 0, inverse⟩ := hΛ.matrix_inv (by simp [Λ, zero])
  have hu : ContinuousAt u 0 := (continuousAt_dslope_same.2 hW.differentiableAt).mul inverse
  refine .intro (k := fun t ↦ (u t)ᴴ * u t) (by simp [start, zero]) (hu.star.mul hu)
    (by simp [u, Λ, zero, hW.deriv]) (unit.mono fun t ne ↦ ?_)
  have square : (ρ t)ᴴ * ρ t = (Λ t)ᴴ * Λ t - (W t)ᴴ * W t := by
    simp [gram, Λ, mul_add, add_mul, ← add_assoc]
  have slope : W t * (Λ t)⁻¹ = t • u t := by
    simpa [zero] using congr($(sub_smul_dslope W 0 t) * (Λ t)⁻¹).symm
  calc _ = (Λ t)⁻¹ᴴ * ((ρ t)ᴴ * ρ t) * (Λ t)⁻¹ := by simp only [Λ, conjTranspose_mul, mul_assoc]
    _ = 1 - (W t * (Λ t)⁻¹)ᴴ * (W t * (Λ t)⁻¹) := by
        simp [square, mul_sub, sub_mul, mul_assoc, conjTranspose_nonsing_inv, ne]
    _ = _ := by simp [slope, smul_smul, mul_conj', ← Complex.coe_smul]

namespace SiegelSpace

/-- The imaginary part at `τ` in coordinates that are orthonormal at `τ₀`. Let `Y₀ = Im τ₀`,
`Y = Im τ`, `ρ = Y^{1/2} Y₀^{-1/2}` and `V = Y₀^{-1/2} (τ - τ₀) Y₀^{-1/2} / 2i`. Then
`ρ* ρ = 1 + V* + V`. -/
theorem conjTranspose_sqrtIm_mul_inv_mul_self (τ₀ τ : SiegelSpace ι) :
    letI V := τ₀.bergmanCoord ((2 * I)⁻¹ • (τ.coord - τ₀.coord))
    letI ρ := τ.sqrtIm * τ₀.sqrtIm⁻¹
    ρᴴ * ρ = 1 + Vᴴ + V := by
  -- This is `Y = Y₀ + Z* + Z` for `Z = (τ - τ₀) / 2i`, which holds entry by entry.
  rw [bergmanCoord_apply]
  set Z := ofSym2 ((2 * I)⁻¹ • (τ.coord - τ₀.coord))
  have im_eq : τ₀.sqrtIm * τ₀.sqrtIm + Zᴴ + Z = τ.sqrtIm * τ.sqrtIm := by
    ext j k
    simp [sqrtIm_mul_self, show Z = (2 * I)⁻¹ • (τ.val - τ₀.val) from rfl, imPart, Complex.ext_iff,
      (isSymm _).apply j k]
    ring
  calc _ = τ₀.sqrtIm⁻¹ * (τ₀.sqrtIm * τ₀.sqrtIm + Zᴴ + Z) * τ₀.sqrtIm⁻¹ := by
        simp [im_eq, conjTranspose_nonsing_inv, mul_assoc]
    _ = _ := by simp [conjTranspose_nonsing_inv, mul_add, add_mul, mul_assoc]

/-- The density `vol(B) ^ (2 g) (det Im τ)²` of tangent vectors `B s` at a point `τ` of Siegel space
of genus `g`, where `vol(B)²` is their Gram determinant for the Bergman metric. The exponents are
chosen so that the logarithm of the density is subharmonic along holomorphic maps. -/
noncomputable def bergmanDensity (τ : SiegelSpace ι) (B : σ → Sym2 ι → ℂ) : ℝ :=
  (gramDet fun s ↦ τ.bergmanCoord (B s)) ^ Fintype.card ι * τ.imPart.det ^ 2

/-- Let `τ` be a holomorphic disc in Siegel space, and `B s` holomorphic tangent fields along it. If
the velocity of the disc at `0` lies in the span of the `B s 0`, then the logarithm of their Bergman
density (`bergmanDensity`) has a nonnegative Levi form at `0`. -/
theorem laplacianGE_log_bergmanDensity {τ : ℂ → SiegelSpace ι}
    (hτ : AnalyticAt ℂ (fun t ↦ (τ t).coord) 0) {B : σ → ℂ → Sym2 ι → ℂ}
    (hB : ∀ s, AnalyticAt ℂ (B s) 0)
    (tangent : deriv (fun t ↦ (τ t).coord) 0 ∈ span ℂ (Set.range (B · 0))) :
    LaplacianGE (fun t ↦ ENNReal.log ‖(τ t).bergmanDensity (B · t)‖ₑ) 0 := by
  -- Write `τ = τ₀ + 2 i W` in coordinates `θ` that are orthonormal at `τ₀`, and let `Λ = 1 + W`.
  -- Then `F = √Y √Y₀⁻¹ Λ⁻¹` is a normal frame of the one-forms, with the curvature `c* c` for
  -- `c = W'(0)`.
  set γ := fun t ↦ (τ t).coord
  let θ := (τ 0).bergmanCoord
  let W (t : ℂ) := θ ((2 * I)⁻¹ • (γ t - γ 0))
  let c := θ ((2 * I)⁻¹ • deriv γ 0)
  let Λ (t : ℂ) := 1 + W t
  let F (t : ℂ) := (τ t).sqrtIm * (τ 0).sqrtIm⁻¹ * (Λ t)⁻¹
  have hW : HasDerivAt W c 0 := θ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    ((hτ.differentiableAt.hasDerivAt.sub_const _).fun_const_smul _)
  have frame : IsNormalFrame F (cᴴ * c) := .mul_inv_one_add (by simp) (by simp [W]) hW
    fun t ↦ conjTranspose_sqrtIm_mul_inv_mul_self (τ 0) (τ t)
  have hΛ : AnalyticAt ℂ Λ 0 :=
    analyticAt_const.add (θ.analyticAt_comp (hτ.sub analyticAt_const).fun_const_smul)
  -- In this frame the section `det √Y` of the determinant is `det (Λ √Y₀)`.
  have det : AnalyticAt ℂ (fun t ↦ (F t)⁻¹.det * (τ t).sqrtIm.det) 0 := by
    have det_Λ : AnalyticAt ℂ (fun t ↦ (Λ t).det) 0 :=
      analyticAt_det fun j k ↦ (entryLinearMap ℂ ℂ j k).analyticAt_comp hΛ
    simpa [F, mul_assoc, det_sqrtIm_ne_zero] using! det_Λ.mul analyticAt_const
  -- The tangent fields are the bilinear forms `Λ⁻¹ θ(B) Λ⁻¹`.
  have forms (s) : AnalyticAt ℂ (fun t ↦ (F t)ᵀ * (τ t).bergmanCoord (B s t) * F t) 0 := by
    have inverse : AnalyticAt ℂ (fun t ↦ (Λ t)⁻¹) 0 := by
      simp only [nonsing_inv_eq_ringInverse]
      exact (analyticAt_inverse 1).comp_of_eq hΛ (by simp [Λ, W])
    refine ((inverse.mul (θ.analyticAt_comp (hB s))).mul inverse).congr (.of_forall fun t ↦ ?_)
    have symm : (Λ t)ᵀ = Λ t := isSymm_one.add (isSymm_bergmanCoord ..)
    simp [F, θ, symm, bergmanCoord_apply, transpose_nonsing_inv, mul_assoc]
  have mem : c ∈ span ℂ (Set.range fun s ↦ θ (B s 0)) := by
    simpa [c, ← Set.range_comp'] using
      smul_mem _ (2 * I)⁻¹ (apply_mem_span_image_of_mem_span θ tangent)
  let G (t) := gramDet fun s ↦ (τ t).bergmanCoord (B s t)
  have gain : LaplacianGE (fun t ↦ Fintype.card ι * ENNReal.log ‖G t‖ₑ) (2 * ‖c‖ ^ 2) :=
    frame.laplacianGE_log_gramDet_of_isSymm forms (isSymm_bergmanCoord ..) mem
  -- Add `log det Y` twice to `g log G`. Each time `tr (c* c) = ‖c‖²` is lost.
  have loss {u a} (hu : LaplacianGE u a) :
      LaplacianGE (fun t ↦ u t + ENNReal.log ‖(τ t).imPart.det‖ₑ) (a - ‖c‖ ^ 2) := by
    simpa only [← frobenius_norm_sq_eq_trace, norm_det_sqrtIm_sq] using
      frame.laplacianGE_add_log_norm_sq det hu
  -- The logarithm of the density is `g log G + 2 log det Y`: the gain pays for both losses.
  have log_eq (t) : ENNReal.log ‖(τ t).bergmanDensity (B · t)‖ₑ =
      Fintype.card ι * ENNReal.log ‖G t‖ₑ + ENNReal.log ‖(τ t).imPart.det‖ₑ +
        ENNReal.log ‖(τ t).imPart.det‖ₑ := by
    simp [G, bergmanDensity, ENNReal.log_mul_add, ENNReal.log_pow, sq, add_assoc]
  simp only [log_eq]
  exact (loss (loss gain)).mono (le_of_eq (by ring))

/-- **Curvature of the Bergman metric.** Let `τ` be a holomorphic map to Siegel space from a Riemann
domain over `ℂ ^ σ`. Then the logarithm of the density of its partial derivatives is
plurisubharmonic. -/
theorem plurisubharmonic_log_bergmanDensity {X : Type} [TopologicalSpace X]
    {p : RiemannDomain X (σ → ℂ)} {τ : X → SiegelSpace ι} (hτ : p.Holomorphic fun x ↦ (τ x).coord) :
    letI B x s := p.fderiv ℂ (fun x ↦ (τ x).coord) x (Pi.single s 1)
    p.Plurisubharmonic fun x ↦ ENNReal.log ‖(τ x).bergmanDensity (B x)‖ₑ := by
  -- The density is continuous, and the velocity of a disc is a combination of the `B s`.
  let B x s := p.fderiv ℂ (fun x ↦ (τ x).coord) x (Pi.single s 1)
  have hB (s) : p.Holomorphic (B · s) := hτ.fderiv_apply _
  have point : Continuous τ := isOpenEmbedding_coord.isInducing.continuous_iff.2 hτ.continuous
  have inverse : Continuous fun x ↦ (τ x).sqrtIm⁻¹ :=
    (continuous_sqrtIm.matrix_inv det_sqrtIm_ne_zero).comp point
  have density : Continuous fun x ↦ (τ x).bergmanDensity (B x) := by
    have fields (s) := continuous_ofSym2.comp (hB s).continuous
    simp only [bergmanDensity, gramDet, gram, bergmanCoord_apply]
    fun_prop
  have continuous : Continuous fun x ↦ ENNReal.log ‖(τ x).bergmanDensity (B x)‖ₑ :=
    ENNReal.continuous_log.comp density.eNorm
  -- It remains to bound the Laplacian on each disc `γ` through `p x`, lifted to the sheet of `x`.
  refine fun x ↦
    { upperSemicontinuousAt := (continuous.upperSemicontinuous _).comp (p.continuousAt_sheet x)
      ne_top := by simp
      laplacianGE γ hγ centre := ?_ }
  have velocity : ∑ s, deriv γ 0 s • B x s = deriv (fun t ↦ (τ (p.sheet x (γ t))).coord) 0 := by
    simp only [B, ← map_smul, ← map_sum, ← pi_eq_sum_univ', hτ.deriv_comp_sheet hγ centre]
  exact laplacianGE_log_bergmanDensity ((hτ x).comp_of_eq hγ centre)
    (fun s ↦ (hB s x).comp_of_eq hγ centre)
    ((mem_span_range_iff_exists_fun ℂ).2 ⟨deriv γ 0, by simpa [centre] using velocity⟩)

end SiegelSpace

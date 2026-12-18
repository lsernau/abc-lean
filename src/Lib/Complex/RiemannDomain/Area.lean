import Lib.Analysis.Integral.AreaFormula
import Lib.Complex.RiemannDomain.Holomorphic

/-!
# The area formula on a Riemann domain

This file proves the change of variables formula for a holomorphic map on a Riemann domain. Here
`p : X → ℂ` is a local homeomorphism from a second countable space, and `g : X → ℂ` is holomorphic,
with derivative `g'` in the coordinate `p`.

For continuous `G ≥ 0`, the sums of `G` over the fibres of `g` have the same integral over `ℂ` as
the sums of `|g'|² G` over the fibres of `p` (`Holomorphic.lintegral_jacobian_mul`). On one sheet
(a local inverse of `p`) this is the area formula in `ℂ`, and countably many sheets cover `X`. The
formula is used in `Lib.Mass.Parameter` and `Lib.Complex.Multivalued.Line`.
-/

open Function MeasureTheory Set
open scoped ENNReal

namespace RiemannDomain

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {p : RiemannDomain X ℂ}

/-- **The area formula** on a Riemann domain. Let `g : X → ℂ` be holomorphic, with derivative `g'`
in the coordinate `p`, and let `G : X → [0, ∞]` be continuous. Then the integral over `ξ` of
`∑_{p x = ξ} |g' x|² G x` equals the integral over `ζ` of `∑_{g x = ζ} G x`. -/
theorem Holomorphic.lintegral_jacobian_mul {g : X → ℂ} {G : X → ℝ≥0∞}
    (hg : p.Holomorphic g) (hG : Continuous G) :
    ∫⁻ ξ, ∑' x : p ⁻¹' {ξ}, ‖p.fderiv ℂ g x 1‖ₑ ^ 2 * G x = ∫⁻ ζ, ∑' x : g ⁻¹' {ζ}, G x := by
  -- Countably many sheets `s i` cover the domain. Shrink their images to disjoint sets `S i`, which
  -- lie over sets `T i` of the base.
  borelize X
  obtain _ | _ := isEmpty_or_nonempty X
  · simp
  obtain ⟨x, covers⟩ := isLindelof_univ.indexed_countable_subcover _
    (fun x ↦ (p.sheet x).open_target) fun x _ ↦ mem_iUnion_of_mem x (p.mem_sheet_target x)
  let s (i) := p.sheet (x i)
  let S := disjointed fun i ↦ (s i).target
  let T (i) := (s i).source ∩ s i ⁻¹' S i
  have image (i) : s i '' T i = S i := by
    rw [image_inter_preimage, (s i).image_source_eq_target]
    exact inter_eq_right.2 (disjointed_subset (fun i ↦ (s i).target) i)
  have hT (i) : MeasurableSet (T i) := by
    simp only [T, ← Subtype.image_preimage_coe]
    exact (s i).open_source.measurableSet.subtype_image <| (s i).continuousOn.domRestrict.measurable
      (.disjointed (fun i ↦ (s i).open_target.measurableSet) i)
  -- Add the area formulas of the base over the sets `T i`, for any map `f`.
  have area {f : X → ℂ} (hf : p.Holomorphic f) {W : X → ℝ≥0∞} (hW : Measurable W) :
      ∫⁻ ζ, ∑' y : f ⁻¹' {ζ}, W y =
        ∑' i, ∫⁻ ξ in T i, ‖p.fderiv ℂ f (s i ξ) 1‖ₑ ^ 2 * W (s i ξ) := by
    choose measurable formula using fun i ↦ lintegral_tsum_fiber_complex volume (f := f ∘ s i)
      (G := fun ξ ↦ W (s i ξ)) (hT i).nullMeasurableSet
      (fun ξ hξ ↦ (hf.analyticAt_comp_sheet hξ.1).differentiableAt)
      (hW.comp ((s i).continuousOn.mono inter_subset_left).domRestrict.measurable)
    have fibre (ζ) :
        ∑' y : f ⁻¹' {ζ}, W y = ∑' i, ∑' ξ : ↥(T i ∩ (f ∘ s i) ⁻¹' {ζ}), W (s i ξ) :=
      calc _ = ∑' i, ∑' y : ↥(S i ∩ f ⁻¹' {ζ}), W y := by
            rw [← tsum_iUnion fun i _ j _ ne ↦
              (disjoint_disjointed _ ne).mono inf_le_left inf_le_left,
              ← iUnion_inter, iUnion_disjointed, univ_subset_iff.1 covers, univ_inter]
        _ = _ := tsum_congr fun i ↦ by
            rw [← image, ← image_inter_preimage, tsum_image W ((s i).injOn.mono (by grind)),
              preimage_comp]
    rw [lintegral_congr fibre, lintegral_tsum measurable]
    refine tsum_congr fun i ↦ (formula i).trans (setLIntegral_congr_fun (hT i) fun ξ hξ ↦ ?_)
    -- The derivative of `f` in the coordinate `p` is that of `f ∘ s i`.
    rw [(p.isSectionOn_sheet _).fderiv_eq ((s i).open_source.mem_nhds hξ.1)]
    simp [s, ← toSpanSingleton_deriv]
  -- Apply this to `g`, and to `p`, whose derivative is `1`.
  have continuous := (hg.fderiv_apply 1).continuous
  rw [area hg hG.measurable,
    area holomorphic_proj (W := fun y ↦ ‖p.fderiv ℂ g y 1‖ₑ ^ 2 * G y) (by fun_prop)]
  simp [fderiv_proj]

end RiemannDomain

import Lib.Automorphic.Form

/-!
# Automorphic forms as functions of a frame

This file translates between two definitions of a cusp form on a hermitian symmetric domain. In
`Definitions.Shimura.Pure`, a form of weight `k` (`IsForm`) is an analytic,
invariant function of a *frame*, a basis `B` of the `i`-eigenspace `𝔭⁺_y` of `ad y` at a point `y`
of the domain; it is homogeneous of degree `-k` in `det B` and has bounded invariant norm. In this
library it is a holomorphic function of `y` of weight `k` with bounded Petersson norm
(`boundedForms`). The two correspond by evaluation at the *standard frame* `E_y` (`hodgeFrame`), the
function of frames being called the *lift* (`isForm_iff_mem_boundedForms`). Indeed `E_y` and the
coordinates of `y` are analytic functions of each other, the factor of automorphy of `E_y` is the
canonical one, and its Gram determinant is the kernel that defines the Petersson norm. This is used
in `Lib.Optimal.FormModel.Quotient`.
-/

open Matrix Complex

noncomputable section

namespace HermitianDatum

variable {n k : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {y : Fin n → ℝ}
  {a : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → Fin D.dim → ℂ} {F : (Fin n → ℝ) → ℂ}
  {f : (Fin n → Fin D.dim → ℂ) → ℂ}

/-- If `f` is the lift of `F` in weight `k` and `a` is a real automorphism, then `B ↦ f(a B)` is the
lift of `F ∣ a`. -/
theorem isHomogeneousLift_slash (h : D.frameBundle.IsHomogeneousLift k F f) (ha : D.IsRealAut a) :
    D.frameBundle.IsHomogeneousLift k (D.slash k a F) fun B => f (a.map ofReal * of B :) := by
  intro y B hB
  -- The frame `a B` at `a y` has the relative determinant `j(a, y) det(B)`.
  have value : f (a.map ofReal * of B :) *
      (D.automorphyFactor (a.map ofReal) y * D.frameBundle.relativeDet B) ^ k = F (a *ᵥ y) := by
    rw [← h _ _ ((isTranslate_iff_isFrame hB).1 (ha.isTranslate hB.1)),
      D.frameBundle.relativeDet_mul_left hB]
    rfl
  rw [slash, ← value, eq_div_iff (pow_ne_zero k (ha.automorphyFactor_ne_zero hB.1))]
  ring

/-! ### Forms on frames and bounded forms -/

section Lifts

variable (h : D.frameBundle.IsHomogeneousLift k F f)
include h

/-- A lift of `F` is analytic on the set of frames if and only if `F` is holomorphic on the
domain. -/
theorem analyticOn_iff_isHolomorphic :
    AnalyticOn ℂ f {B | ∃ y, D.frameBundle.IsFrame y B} ↔ D.IsHolomorphic F := by
  -- The standard frame at a point and the point are holomorphic in each other.
  constructor
  · -- The standard frame is holomorphic, and so is the value `F` of `f` on it.
    have frame : ChartedSet.IsHolomorphic D.domain _ D.frameBundle.frame :=
      ⟨fun hβ _ hz => analyticAt_matrix_iff_pi.1 (hβ.analyticAt_hodgeFrame hz)⟩
    exact fun hf =>
      (frame.analyticOn_comp hf fun _ hy => ⟨_, D.frameBundle.isFrame_frame hy⟩).congr h.eqOn
  · -- The point of a frame is holomorphic in the frame, and so is the value of `F` there.
    intro hF
    refine h.analyticOn (Φ := F ∘ fun B => D.framePoint (of B)) fun y hy => ?_
    obtain ⟨point_eq, point⟩ :=
      framePoint_eq_and_isHolomorphicMap (D.frameBundle.isFrame_frame hy)
    exact ⟨hF.analyticOnNhd_comp point _ rfl, congrArg F point_eq.symm⟩

/-- A function has weight `k` for `Γ` if and only if its lift in weight `k` is invariant under
`Γ`. -/
theorem hasWeight_iff_of_isHomogeneousLift : D.HasWeight Γ k F ↔
    ∀ γ ∈ Γ.map D.aut.subtype, ∀ y B, D.frameBundle.IsFrame y B →
      f (γ.1.map (Int.cast : ℤ → ℂ) * of B) = f B := by
  refine .trans (forall₂_congr fun γ _ => ?_) Set.forall_mem_image.symm
  exact (isHomogeneousLift_slash h (isRealAut_coe γ)).eqOn_iff h

/-- The two invariant norms agree: for a frame `B` at `y`, the number `|f(B)| ^ 2` times the `k`-th
power of the absolute Gram determinant of `B` for the Killing form is the square of the Petersson
norm of `F` at `y`. -/
theorem norm_sq_mul_gram (hB : D.frameBundle.IsFrame y B) :
    ‖f B‖ ^ 2 * ‖((of B)ᴴ * D.killing ℂ * of B).det‖ ^ k = D.peterssonNorm k F y ^ 2 := by
  -- The powers of the determinant of `B` relative to the standard frame `E_y` cancel.
  have gram : ‖((of B)ᴴ * D.killing ℂ * of B).det‖ = D.frameVolume (of B) ^ 2 := by
    simp [frameVolume]
  rw [gram, frameVolume_eq hB, peterssonNorm, ← h y B hB, norm_mul, norm_pow]
  ring

/-- **The two definitions of a cusp form agree.** The lift of `F` in weight `k` is analytic,
homogeneous, invariant under `Γ` and of bounded invariant norm (`IsForm`) if and only
if `F` is holomorphic, has weight `k` for `Γ` and has bounded Petersson norm. -/
theorem isForm_iff_mem_boundedForms :
    D.IsForm (Γ.map D.aut.subtype) k f ↔ F ∈ D.boundedForms Γ k := by
  constructor
  · rintro ⟨analytic, -, invariant, C, bound⟩
    refine ⟨(analyticOn_iff_isHolomorphic h).1 analytic,
      (hasWeight_iff_of_isHomogeneousLift h).2 invariant, √C, fun y hy => ?_⟩
    have frame := D.frameBundle.isFrame_frame hy
    exact Real.le_sqrt_of_sq_le ((norm_sq_mul_gram h frame).ge.trans (bound y _ frame))
  · rintro ⟨holomorphic, weight, C, bound⟩
    exact ⟨(analyticOn_iff_isHolomorphic h).2 holomorphic, h.homogeneous,
      (hasWeight_iff_of_isHomogeneousLift h).1 weight, C ^ 2,
        fun y B hB => (norm_sq_mul_gram h hB).trans_le
        (pow_le_pow_left₀ peterssonNorm_nonneg (bound y hB.1) 2)⟩

end Lifts

/-- Every form on frames (`IsForm`) is the lift of a holomorphic function of weight
`k` with bounded Petersson norm, namely of its values at the standard frames. -/
theorem exists_mem_boundedForms_of_isForm
    (hf : D.IsForm (Γ.map D.aut.subtype) k f) :
    ∃ F ∈ D.boundedForms Γ k, D.frameBundle.IsHomogeneousLift k F f :=
  have lifts := D.frameBundle.isHomogeneousLift_comp_frame hf.wt
  ⟨_, (isForm_iff_mem_boundedForms lifts).1 hf, lifts⟩

/-- Every holomorphic function of weight `k` with bounded Petersson norm has a lift that is a form
on frames (`IsForm`). -/
theorem exists_isForm_of_mem_boundedForms (hF : F ∈ D.boundedForms Γ k) :
    ∃ f, D.IsForm (Γ.map D.aut.subtype) k f ∧
      D.frameBundle.IsHomogeneousLift k F f :=
  (D.frameBundle.exists_isHomogeneousLift k F).imp fun _ lifts =>
    ⟨(isForm_iff_mem_boundedForms lifts).2 hF, lifts⟩

end HermitianDatum

import Lib.Automorphic.Weight.FrameBundle
import Lib.GradedDatum.Chart
import Lib.LinearAlgebra.Nilpotent.Basic

/-!
# Cotangent frames on the domain of a mixed Shimura datum

This file builds the cotangent frame bundle of the domain of a graded Shimura datum `D`, and
compares analytic functions of frames with holomorphic functions of points. The Lie algebra is
`P = P₀ ⊕ P₁ ⊕ P₂`, and a point `μ ∈ P_ℂ` of the domain is a Hodge cocharacter. A frame at `μ` is a
basis of the covectors on `P_ℂ` that vanish on the Hodge filtration of `μ`, written as the columns
of a matrix. The Harish-Chandra chart gives a standard frame at each point, and the determinant of a
frame is taken relative to it.

Automorphisms act linearly on frames, and `exp (ad y)` for `y ∈ P₁ ⊕ P₂` preserves determinants,
being unipotent (`relativeDet_pull_innerAut`). The standard frame and the coordinate of a
point are polynomials in each other. So a homogeneous function of frames is analytic if and only if
its values at the standard frames are holomorphic on the domain (`analyticOn_iff_isHolomorphic`).
The chart for this comes from the image of the domain in the ambient datum, of Siegel type times a
pure factor.
`Lib.GradedDatum.Volume` goes on to bound the determinants of frames.
-/

open Matrix Complex Set LieLattice Topology
open Cocharacter (tangent harishChandraCoord)

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} (D : GradedShimuraDatum n)

/-- The complex matrices whose columns are covectors on `P`, as many as the dimension of the domain.
Frames are such matrices. -/
abbrev CovectorMatrix : Type := Fin n → Fin D.dim → ℂ

/-- The point `μ` lies in the domain, and the columns of `B` form a frame at `μ`: a basis of the
holomorphic cotangent space, the covectors on which the transpose of `ad μ` acts as `-1`. -/
def IsFrame (μ : Fin n → ℂ) (B : D.CovectorMatrix) : Prop :=
  μ ∈ D.domain ∧ (D.ad ℂ μ)ᵀ * of B = -of B ∧ (of B).rank = D.dim

/-- The set of the frames at all points of the domain: the total space of the cotangent frame
bundle, as a set of matrices. -/
def frameSet : Set D.CovectorMatrix := {B | ∃ μ, D.IsFrame μ B}

variable {D} in
/-- The pull-back `gᵀ B` along the matrix `g` of the covectors that form the columns of `B`. -/
def pull (g : Matrix (Fin n) (Fin n) ℂ) (B : D.CovectorMatrix) : D.CovectorMatrix := (gᵀ * of B :)

/-- Fixed linear coordinates on the tangent space at the base point. -/
def tangentCoord : tangent D.basePoint ≃ₗ[ℂ] Fin D.dim → ℂ := (Module.finBasis ℂ _).equivFun

/-- The basis of the tangent space at the base point given by `tangentCoord`, as rows. It is dual to
the cotangent frame `baseFrame`. -/
def dualBaseFrame : Matrix (Fin D.dim) (Fin n) ℂ :=
  ((tangent D.basePoint).subtype ∘ₗ D.tangentCoord.symm.toLinearMap).toMatrix'ᵀ

/-- A fixed frame at the base point, that is, a basis of the cotangent space, as columns. These
covectors project a vector onto the tangent space along the Hodge filtration of the base point and
take its coordinates `tangentCoord`. -/
def baseFrame : Matrix (Fin n) (Fin D.dim) ℂ :=
  (D.tangentCoord.toLinearMap ∘ₗ (isProj_chartProj basePoint_mem).codRestrict).toMatrix'ᵀ

variable {D} in
/-- The standard frame at `μ`, multiplied by the dual of the base frame, is the transpose of the
projection along the Hodge filtration of `μ` onto the tangent space at the base point. -/
theorem pull_baseFrame_mul {μ} (hμ : μ ∈ D.domain) :
    of (pull (D.chartProj μ) D.baseFrame) * D.dualBaseFrame = (D.chartProj μ)ᵀ := by
  change (D.chartProj μ)ᵀ * D.baseFrame * _ = _
  refine transpose_injective (ext_iff_mulVec.2 fun x ↦ ?_)
  -- The projection at the base point fixes the tangent vector `chartProj μ x`.
  have fixed : D.chartProj D.basePoint *ᵥ D.chartProj μ *ᵥ x = D.chartProj μ *ᵥ x :=
    (isProj_chartProj basePoint_mem).map_id _ ((isProj_chartProj hμ).map_mem x)
  simp [baseFrame, dualBaseFrame, ← mulVec_mulVec, fixed]

variable {D} in
/-- The basis `dualBaseFrame` of the tangent space at the base point is dual to the standard frame
at `μ`, the pull-back of `baseFrame` along the projection `chartProj μ`. -/
theorem dualBaseFrame_mul_pull {μ} (hμ : μ ∈ D.domain) :
    D.dualBaseFrame * of (pull (D.chartProj μ) D.baseFrame) = 1 := by
  change D.dualBaseFrame * ((D.chartProj μ)ᵀ * D.baseFrame) = 1
  refine transpose_injective (ext_iff_mulVec.2 fun x ↦ ?_)
  -- The projection `chartProj μ` fixes the tangent vectors at the base point.
  have fixed (Z : tangent D.basePoint) : D.chartProj μ *ᵥ Z = Z :=
    (isProj_chartProj hμ).map_id _ Z.2
  simp [baseFrame, dualBaseFrame, ← mulVec_mulVec, fixed]

variable {D} in
/-- The coordinate of a point is a linear function of its standard frame. -/
theorem harishChandraCoord_eq {μ} (hμ : μ ∈ D.domain) : harishChandraCoord D.basePoint μ =
    D.dualBaseFrameᵀ *ᵥ (-D.basePoint ᵥ* of (pull (D.chartProj μ) D.baseFrame)) := by
  -- The projection of minus the base point has the two properties that determine the coordinate.
  have projection :
      harishChandraCoord D.basePoint μ = (D.chartProj μ).mulVecLin (-D.basePoint) := by
    rw [mulVecLin_chartProj hμ, (isTransversal basePoint_mem hμ).harishChandraCoord_eq_iff,
      ← neg_mem_iff (x := _ + _), neg_add']
    exact ⟨Submodule.projection_apply_mem .., Submodule.sub_projection_mem ..⟩
  -- The right side is this projection, as the frame times the dual frame is `(D.chartProj μ)ᵀ`.
  rwa [← mulVec_transpose, mulVec_mulVec, ← transpose_mul, pull_baseFrame_mul hμ,
    transpose_transpose]

/-- The cotangent frame bundle of the domain. The standard frame at `μ` is the pull-back of the base
frame along the projection onto the tangent space at the base point whose kernel is the Hodge
filtration of `μ`; it consists of the differentials of the Harish-Chandra coordinates. -/
abbrev frameBundle : SubspaceFrameBundle (Fin n → ℂ) n D.dim where
  domain := D.domain
  IsFrame := D.IsFrame
  frame μ := pull (D.chartProj μ) D.baseFrame
  coframe := D.dualBaseFrame
  dual_mul_frame := dualBaseFrame_mul_pull
  injOn_frame μ hμ ν hν (eq : pull _ _ = pull _ _) :=
    injOn_harishChandraCoord hμ hν <| by
      rw [harishChandraCoord_eq hμ, harishChandraCoord_eq hν, eq]
  isFrame_iff μ B := and_congr_right fun hμ => by
    rw [exists_eq_mul_iff_of_leftInverse (dualBaseFrame_mul_pull hμ), ← Matrix.mul_assoc,
      pull_baseFrame_mul hμ, transpose_chartProj_mul_eq_self_iff hμ]

variable {D} {μ ν s y : Fin n → ℂ} {B : D.CovectorMatrix} {a : Matrix (Fin n) (Fin n) ℝ}
  {g : Matrix (Fin n) (Fin n) ℂ} {F : (Fin n → ℂ) → ℂ}

/-- The standard frame at a point of the domain is a frame at that point. -/
theorem isFrame_frame (hμ : μ ∈ D.domain) :
    D.IsFrame μ (D.frameBundle.frame μ) := D.frameBundle.isFrame_frame hμ

/-! ### The action of automorphisms -/

/-- The pull-back along `g g'` is the pull-back along `g` followed by that along `g'`. -/
theorem pull_mul (g g' : Matrix (Fin n) (Fin n) ℂ) (B : D.CovectorMatrix) :
    pull (g * g') B = pull g' (pull g B) :=
  (congrArg (· * of B) (transpose_mul ..)).trans (Matrix.mul_assoc ..)

/-- A real automorphism is an automorphism of the complex Lie algebra. -/
theorem IsRealAut.isAutomorphism (ha : D.IsRealAut a) : D.IsAutomorphism (a.map ofReal) :=
  ha.toIsAutomorphism.map ofRealHom

/-- An automorphism `g` pulls the frames at `ν = g μ` back to frames at `μ`. -/
theorem IsFrame.pull (hB : D.IsFrame ν B) (hg : D.IsAutomorphism g) (hμ : μ ∈ D.domain)
    (moves : g *ᵥ μ = ν) : D.IsFrame μ (pull g B) := by
  obtain ⟨-, eigen, rank_eq⟩ := hB
  refine ⟨hμ, ?_, (rank_mul_eq_right_of_isUnit_det gᵀ _
    (by simpa [isUnit_iff_isUnit_det] using hg.isUnit)).trans rank_eq⟩
  change _ * (gᵀ * of B) = -(gᵀ * of B)
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hg.isHom, moves, Matrix.transpose_mul,
    Matrix.mul_assoc, eigen, Matrix.mul_neg]

/-- A real automorphism `a` pulls the frames at `μ` back to frames at `a⁻¹ μ`. -/
theorem IsFrame.pull_realAut (hB : D.IsFrame μ B) (a : D.realAut) :
    D.IsFrame (a⁻¹ • μ) (GradedShimuraDatum.pull (a.1.1.map ofReal) B) :=
  hB.pull (IsRealAut.isAutomorphism a.2) (realAut_smul_mem a⁻¹ hB.1) (smul_inv_smul a μ)

/-- The factor of automorphy of the real automorphism `a` at `μ`, its Jacobian determinant in the
Harish-Chandra chart: the determinant of the pull-back of the standard frame at `a μ`, relative to
that at `μ`. On the unit disc it is `a' (z)`. -/
def automorphyFactor (a : D.realAut) (μ : Fin n → ℂ) : ℂ :=
  D.frameBundle.relativeDet (pull (a.1.1.map ofReal) (D.frameBundle.frame (a • μ)))

theorem automorphyFactor_ne_zero (hμ : μ ∈ D.domain) (a : D.realAut) : automorphyFactor a μ ≠ 0 :=
  D.frameBundle.relativeDet_ne_zero ((isFrame_frame (realAut_smul_mem a hμ)).pull_realAut a)

/-- Pull-back along `a` multiplies the determinant of a frame at `a μ` by the factor of
automorphy. -/
theorem IsFrame.relativeDet_pull {a : D.realAut} (hB : D.IsFrame (a • μ) B) :
    D.frameBundle.relativeDet (GradedShimuraDatum.pull (a.1.1.map ofReal) B) =
      automorphyFactor a μ * D.frameBundle.relativeDet B :=
  D.frameBundle.relativeDet_mul_left hB _

/-- **The chain rule** for the factor of automorphy. -/
theorem automorphyFactor_mul (hμ : μ ∈ D.domain) (a b : D.realAut) :
    automorphyFactor (a * b) μ = automorphyFactor b μ * automorphyFactor a (b • μ) := by
  -- Pulling the standard frame at `a b μ` back along `a` gives a frame at `b μ`, of determinant
  -- `automorphyFactor a (b • μ)`. Pulling back along `b` multiplies it by `automorphyFactor b μ`.
  have frame : D.IsFrame (b • μ) (pull (a.1.1.map ofReal) (D.frameBundle.frame (a • b • μ))) := by
    simpa using (isFrame_frame (realAut_smul_mem a (realAut_smul_mem b hμ))).pull_realAut a
  simpa [automorphyFactor, map_ofReal_mul, pull_mul, mul_smul] using frame.relativeDet_pull

/-- For `y` in the unipotent radical `P₁ ⊕ P₂`, the pull-back of a standard frame along
`exp (ad y)` has determinant one. -/
theorem relativeDet_pull_innerAut (hμ : μ ∈ D.domain) (hy : y ∈ D.unipotentRadicalOf ℂ) :
    D.frameBundle.relativeDet (pull (D.innerAut ℂ y) (D.frameBundle.frame μ)) = 1 := by
  -- The determinant is `det (1 + N)`, where `N` is `exp (ad y) - 1` followed by the
  -- tangent projection. The projection is a polynomial in brackets, so it preserves the ideal `F k`
  -- of the vectors of degrees at least `k`. Hence `N` raises degrees, and is nilpotent.
  set g := D.innerAut ℂ y
  let N := D.chartProj μ * (g - 1)
  let F := D.degreeGE (D.gradingElement ℂ)
  have graded := D.isGradingElement ℂ
  have raises (k z) (hz : z ∈ F k) : N *ᵥ z ∈ F (k + 1) := by
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, chartProj, D.hodgeProj_mulVec]
    exact Cocharacter.tangentProj_mem_of_mem_normalizer (U := F (k + 1))
      (fun _ => lie_mem_degrees (graded.ge trivial)) (innerAut_mulVec_sub_mem_degreeGE hy hz)
  calc D.frameBundle.relativeDet (gᵀ * of (D.frameBundle.frame μ) :)
    _ = (1 + D.dualBaseFrame * ((g - 1)ᵀ * of (D.frameBundle.frame μ))).det := by
      rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, transpose_one, Matrix.one_mul,
        D.frameBundle.dual_mul_frame hμ, add_sub_cancel]
      rfl
    _ = (1 + N).det := by
      rw [det_one_add_mul_comm, Matrix.mul_assoc, pull_baseFrame_mul hμ, ← det_transpose]
      simp [N]
    _ = 1 := det_one_add_of_isNilpotent (graded.isNilpotent_of_mulVec_mem_degreeGE raises)

/-- The unipotent automorphism `exp (ad x)`, for real `x ∈ P₁ ⊕ P₂`, has factor of automorphy
one. -/
theorem automorphyFactor_eq_one (hμ : μ ∈ D.domain) {x} (hx : x ∈ D.unipotentRadicalOf ℝ)
    {u : D.realAut} (eq : u.1.1 = D.innerAut ℝ x) : automorphyFactor u μ = 1 := by
  rw [automorphyFactor, eq, D.map_innerAut,
    relativeDet_pull_innerAut (realAut_smul_mem u hμ) (ofReal_mem_degrees hx)]

/-- The translation by `s ∈ P₂` is the unipotent automorphism `1 + ad s`. It pulls a frame at `μ`
back to a frame at `μ - s` with the same determinant. -/
theorem IsFrame.pull_one_add_ad (hB : D.IsFrame μ B) (hs : s ∈ D.gradedPiece ℂ 2) :
    D.IsFrame (μ - s) (GradedShimuraDatum.pull (1 + D.ad ℂ s) B) ∧
      D.frameBundle.relativeDet
      (GradedShimuraDatum.pull (1 + D.ad ℂ s) B) = D.frameBundle.relativeDet B := by
  have mem : μ - s ∈ D.domain := sub_eq_add_neg μ s ▸ add_mem_domain hB.1 (neg_mem hs)
  have moves : (1 + D.ad ℂ s) *ᵥ (μ - s) = μ := by
    simp [add_mulVec, lie_eq_left_of_mem_gradedPiece_two (domain_subset_periodPoints mem) hs]
  rw [← innerAut_eq_of_mem_gradedPiece_two hs] at moves ⊢
  refine ⟨hB.pull (D.isAutomorphism_innerAut s) mem moves, ?_⟩
  -- The determinant is multiplied by that of the pull-back of the standard frame, which is one.
  rw [← one_mul (D.frameBundle.relativeDet B),
    ← relativeDet_pull_innerAut hB.1 (mem_degrees_of_subset hs)]
  exact D.frameBundle.relativeDet_mul_left hB _

/-! ### Holomorphic functions -/

/-- The standard frame at a point is a polynomial, hence analytic, function of its coordinate
`Z`. -/
theorem analyticOnNhd_frame :
    AnalyticOnNhd ℂ (fun Z => pull (D.hodgeProj (D.basePoint + Z)) D.baseFrame) univ := by
  refine fun Z _ => .pi fun i => .pi fun j => ?_
  simp only [pull, LieLattice.hodgeProj, LieLattice.ad_eq_sum, Matrix.mul_apply, transpose_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Pi.add_apply, smul_eq_mul]
  fun_prop

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (D) in
/-- The holomorphic functions on the domain, with values in a normed space, for the complex
structure given by the Harish-Chandra coordinates centred at the points of the domain. -/
abbrev IsHolomorphic (F : (Fin n → ℂ) → V) : Prop :=
  ChartedSet.IsHolomorphic D.domain harishChandraCoord F

/-- The image of the domain under an embedding is a weakly special subdomain
(`PolarizedMixedDatum.slice`) of the ambient domain, so one convex open set parametrises it. -/
instance (e : D.Embedding) :
    ChartedSet.HasGlobalChart (e '' D.domain) PolarizedMixedDatum.Point.coord :=
  ⟨_, e.image_domain_eq_slice basePoint_mem ▸
    (e.isNormalizedBy_imageAlgebra basePoint_mem).nonempty_sliceChart⟩

/-- A holomorphic function on a set of ambient points that contains the image of the domain
restricts to a holomorphic function on the domain of `D`. -/
theorem Embedding.isHolomorphic_comp (e : D.Embedding) {T} {G : e.ambientDatum.Point → V}
    (maps : MapsTo e D.domain T)
    (hG : ChartedSet.IsHolomorphic T PolarizedMixedDatum.Point.coord G) :
    D.IsHolomorphic (G ∘ e) := by
  -- The map `e` is real analytic, and linear in the coordinates. So it carries holomorphic maps to
  -- the domain into holomorphic maps to `T`.
  let Λ := (e.hom ℂ).toContinuousLinearMap
  have real : AnalyticOnNhd ℝ e D.domain := fun μ _ =>
    (PolarizedMixedDatum.Point.analyticAt_ofCocharacter _).comp
      ((Λ.analyticAt μ).restrictScalars.sub analyticAt_const)
  have linear : ∀ o ∈ D.domain, ∀ μ ∈ D.domain, (e o).coord (e μ) = Λ (harishChandraCoord o μ) :=
    fun _ ho _ hμ => (e.hom_harishChandraCoord ho hμ).symm
  exact ⟨fun hf => hG.analyticOnNhd_comp (hf.linear_comp real maps Λ linear)⟩

/-- A holomorphic function on the domain, read on the image under an embedding, is holomorphic, as
`e.back` is linear in the coordinates. -/
theorem IsHolomorphic.comp_back {F : (Fin n → ℂ) → V} (hF : D.IsHolomorphic F) (e : D.Embedding) :
    ChartedSet.IsHolomorphic (e '' D.domain) PolarizedMixedDatum.Point.coord (F ∘ e.back) := by
  let ψ := (e.mapBack ℂ).toContinuousLinearMap
  have real : AnalyticOnNhd ℝ e.back (e '' D.domain) :=
    fun p _ => (ψ.analyticAt _).restrictScalars.comp p.analyticAt_μ
  have linear : ∀ o ∈ e '' D.domain, ∀ p ∈ e '' D.domain,
      harishChandraCoord (e.back o) (e.back p) = ψ (o.coord p) := by
    rintro _ ⟨o, ho, rfl⟩ _ ⟨μ, hμ, rfl⟩
    rw [e.back_toFun ho, e.back_toFun hμ]
    exact (e.mapBack_harishChandraCoord ho hμ).symm
  -- So `e.back` carries holomorphic maps to the image into holomorphic maps to the domain.
  exact ⟨fun hβ => hF.analyticOnNhd_comp
    (hβ.linear_comp real (e.back_toFun.mapsTo (surjOn_image ..)) ψ linear)⟩

/-- The Harish-Chandra coordinate is holomorphic, as it is linear in the ambient coordinate. -/
theorem isHolomorphic_harishChandraCoord : D.IsHolomorphic (harishChandraCoord D.basePoint) :=
  have ⟨e⟩ := D.nonempty_embedding
  have ambient := e.ambientDatum.periodDomain.isHolomorphic_coord (e.mapsTo basePoint_mem)
  (e.isHolomorphic_comp e.mapsTo (ambient.linear_comp (e.mapBack ℂ))).congr
    fun _ => e.mapBack_harishChandraCoord basePoint_mem

/-- Let `F` be a function on the domain of `D`, and `f` its lift in weight `k`: the function of
cotangent frames with `f B = F μ / det B ^ k` for each frame `B` at `μ`. Then `f` is analytic on
the set of all frames if and only if `F` is holomorphic. -/
theorem analyticOn_iff_isHolomorphic {k} {f : D.CovectorMatrix → ℂ}
    (h : D.frameBundle.IsHomogeneousLift k F f) :
    AnalyticOn ℂ f D.frameSet ↔ D.IsHolomorphic F := by
  refine ⟨fun hf => ?_, fun hF => ?_⟩
  · -- The function is `f` of the standard frame, which is an analytic function of the coordinate.
    have frame : D.IsHolomorphic D.frameBundle.frame := ⟨fun hβ => (D.analyticOnNhd_frame.comp
      (isHolomorphic_harishChandraCoord.analyticOnNhd_comp hβ) (mapsTo_univ ..) :)⟩
    exact (frame.analyticOn_comp hf fun _ hμ => ⟨_, isFrame_frame hμ⟩).congr h.eqOn
  -- The image of the domain under an embedding `e` is a slice: it is cut out by the condition that
  -- the ambient coordinate `c` lies in a subspace. So it has a chart `χ = r ∘ c` with `r` linear.
  obtain ⟨e⟩ := D.nonempty_embedding
  let c := (e D.basePoint).coord
  have slice (p) : p ∈ e '' D.domain ↔
      p ∈ e.ambientDatum.domain ∧ c p ∈ e.imageAlgebra.complexSpan := by
    rw [e.image_domain_eq_slice basePoint_mem]
    exact (e.isNormalizedBy_imageAlgebra basePoint_mem).isStable.mem_slice_iff
  obtain ⟨χ, -, -, r, linear : χ.coord = r ∘ c⟩ :=
    e.ambientDatum.periodDomain.exists_chart_of_linear_section (e.mapsTo basePoint_mem) slice
      (Module.finBasis ℂ _).equivFun.symm
  -- The coordinate of `μ` is a linear function `Y` of the standard frame, and `e.hom` maps it to
  -- `c`. So a linear map `Z` takes the frame to the coordinates in `χ`, where `F` is analytic.
  let Y : D.CovectorMatrix →ₗ[ℂ] _ := D.dualBaseFrameᵀ.mulVecLin ∘ₗ vecMulBilin ℂ ℂ (-D.basePoint)
  let Z := r ∘ₗ e.hom ℂ ∘ₗ Y
  let Φ := (F ∘ e.back) ∘ χ.point
  refine h.analyticOn (Φ := Φ ∘ Z) fun μ hμ => ?_
  have mem : e μ ∈ e '' D.domain := mem_image_of_mem e hμ
  have coord_eq : Z (D.frameBundle.frame μ) = χ.coord (e μ) := calc
    _ = r (e.hom ℂ (harishChandraCoord D.basePoint μ)) := by rw [harishChandraCoord_eq hμ]; rfl
    _ = r (c (e μ)) := by rw [e.hom_harishChandraCoord basePoint_mem hμ]
    _ = χ.coord (e μ) := by rw [linear, Function.comp]
  have analytic : AnalyticAt ℂ Φ (χ.coord (e μ)) :=
    χ.isHolomorphic_iff.1 (hF.comp_back e) _ (χ.coord_mem mem)
  have value : F μ = Φ (χ.coord (e μ)) := by simp [Φ, χ.point_coord mem, e.back_toFun hμ]
  exact ⟨analytic.comp_of_eq (Z.toContinuousLinearMap.analyticAt _) coord_eq,
    value.trans (congrArg Φ coord_eq.symm)⟩

end GradedShimuraDatum

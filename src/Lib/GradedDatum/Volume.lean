import Lib.GradedDatum.Frame

/-!
# The factor of automorphy on the domain of a graded Shimura datum

This file bounds the factor of automorphy of the canonical bundle of the domain of a mixed Shimura
datum, for use with the automorphic forms of `Lib.GradedDatum.Form`. The datum `D` is a Lie lattice
`P = P₀ ⊕ P₁ ⊕ P₂`, and its domain lies in `P ⊗ ℂ`. A frame is a basis of the holomorphic cotangent
space at a point. Let `a` be a real automorphism and `μ = a μ₀` the translate of the base point. An
embedding `e` of `D` maps `μ` to a point `e.toPure μ` of a hermitian symmetric domain; let
`r = e.pureSize μ` be one plus its norm. The factor of automorphy of `a` at `μ₀`, its Jacobian
determinant in the Harish-Chandra chart, lies up to constants between `1 / r ^ D.dim`
(`Embedding.inv_automorphyFactor_isBigO`) and `1 / √r` (`Embedding.automorphyFactor_sq_isBigO`).

The graded automorphisms preserve a nondegenerate form, hence the metric `H` that it induces on the
tangent spaces at the points of degree zero (`pureLocus`). So the square of the factor
is a constant over `|det H|` at the point of degree zero below `μ`. The matrix `H` is linear
in the Hodge projection `π`, which is quadratic in `e.toPure μ`; so `det H = O(r ^ (2 dim))`. The
inverse of `H` is the Gram matrix of the standard frame, which is bounded; so
`r = O(1 + ‖π‖) = O(det H)` by Cramer's rule.

Reference: Helgason, Differential Geometry, Lie Groups, and Symmetric Spaces, 2001; Satake,
Algebraic Structures of Symmetric Domains, 1980.
-/

open Matrix Complex Set LieLattice

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} (D : GradedShimuraDatum n)

/-- The invariant form `E` (`invariantForm`) of a chosen linear form `χ` such that `χ [·, [J, ·]]`
is positive definite on `P₁` at the base point `J`, as a complex matrix. It is invertible. -/
abbrev baseForm : Matrix (Fin n) (Fin n) ℂ :=
  (D.invariantForm D.base_mem.exists_polarisation.choose).map ofReal

/-- The matrix, in the Harish-Chandra chart, of the sesquilinear form that the invariant form
induces on the tangent space at a point `ν` of degree zero. This *metric* is hermitian on the parts
in `P₀` and `P₂`, and skew-hermitian on the part in `P₁`. The coordinate vectors are the Hodge
projections of the rows of `coframe`. On the unit disc it is a multiple of `(1 - |z|²)⁻²`. -/
def metric (ν : Fin n → ℂ) : Matrix (Fin D.dim) (Fin D.dim) ℂ :=
  D.frameBundle.coframe * ((D.hodgeProj ν)ᵀ * D.baseForm) * D.frameBundle.coframeᴴ

variable {D} {g : D.realAut} {μ ν : Fin n → ℂ} {χ : Fin n → ℝ}

/-! ### The invariant form -/

/-- The grading element is self-adjoint for the invariant form, as it acts on `Pₖ` by `k`. -/
theorem semiconjBy_invariantForm_w :
    SemiconjBy (D.invariantForm χ) (D.ad ℝ (D.gradingElement ℝ)) (D.ad ℝ (D.gradingElement ℝ))ᵀ :=
  ext_dotProduct_mulVec fun x z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x _ᵀ, vecMul_transpose]
    simp [dotProduct_invariantForm_mulVec, proj_mulVec_lie_of_mem self_mem_degreePart_zero,
      mem_degreePart.1 (proj_mulVec_mem _ _), -mulVec_mulVec]

/-! ### The metric -/

section Pure

variable (hν : ν ∈ D.pureLocus)
include hν

/-- A point of the domain of degree zero acts on `P ⊗ ℂ` as `-i ad J - ad w / 2`, where `J` is its
pure part. -/
theorem ad_eq_of_mem_pureLocus : D.ad ℂ ν = -I • (D.ad ℝ (D.purePart ν)).map ofReal -
    (2⁻¹ : ℂ) • (D.ad ℝ (D.gradingElement ℝ)).map ofReal := by
  conv_lhs => rw [eq_point_purePart hν, point_zero_zero_eq_smul_sub_gradingElement]
  rw [map_sub, map_smul, map_smul, D.map_ofReal_ad, D.map_ofReal_ad]
  rfl

/-- At a point of the domain of degree zero, the Hodge projection is self-adjoint for the
sesquilinear extension of the invariant form. -/
theorem semiconjBy_hodgeProj : SemiconjBy D.baseForm (D.hodgeProj ν)ᵀᴴ (D.hodgeProj ν)ᵀ := by
  -- The operator `ad J` is skew-adjoint and `ad w` is self-adjoint. So the adjoint of
  -- `ν = -i J - w / 2` is its conjugate `i J - w / 2`.
  have pure := isPurePoint_purePart hν.1
  have skew : SemiconjBy D.baseForm _ _ :=
    (semiconjBy_invariantForm _ pure.mem pure.ad_eq_zero).map ofRealHom.mapMatrix
  have symm : SemiconjBy D.baseForm _ _ := D.semiconjBy_invariantForm_w.map ofRealHom.mapMatrix
  have selfAdjoint : SemiconjBy D.baseForm (D.ad ℂ ν)ᵀᴴ (D.ad ℂ ν)ᵀ := by
    rw [ad_eq_of_mem_pureLocus hν]
    convert! (skew.smul_right (-I)).sub_right (symm.smul_right (2⁻¹ : ℂ)) using 1
    ext
    simp
  -- The same holds for the projection, which is a real polynomial in `ad ν`.
  simpa [LieLattice.hodgeProj, SemiconjBy, mul_sub, sub_mul] using
    (selfAdjoint.mul_right selfAdjoint).sub_right selfAdjoint

/-- At a point of degree zero the form `E (π ·, ·)`, where `π` is the Hodge projection, is the
pull-back of the metric `H` along the standard frame `F`: we have `F H Fᴴ = πᵀ E`. -/
theorem frame_mul_metric_mul :
    of (D.frameBundle.frame ν) * D.metric ν * (of (D.frameBundle.frame ν))ᴴ =
      (D.hodgeProj ν)ᵀ * D.baseForm := by
  -- The projection `A = F C` onto the span of `F` fixes the values of `P = πᵀ`, as the transposes
  -- of both have the step `F⁰` of the Hodge filtration as their kernel.
  let A := of (D.frameBundle.frame ν) * D.frameBundle.coframe
  set P := (D.hodgeProj ν)ᵀ
  set E := D.baseForm
  have span : A * P = P := by
    simp only [A, P, pull_baseFrame_mul hν.1, ← transpose_mul, hodgeProj_mul_chartProj hν.1]
  have adjoint : E * Pᴴ = P * E := semiconjBy_hodgeProj hν
  calc _ = A * P * E * Aᴴ := by simp [A, P, E, metric, Matrix.mul_assoc]
    _ = E * (A * P)ᴴ := by rw [conjTranspose_mul A, span, ← adjoint, mul_assoc]
    _ = P * E := by rw [span, adjoint]

/-- **Transformation law for the determinant of the metric.** Let the graded automorphism `g` map
`μ` to the point `ν` of degree zero. Then the determinants of the metric at the two points differ by
the square of the factor of automorphy, in absolute value. -/
theorem IsGradedAut.norm_det_metric (hg : D.IsGradedAut g.1.1) (moves : g • μ = ν) :
    ‖(D.metric μ).det‖ = ‖(D.metric ν).det‖ * ‖automorphyFactor g μ‖ ^ 2 := by
  -- The matrix `G` preserves `E` and intertwines the Hodge projections.
  let E := D.baseForm
  let G := g.1.1.map ofReal
  have invariant : Gᵀ * E * G = E := by
    simpa only [map_ofReal_mul] using! congr($(hg.transpose_mul_invariantForm_mul _).map ofReal)
  have real : Gᵀᴴ = G := by ext; simp [G]
  -- So the two matrices differ by the change of coordinates `u`.
  let C := D.frameBundle.coframe
  let u := C * (Gᵀ * of (D.frameBundle.frame ν))
  have change := calc u * D.metric ν * uᴴ
    _ = C * (Gᵀ * ((D.hodgeProj ν)ᵀ * E) * G) * Cᴴ := by
      simp only [u, E, ← frame_mul_metric_mul hν, conjTranspose_mul, real, Matrix.mul_assoc]
    _ = C * ((D.hodgeProj μ)ᵀ * (Gᵀ * E * G)) * Cᴴ := by
      simp only [← mul_assoc, ← transpose_mul, G, hg.isAutomorphism.isHom.mul_hodgeProj moves]
    _ = D.metric μ := by rw [invariant, metric]
  have factor : automorphyFactor g μ = u.det := by
    rw [automorphyFactor, moves]
    rfl
  simp [factor, ← change, sq, mul_assoc, mul_left_comm]

end Pure

/-! ### The size of the metric -/

open Asymptotics Filter Matrix.Norms.Operator

variable (e : D.Embedding)

/-- On the points of degree zero the Hodge projection is `O((1 + ‖y‖) ^ 2)`, where `y` is the image
of the point in a hermitian symmetric domain. -/
theorem Embedding.hodgeProj_isBigO : D.hodgeProj =O[𝓟 D.pureLocus] (e.pureSize * e.pureSize) := by
  -- It is `M (M - 1) / 2`, where `M = ad ν` is linear in the cocharacter `-i y - w / 2` of `e ν`.
  set l := 𝓟 D.pureLocus
  have one : (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) =O[l] e.pureSize :=
    (isBigO_const_one ℝ _ _).trans_le fun μ => by simp [pureSize, le_abs]
  have μ_le {ν} (hν : ν ∈ D.pureLocus) : ‖(e ν).μ‖ ≤ e.pureSize ν := by
    -- The coordinates of the cocharacter are `-1 / 2`, the `-i y j`, and zeros.
    rw [e.toFun_of_mem_pureLocus hν, pureSize, pi_norm_le_iff_of_nonneg (by positivity)]
    have coordinate := norm_le_pi_norm (e ν).y
    rintro (_ | j | _ | _) <;> simp [PolarizedMixedDatum.Point.μ, PolarizedMixedDatum.LieAlg.mk] <;>
      grind [norm_nonneg, Real.norm_eq_abs]
  have linear := calc
    D.ad ℂ =ᶠ[l] fun ν => D.ad ℂ (e.mapBack ℂ (e ν).μ) := fun ν hν => by simp [e.mapBack_μ hν.1]
    _ =O[l] fun ν => (e ν).μ :=
      (D.ad ℂ ∘ₗ e.mapBack ℂ).toContinuousLinearMap.isBigO_comp _ _
    _ =O[l] e.pureSize := Eventually.isBigO fun _ => μ_le
  exact (linear.mul (linear.sub one)).const_smul_left (2⁻¹ : ℂ)

/-- On the points of degree zero, the determinant of the metric is `O((1 + ‖y‖) ^ (2 dim))`, where
`y` is the image of the point in a hermitian symmetric domain. -/
theorem Embedding.det_metric_isBigO :
    (fun ν => (D.metric ν).det) =O[𝓟 D.pureLocus] fun ν => (e.pureSize ν ^ 2) ^ D.dim := by
  -- Each entry of the metric is a linear function `ℓ` of the Hodge projection.
  have entry (i j) : (D.metric · i j) =O[𝓟 D.pureLocus] (e.pureSize * e.pureSize) := by
    let ℓ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
      { toFun π := (D.frameBundle.coframe * (πᵀ * D.baseForm) *
          D.frameBundle.coframeᴴ) i j
        map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' _ _ := by simp }
    exact (ℓ.toContinuousLinearMap.isBigO_comp _ _).trans e.hodgeProj_isBigO
  -- The determinant is a sum of products of `dim` entries.
  simp only [det_apply']
  refine .fun_sum fun τ _ => .const_mul_left ?_ _
  simpa [sq] using IsBigO.finsetProd (s := .univ) fun i _ => entry (τ i) i

/-- On the points `ν` of degree zero we have `1 + ‖y‖ = O(1 + ‖π‖)`. Here `y = e.toPure ν` is the
image of the point in a hermitian symmetric domain, so that `1 + ‖y‖ = e.pureSize ν`, and
`π = D.hodgeProj ν` is the projection onto its tangent space. -/
theorem Embedding.pureSize_isBigO :
    e.pureSize =O[𝓟 D.pureLocus] fun ν => ((1 : ℂ), D.hodgeProj ν) := by
  -- The point `y` is linear in the pure part `J`, and `Im π = ad J ∘ V`, where
  -- `V = (ad w + 1) / 2`.
  let V := (2⁻¹ : ℝ) • (D.ad ℝ (D.gradingElement ℝ) + 1)
  have im_eq {ν} (hν : ν ∈ D.pureLocus) : (D.hodgeProj ν).map im = D.ad ℝ (D.purePart ν) * V := by
    -- Expand `M (M - 1) / 2` for `M = -i ad J - ad w / 2`, where `ad J` and `ad w` commute.
    have commute :=
      D.commute_ad_of_lie_eq_zero (mem_degreePart_zero.1 (isPurePoint_purePart hν.1).mem)
    simp only [LieLattice.hodgeProj, ad_eq_of_mem_pureLocus hν, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, ← map_ofReal_mul, commute.eq]
    ext i j
    simp [V, mul_add]
    ring
  -- The factor `V` is invertible, as the degree `-1` does not occur, and `ad` is injective. So some
  -- linear map `ℓ` recovers `J` from `Im π`.
  have unit : IsUnit V := mulVec_injective_iff_isUnit.1 <|
    (injective_iff_map_eq_zero V.mulVecLin).2 fun v zero => by
      have degree : v ∈ D.gradedPiece ℝ (-1) := by
        simpa [V, mem_degreePart, add_eq_zero_iff_eq_neg, -smul_add] using zero
      simpa [proj_eq_zero] using (degreeProj_mulVec degree (-1)).symm
  obtain ⟨ℓ, left⟩ := LinearMap.exists_leftInverse_of_injective (.mulRight ℝ V ∘ₗ D.ad ℝ)
    (LinearMap.ker_eq_bot.2 (unit.mul_left_injective.comp D.ad_injective))
  let L := PolarizedMixedDatum.LieAlg.x ∘ₗ e.hom ℝ ∘ₗ ℓ ∘ₗ imLm.mapMatrix
  have linear : L ∘ D.hodgeProj =ᶠ[𝓟 D.pureLocus] e.toPure := fun ν hν => by
    have recover : ℓ ((D.hodgeProj ν).map im) = D.purePart ν := by
      rw [im_eq hν]
      exact LinearMap.congr_fun left _
    exact congr((e.hom ℝ $recover).x).trans (e.toPure_eq hν.1).symm
  have bound := (L.toContinuousLinearMap.isBigO_comp D.hodgeProj _).congr' linear .rfl
  exact .add (.of_bound' (.of_forall fun μ => by simp)) (bound.trans isBigO_snd_prod).norm_left

/-- On the points of degree zero we have `1 + ‖π‖ = O(det H)`, where `π` is the Hodge projection and
`H` the metric. -/
theorem isBigO_det_metric :
    (fun ν => ((1 : ℂ), D.hodgeProj ν)) =O[𝓟 D.pureLocus] fun ν => (D.metric ν).det := by
  -- The metric is the inverse of the Gram matrix `G` of the standard frame `F` for the dual form.
  -- By Cramer's rule `(1, π)` is `det H` times a polynomial `Φ` in `F` and `Fᴴ`.
  let E := D.baseForm
  have ne := det_invariantForm_ne_zero D.base_mem D.base_mem.exists_polarisation.choose_spec
  have : Invertible D.baseForm :=
    (((isUnit_iff_isUnit_det _).2 ne.isUnit).map ofRealHom.mapMatrix).invertible
  let G (F : D.CovectorMatrix) := (of F)ᴴ * E⁻¹ * of F
  let Φ (F) := ((G F).det, (of F * (G F).adjugate * (of F)ᴴ * E⁻¹)ᵀ)
  have cramer {ν} (hν : ν ∈ D.pureLocus) :
      (1, D.hodgeProj ν) = (D.metric ν).det • Φ (D.frameBundle.frame ν) := by
    set F := D.frameBundle.frame ν
    set H := D.metric ν
    have proj_eq : of F * H * (of F)ᴴ * E⁻¹ = (D.hodgeProj ν)ᵀ := by
      rw [frame_mul_metric_mul hν, mul_inv_cancel_right_of_invertible]
    obtain ⟨-, eigen : (D.ad ℂ ν)ᵀ * of F = -of F, -⟩ := isFrame_frame hν.1
    have fixed : (D.hodgeProj ν)ᵀ * of F = of F := by
      simp [LieLattice.hodgeProj, Matrix.mul_assoc, Matrix.sub_mul, eigen, ← two_smul ℂ, -neg_of]
    -- Take coordinates in the frame `F` on both sides of `F H G = πᵀ F = F`.
    have dual : D.frameBundle.coframe * of F = 1 := D.frameBundle.dual_mul_frame hν.1
    have inverse : H * G F = 1 := by
      simpa [← proj_eq, ← Matrix.mul_assoc, dual, G] using congr(D.frameBundle.coframe * $fixed)
    have det_eq : H.det * (G F).det = 1 := by rw [← det_mul, inverse, det_one]
    have adjugate_eq : (G F).adjugate = (G F).det • H := by
      simpa [mul_assoc, mul_adjugate] using congr($inverse.symm * (G F).adjugate)
    simp [Φ, adjugate_eq, smul_smul, det_eq, proj_eq, -transpose_mul]
  -- The standard frames lie in a compact set, as the coordinate does, and `Φ` is continuous.
  have continuous : Continuous Φ := by fun_prop
  have frame := D.analyticOnNhd_frame.continuous
  obtain ⟨K, compact, mem⟩ := D.exists_isCompact_harishChandraCoord_mem
  obtain ⟨M, le⟩ := (compact.image frame).exists_bound_of_continuousOn continuous.continuousOn
  refine isBigO_principal.2 ⟨M, fun ν hν => ?_⟩
  grw [cramer hν, norm_smul, le (D.frameBundle.frame ν) ⟨_, mem hν, rfl⟩, mul_comm]

/-! ### The factor of automorphy -/

/-- Let `a` be a real automorphism and `μ₀` the base point. Then the component `(e (a μ₀)).s` of
degree two of the image of `a μ₀` under the embedding `e` is real. Some point `ν` of degree zero has
the size `e.pureSize` of `a μ₀`, and the determinant of the metric at `μ₀` is, in absolute value,
that at `ν` times the square of the factor of automorphy of `a` at `μ₀`. -/
theorem Embedding.exists_norm_det_metric_eq (a : D.realAut) :
    (∀ o, ((e (a • D.basePoint)).s o).im = 0) ∧
      ∃ ν ∈ D.pureLocus, e.pureSize (a • D.basePoint) = e.pureSize ν ∧
        ‖(D.metric D.basePoint).det‖ =
          ‖(D.metric ν).det‖ * ‖automorphyFactor a D.basePoint‖ ^ 2 := by
  -- Write `a = u g`, with `u` unipotent and `g` graded, and let `ν` be the image of the base point
  -- under `g`.
  obtain ⟨x, hx, g, hg, levi⟩ := IsRealAut.exists_eq_innerAut_mul a.2
  lift g to D.realAut using hg.1
  lift D.innerAut ℝ x to D.realAut using isRealAut_innerAut_of_mem_unipotentRadicalOf hx with u hu
  obtain rfl : a = u * g := Subtype.ext (Units.ext levi)
  let ν := g • D.basePoint
  have hν : ν ∈ D.pureLocus := ⟨realAut_smul_mem g basePoint_mem, mem_of_eq_of_mem
    (mulVec_point_zero_zero hg.mulVec_w _) (point_zero_zero_mem_gradedPiece hg.isPurePoint.mem)⟩
  -- The image of `ν` has the form `(y, 0, 0)`, and `u` acts on it as a real translation.
  have image : e ((u * g) • D.basePoint) = .mk (e ν).y (e.hom ℝ x).v (ofReal ∘ (e.hom ℝ x).s) := by
    have complex := ofReal_mem_degrees hx
    have translate : e (u • ν) = (e ν).translate (e.hom ℝ x).v (ofReal ∘ (e.hom ℝ x).s) := by
      -- Both have the cocharacter `exp (ad (Λ x)) (Λ ν - δ / 2)`.
      have act : u • ν = D.innerAut ℂ (ofReal ∘ x) *ᵥ ν := by rw [← D.map_innerAut, ← hu]; rfl
      apply PolarizedMixedDatum.Point.μ_injective
      rw [e.μ_toFun (realAut_smul_mem u hν.1), act, e.hom_innerAut complex,
        ← e.expAd_shift complex, ← map_smul, ← map_sub, ← e.μ_toFun hν.1, e.hom_ofReal]
      exact ((e ν).μ_translate ..).symm
    rw [mul_smul, translate, e.toFun_of_mem_pureLocus hν]
    simp [PolarizedMixedDatum.Point.translate]
  refine ⟨by simp [image], ν, hν, by simp [Embedding.pureSize, Embedding.toPure, image], ?_⟩
  -- By the chain rule `u g` has the factor of automorphy of `g`.
  rw [automorphyFactor_mul basePoint_mem, automorphyFactor_eq_one hν.1 hx hu, mul_one,
    hg.norm_det_metric hν rfl]

/-- The real translates of the base point have real toric coordinates in the ambient domain. -/
theorem Embedding.im_eq_zero (a : D.realAut) (o) : ((e (a • D.basePoint)).s o).im = 0 :=
  (e.exists_norm_det_metric_eq a).1 o

/-- **The lower bound.** Let `j` be the factor of automorphy of a real automorphism `a` at the base
point `μ₀`. Then `1 / j = O((1 + ‖y‖) ^ D.dim)`, where `y = e.toPure (a μ₀)` is the image of `a μ₀`
in a hermitian symmetric domain. -/
theorem Embedding.inv_automorphyFactor_isBigO : (automorphyFactor · D.basePoint)⁻¹ =O[⊤]
    fun a : D.realAut => e.pureSize (a • D.basePoint) ^ D.dim := by
  -- The determinant `d` of the metric at the base point is not zero, as `1 = O(det H)`.
  let d := (D.metric D.basePoint).det
  have ne : ‖d‖ ≠ 0 := fun zero => by
    simpa using isBigO_det_metric.eq_zero_imp basePoint_mem_pureLocus (norm_eq_zero.1 zero)
  -- The square of `1 / j` is `|det H / d|` at a point of degree zero of the same size.
  obtain ⟨A, bound⟩ := isBigO_principal.1 (e.det_metric_isBigO.const_mul_left d⁻¹)
  refine .of_pow two_ne_zero (isBigO_top.2 ⟨A, fun a => ?_⟩)
  obtain ⟨-, ν, hν, size_eq, det_eq⟩ := e.exists_norm_det_metric_eq a
  calc ‖(automorphyFactor a D.basePoint)⁻¹ ^ 2‖ = ‖d⁻¹ * (D.metric ν).det‖ := by
        simp [det_eq, d, left_ne_zero_of_mul (det_eq ▸ ne)]
    _ ≤ A * ‖(e.pureSize ν ^ 2) ^ D.dim‖ := bound ν hν
    _ = A * ‖(e.pureSize (a • D.basePoint) ^ D.dim) ^ 2‖ := by rw [size_eq, pow_right_comm]

/-- **The upper bound.** Let `j` be the factor of automorphy of a real automorphism `a` at the base
point `μ₀`. Then `j² = O(1 / (1 + ‖y‖))`, where `y = e.toPure (a μ₀)` is the image of `a μ₀` in a
hermitian symmetric domain, as a real vector, and the implied constant does not depend on `a`. So
`j` tends to zero as `‖y‖ → ∞`. -/
theorem Embedding.automorphyFactor_sq_isBigO : (automorphyFactor · D.basePoint ^ 2) =O[⊤]
    fun a : D.realAut => (e.pureSize (a • D.basePoint))⁻¹ := by
  -- On the points of degree zero `1 + ‖y‖ = O(1 + ‖π‖) = O(det H)`.
  obtain ⟨A, bound⟩ := isBigO_principal.1 (e.pureSize_isBigO.trans isBigO_det_metric)
  refine isBigO_top.2 ⟨A * ‖(D.metric D.basePoint).det‖, fun a => ?_⟩
  obtain ⟨-, ν, hν, size_eq, det_eq⟩ := e.exists_norm_det_metric_eq a
  have pos : 0 < e.pureSize ν := one_pos.trans_le (e.one_le_pureSize ν)
  rw [size_eq, norm_inv, le_mul_inv_iff₀' (norm_pos_iff.2 pos.ne')]
  calc ‖e.pureSize ν‖ * ‖automorphyFactor a D.basePoint ^ 2‖
    _ ≤ A * ‖(D.metric ν).det‖ * ‖automorphyFactor a D.basePoint ^ 2‖ := by grw [bound ν hν]
    _ = _ := by rw [det_eq, norm_pow, mul_assoc]

end GradedShimuraDatum

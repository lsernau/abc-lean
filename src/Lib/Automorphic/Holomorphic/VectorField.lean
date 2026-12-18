import Lib.Automorphic.Holomorphic.DualBasis
import Lib.Complex.Variety.Etale
import Lib.Hermitian.Slice.SpecialPoint
import Lib.Hermitian.Cusp.TranslateSize
import Lib.Polynomial.Homogeneous.Basic

/-!
# Partial derivatives and complex translates on a hermitian domain

This file gives the rules for the partial derivatives (`Chart.partialDeriv`) in a chart `c` of a
hermitian symmetric domain, the Harish-Chandra embedding in the `𝔭⁻` of the base point, written in a
basis. At a point `y` the complex Lie algebra is `𝔤_ℂ = 𝔭⁺_y ⊕ 𝔨_y ⊕ 𝔭⁻_y`.

An automorphism `g` of `𝔤_ℂ` may move points out of the domain. Where `g x` is in the domain, it
is read off from the basis `g E_x` of its `𝔭⁺` (`framePoint`, `translate`), and it is holomorphic in
this basis (`framePoint_eq_and_isHolomorphicMap`).

Reference: Satake, Algebraic Structures of Symmetric Domains, 1980; Helgason, Differential Geometry,
Lie Groups, and Symmetric Spaces, 2001 ed.
-/

open Matrix Filter Topology

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} (c : D.Chart) {f f' : (Fin n → ℝ) → ℂ} {x y : Fin n → ℝ}
  {g : Matrix (Fin n) (Fin n) ℂ}

/-- The partial derivative at `y` of a function on the domain with respect to the `p`-th coordinate
of the chart. -/
def Chart.partialDeriv (p : Fin D.dim) (f : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : ℂ :=
  fderiv ℂ (f ∘ c.point) (c.coord y) (Pi.single p 1)

/-! ### Partial derivatives -/

/-- A holomorphic function, written in a chart, is complex differentiable at the coordinates of
every point of the domain. -/
theorem IsHolomorphic.differentiableAt_comp_point (hf : D.IsHolomorphic f) (c : D.Chart)
    (hy : y ∈ D.domain) : DifferentiableAt ℂ (f ∘ c.point) (c.coord y) :=
  (c.isHolomorphic_iff.1 hf _ (c.coord_mem hy)).differentiableAt

/-- **Chain rule through the chart**, over `𝕜 = ℝ` or `ℂ`. Let `β` be a map to the domain whose
coordinates have the derivative `z'` at `e`. Then `d(f ∘ β) = ∑ p, (∂_p f)(β e) z'_p`. -/
theorem Chart.hasFDerivAt_comp {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hf : D.IsHolomorphic f) {β : E → Fin n → ℝ} {e z'}
    (mem : ∀ᶠ x in 𝓝 e, β x ∈ D.domain) (hz : HasFDerivAt (𝕜 := 𝕜) (c.coord ∘ β) z' e) :
    HasFDerivAt (f ∘ β) (∑ p, c.partialDeriv p f (β e) • .proj p ∘L z') e := by
  have factors : f ∘ β =ᶠ[𝓝 e] (f ∘ c.point) ∘ c.coord ∘ β :=
    mem.mono fun x hx => by simp [c.point_coord hx]
  have outer := (hf.differentiableAt_comp_point c mem.self_of_nhds).hasFDerivAt.restrictScalars 𝕜
  refine ((outer.comp e hz).congr_of_eventuallyEq factors).congr_fderiv
    (DFunLike.ext _ _ fun v => ?_)
  -- Expand the vector `z' v` in the unit vectors.
  rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (z' v)]
  simp [partialDeriv, mul_comm]

/-- Functions that agree on the domain have the same partial derivatives there. -/
theorem Chart.partialDeriv_congr (eq : Set.EqOn f f' D.domain) (hy : y ∈ D.domain)
    (p : Fin D.dim) : c.partialDeriv p f y = c.partialDeriv p f' y := by
  simp only [partialDeriv, (eq.eventuallyEq_nhdsWithin.comp_tendsto (c.tendsto_point hy)).fderiv_eq]

/-- The Leibniz rule for the partial derivatives of a chart. -/
theorem Chart.partialDeriv_mul (hf : D.IsHolomorphic f) (hf' : D.IsHolomorphic f')
    (hy : y ∈ D.domain) (p : Fin D.dim) :
    c.partialDeriv p (f * f') y = f y * c.partialDeriv p f' y + f' y * c.partialDeriv p f y := by
  simp [partialDeriv, Pi.mul_comp, c.point_coord hy,
    fderiv_mul (hf.differentiableAt_comp_point c hy) (hf'.differentiableAt_comp_point c hy)]

/-- The partial derivatives of a function of moderate growth (holomorphic, of polynomial growth)
have moderate growth. -/
theorem Chart.partialDeriv_mem_moderateGrowth (hf : f ∈ D.moderateGrowth) (p : Fin D.dim) :
    c.partialDeriv p f ∈ D.moderateGrowth := by
  -- In the chart the derivative of an analytic function is analytic. Cauchy's estimate bounds it.
  obtain ⟨k, mem⟩ := mem_moderateGrowth_iff_exists_growthLE.1 hf
  obtain ⟨C, cauchy⟩ := c.exists_norm_fderiv_le mem
  have analytic := (ContinuousLinearMap.apply ℂ ℂ (Pi.single p 1)).comp_analyticOnNhd
    (c.isHolomorphic_iff.1 hf.1).fderiv
  refine ⟨c.isHolomorphic_comp_coord analytic,
    isPolyBounded_principal.2 ⟨C, k + 1, fun y hy => ?_⟩⟩
  calc ‖c.partialDeriv p f y‖ ≤ ‖fderiv ℂ (f ∘ c.point) (c.coord y)‖ :=
        ContinuousLinearMap.unit_le_opNorm _ _ (by simp [Pi.norm_single])
    _ ≤ C * (1 + ‖y‖) ^ (k + 1) := cauchy _ y ⟨hy, le_rfl⟩ y ⟨hy, le_rfl⟩ _ (left_mem_segment ..)

/-! ### The action of complex automorphisms -/

variable (D) in
/-- The point `y` of the domain whose space `𝔭⁺_y` is spanned by the columns of `B`, if there is
one. Its coordinates are a rational function of `B`. -/
def framePoint (B : Matrix (Fin n) (Fin D.dim) ℂ) : Fin n → ℝ :=
  D.fixedChart.point <| (B * (D.coframe * B)⁻¹ * (D.coframe * D.fixedChart.dualBasis))ᵀ *ᵥ
    D.killing ℂ *ᵥ (-hodgeCocharacter D.base)

open scoped Matrix.Norms.Operator in
/-- The point of a frame at `y` is `y`, and it depends holomorphically on the matrix near that
frame. -/
theorem framePoint_eq_and_isHolomorphicMap {B} (hB : D.frameBundle.IsFrame y B) :
    D.framePoint (of B) = y ∧ D.IsHolomorphicMap (fun B => D.framePoint (of B)) {B} := by
  -- At a frame for `y` the matrix `F = B (coframe * B)⁻¹` is the standard frame `E_y`, and the
  -- vector `w` read off from it is the coordinate of `y`.
  let c := D.fixedChart
  let F (B : Fin n → Fin D.dim → ℂ) := of B * (D.coframe * of B)⁻¹
  let w (B) := (F B * (D.coframe * c.dualBasis))ᵀ *ᵥ D.killing ℂ *ᵥ (-hodgeCocharacter D.base)
  have standard : F B = D.hodgeFrame y := D.frameBundle.mul_inv_eq_frame hB
  have value : w B = c.coord y := by
    simp only [w]
    rw [standard, ← c.plusBasis_coord hB.1]
    exact c.transpose_plusBasis_mulVec_base _
  -- The function `w` is analytic at `B`.
  have hF : AnalyticAt ℂ F B := D.frameBundle.analyticAt_mul_inv hB
  have hw : AnalyticAt ℂ w B :=
    (hF.matrix_mul analyticAt_const).matrix_transpose.mulVec analyticAt_const
  have inside : w B ∈ c.target := value ▸ c.coord_mem hB.1
  exact ⟨(congrArg c.point value).trans (c.point_coord hB.1),
    c.isHolomorphicMap_point.comp (forall_eq.2 hw) (Set.mapsTo_singleton.2 inside)⟩

variable (D) in
/-- The translate `g · x`: the point of the frame `g E_x`. It is the point `y` of the domain with
`𝔭⁺_y = g 𝔭⁺_x` if there is one. -/
def translate (g : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) : Fin n → ℝ :=
  D.framePoint (g * D.hodgeFrame x)

namespace IsTranslate

variable (h : D.IsTranslate g x y)
include h

/-- If `y = g · x`, then `D.translate g x` is `y`. -/
theorem translate_eq : D.translate g x = y := (framePoint_eq_and_isHolomorphicMap h.isFrame).1

/-- If `y = g · x`, then `(g' g) · x = g' · y`: the matrices `g' g E_x` and `g' E_y` have the same
column space. -/
theorem translate_mul (g' : Matrix (Fin n) (Fin n) ℂ) :
    D.translate (g' * g) x = D.translate g' y := by
  obtain ⟨-, u, det_ne, eq : g * D.hodgeFrame x = D.hodgeFrame y * u⟩ :=
    (D.frameBundle.isFrame_iff ..).1 h.isFrame
  let B := g' * D.hodgeFrame y
  have basis : g' * g * D.hodgeFrame x = B * u := by rw [Matrix.mul_assoc, eq, Matrix.mul_assoc]
  have cancel : B * u * (D.coframe * (B * u))⁻¹ = B * (D.coframe * B)⁻¹ := by
    rw [← D.coframe.mul_assoc, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ det_ne.isUnit]
  simp only [translate, framePoint, basis, cancel, B]

end IsTranslate

end HermitianDatum

import Lib.Automorphic.Weight.FrameBundle
import Lib.Hermitian.BoundedDomain.Growth

/-!
# The canonical automorphy factor and the kernel function

This file defines the automorphy factor `j(g, y)` of a hermitian symmetric domain, which is
`(c z + d)²` on the unit disc, and the kernel function that gives the invariant (Petersson) metric
on automorphic forms. A point `y` of the domain gives the `i`-eigenspace `𝔭⁺_y` of `ad y` in the
complex Lie algebra, the fibre of the cotangent bundle. Let `T` be an orthonormal basis of `𝔭⁺` at
the base point, and `Z` the Harish-Chandra coordinate of `y`. Then `E_y = exp (ad Z) T` is a basis
of `𝔭⁺_y` that depends holomorphically on `y`, the standard frame of a bundle of frames
(`frameBundle`).

If an automorphism `g` takes `x` to `y`, then `g E_x = E_y u` for a square matrix `u`, and
`j(g, x) = det u` is a cocycle (`IsTranslate.automorphyFactor_mul`). The kernel `k(y, y)` is the
squared volume of `E_y` (`frameVolume`, `kernelMetric`). A real automorphism keeps volumes, so
`√k(g y, g y) |j(g, y)| = √k(y, y)` (`IsRealAut.kernelMetric_mul_norm_automorphyFactor`). On the
stabiliser of a point `j` is a character, and `isTranslate_innerAut_self` computes it on
exponentials. Satake's factor and kernel take values in `K_ℂ`; the scalars `j` and `k` are
determinants of their adjoint actions on `𝔭⁺` or `𝔭⁻`.

Reference: Satake, Algebraic Structures of Symmetric Domains, 1980, ch. II, §5 (canonical automorphy
factor, kernel); Baily, Borel, Compactification of arithmetic quotients of bounded symmetric
domains, 1966.
-/

open Matrix Complex

noncomputable section

open scoped Matrix.Norms.Operator in
/-- The determinant of an exponential is the exponential of the trace. -/
theorem Matrix.det_exp {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (NormedSpace.exp A).det = exp A.trace := by
  -- As the determinant is multilinear in the rows, `f t = det (exp (t A))` solves `f' = tr A · f`.
  let d : ContinuousMultilinearMap ℂ (fun _ : ι ↦ ι → ℂ) ℂ :=
    ⟨detRowAlternating.toMultilinearMap, continuous_id.matrix_det⟩
  have jacobi (M : Matrix ι ι ℂ) := calc d.linearDeriv M (A * M)
    _ = ∑ i, (M.updateRow i ((A * M) i)).det := d.linearDeriv_apply ..
    _ = A.trace * M.det := by
      simp [mul_apply_eq_vecMul, vecMul_eq_sum, det_updateRow_sum, trace, Finset.sum_mul]
  let f (t : ℂ) := (NormedSpace.exp (t • A)).det
  have deriv (t) : HasDerivAt f (A.trace * f t) t :=
    ((d.hasFDerivAt _).comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)).congr_deriv (jacobi _)
  -- So `f t / exp (t tr A)` is constant.
  have zero (t) : HasDerivAt (fun t ↦ f t / exp (t * A.trace)) 0 t :=
    ((deriv t).div (hasDerivAt_mul_const A.trace).cexp (exp_ne_zero _)).congr_deriv (by ring)
  simpa [f, div_eq_one_iff_eq] using
    is_const_of_deriv_eq_zero (fun t ↦ (zero t).differentiableAt) (fun t ↦ (zero t).deriv) 1 0

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {x y : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℂ}

/-! ### Frames -/

/-- The columns of `B` are eigenvectors of `ad y` for `i` if and only if they lie in `𝔭⁺_y`. -/
theorem ad_mul_eq_smul_iff {d} {B : Matrix (Fin n) (Fin d) ℂ} :
    (D.ad ℝ y).map ofReal * B = I • B ↔ ∀ v, B *ᵥ v ∈ D.pPlus y := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, smul_mulVec, mem_pPlus_iff_lie, D.map_ofReal_ad,
    ad_mulVec]

/-- On `𝔭⁺_y` the Hodge form is the Killing form. -/
theorem hodgeForm_mulVec_of_mem_pPlus {v} (hv : v ∈ D.pPlus y) :
    (D.hodgeForm y).map ofReal *ᵥ v = D.killing ℂ *ᵥ v := by
  -- There `ad y = i`, so `θ_y = 1 + 2 (ad y)² = -1`.
  simp [D.map_ofReal_hodgeForm, LieLattice.cartanInvolution, two_smul, sq, Matrix.map_add,
    map_ofReal_mul, D.map_ofReal_ad, ← mulVec_mulVec, add_mulVec, neg_mulVec, mulVec_neg,
    mem_pPlus_iff_lie.1 hv, smul_smul]

open scoped ComplexOrder in
variable (D) in
/-- At the base point, `𝔭⁺` has a basis `T` that is orthonormal for the hermitian form `B(v̄, w)`,
where `B` is the Killing form. -/
theorem exists_baseFrame : ∃ T : Matrix (Fin n) (Fin D.dim) ℂ,
    T.mulVecLin.range = D.pPlus D.base ∧ Tᴴ * D.killing ℂ * T = 1 := by
  -- On `𝔭⁺` this form is the Hodge form, which is an inner product.
  have posDef := (posDef_hodgeForm D.base_mem_domain).map_ofReal
  let := toNormedAddCommGroup _ posDef
  let := toSeminormedAddCommGroup _ posDef.posSemidef
  let := toInnerProductSpace _ posDef.posSemidef
  let b := (stdOrthonormalBasis ℂ (D.pPlus D.base)).reindex
    (finCongr (finrank_pPlus base_mem_domain))
  refine ⟨(of fun j ↦ (b j).1)ᵀ, ?spans, ext fun i j ↦ ?orthonormal⟩
  case spans =>
    simpa [range_mulVecLin, Submodule.map_span, ← Set.range_comp] using!
      congrArg (Submodule.map (Submodule.subtype _)) b.toBasis.span_eq
  case orthonormal =>
    have inner_eq : inner ℂ (b i) (b j) = star (b i).1 ⬝ᵥ D.killing ℂ *ᵥ b j := by
      rw [← hodgeForm_mulVec_of_mem_pPlus (b j).2, dotProduct_comm]
      rfl
    rw [mul_mul_apply]
    exact inner_eq.symm.trans (b.inner_eq_ite i j)

variable (D)

/-- The base frame `T`: a fixed basis of `𝔭⁺` at the base point, orthonormal for the hermitian
Killing form, as the columns of a matrix. -/
def baseFrame : Matrix (Fin n) (Fin D.dim) ℂ := D.exists_baseFrame.choose

/-- The projection onto `𝔭⁺` at the base point, written in the coordinates of the base frame `T`. On
each `𝔭⁺_y` it gives the coordinates in the frame `E_y`. -/
def coframe : Matrix (Fin D.dim) (Fin n) ℂ := D.baseFrameᴴ * D.killing ℂ

/-- The frame `E_y = exp (ad Z) T`, for the Harish-Chandra coordinate `Z` of `y`: the basis of
`𝔭⁺_y` that projects to the base frame `T`. It is a holomorphic trivialisation of the cotangent
bundle of the domain. -/
def hodgeFrame (y : Fin n → ℝ) : Matrix (Fin n) (Fin D.dim) ℂ :=
  D.innerAut ℂ (D.harishChandraCoord D.base y) * D.baseFrame

/-- The automorphy factor `j(g, y)`: the determinant of the projection of `g E_y` to `𝔭⁺` at the
base point. If `g` takes `y` to a point `y'` of the domain, it is the determinant of
`g : 𝔭⁺_y → 𝔭⁺_y'` in the frames `E_y` and `E_y'`. -/
def automorphyFactor (g : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℝ) : ℂ :=
  (D.coframe * (g * D.hodgeFrame y)).det

/-- The volume of the columns of `B` for the hermitian Killing form, the root of their Gram
determinant. On frames of `𝔭⁺_y` it is the invariant metric of the canonical bundle. -/
def frameVolume (B : Matrix (Fin n) (Fin D.dim) ℂ) : NNReal :=
  .sqrt ‖(Bᴴ * D.killing ℂ * B).det‖₊

/-- The metric `√k(y, y)` of weight one: the volume of the frame `E_y`. Its square, the kernel
`k(y, y)`, is a constant times the reciprocal of the Bergman kernel on the diagonal. The invariant
norm of a form `f` of weight one is `|f(y)| √k(y, y)`. On the domain the metric lies in `(0, 1]` and
tends to zero at the boundary; on the unit disc it is `1 - |z|²`. -/
def kernelMetric (y : Fin n → ℝ) : NNReal := D.frameVolume (D.hodgeFrame y)

theorem hodgeFrame_base : D.hodgeFrame D.base = D.baseFrame := by
  simp [hodgeFrame, D.innerAut_zero]

theorem range_baseFrame : D.baseFrame.mulVecLin.range = D.pPlus D.base :=
  D.exists_baseFrame.choose_spec.1

theorem coframe_mul_baseFrame : D.coframe * D.baseFrame = 1 := D.exists_baseFrame.choose_spec.2

variable {D}

/-- The frame `E_y` spans `𝔭⁺_y`. -/
theorem range_hodgeFrame (hy : y ∈ D.domain) : (D.hodgeFrame y).mulVecLin.range = D.pPlus y := by
  rw [hodgeFrame, mulVecLin_mul, LinearMap.range_comp, range_baseFrame,
    (isTranslate_harishChandraCoord hy base_mem_domain).2]

/-- If `ad ν` acts on `𝔭⁻` at the base point `y₀` as the scalar `a`, then it multiplies the coframe
by `-a`. For `ν = -i y₀` the scalar is `-1`, and `ad ν` is `0` on `𝔨`. So the coframe vanishes on
`𝔨 ⊕ 𝔭⁻`. -/
theorem coframe_mul_ad {ν} {a : ℂ} (scalar : ∀ Z ∈ D.pMinus D.base, ⁅ν, Z⁆ = a • Z) :
    D.coframe * D.ad ℂ ν = -a • D.coframe := by
  -- The columns of the conjugate `T̄` of the base frame lie in `𝔭⁻`: conjugate `[y₀, w] = i w`.
  have conj {w} (hw : w ∈ D.pPlus D.base) : star w ∈ D.pMinus D.base := by
    have bracket : star ⁅ofReal ∘ D.base, w⁆ = ⁅ofReal ∘ D.base, star w⁆ := by
      simpa [Function.comp_def] using! D.comp_lie (ofReal ∘ D.base) w (starRingEnd ℂ)
    simp [D.mem_pMinus_iff_lie, ← bracket, mem_pPlus_iff_lie.1 hw]
  have eigen : D.ad ℂ ν * D.baseFrameᴴᵀ = a • D.baseFrameᴴᵀ := ext_col fun j ↦
    (ad_mulVec ..).trans (scalar _ (conj (D.range_baseFrame.le ⟨_, mulVec_single_one _ j⟩)))
  -- The coframe is `T̄ᵀ B`, and `ad ν` is skew for the Killing form `B`.
  calc D.coframe * D.ad ℂ ν = -((D.ad ℂ ν * D.baseFrameᴴᵀ)ᵀ * D.killing ℂ) := by
        simp [coframe, Matrix.mul_assoc, D.transpose_ad_mul_killing]
    _ = -a • D.coframe := by simp [eigen, coframe]

/-- The coframe is a left inverse of each frame `E_y`. -/
theorem coframe_mul_hodgeFrame (hy : y ∈ D.domain) : D.coframe * D.hodgeFrame y = 1 := by
  -- The coordinate `Z` of `y` lies in `𝔭⁻`, which is abelian. So the coframe kills the image of
  -- `ad Z`.
  have kills : D.coframe * D.ad ℂ (D.harishChandraCoord D.base y) = 0 := by
    simpa using coframe_mul_ad (a := 0) fun _ mem ↦ by
      simpa using (isShort_hodgeCocharacter base_mem_domain).lie_eq_zero_of_mem_tangent
        (harishChandraCoord_mem_pMinus hy base_mem_domain) mem
  rw [hodgeFrame, ← Matrix.mul_assoc, LieLattice.innerAut,
    mul_exp_eq_exp_mul (kills.trans (Matrix.zero_mul _).symm)]
  simp [coframe_mul_baseFrame]

/-- The frame `E_y` times the coframe projects onto `𝔭⁺_y`. -/
theorem isProj_hodgeFrame_mul_coframe (hy : y ∈ D.domain) :
    LinearMap.IsProj (D.pPlus y) (D.hodgeFrame y * D.coframe).mulVecLin := by
  rw [← range_hodgeFrame hy]
  exact ⟨by simp [-mulVec_mulVec], by simp [Matrix.mul_assoc, coframe_mul_hodgeFrame hy]⟩

/-- The columns of `B` lie in `𝔭⁺_y` if and only if `B` is the frame `E_y` times the matrix of their
coordinates. -/
theorem hodgeFrame_mul_eq_iff (hy : y ∈ D.domain) {d} {B : Matrix (Fin n) (Fin d) ℂ} :
    D.hodgeFrame y * (D.coframe * B) = B ↔ ∀ v, B *ᵥ v ∈ D.pPlus y := by
  simp [ext_iff_mulVec (A := _ * (_ * _)), (isProj_hodgeFrame_mul_coframe hy).mem_iff_map_id]

variable (D) in
/-- The frame bundle of the domain: the subspaces `𝔭⁺_y`, the `i`-eigenspaces of `ad y`, with their
bases and with the standard frames `E_y`. Its factor of automorphy is `automorphyFactor`. -/
def frameBundle : SubspaceFrameBundle (Fin n → ℝ) n D.dim where
  domain := D.domain
  IsFrame y B := y ∈ D.domain ∧ (D.ad ℝ y).map ofReal * of B = I • of B ∧ (of B).rank = D.dim
  frame := D.hodgeFrame
  coframe := D.coframe
  dual_mul_frame := coframe_mul_hodgeFrame
  injOn_frame x hx y hy (eq : D.hodgeFrame x = D.hodgeFrame y) :=
    (isTranslate_one hx).unique ⟨hy, by simp [← range_hodgeFrame, hx, hy, eq], hx⟩
  isFrame_iff y B := and_congr_right fun hy => by
    rw [ad_mul_eq_smul_iff, ← hodgeFrame_mul_eq_iff hy]
    exact (exists_eq_mul_iff_of_leftInverse (coframe_mul_hodgeFrame hy)).symm

/-- The frames at `y` are the matrices whose columns span `𝔭⁺_y`. -/
theorem isFrame_iff_range_eq {B : Fin n → Fin D.dim → ℂ} :
    D.frameBundle.IsFrame y B ↔ y ∈ D.domain ∧ (of B).mulVecLin.range = D.pPlus y := by
  refine and_congr_right fun hy => ?_
  -- The columns lie in `𝔭⁺_y`, and their rank is its dimension.
  have dim := finrank_pPlus hy
  rw [ad_mul_eq_smul_iff]
  refine ⟨fun ⟨mem, rank_eq⟩ => ?_, fun eq => ⟨fun v => eq.le ⟨v, rfl⟩, by rw [rank, eq, dim]⟩⟩
  exact Submodule.eq_of_le_of_finrank_eq (Set.forall_mem_range.2 mem) (rank_eq.trans dim.symm)

/-- Let `B` be a frame at `x`. Then `y = g · x` if and only if `g B` is a frame at `y`. -/
theorem isTranslate_iff_isFrame {B} (hB : D.frameBundle.IsFrame x B) :
    D.IsTranslate g x y ↔ D.frameBundle.IsFrame y (g * of B :) := by
  have range : (g * of B).mulVecLin.range = (D.pPlus x).map g.mulVecLin := by
    rw [mulVecLin_mul, LinearMap.range_comp, (isFrame_iff_range_eq.1 hB).2]
  refine .trans ?_ isFrame_iff_range_eq.symm
  exact ⟨fun h => ⟨h.1, range.trans h.2.symm⟩, fun h => ⟨h.1, h.2.symm.trans range, hB.1⟩⟩

/-- If `y = g · x`, then `g E_x` is a frame at `y`. -/
theorem IsTranslate.isFrame (h : D.IsTranslate g x y) :
    D.frameBundle.IsFrame y (g * D.hodgeFrame x :) :=
  (isTranslate_iff_isFrame (D.frameBundle.isFrame_frame h.mem_left)).1 h

/-! ### Analyticity -/

section

open scoped Matrix.Norms.Operator

/-- For a fixed matrix `g`, the function `y ↦ j(g, y)` is holomorphic and bounded. -/
theorem automorphyFactor_mem_growthLE (g : Matrix (Fin n) (Fin n) ℂ) :
    D.automorphyFactor g ∈ D.growthLE 0 :=
  comp_harishChandraCoord_mem_growthLE fun Z => analyticAt_det <| analyticAt_matrix_iff.1 <|
    analyticAt_const.matrix_mul <| analyticAt_const.matrix_mul <|
      (D.analyticAt_innerAut Z).matrix_mul analyticAt_const

/-- The function `y ↦ √k(y, y)` is continuous on the domain. -/
theorem continuousOn_kernelMetric : ContinuousOn (D.kernelMetric · : _ → ℝ) D.domain := by
  have volume : Continuous (D.frameVolume · : _ → ℝ) := by
    unfold frameVolume
    fun_prop
  exact (volume.comp (D.continuous_innerAut.matrix_mul continuous_const)).comp_continuousOn
    (D.periodDomain.analyticOnNhd_coord base_mem_domain).continuousOn

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}
  (hβ : D.IsHolomorphicMap β s)
include hβ

/-- Along a holomorphic map to the domain the frame `E_y` is analytic. -/
theorem _root_.ChartedSet.IsHolomorphicMap.analyticAt_hodgeFrame {w} (hw : w ∈ s) :
    AnalyticAt ℂ (fun w => D.hodgeFrame (β w)) w :=
  ((D.analyticAt_innerAut _).matrix_mul analyticAt_const).comp
    (analyticOnNhd_harishChandraCoord_comp base_mem_domain hβ w hw)

/-- The automorphy factor is holomorphic in both variables: `j(g(w), β(w))` is analytic in `w` if
`β` is a holomorphic map to the domain and the entries of `g` are analytic. -/
theorem _root_.ChartedSet.IsHolomorphicMap.analyticOnNhd_automorphyFactor
    {g : E → Matrix (Fin n) (Fin n) ℂ} (hg : ∀ i j, AnalyticOnNhd ℂ (fun w => g w i j) s) :
    AnalyticOnNhd ℂ (fun w => D.automorphyFactor (g w) (β w)) s := fun w hw =>
  analyticAt_det <| analyticAt_matrix_iff.1 <| analyticAt_const.matrix_mul <|
    (analyticAt_matrix_iff.2 (hg · · w hw)).matrix_mul (hβ.analyticAt_hodgeFrame hw)

end

/-! ### The cocycle -/

/-- The automorphy factor of the identity is `1` on the domain. -/
theorem automorphyFactor_one (hy : y ∈ D.domain) : D.automorphyFactor 1 y = 1 := by
  simp [automorphyFactor, coframe_mul_hodgeFrame hy]

/-- **The cocycle relation** `j(g' g, x) = j(g', g · x) j(g, x)`. -/
theorem IsTranslate.automorphyFactor_mul (h : D.IsTranslate g x y) (g' : Matrix (Fin n) (Fin n) ℂ) :
    D.automorphyFactor (g' * g) x = D.automorphyFactor g' y * D.automorphyFactor g x := by
  rw [automorphyFactor, Matrix.mul_assoc]
  exact D.frameBundle.relativeDet_mul_left h.isFrame g'

/-- The cocycle relation for real automorphisms. -/
theorem IsRealAut.automorphyFactor_mul {g g' : Matrix (Fin n) (Fin n) ℝ} (hg' : D.IsRealAut g')
    (hy : y ∈ D.domain) : D.automorphyFactor ((g * g').map ofReal) y =
      D.automorphyFactor (g.map ofReal) (g' *ᵥ y) * D.automorphyFactor (g'.map ofReal) y := by
  rw [map_ofReal_mul, (hg'.isTranslate hy).automorphyFactor_mul]

/-- If `g` takes `x` to a point of the domain, then `j(g, x) ≠ 0`. -/
theorem IsTranslate.automorphyFactor_ne_zero (h : D.IsTranslate g x y) :
    D.automorphyFactor g x ≠ 0 :=
  D.frameBundle.relativeDet_ne_zero h.isFrame

/-! ### The transformation law of the kernel -/

/-- The metric is `1` at the base point. -/
theorem kernelMetric_base : D.kernelMetric D.base = 1 := by
  simp [kernelMetric, frameVolume, hodgeFrame_base, ← coframe.eq_1, coframe_mul_baseFrame]

/-- A change `u` of the columns multiplies their volume by `|det u|`. -/
theorem frameVolume_mul_right (B : Matrix (Fin n) (Fin D.dim) ℂ) (u : Matrix _ (Fin D.dim) ℂ) :
    D.frameVolume (B * u) = D.frameVolume B * ‖u.det‖ := by
  -- The Gram matrix of `B u` is `uᴴ G u`, with the Gram matrix `G` of `B`.
  have gram : (B * u)ᴴ * D.killing ℂ * (B * u) = uᴴ * (Bᴴ * D.killing ℂ * B) * u := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [frameVolume, gram]
  simp [frameVolume, mul_left_comm √‖u.det‖, mul_assoc]

/-- A frame `B = E_y u` at `y` has the volume `√k(y, y) |det u|`. -/
theorem frameVolume_eq {B} (hB : D.frameBundle.IsFrame y B) :
    D.frameVolume (of B) = D.kernelMetric y * ‖D.frameBundle.relativeDet B‖ := by
  rw [← D.frameBundle.frame_mul_dual_mul hB]
  exact frameVolume_mul_right ..

/-- If `g` takes `x` to `y`, the frame `g E_x` has the volume `√k(y, y) |j(g, x)|`. -/
theorem IsTranslate.frameVolume_mul (h : D.IsTranslate g x y) :
    D.frameVolume (g * D.hodgeFrame x) = D.kernelMetric y * ‖D.automorphyFactor g x‖ :=
  frameVolume_eq h.isFrame

namespace IsRealAut

variable {σ : Matrix (Fin n) (Fin n) ℝ} (hσ : D.IsRealAut σ)
include hσ

/-- A real automorphism keeps the volumes of frames, as it keeps the hermitian Killing form. -/
theorem frameVolume_mul (B) : D.frameVolume (σ.map ofReal * B) = D.frameVolume B := by
  have unitary : (σ.map ofReal)ᴴ * D.killing ℂ * σ.map ofReal = D.killing ℂ := by
    rw [show (σ.map ofReal)ᴴ = (σ.map ofReal)ᵀ by ext; simp]
    exact (hσ.isHom.map ofRealHom).transpose_mul_killing_mul
      (hσ.isUnit.map ofRealHom.mapMatrix)
  conv_rhs => rw [frameVolume, ← unitary]
  simp only [frameVolume, conjTranspose_mul, Matrix.mul_assoc]

/-- **The transformation law** `√k(σ y, σ y) |j(σ, y)| = √k(y, y)` for a real automorphism `σ`. So
`|f(y)| √k(y, y)` is invariant under `σ` if `f(σ y) = j(σ, y) f(y)`. -/
theorem kernelMetric_mul_norm_automorphyFactor (hy : y ∈ D.domain) :
    D.kernelMetric (σ *ᵥ y) * ‖D.automorphyFactor (σ.map ofReal) y‖ = D.kernelMetric y := by
  rw [← (hσ.isTranslate hy).frameVolume_mul, hσ.frameVolume_mul, kernelMetric]

end IsRealAut

/-- The metric `√k(y, y)` is positive on the domain. -/
theorem kernelMetric_pos (hy : y ∈ D.domain) : 0 < D.kernelMetric y := by
  obtain ⟨H, -, rfl⟩ := (mem_domain_iff_exists_innerAut base_mem_domain).1 hy
  have law := (D.isRealAut_innerAut H).kernelMetric_mul_norm_automorphyFactor base_mem_domain
  exact pos_of_ne_zero fun zero => by simp [zero, kernelMetric_base] at law

/-! ### The factor at a fixed point -/

/-- If `g` acts on a frame `B` at `y` by the matrix `A`, then `j(g, y) = det A`. -/
theorem automorphyFactor_eq_det {B} {A : Matrix (Fin D.dim) (Fin D.dim) ℂ}
    (hB : D.frameBundle.IsFrame y B) (action : g * of B = of B * A) :
    D.automorphyFactor g y = A.det :=
  mul_right_cancel₀ (D.frameBundle.relativeDet_ne_zero hB) <|
    calc D.automorphyFactor g y * D.frameBundle.relativeDet B
      _ = D.frameBundle.relativeDet (g * of B :) := (D.frameBundle.relativeDet_mul_left hB g).symm
      _ = A.det * D.frameBundle.relativeDet B := by
        rw [action, D.frameBundle.relativeDet_mul, mul_comm]

/-- **The automorphy factor on the stabiliser of a point.** For `ξ` in the isotropy algebra
`F⁰_x = 𝔨_x ⊕ 𝔭⁺_x` the map `exp (ad ξ)` fixes `x`, and `j(exp (ad ξ), x) = exp (B(ξ, -i x) / 2)`,
where `B` is the Killing form. -/
theorem isTranslate_innerAut_self (hx : x ∈ D.domain) {ξ} (mem : ξ ∈ D.hodgeFiltration x) :
    D.IsTranslate (D.innerAut ℂ ξ) x x ∧ D.automorphyFactor (D.innerAut ℂ ξ) x =
      exp (ξ ⬝ᵥ D.killing ℂ *ᵥ hodgeCocharacter x / 2) := by
  -- The map `ad ξ` keeps `𝔭⁺_x`. So it acts on the frame `E_x` by a matrix `M`, and `exp (ad ξ)`
  -- acts by `exp M`.
  have short := isShort_hodgeCocharacter hx
  let M := D.coframe * (D.ad ℂ ξ * D.hodgeFrame x)
  have keeps : D.hodgeFrame x * M = D.ad ℂ ξ * D.hodgeFrame x :=
    (hodgeFrame_mul_eq_iff hx).2 fun v => by
      simpa [← mulVec_mulVec] using!
        short.filtrationZero_le_normalizer mem _ ((range_hodgeFrame hx).le ⟨v, rfl⟩)
  have acts : D.hodgeFrame x * NormedSpace.exp M = D.innerAut ℂ ξ * D.hodgeFrame x :=
    mul_exp_eq_exp_mul keeps
  have frame := D.frameBundle.isFrame_frame hx
  have moved : D.frameBundle.IsFrame x (D.innerAut ℂ ξ * D.hodgeFrame x :) :=
    acts ▸ D.frameBundle.isFrame_mul frame (by simp [det_exp])
  refine ⟨(isTranslate_iff_isFrame frame).2 moved, ?_⟩
  -- The trace of `M` is that of `ad ξ` after a projection onto `𝔭⁺_x`.
  rw [automorphyFactor_eq_det frame acts.symm, det_exp, trace_mul_comm, Matrix.mul_assoc,
    D.isKilling.trace_ad_mul_of_isProj short mem (isProj_hodgeFrame_mul_coframe hx)]

end HermitianDatum

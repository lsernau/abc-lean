import Lib.Complex.Curvature.Metric

/-!
# The Hodge metric of a harmonic Higgs bundle

This file proves that the Hodge metric on the base of a harmonic Higgs bundle with nilpotent Higgs
field, such as the bundle of a variation of Hodge structure, is negatively curved. The base is a
subset `O` of a complex vector space `B` of finite dimension. In orthonormal bases of the fibres,
the Higgs field at the point `s`
in the direction `v` is a matrix `θ s v`, and the Hodge metric is its Frobenius norm. Suppose that
at each point these matrices commute and are nilpotent, that `θ` is holomorphic, and that the
curvature of the bundle is `[θ*, θ] = -[θ, θ*]` (`IsNormalHiggsFrame`). Then on all complex
submanifolds the Ricci curvature of the metric is below one negative constant
(`Matrix.exists_isNegativelyCurved_smul_higgsField`).
Indeed, in the direction with Higgs field `T` it is at most `-‖[T*, T]‖² / ‖T‖²`
(`IsNormalFrame.laplacianGE_log_gramDet_of_commute`), and nilpotent matrices are uniformly far from
normal. `Lib.Hodge.Variation.Deformation` applies this to the cohomology of a family of
differentials.

Reference: Griffiths, Schmid, Locally homogeneous complex manifolds, 1969, Theorem 9.1; Sabbah,
Schnell, Degenerating complex variations of Hodge structure, 2022, §§56–57.
-/

open Filter Matrix Submodule Topology SeveralVariables
open scoped InnerProductSpace Matrix.Norms.Frobenius

attribute [local instance] LieRing.ofAssociativeRing

variable {B n : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype n] [DecidableEq n]

/-- If `T` commutes with `y`, then `⟪y, [y, [T*, T]]⟫ = ‖[T*, y]‖²`. -/
theorem Commute.inner_lie_lie {T y : Matrix n n ℂ} (commute : Commute T y) :
    ⟪y, ⁅y, ⁅Tᴴ, T⁆⁆⟫_ℂ = ⟪⁅Tᴴ, y⁆, ⁅Tᴴ, y⁆⟫_ℂ := by
  -- Use Jacobi's identity, and that the adjoint of `ad T` is `ad T*`.
  have jacobi : ⁅y, ⁅Tᴴ, T⁆⁆ = ⁅T, ⁅Tᴴ, y⁆⁆ := by
    rw [leibniz_lie, commute.symm.lie_eq, lie_zero, add_zero, ← lie_skew y, neg_lie, lie_skew]
  have adjoint (Z) : ⟪y, ⁅T, Z⁆⟫_ℂ = ⟪⁅Tᴴ, y⁆, Z⟫_ℂ := by
    simp [inner_eq_trace, Ring.lie_def, mul_assoc, trace_mul_comm T]
  rw [jacobi, adjoint]

/-- The curvature bound for the Hodge metric. Let the columns of `G` be a normal frame of a
Hermitian bundle on a disc, with the curvature `[T*, T]` at the centre. Let the endomorphisms
`y a` be holomorphic in this frame. Suppose that at the centre they commute with `T` and their span
contains `T`. Then their Gram determinant has `∂∂̄ log ≥ ‖[T*, T]‖² / ‖T‖²` at the centre, in the
viscosity sense. -/
theorem IsNormalFrame.laplacianGE_log_gramDet_of_commute {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : ℂ → Matrix n n ℂ} {T : Matrix n n ℂ} (frame : IsNormalFrame G ⁅Tᴴ, T⁆)
    {y : ι → ℂ → Matrix n n ℂ} (hy : ∀ a, AnalyticAt ℂ (fun t ↦ (G t)⁻¹ * y a t * G t) 0)
    (commute : ∀ a, Commute T (y a 0)) (mem : T ∈ span ℂ (Set.range (y · 0))) :
    LaplacianGE (fun t ↦ ENNReal.log ‖gramDet (y · t)‖ₑ) (‖⁅Tᴴ, T⁆‖ ^ 2 / ‖T‖ ^ 2) := by
  -- On an endomorphism `e` that commutes with `T` the curvature is `-‖[T*, e]‖²`.
  have curvature (e) (he : e ∈ span ℂ (Set.range (y · 0))) :
      (⟪e, -⁅Tᴴ, T⁆ * e + e * ⁅Tᴴ, T⁆⟫_ℂ).re = ‖⁅Tᴴ, e⁆‖ ^ 2 := by
    have commute : Commute T e := .span_right (Set.forall_mem_range.2 commute) e he
    rw [neg_mul, neg_add_eq_sub, ← Ring.lie_def, commute.inner_lie_lie]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← curvature T mem]
  exact frame.laplacianGE_log_gramDet frame.inv hy
    (fun e he ↦ (sq_nonneg _).trans_eq (curvature e he).symm) mem

/-- A normal frame at `s`: a holomorphic frame of a Higgs bundle that is orthonormal to first order
at `s`, as geodesic coordinates are, in which the Higgs field `θ` is holomorphic and the curvature
at `s` is `[θ*, θ]`. The frame at `t` consists of the columns of `g t`, written in orthonormal
coordinates of the fibre that need not be continuous in `t`. -/
structure IsNormalHiggsFrame (θ : B → B →ₗ[ℂ] Matrix n n ℂ) (s : B) (g : B → Matrix n n ℂ) :
    Prop where
  /-- The frame is orthonormal at `s`. -/
  orthonormal : g s = 1
  /-- The Gram matrix at `t = s + v` is `1 - [T*, T] - ‖v‖² r(t)`, where `T` is the Higgs field of
  `v` at `s` and `r` tends to zero at `s`. -/
  gram : ∃ r : B → Matrix n n ℂ, ContinuousAt r s ∧ r s = 0 ∧
    ∀ᶠ t in 𝓝 s, (g t)ᴴ * g t = 1 - ⁅(θ s (t - s))ᴴ, θ s (t - s)⁆ - ‖t - s‖ ^ 2 • r t
  /-- The matrix of the Higgs field in the frame is holomorphic at `s`. -/
  analyticAt (v : B) : AnalyticAt ℂ (fun x : B × B ↦ (g x.1)⁻¹ * θ x.1 x.2 * g x.1) (s, v)

variable [FiniteDimensional ℂ B]

/-- A normal frame of a Higgs bundle is normal on each holomorphic disc through its centre, with the
curvature `[T*, T]`, where `T` is the Higgs field of the velocity. -/
theorem IsNormalHiggsFrame.isNormalFrame {θ : B → B →ₗ[ℂ] Matrix n n ℂ} {g} {γ : ℂ → B}
    (h : IsNormalHiggsFrame θ (γ 0) g) (hγ : AnalyticAt ℂ γ 0) :
    IsNormalFrame (g ∘ γ) ⁅(θ (γ 0) (deriv γ 0))ᴴ, θ (γ 0) (deriv γ 0)⁆ := by
  -- As `γ z - γ 0 = z • v z` for the slope `v`, the factor `|z|²` comes out of both terms.
  obtain ⟨r, hr, zero, gram⟩ := h.gram
  let v := dslope γ 0
  let T (z) := θ (γ 0) (v z)
  have hv : ContinuousAt v 0 := (hγ.dslope 0).continuousAt
  have hT : ContinuousAt T 0 := (θ _).continuous_of_finiteDimensional.continuousAt.comp hv
  let k (z) := ⁅(T z)ᴴ, T z⁆ + ‖v z‖ ^ 2 • r (γ z)
  have hk : ContinuousAt k 0 := ((hT.star.mul hT).sub (hT.mul hT.star)).add
    ((hv.norm.pow 2).smul (hr.comp hγ.continuousAt))
  refine ⟨h.orthonormal, hk, by simp [k, T, v, zero], ?_⟩
  filter_upwards [hγ.continuousAt.eventually gram] with z gram
  -- Use `[(z T)*, z T] = |z|² [T*, T]` and `‖z • v‖² = |z|² ‖v‖²`.
  simp [gram, k, T, v, ← sub_smul_dslope γ 0 z, -map_sub, Ring.lie_def, smul_smul, smul_sub,
    sub_sub, norm_smul, mul_pow, Complex.conj_mul', Complex.mul_conj', ← Complex.coe_smul]

/-- The Hodge metric is continuous at a point with a normal frame: the Frobenius inner product of
`θ t v` and `θ t w` is continuous in `(t, v, w)` at `t = s`. -/
theorem IsNormalHiggsFrame.continuousAt_inner {θ : B → B →ₗ[ℂ] Matrix n n ℂ} {s : B} {g}
    (h : IsNormalHiggsFrame θ s g) (v w : B) :
    ContinuousAt (fun (t, v, w) ↦ ⟪θ t v, θ t w⟫_ℂ) (s, v, w) := by
  -- Write it with the Gram matrix `M` of the frame and the matrix `Θ` of `θ` in the frame.
  let M (t) := (g t)ᴴ * g t
  let Θ (x : B × B) := (g x.1)⁻¹ * θ x.1 x.2 * g x.1
  have cancel (t v w) (ne : (g t).det ≠ 0) :
      ⟪Θ (t, v), M t * Θ (t, w) * (M t)⁻¹⟫_ℂ = ⟪θ t v, θ t w⟫_ℂ := by
    -- In the trace of the product all factors `g` and `g*` cancel.
    simp [M, Θ, inner_eq_trace, Matrix.mul_inv_rev, conjTranspose_nonsing_inv, mul_assoc, ne,
      trace_mul_comm (g t)ᴴ]
  have metric : ContinuousAt M s := by
    -- Each term of the expansion of `M` is continuous at `s`.
    obtain ⟨r, hr, -, gram⟩ := h.gram
    have hθ := (θ s).continuous_of_finiteDimensional
    refine .congr ?_ (.symm gram)
    simp only [Ring.lie_def, ← star_eq_conjTranspose]
    fun_prop
  obtain ⟨unit, inverse⟩ := metric.matrix_inv (by simp [M, h.orthonormal])
  replace unit : ∀ᶠ t in 𝓝 s, (g t).det ≠ 0 := by simpa [M] using unit
  have hΘ (v) : ContinuousAt Θ (s, v) := (h.analyticAt v).continuousAt
  have continuous :
      ContinuousAt (fun (t, v, w) ↦ ⟪Θ (t, v), M t * Θ (t, w) * (M t)⁻¹⟫_ℂ) (s, v, w) :=
    .inner (by fun_prop) (.mul (by fun_prop) inverse.fst')
  exact continuous.congr ((continuousAt_fst.eventually unit).mono fun _ ↦ cancel _ _ _)

/-- **The Hodge metric is negatively curved.** Let `B` have finite dimension. Suppose that at each
point of `O` the matrices `θ s v` commute and are nilpotent, and that there is a normal frame
(`IsNormalHiggsFrame`). Then the Frobenius norm of `θ`, suitably scaled, is a pseudometric on `O`
whose Ricci curvature on all complex submanifolds is at most `-1`. -/
theorem Matrix.exists_isNegativelyCurved_smul_higgsField {θ : B → B →ₗ[ℂ] Matrix n n ℂ} {O : Set B}
    (commute : ∀ s ∈ O, ∀ v w, Commute (θ s v) (θ s w))
    (nilpotent : ∀ s ∈ O, ∀ v, IsNilpotent (θ s v))
    (frame : ∀ s ∈ O, ∃ g, IsNormalHiggsFrame θ s g) :
    ∃ c : ℂ, c ≠ 0 ∧ IsNegativelyCurved (c • θ) O := by
  -- Nilpotent matrices have `‖[T*, T]‖ / ‖T‖ ≥ κ ‖T‖`. Scale the vector fields by `κ`.
  obtain ⟨κ, κ_pos, far_from_normal⟩ := exists_norm_le_norm_lie_of_isNilpotent n
  choose g hg using frame
  let c : ℂ := κ
  have ne : c ≠ 0 := Complex.ofReal_ne_zero.2 κ_pos.ne'
  refine ⟨c, ne, fun s hs v w ↦ ?continuous, fun {ι _ _ γ ξ} hγ hs hξ tangent ↦ ?curvature⟩
  case continuous =>
    -- Scaling multiplies the inner product by the constant `|c|²`.
    simpa only [Pi.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right] using
      (((hg s hs).continuousAt_inner v w).const_mul _).const_mul c
  case curvature =>
    -- The Higgs fields `y a` of the scaled vector fields are holomorphic in the frame, and their
    -- span contains the Higgs field `T` of the velocity.
    have h := hg _ hs
    let T := θ (γ 0) (deriv γ 0)
    let y (a : ι) (t : ℂ) := θ (γ t) (c • ξ a t)
    have mem : T ∈ span ℂ (Set.range (y · 0)) := (smul_mem_iff _ ne).1 <| by
      simpa [y, ← Set.range_comp'] using apply_mem_span_image_of_mem_span (c • θ (γ 0)) tangent
    have bound : LaplacianGE (fun t ↦ ENNReal.log ‖gramDet (y · t)‖ₑ) (‖⁅Tᴴ, T⁆‖ ^ 2 / ‖T‖ ^ 2) :=
      (h.isNormalFrame hγ).laplacianGE_log_gramDet_of_commute
        (fun a ↦ (h.analyticAt _).comp (f := fun t ↦ (γ t, c • ξ a t)) (by fun_prop))
        (fun _ ↦ commute _ hs ..) mem
    -- The bound is at least `‖κ T‖²`, the squared speed in the scaled metric.
    have speed : (κ * ‖T‖) ^ 2 ≤ ‖⁅Tᴴ, T⁆‖ ^ 2 / ‖T‖ ^ 2 := by
      grw [far_from_normal T (nilpotent _ hs _), div_pow]
    simpa [y, T, c, norm_smul, abs_of_pos κ_pos, -Complex.coe_smul] using bound.mono speed

import Lib.Khovanskii.Poly
import Lib.Khovanskii.Regular

/-!
# Vector fields along the curves of a system of equations

This file provides the means to move along the solution curves of a system `Φ : E → W` with one
equation fewer than variables, as Khovanskii's form of Rolle's theorem requires. Let `𝒢` be a family
of real functions on the real vector space `E`. Suppose that the tangent spaces of the fibres of `Φ`
are the kernels of linear maps that are polynomial in `𝒢` (`HasPolyFibers`). Then there is a vector
field, polynomial in `𝒢`, that is tangent to the fibres and nonzero at their regular points
(`HasPolyFibers.exists_isTangentField`): the cross product of the equations of the tangent line. A
bounded `C¹` field has integral curves for all times (`ContDiff.exists_isIntegralCurve`). Such a
curve leaves every compact set on which some function increases along the field. If the field spans
the tangent lines of the fibres where it is not zero (`IsTangentField`), almost every level of a
function `g` cuts the curve in regular solutions of the system `(Φ, g)`
(`IsTangentField.ae_forall_mem_regularFiber`). The results are used in `Lib.Khovanskii.Rolle` and
`New.Shimura.ZilberPink.Counting.SubspaceApproximation`.

Reference: Khovanskii, Fewnomials, 1991, Chapter III.
-/

open Set Function Module Filter Topology MeasureTheory Khovanskii

variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {v : E → E} {Φ : E → W}

/-! ### Integral curves -/

open scoped Manifold in
/-- A bounded `C¹` vector field on a finite-dimensional space has, through each point, an integral
curve that is defined for all times. -/
theorem ContDiff.exists_isIntegralCurve [FiniteDimensional ℝ E] (hv : ContDiff ℝ 1 v) {M : ℝ}
    (bound : ∀ x, ‖v x‖ ≤ M) (p : E) : ∃ γ, γ 0 = p ∧ IsIntegralCurve γ fun _ => v := by
  -- On each ball of radius `M` the field is Lipschitz, so there are curves for the time one.
  lift M to NNReal using (norm_nonneg _).trans (bound p)
  have short (p : E) : ∃ γ, γ 0 = p ∧ IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ v (Ioo (-1) 1) := by
    obtain ⟨L, lipschitz⟩ := hv.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall p M) (isCompact_closedBall p M)
    have picard : IsPicardLindelof (fun _ => v) (tmin := -1) (tmax := 1) ⟨0, by simp⟩ p M 0 M L :=
      .of_time_independent (fun x _ => bound x) lipschitz (by simp)
    obtain ⟨γ, zero, hγ⟩ := picard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨γ, zero, fun t ht => ((hγ t (Ioo_subset_Icc_self ht)).mono
      Ioo_subset_Icc_self).hasFDerivWithinAt.hasMFDerivWithinAt⟩
  obtain ⟨γ, zero, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn
    (contMDiff_vectorSpace_iff_contDiff.2 hv) one_pos short p
  exact ⟨γ, zero, fun t => (hγ t).hasFDerivAt⟩

namespace IsIntegralCurve

variable {γ γ' : ℝ → E} (hγ : IsIntegralCurve γ fun _ => v)
include hγ

open scoped Manifold in
/-- Two integral curves of a `C¹` vector field that meet differ by a shift in time. -/
theorem add_eq_add (hγ' : IsIntegralCurve γ' fun _ => v) (hv : ContDiff ℝ 1 v) {a b : ℝ}
    (meet : γ a = γ' b) (t : ℝ) : γ (t + a) = γ' (t + b) :=
  congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (I := 𝓘(ℝ, E)) (t₀ := 0)
    (contMDiff_vectorSpace_iff_contDiff.2 hv) (fun s => (hγ.comp_add a s).hasFDerivAt.hasMFDerivAt)
    (fun s => (hγ'.comp_add b s).hasFDerivAt.hasMFDerivAt) (by simpa)) t

/-- Along an integral curve of `v`, the derivative of `g` is its derivative in the direction `v`. -/
theorem hasDerivAt_comp {g : E → V} (hg : Differentiable ℝ g) (t : ℝ) :
    HasDerivAt (fun t => g (γ t)) (fderiv ℝ g (γ t) (v (γ t))) t :=
  (hg _).hasFDerivAt.comp_hasDerivAt t (hγ t)

/-- Let `v` be continuous, and let a `C¹` function have positive derivative in the direction `v` on
a compact set `C`. Then no integral curve is contained in `C`. -/
theorem exists_notMem_of_isCompact {C : Set E} {f : E → ℝ} (hv : Continuous v)
    (hf : ContDiff ℝ 1 f) (hC : IsCompact C) (moves : ∀ x ∈ C, 0 < fderiv ℝ f x (v x)) :
    ∃ t, γ t ∉ C := by
  -- On `C` the function is at most `B`, and its speed is at least `c > 0`.
  by_contra! mem
  obtain ⟨c, hc, fast⟩ := hC.exists_forall_le'
    ((hf.continuous_fderiv one_ne_zero).clm_apply hv).continuousOn moves
  obtain ⟨B, bound⟩ := hC.bddAbove_image hf.continuous.continuousOn
  -- After a long time `T` it would exceed `B`.
  obtain ⟨T, hT, long⟩ := exists_pos_lt_mul hc (B - f (γ 0))
  have deriv := hγ.hasDerivAt_comp hf.differentiable_one
  have growth : c * (T - 0) ≤ f (γ T) - f (γ 0) := mul_sub_le_image_sub_of_le_deriv
    (fun t => (deriv t).differentiableAt) (fun t => (deriv t).deriv ▸ fast _ (mem t)) hT.le
  linarith [bound (mem_image_of_mem f (mem T))]

end IsIntegralCurve

namespace Khovanskii

/-! ### Fields along the fibres -/

/-- Wherever the vector field `v` is not zero, the fibre of `Φ` is a regular curve and `v` spans its
tangent line. Formally, every linear form `m` with `m (v x) ≠ 0` makes `(dΦ, m)` an isomorphism at
`x`. -/
def IsTangentField (Φ : E → W) (v : E → E) : Prop :=
  ∀ x (m : E →L[ℝ] ℝ), m (v x) ≠ 0 → Bijective ((fderiv ℝ Φ x).prod m)

theorem IsTangentField.smul (hv : IsTangentField Φ v) (c : E → ℝ) :
    IsTangentField Φ fun x => c x • v x :=
  fun x m ne_zero => hv x m fun zero => ne_zero (by simp [zero])

/-- **Almost every level cuts a curve in regular solutions.** Let `γ` be an integral curve of a
tangent field of the fibres of `Φ`, and `g` a differentiable function. For almost every `η`, the
points of `γ` at which `g = η` are regular solutions of the system `Φ = Φ (γ 0)`, `g = η`. -/
theorem IsTangentField.ae_forall_mem_regularFiber {γ : ℝ → E} {g : E → ℝ} (hv : IsTangentField Φ v)
    (hγ : IsIntegralCurve γ fun _ => v) (hΦ : Differentiable ℝ Φ) (hg : Differentiable ℝ g) :
    ∀ᵐ η, ∀ t, g (γ t) = η → γ t ∈ regularFiber (fun x => (Φ x, g x)) (Φ (γ 0), η) := by
  -- The curve stays in one fibre: `dΦ v = 0`, since no form `l ∘ dΦ` completes `dΦ`.
  have tangent (x) : fderiv ℝ Φ x (v x) = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => by_contra fun ne => ?_
    obtain ⟨ξ, hξ⟩ := (hv x (l ∘L fderiv ℝ Φ x) ne).surjective (0, 1)
    obtain ⟨zero, one⟩ : fderiv ℝ Φ x ξ = 0 ∧ l (fderiv ℝ Φ x ξ) = 1 := Prod.mk.inj hξ
    simp [zero] at one
  have rests (t) : HasDerivAt (fun t => Φ (γ t)) 0 t := tangent _ ▸ hγ.hasDerivAt_comp hΦ t
  have fibre (t) : Φ (γ t) = Φ (γ 0) :=
    is_const_of_deriv_eq_zero (fun s => (rests s).differentiableAt) (fun s => (rests s).deriv) t 0
  -- By Sard's theorem on the line, almost every `η` is a regular value of `g ∘ γ`. So `dg v ≠ 0`
  -- where `g = η`, and `dg` completes `dΦ`.
  have speed := hγ.hasDerivAt_comp hg
  filter_upwards [ae_forall_bijective_fderiv volume (fun t => (speed t).differentiableAt) rfl]
    with η regular t level
  have moves : fderiv ℝ g (γ t) (v (γ t)) ≠ 0 := by
    simpa [(speed t).hasFDerivAt.fderiv] using (regular t level).injective.ne one_ne_zero
  refine ⟨Prod.ext (fibre t) level, ?_⟩
  rw [(hΦ _).fderiv_prodMk (hg _)]
  exact hv _ _ moves

/-- The fibres of the `C¹` map `Φ` have polynomial tangent spaces: the kernel of `dΦ` at `x` is the
kernel of a linear map `L x` that is a polynomial of degree at most `d` in the members of `𝒢` and
the coordinates of `x`. The map `Φ` need not be polynomial: for `Φ (a, u) = exp (-a) u` one can take
`L = du - u da`. -/
structure HasPolyFibers (𝒢 : FunctionFamily E) (d : ℕ) (Φ : E → W) : Prop where
  contDiff : ContDiff ℝ 1 Φ
  /-- The kernel of `dΦ` is everywhere that of a linear map polynomial in `𝒢`. -/
  exists_isPoly :
    ∃ L : E → E →L[ℝ] W, IsPoly 𝒢 d L ∧ ∀ x ξ, L x ξ = 0 ↔ fderiv ℝ Φ x ξ = 0

variable {𝒢 : FunctionFamily E} {d e : ℕ}

theorem HasPolyFibers.differentiable (hΦ : HasPolyFibers 𝒢 d Φ) : Differentiable ℝ Φ :=
  hΦ.contDiff.differentiable_one

theorem HasPolyFibers.mono (hΦ : HasPolyFibers 𝒢 d Φ) (hde : d ≤ e) : HasPolyFibers 𝒢 e Φ :=
  ⟨hΦ.contDiff, hΦ.exists_isPoly.imp fun _ hL => ⟨hL.1.mono hde, hL.2⟩⟩

theorem HasPolyFibers.comap (hΦ : HasPolyFibers 𝒢 d Φ) (π : V →L[ℝ] E) :
    HasPolyFibers (comap π 𝒢) d fun x => Φ (π x) := by
  obtain ⟨L, hL, ker⟩ := hΦ.exists_isPoly
  refine ⟨hΦ.1.comp π.contDiff, fun x => L (π x) ∘L π,
    (hL.comap π).map (π.precomp W).toLinearMap, fun x ξ => ?_⟩
  rw [fderiv_fun_comp x (hΦ.differentiable _) π.differentiableAt, π.fderiv]
  exact ker ..

/-- If the fibres of `Φ` and of `Ψ` have polynomial tangent spaces, so do those of `(Φ, Ψ)`, with
the same degree. -/
theorem HasPolyFibers.prodMk {Ψ : E → V} (hΦ : HasPolyFibers 𝒢 d Φ) (hΨ : HasPolyFibers 𝒢 d Ψ) :
    HasPolyFibers 𝒢 d fun x => (Φ x, Ψ x) := by
  obtain ⟨L, hL, ker_L⟩ := hΦ.exists_isPoly
  obtain ⟨M, hM, ker_M⟩ := hΨ.exists_isPoly
  refine ⟨hΦ.1.prodMk hΨ.1, fun x => (L x).prod (M x),
    (hL.prodMk hM).map (ContinuousLinearMap.prodₗ ℝ).toLinearMap, fun x ξ => ?_⟩
  simp [(hΦ.differentiable x).fderiv_prodMk (hΨ.differentiable x), ker_L, ker_M]

variable [FiniteDimensional ℝ E]

/-- If `𝒢` is a Noetherian chain, the fibres of a map whose derivative is polynomial in `𝒢` have
polynomial tangent spaces. -/
theorem HasPolyDeriv.hasPolyFibers (hΦ : HasPolyDeriv 𝒢 d Φ) (h𝒢 : IsNoetherianChain 𝒢 e) :
    HasPolyFibers 𝒢 d Φ :=
  ⟨hΦ.contDiff h𝒢, _, hΦ.2, fun _ _ => Iff.rfl⟩

/-- Let `Φ` have one equation fewer than variables, and let its fibres have polynomial tangent
spaces of degree at most `d`. Then they have a tangent field `v` that is a polynomial of degree at
most `d dim E` in `𝒢` and does not vanish at regular points: `m (v x) ≠ 0` whenever `(dΦ, m)` is an
isomorphism at `x`. -/
theorem HasPolyFibers.exists_isTangentField [FiniteDimensional ℝ W] (hΦ : HasPolyFibers 𝒢 d Φ)
    (dim : finrank ℝ E = finrank ℝ W + 1) : ∃ v, IsPoly 𝒢 (finrank ℝ E * d) v ∧ IsTangentField Φ v ∧
      ∀ x (m : E →L[ℝ] ℝ), Bijective ((fderiv ℝ Φ x).prod m) → m (v x) ≠ 0 := by
  -- Let `L x` be a polynomial map with the kernel of `dΦ`. The determinant of `T = (m, L x)` in
  -- bases `b` and `w` is linear in the form `m`, so it is the value of `m` at a vector `v x`.
  obtain ⟨L, hL, ker⟩ := hΦ.exists_isPoly
  let b := finBasisOfFinrankEq ℝ E dim
  let w := finBasis ℝ W
  let T (m : Dual ℝ E) (x) := m.vecCons (w.equivFun.toLinearMap ∘ₗ (L x).toLinearMap)
  let Δ (m x) := ((T m x).toMatrix b (Pi.basisFun ℝ _)).det
  let v (x) := ∑ j, Δ (b.coord j) x • b j
  have value (m : Dual ℝ E) (x) : m (v x) = Δ m x := by
    -- Expand both sides along the row `m`.
    simp [v, Δ, T, Matrix.det_succ_row_zero, Matrix.submatrix, LinearMap.toMatrix_apply,
      Finsupp.single_apply, mul_right_comm]
  have poly (m) : IsPoly 𝒢 ((finrank ℝ W + 1) * d) (Δ m) := .det <| by
    simpa [isPolyIn_matrix_iff, Fin.forall_fin_succ, T, LinearMap.toMatrix_apply, IsPolyIn.const]
      using fun i k => (isPolyIn_clm_iff.1 hL (b k)).map (w.coord i)
  have regular_iff (x : E) (m : E →L[ℝ] ℝ) : m (v x) ≠ 0 ↔ Bijective ((fderiv ℝ Φ x).prod m) :=
    calc m.toLinearMap (v x) ≠ 0 ↔ ∀ ξ, T m x ξ = 0 → ξ = 0 := by
          rw [value, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff, b.equivFun.surjective.exists]
          simp [not_imp_not, LinearMap.toMatrix_mulVec_repr]
      _ ↔ Bijective ((fderiv ℝ Φ x).prod m) := by
          -- The two maps have the same kernel, and the system is square.
          simp [T, bijective_iff_map_eq_zero (W := W × ℝ) (by simpa using dim), ker, imp.swap]
  exact ⟨v, dim ▸ .sum fun j _ => (poly _).map (.toSpanSingleton ℝ E (b j)),
    fun x m => (regular_iff x m).1, fun x m => (regular_iff x m).2⟩

end Khovanskii


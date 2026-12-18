import Lib.Automorphic.Model
import Lib.Hermitian.Cusp.TranslateSize

/-!
# Immersions and nonzero Wronskians

This file proves the Wronskian criterion for an immersion of a hermitian symmetric domain, of
dimension `N`, in projective space. It serves to choose local coordinates among the ratios of the
coordinates of a projective embedding. The *Wronskian* of `N + 1` functions is the determinant of
their values and first partial derivatives in a chart. Where it and the first function are nonzero,
the ratios of the others to the first are local coordinates, by the inverse function theorem (not
applied in this file); this open set is their *étale locus*.

A map to projective space is an immersion exactly where some `N + 1` of its coordinates have a
nonzero Wronskian (`Chart.isProjectiveImmersionAt_iff`). This applies at every point to a *model*, a
projective embedding of an arithmetic quotient (`Model.exists_wronskian_ne_zero`). It is used to
isolate a point in its orbit in `Lib.Automorphic.Wronskian.Division` and, in
`New.Shimura.SmallForms.Model.Existence`, to build the étale charts that `New.Period.IntegralModel`
works on.
-/

open Matrix MvPolynomial Filter Topology Complex

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {κ : Type} (c : D.Chart) {θ : (Fin n → ℝ) → κ → ℂ}
  {y : Fin n → ℝ}

/-- Functions whose Wronskian is nonzero at a point of the domain do not vanish identically. -/
theorem Chart.restrict_ne_zero {f} (hy : y ∈ D.domain) (ne : c.wronskian f y ≠ 0) (i) :
    D.restrict (f i) ≠ 0 := fun zero =>
  have eq : Set.EqOn (f i) 0 D.domain := fun x hx => congrFun zero ⟨x, hx⟩
  ne <| det_eq_zero_of_row_eq_zero i <| Fin.cases (eq hy) fun p =>
    (c.partialDeriv_congr eq hy p).trans (by simp [partialDeriv])

/-- A family of holomorphic functions is an immersion into projective space at a point if and only
if some `N + 1` of its members have a nonzero Wronskian there. -/
theorem Chart.isProjectiveImmersionAt_iff [Fintype κ] (hθ : ∀ i, D.IsHolomorphic (θ · i))
    (hy : y ∈ D.domain) :
    IsProjectiveImmersionAt (θ ∘ c.point) (c.coord y) ↔
      ∃ J : Fin (D.dim + 1) → κ, c.wronskian (fun l y => θ y (J l)) y ≠ 0 := by
  -- The matrix `M` of first jets maps `(a, v)` to `a g + dg v`, where `g` is the family in the
  -- chart.
  let M := of fun i => c.firstJet (θ · i) y
  set g := θ ∘ c.point
  have analytic : AnalyticAt ℂ g (c.coord y) :=
    c.isHolomorphicMap_point.analyticOnNhd_pi hθ _ (c.coord_mem hy)
  have jets (a v) : M *ᵥ Fin.cons a v = a • g (c.coord y) + fderiv ℂ g (c.coord y) v := by
    ext i
    rw [fderiv_pi (differentiableAt_pi.1 analytic.differentiableAt), pi_eq_sum_univ' v]
    simp [M, g, firstJet, partialDeriv, mulVec, dotProduct, Fin.sum_univ_succ, c.point_coord hy,
      mul_comm, Function.comp_def, Pi.single_apply]
  -- So the family is an immersion if and only if `M` is injective.
  have immersion : IsProjectiveImmersionAt g (c.coord y) ↔ Function.Injective M.mulVec := by
    rw [analytic.isProjectiveImmersionAt_iff, ← coe_mulVecLin, injective_iff_map_eq_zero,
      Fin.forall_fin_succ_pi]
    simp only [mulVecLin_apply, jets, ← cons_eq_zero_iff, vecCons]
  -- This says that its columns are independent, and the Wronskians are its maximal minors.
  rw [immersion, mulVec_injective_iff, linearIndependent_iff_exists_det_ne_zero]
  refine exists_congr fun J => ?_
  rw [← det_transpose]
  rfl

namespace Model

variable (P : D.Model) (c : D.Chart)

/-- At each point of the domain some `N + 1` coordinates of a model have a nonzero Wronskian. -/
theorem exists_wronskian_ne_zero {y : Fin n → ℝ} (hy : y ∈ D.domain) :
    ∃ J : Fin (D.dim + 1) → P.κ, c.wronskian (fun l y => P.θ y (J l)) y ≠ 0 :=
  (c.isProjectiveImmersionAt_iff P.isLocalEmbedding.isHolomorphic hy).1 <|
    P.isLocalEmbedding.isProjectiveImmersionAt c.toChart subset_rfl (c.coord_mem hy)

/-- The cone over the image of a model is the image of a connected open set of dimension `N + 1`
under an analytic immersion. -/
theorem isImmersed_cone : P.cone.IsImmersed (D.dim + 1) :=
  D.fixedChart.isImmersed_coneOver base_mem_domain
    fun _ ↦ P.isLocalEmbedding.isProjectiveImmersionAt _ subset_rfl

end Model

end HermitianDatum

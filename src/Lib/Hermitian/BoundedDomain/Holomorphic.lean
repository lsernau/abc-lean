import Lib.Analysis.Normed.Auerbach
import Lib.Complex.Holomorphic.QParam
import Lib.Hermitian.BoundedDomain.Cayley
import Lib.Lie.ShortGrading.PeriodDomain
import Lib.LinearAlgebra.Rank.Factorization

/-!
# Holomorphic maps to a hermitian symmetric domain

This file sets up the complex analysis on the domain of `D : HermitianDatum n`, a subset of the real
Lie algebra `𝔤_ℝ = ℝⁿ`. Write `𝔭⁺_y`, `𝔭⁻_y` for the eigenspaces of `ad y` for `i`, `-i`. The
Harish-Chandra coordinate centred at `y` maps the domain onto the open unit ball of `𝔭⁻_y` for the
spectral norm (the largest eigenvalue of `ad (Re Z)`); a *chart* is the coordinate at the base
point, written in a basis. An Auerbach basis gives a chart whose image lies between two polydiscs
with radii that depend on the dimension alone (`Chart.exists_spectralNorm_mem_Icc`). Derivatives
and Wronskians of automorphic forms are taken in one such chart (`fixedChart`).

The Harish-Chandra coordinates make the domain a period domain (`periodDomain`), so the one at any
centre suffices to test whether a map `β` to the domain is holomorphic. The file obtains the
Cauchy–Riemann equations (`cauchyRiemann`), contractibility of the domain, charts of its *slices*
(the weakly special subdomains `D.slice U y`, linear in the coordinate), the Schwarz–Pick lemma
(`schwarz_pick`) and extension over a puncture (`exists_extendsOverPuncture`). The files on moderate
functions, slices and Siegel space build on these facts.

Reference: Viviani, A tour on Hermitian symmetric manifolds, 2013, Thm 2.25.
-/

open Matrix Complex Topology Set ChartedSet

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {U : Submodule ℚ (Fin n → ℚ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}

/-! ### The period domain -/

section PeriodDomain

open Cocharacter Submodule

variable (D) in
/-- The complex Lie algebra `𝔤 ⊗ ℂ` together with the standard basis of the Lie lattice `𝔤 = ℤⁿ` of
the datum, which defines its rational subspaces. -/
abbrev lieBasis : LieBasis where
  ι := Fin n
  lie := mulVecBilin ℂ ℂ ∘ₗ D.ad ℂ
  lie_self a := lie_self a
  leibniz := leibniz_lie
  comp_lie φ a b := D.comp_lie a b φ.toRingHom

/-- The complex span of a rational subspace `U` is a subalgebra if and only if `U` is one. -/
theorem isSubalgebra_complexSpan_iff : U.complexSpan.IsSubalgebra ↔ U.IsSubalgebra := by
  refine ⟨fun hU a ha b hb => ?_, (·.piBaseChange ℂ)⟩
  rw [← algebraMap_comp_mem_piBaseChange_iff (L := ℂ)] at ha hb ⊢
  exact D.comp_lie a b (algebraMap ℚ ℂ) ▸ hU _ ha _ hb

variable (D) in
/-- The hermitian domain with its Hodge cocharacters `-i y` is a period domain. The charts are the
Harish-Chandra embeddings onto the unit balls of the `𝔭⁻_y`, and their inverses are the Cayley
transforms. -/
abbrev periodDomain : PeriodDomain D.lieBasis D.domain where
  μ := hodgeCocharacter
  nonempty := ⟨_, base_mem_domain⟩
  isTransversal ho hp := isTransversal_hodgeCocharacter hp ho
  analyticOnNhd_μ y _ := hodgeCocharacter.analyticAt y
  norm := D.spectralNorm
  image_coord := image_harishChandraCoord
  exists_leftInvOn hy := ⟨_, forall_mem_image.2 fun _ hx => analyticAt_cayley hx hy,
    fun _ hx => cayley_harishChandraCoord hx hy⟩
  sub_mem (hU : IsStableAt D.domain hodgeCocharacter _ _) hp mem := hodgeCocharacter_sub_mem_iff.2
    (IsNormalisedSubalgebra.mem_slice_of_harishChandraCoord_mem
      ⟨hU.mem, isSubalgebra_complexSpan_iff.1 hU.isSubalgebra,
        hodgeCocharacter_lie_mem_iff.1 hU.lie_mem⟩ hp mem).2

/-- A rational subalgebra `U` is stable at `y` in the period domain (`U ⊗ ℂ` is stable under `ad μ`,
`μ = -i y`) if and only if it is normalised by `y` in the datum (`U ⊗ ℝ` is stable under `ad y`). -/
theorem isNormalisedSubalgebra_periodDomain_iff :
    D.periodDomain.IsStable U y ↔ D.IsNormalisedSubalgebra U y :=
  show IsStableAt D.domain hodgeCocharacter U.complexSpan y ↔ _ from
  ⟨fun ⟨mem, closed, lie_mem⟩ =>
    ⟨mem, isSubalgebra_complexSpan_iff.1 closed, hodgeCocharacter_lie_mem_iff.1 lie_mem⟩,
    fun ⟨mem, closed, lie_mem⟩ =>
    ⟨mem, isSubalgebra_complexSpan_iff.2 closed, hodgeCocharacter_lie_mem_iff.2 lie_mem⟩⟩

/-- The slices of the period domain are those of the hermitian domain. -/
theorem slice_periodDomain : D.periodDomain.slice U y = D.slice U y :=
  Set.ext fun _ => and_congr_right' hodgeCocharacter_sub_mem_iff

variable (D U) in
/-- The common complex dimension of the slices `X_U(y)` at the points `y` that normalise `U`. -/
abbrev sliceDim : ℕ := D.periodDomain.sliceDim U

/-- If the subalgebra `U` is normalised by `y`, its slices have the dimension of `U_ℂ ∩ 𝔭⁻_y`. -/
theorem IsNormalisedSubalgebra.sliceDim_eq (hU : D.IsNormalisedSubalgebra U y) :
    D.sliceDim U = Module.finrank ℂ ↥(U.complexSpan ⊓ D.pMinus y) :=
  (isNormalisedSubalgebra_periodDomain_iff.2 hU).sliceDim_eq

end PeriodDomain

instance : HasGlobalChart D.domain D.harishChandraCoord := D.periodDomain.hasGlobalChart

/-- Along a holomorphic map to the domain, the Harish-Chandra coordinate centred at any point `y` is
complex analytic. -/
theorem analyticOnNhd_harishChandraCoord_comp (hy : y ∈ D.domain) (hβ : D.IsHolomorphicMap β s) :
    AnalyticOnNhd ℂ (D.harishChandraCoord y ∘ β) s :=
  (D.periodDomain.isHolomorphic_coord hy).analyticOnNhd_comp hβ

end HermitianDatum

namespace ChartedSet.IsHolomorphicMap

open HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}

/-! ### The Cauchy–Riemann equations and operations on holomorphic maps -/

/-- **The Cauchy–Riemann equations**: a holomorphic map `β` to the domain satisfies
`dβ (i w) = -[β z, dβ w]` at `z`. So the complex structure on the tangent space at `x` is
`-ad x`. -/
theorem cauchyRiemann (hβ : D.IsHolomorphicMap β s) (z : E) (hz : z ∈ s) (w : E) :
    fderiv ℝ β z (I • w) = -⁅β z, fderiv ℝ β z w⁆ := by
  -- Let `μ = -i β`, and let `Z` be the coordinate centred at `β z`. The section `f = μ - (μ z + Z)`
  -- of `𝔭⁺` vanishes at `z`, so the derivative of `[μ, f] = f` at `z` is `[μ z, df] = df`.
  have hx : β z ∈ D.domain := hβ.mapsTo hz
  obtain ⟨dZ, hZ⟩ := (hβ.analyticAt_coord z hz).differentiableAt
  set dβ := fderiv ℝ β z
  let μ := hodgeCocharacter ∘ β
  let f (v) := μ v - (μ z + D.harishChandraCoord (β z) (β v))
  let B := (mulVecBilin ℝ ℝ ∘ₗ (D.ad ℂ).restrictScalars ℝ).toContinuousBilinearMap
  have hμ : HasFDerivAt μ (hodgeCocharacter ∘L dβ) z :=
    hodgeCocharacter.hasFDerivAt.comp z (hβ.analyticOnNhd z hz).differentiableAt.hasFDerivAt
  have hf : HasFDerivAt f (hodgeCocharacter ∘L dβ - dZ.restrictScalars ℝ) z :=
    hμ.sub ((hZ.restrictScalars ℝ).const_add (μ z))
  have equation : ∀ᶠ v in 𝓝 z, f v = ⁅μ v, f v⁆ := (hβ.eventually_mem z hz).mono fun v hv =>
    (mem_pPlus.1 (hodgeCocharacter_sub_mem_pPlus hv hx)).symm
  have bracket := (B.hasFDerivAt_of_bilinear hμ hf).congr_of_eventuallyEq equation
  have zero : f z = 0 := by simp [f]
  have plus (w) : hodgeCocharacter (dβ w) - dZ w ∈ D.pPlus (β z) := by
    have leibniz : ⁅μ z, hodgeCocharacter (dβ w) - dZ w⁆ + ⁅hodgeCocharacter (dβ w), f z⁆ =
        hodgeCocharacter (dβ w) - dZ w := congr($(bracket.unique hf) w)
    rw [zero, lie_zero, add_zero] at leibniz
    exact mem_pPlus.2 leibniz
  -- As `dZ` is complex linear, `-i dβ (i w) - dβ w` lies in `𝔭⁺_x`. Take real parts.
  have difference :
      hodgeCocharacter (dβ (I • w)) - I • hodgeCocharacter (dβ w) ∈ D.pPlus (β z) := by
    simpa [smul_sub] using sub_mem (plus (I • w)) (Submodule.smul_mem _ I (plus w))
  ext i
  simpa [hodgeCocharacter_apply, ← D.ofReal_comp_lie] using
    congr(($(mem_pPlus_iff_lie.1 difference) i).re).symm

/-- A holomorphic map to the domain of `D`, followed by a morphism to `D'`, is holomorphic. -/
theorem mulVec {m : ℕ} {D' : HermitianDatum m} {α : Matrix (Fin m) (Fin n) ℝ}
    (hβ : D.IsHolomorphicMap β s) (hα : D.IsMorphism D' α) :
    D'.IsHolomorphicMap (α.mulVec ∘ β) s :=
  hβ.linear_comp (α.mulVecLin.toContinuousLinearMap.analyticOnNhd _) hα.mapsTo
    (α.map ofReal).mulVecLin.toContinuousLinearMap fun _ hy _ hx =>
      hα.harishChandraCoord_mulVec hx hy

end ChartedSet.IsHolomorphicMap

namespace HermitianDatum

export ChartedSet (isHolomorphicMap_const isHolomorphic_eval)

variable {n : ℕ} {D : HermitianDatum n} {x y : Fin n → ℝ}

/-- The pull-back of a holomorphic function by a morphism is holomorphic. -/
theorem IsHolomorphic.comp_mulVec {m : ℕ} {D' : HermitianDatum m} {f : (Fin m → ℝ) → ℂ}
    {α : Matrix (Fin m) (Fin n) ℝ} (hf : D'.IsHolomorphic f) (hα : D.IsMorphism D' α) :
    D.IsHolomorphic (f ∘ α.mulVec) :=
  ⟨fun hβ => hf.analyticOnNhd_comp (hβ.mulVec hα)⟩

/-! ### Charts of slices -/

variable {U : Submodule ℚ (Fin n → ℚ)}

/-- For a rational subalgebra `U` normalised by the point `y` of the domain, the slice of `U`
through `y` has a holomorphic parametrisation by a convex open subset of `ℂ^d`, with
`d = D.sliceDim U`. -/
theorem IsNormalisedSubalgebra.nonempty_sliceChart (hU : D.IsNormalisedSubalgebra U y) :
    Nonempty (ChartedSet.Chart (D.slice U y) D.harishChandraCoord (D.sliceDim U)) := by
  rw [← slice_periodDomain]
  exact (isNormalisedSubalgebra_periodDomain_iff.2 hU).nonempty_sliceChart

/-! ### Charts of the domain -/

namespace Chart

/-- Every basis of `𝔭⁻` at the base point, given as the columns of `B`, is the basis of a chart. -/
theorem exists_basis_eq (B : Matrix (Fin n) (Fin D.dim) ℂ) (injective : Function.Injective B.mulVec)
    (mem : ∀ j, B.col j ∈ D.pMinus D.base) : ∃ c : D.Chart, c.basis = B := by
  -- By counting dimensions the columns span `𝔭⁻`, where the Harish-Chandra coordinate lies.
  have spans : B.mulVecLin.range = D.pMinus D.base := Submodule.eq_of_le_of_finrank_eq
    (B.range_mulVecLin.trans_le (Submodule.span_le.2 (range_subset_iff.2 mem)))
    (by simp [B.mulVecLin.finrank_range_of_inj injective, finrank_pMinus base_mem_domain])
  -- So the coefficients in the columns of `B` are coordinates `e` on `𝔭⁻`. The whole domain is a
  -- linear section, and has a chart with these coordinates.
  let e := (LinearEquiv.ofInjective B.mulVecLin injective).trans
    (.ofEq _ _ (spans.trans (top_inf_eq _).symm))
  obtain ⟨c, -, coord_eq, -⟩ :=
    D.periodDomain.exists_chart_of_linear_section base_mem_domain (S := D.domain) (by simp) e
  exact ⟨⟨c, B, injective, spans, coord_eq _⟩, rfl⟩

/-- The spectral norm in the coordinates of a chart: that of the element of `𝔭⁻` with the given
coordinates. The image of the chart is its open unit ball (`mem_target_iff`). -/
def spectralNorm (c : D.Chart) : Seminorm ℂ (Fin D.dim → ℂ) :=
  (D.spectralNorm D.base).comp c.basis.mulVecLin

variable (D) in
/-- **A chart between two polydiscs.** In the basis of some chart the vector with coordinates `v`
has spectral norm between `max |v i|` and `d max |v i|`, where `d = D.dim`. So the image of this
chart lies between the polydiscs of radii `1 / d` and `1`. -/
theorem exists_spectralNorm_mem_Icc :
    ∃ c : D.Chart, ∀ v, c.spectralNorm v ∈ Icc ‖v‖ (D.dim * ‖v‖) := by
  -- The columns of `B` are an Auerbach basis of `𝔭⁻` for the spectral norm.
  let P := D.pMinus D.base
  obtain ⟨e, comparable⟩ := ((D.spectralNorm D.base).comp P.subtype).exists_linearEquiv_mem_Icc
    (fun Z zero => Subtype.ext (eq_zero_of_spectralNorm_eq_zero base_mem_domain Z.2 zero))
    (finrank_pMinus base_mem_domain)
  let B := (P.subtype ∘ₗ e.toLinearMap).toMatrix'
  have mulVec_eq (v) : B *ᵥ v = e v := LinearMap.toMatrix'_mulVec _ v
  obtain ⟨c, basis_eq⟩ := exists_basis_eq B (fun v w => by simp [mulVec_eq]) fun _ => (e _).2
  exact ⟨c, by simpa [spectralNorm, basis_eq, mulVec_eq] using! comparable⟩

variable (c : D.Chart) {v : Fin D.dim → ℂ}

/-- Every linear combination of the basis vectors of a chart lies in `𝔭⁻` at the base point. -/
theorem basis_mulVec_mem (v : Fin D.dim → ℂ) : c.basis *ᵥ v ∈ D.pMinus D.base :=
  c.range_basis.le ⟨v, rfl⟩

/-- The projection onto `𝔭⁻` at the base point fixes the basis of a chart. -/
theorem projMinus_mul : D.projMinus D.base * c.basis = c.basis := ext_iff_mulVec.2 fun v => by
  simpa using (isProj_projMinus base_mem_domain).map_id _ (c.basis_mulVec_mem v)

/-- The basis matrix of a chart has a left inverse `C` such that `c.basis * C` is the projection
onto `𝔭⁻` at the base point. -/
theorem exists_leftInverse_basis :
    ∃ C : Matrix (Fin D.dim) (Fin n) ℂ, C * c.basis = 1 ∧ c.basis * C = D.projMinus D.base := by
  -- The basis and the projection have the same column space `𝔭⁻`.
  obtain ⟨C, eq : c.basis * C = D.projMinus D.base⟩ := exists_mul_eq_of_range_mulVecLin_le
    ((isProj_projMinus base_mem_domain).range.trans c.range_basis.symm).le
  exact ⟨C, ext_iff_mulVec.2 fun v =>
    c.injective (by simp [← Matrix.mul_assoc, eq, c.projMinus_mul]), eq⟩

/-- The Hodge norms at the base point and at `x` agree up to the factor `κ` if and only if the
coordinates of `x` have spectral norm at most `(κ - 1) / (κ + 1)`. -/
theorem hodgeNormsComparable_base_iff (hx : x ∈ D.domain) {κ : ℝ} (hκ : 1 ≤ κ) :
    D.HodgeNormsComparable κ D.base x ↔ c.spectralNorm (c.coord x) ≤ (κ - 1) / (κ + 1) := by
  rw [hodgeNormsComparable_iff_spectralNorm_le hx base_mem_domain hκ,
    ← c.basis_mulVec_harishChandraCoord hx]
  rfl

/-- A vector lies in the image of a chart if and only if its spectral norm is less than one. -/
theorem mem_target_iff : v ∈ c.target ↔ c.spectralNorm v < 1 := by
  -- The basis maps the image of the chart onto that of the Harish-Chandra embedding.
  have image : c.basis.mulVec '' c.target = D.harishChandraCoord D.base '' D.domain := by
    rw [← c.bijOn_coord.image_eq, image_image]
    exact image_congr fun _ => c.basis_mulVec_harishChandraCoord
  rw [← c.injective.mem_set_image, image, image_harishChandraCoord base_mem_domain]
  exact and_iff_right (c.basis_mulVec_mem v)

end Chart

variable (D) in
/-- A chart of the domain, chosen once and for all. In it the domain lies between the polydiscs of
radii `1 / d` and `1`, where `d = D.dim`. -/
def fixedChart : D.Chart := (Chart.exists_spectralNorm_mem_Icc D).choose

/-- In the fixed chart the spectral norm is at most `D.dim` times the norm of the coordinates. -/
theorem spectralNorm_fixedChart_le (v) : D.fixedChart.spectralNorm v ≤ D.dim * ‖v‖ :=
  ((Chart.exists_spectralNorm_mem_Icc D).choose_spec v).2

/-- In the fixed chart the coordinates of a point have norm at most `1`. -/
theorem norm_fixedChart_coord_le (hx : x ∈ D.domain) : ‖D.fixedChart.coord x‖ ≤ 1 :=
  -- The norm is at most the spectral norm, which is less than `1`.
  ((Chart.exists_spectralNorm_mem_Icc D).choose_spec _).1.trans
    (D.fixedChart.mem_target_iff.1 (D.fixedChart.coord_mem hx)).le

/-- The image of a chart is a bounded subset of `ℂ^d`. -/
theorem Chart.isBounded_target (c : D.Chart) : Bornology.IsBounded c.target := by
  -- It is the preimage of a unit ball under an injective linear map `N`.
  let N := (D.rayleighQuotient D.base).toLinearMap ∘ₗ c.basis.mulVecLin
  have injective (v) (zero : N v = 0) : v = 0 := c.injective <| by
    simpa using eq_zero_of_spectralNorm_eq_zero base_mem_domain (c.basis_mulVec_mem v)
      (norm_eq_zero.2 zero)
  obtain ⟨K, -, hK⟩ := N.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 injective)
  exact (hK.isBounded_preimage (Metric.isBounded_ball (x := 0) (r := 1))).subset
    fun v hv => mem_preimage.2 (mem_ball_zero_iff.2 (c.mem_target_iff.1 hv))

/-- The homeomorphism that a chart defines between the domain and its image, a convex open subset of
`ℂ^d`. -/
def Chart.homeomorph (c : D.Chart) : D.domain ≃ₜ c.target where
  toFun y := ⟨c.coord y, c.coord_mem y.2⟩
  invFun v := ⟨c.point v, c.point_mem v.2⟩
  left_inv y := Subtype.ext (c.point_coord y.2)
  right_inv v := Subtype.ext (c.coord_point v.2)
  continuous_toFun := c.analyticOnNhd_coord.continuousOn.domRestrict.subtype_mk _
  continuous_invFun := c.isHolomorphicMap_point.continuousOn.domRestrict.subtype_mk _

/-- The coordinates of a chart embed the domain as an open subset of `ℂ^d`. -/
theorem Chart.isOpenEmbedding_coord (c : D.Chart) : IsOpenEmbedding fun y : D.domain ↦ c.coord y :=
  c.isOpen_target.isOpenEmbedding_subtypeVal.comp c.homeomorph.isOpenEmbedding

instance instContractibleSpaceElemForallFinRealDomain : ContractibleSpace D.domain := by
  let c := D.fixedChart
  have := c.convex_target.contractibleSpace ⟨_, c.coord_mem D.base_mem_domain⟩
  exact c.homeomorph.contractibleSpace

/-! ### Discs and punctured discs -/

open Metric

/-- **The Schwarz–Pick lemma.** If `β` is a holomorphic map from the unit disc to the domain, then
the Hodge norms on `𝔤_ℝ` at `β 0` and `β u` agree up to the factor `(1 + |u|) / (1 - |u|)`. The
square of the Hodge norm at `y` is `-B(v, θ_y v)`, with `B` the Killing form and `θ_y` the Cartan
involution. -/
theorem _root_.ChartedSet.IsHolomorphicMap.schwarz_pick {β : ℂ → Fin n → ℝ}
    (hβ : D.IsHolomorphicMap β (ball 0 1)) {u : ℂ} (hu : u ∈ ball 0 1) :
    D.HodgeNormsComparable ((1 + ‖u‖) / (1 - ‖u‖)) (β 0) (β u) := by
  -- Apply the Schwarz lemma to the Harish-Chandra coordinate centred at `β 0`.
  have pos : 0 < 1 - ‖u‖ := sub_pos.2 (mem_ball_zero_iff.1 hu)
  have centre_mem : β 0 ∈ D.domain := hβ.mapsTo (by simp)
  let f (w) := D.rayleighQuotient (β 0) (D.harishChandraCoord (β 0) (β w))
  have centre : f 0 = 0 := by simp [f]
  have analytic : AnalyticOnNhd ℂ (D.harishChandraCoord (β 0) ∘ β) (ball 0 1) :=
    analyticOnNhd_harishChandraCoord_comp centre_mem hβ
  have differentiable : DifferentiableOn ℂ f (ball 0 1) :=
    (D.rayleighQuotient (β 0)).differentiable.comp_differentiableOn analytic.differentiableOn
  have maps : MapsTo f (ball 0 1) (closedBall 0 1) := fun w hw => mem_closedBall_zero_iff.2
    (spectralNorm_harishChandraCoord_lt_one (hβ.mapsTo hw) centre_mem).le
  have one_le : 1 ≤ (1 + ‖u‖) / (1 - ‖u‖) := (one_le_div pos).2 (by linarith [norm_nonneg u])
  rw [hodgeNormsComparable_iff_spectralNorm_le (hβ.mapsTo hu) centre_mem one_le]
  calc ‖f u‖ ≤ ‖u‖ := norm_le_norm_of_mapsTo_ball differentiable maps centre (sub_pos.1 pos)
    _ = _ := by field

/-- If `β` is a holomorphic map from the unit disc to the domain and `|u| ≤ 1 / 2`, then the Hodge
norms at `β 0` and `β u` agree up to the factor `(1 + |u|) ^ 4`. -/
theorem _root_.ChartedSet.IsHolomorphicMap.hodgeNormsComparable_exp {β : ℂ → Fin n → ℝ}
    (hβ : D.IsHolomorphicMap β (ball 0 1)) {u : ℂ} (hu : u ∈ closedBall 0 2⁻¹) :
    D.HodgeNormsComparable ((1 + ‖u‖) ^ 4) (β 0) (β u) := by
  have le := mem_closedBall_zero_iff.1 hu
  refine (hβ.schwarz_pick (closedBall_subset_ball (by norm_num) hu)).mono ?_
  calc (1 + ‖u‖) / (1 - ‖u‖) ≤ 1 + 4 * ‖u‖ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg u]
    _ ≤ _ := mod_cast one_add_mul_le_pow (by linarith [norm_nonneg u]) 4

open Function.Periodic UpperHalfPlane in
/-- **Extension over a puncture.** A holomorphic map of period `1` from the upper half-plane to the
domain is a continuous function of `q = exp (2 π i u)` on the whole unit disc. -/
theorem _root_.ChartedSet.IsHolomorphicMap.exists_extendsOverPuncture {y : ℍ → D.domain}
    (hy : D.IsHolomorphicMap ((↑) ∘ y ∘ ofComplex) upperHalfPlaneSet)
    (periodic : ∀ u, y ((1 : ℝ) +ᵥ u) = y u) : ∃ f, ExtendsOverPuncture f y := by
  -- The coordinates `z i` in a chart are bounded, so they are holomorphic functions of `q`.
  let c := D.fixedChart
  let z (i u) := c.coord (y u) i
  let g (q i) := UpperHalfPlane.cuspFunction 1 (z i) q
  have period (i) : (z i ∘ ofComplex).Periodic (1 : ℝ) :=
    periodic_comp_ofComplex (by simp [z, periodic])
  have holomorphic :=
    differentiableOn_pi.1 (c.isHolomorphic_coord.analyticOnNhd_comp hy).differentiableOn
  have bounded (i) : IsBoundedAtImInfty (z i) := .of_bound' <| .of_forall fun u ↦ by
    simpa using (norm_le_pi_norm _ i).trans (norm_fixedChart_coord_le (y u).2)
  have hg : DifferentiableOn ℂ g (ball 0 1) := differentiableOn_pi.2 fun i ↦
    differentiableOn_cuspFunction_ball one_pos (period i) (mdifferentiable_iff.2 (holomorphic i))
      (bounded i)
  have eq (u : ℍ) : g (qParam 1 u) = c.coord (y u) :=
    funext fun i ↦ u.eq_cuspFunction one_ne_zero (period i)
  -- The image of the chart is a unit ball. It holds the values of `g` on each circle about `0`, so
  -- by the maximum principle it holds those inside.
  have maps : MapsTo g (ball 0 1) c.target := fun q hq ↦ by
    let N := D.rayleighQuotient D.base ∘L c.basis.mulVecLin.toContinuousLinearMap
    obtain ⟨r, inside : q ∈ ball 0 r, lt⟩ := exists_between (mem_ball.1 hq)
    have ne : r ≠ 0 := (pos_of_mem_ball inside).ne'
    obtain ⟨p, hp, largest⟩ := exists_mem_frontier_isMaxOn_norm isBounded_ball ⟨q, inside⟩
      ((N.differentiable.comp_differentiableOn hg).diffContOnCl_ball (closedBall_subset_ball lt))
    rw [frontier_ball _ ne] at hp
    obtain ⟨u, rfl⟩ := exists_qParam_eq one_pos (sphere_subset_ball lt hp) (ne_of_mem_sphere hp ne)
    rw [c.mem_target_iff]
    calc ‖N (g q)‖ ≤ ‖N (g (qParam 1 u))‖ := largest (subset_closure inside)
      _ < 1 := c.mem_target_iff.1 (by simpa only [eq u] using c.coord_mem (y u).2)
  -- Apply the inverse `e.symm` of the chart.
  let e := c.isOpenEmbedding_coord.toOpenPartialHomeomorph _
  have target : e.target = c.target := by simp [e, ← c.bijOn_coord.image_eq, image_eq_range]
  exact ⟨e.symm ∘ g, e.continuousOn_symm.comp hg.continuousOn (maps.mono_right target.ge),
    fun u ↦ (congrArg e.symm (eq u)).trans (e.left_inv trivial)⟩

end HermitianDatum

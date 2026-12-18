import Lib.Lie.ShortGrading.PeriodDomain
import Lib.MixedDomain.Theta.Basic
import Lib.Theta.Series

/-!
# Holomorphic maps and functions on a mixed domain

This file makes the domain `X × V_ℝ × W_ℂ` of a mixed Shimura datum a complex manifold and shows
that its theta coordinates are holomorphic. Here `X` is the hermitian symmetric domain of the pure
part, a point is `p = (y, v, s)`, and `o.coord` is the Harish-Chandra chart centred at `o`, with
values in the Lie algebra `P_ℂ`. For a centre `o = (y, 0, 0)` its components along the abelian and
torus fibres are `ζ` and `σ`.

These charts make it a period domain (`periodDomain`), so holomorphy of a map to the domain can be
tested in one chart. A weakly special subdomain (`slice`) is biholomorphic to a convex open set
(`IsNormalizedBy.nonempty_sliceChart`), whose dimension is a sum over the graded pieces of the
algebra (`IsNormalizedBy.sliceDim_eq_pure_add_abelian_add_toric`). The theta coordinates, which
embed the fibres modulo the integral translations in projective space, are holomorphic
(`isHolomorphic_coord`), because they are given by theta series and exponentials in `ζ`, `σ` and the
period matrix of `y`. The results are used in `Lib.MixedDomain.Theta`,
`Lib.MixedDomain.Slice.Special` and `Lib.MixedDomain.Model.Tower`.

Reference: Gao, *Towards the André-Oort conjecture for mixed Shimura varieties*, 2017 (arXiv
1310.1302), Prop. 4.1.
-/

open Matrix Complex Filter Set Topology ChartedSet Module Cocharacter
open scoped Real

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {U : LieSubalgebra ℚ (M.LieAlg ℚ)} {o p : M.Point} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E → M.Point} {Ω : Set E}

/-! ### The complex structure -/

variable (M) in
/-- The map `f` to the mixed domain is holomorphic on `Ω`: near each point of `Ω` it has values in
the domain, is real analytic, and is complex analytic in the chart centred at its value. -/
abbrev IsHolomorphicMap (f : E → M.Point) (Ω : Set E) : Prop :=
  ChartedSet.IsHolomorphicMap M.domain Point.coord f Ω

variable (M) in
/-- The function `F` is holomorphic on the mixed domain: it is complex analytic along every
holomorphic map to the domain from a subset of a complex normed space. -/
abbrev IsHolomorphic (F : M.Point → ℂ) : Prop := ChartedSet.IsHolomorphic M.domain Point.coord F

variable (M) in
/-- The Lie algebra `P_ℂ` with its standard basis, in the form that `PeriodDomain` requires. -/
abbrev lieBasis : LieBasis where
  ι := M.Index
  lie := LieAlgebra.ad ℂ (M.LieAlg ℂ)
  lie_self := lie_self
  leibniz := leibniz_lie
  comp_lie φ a b := LieAlg.map_lie (M := M) a b φ.toRingHom

/-- A rational subspace of `P` whose complex span is closed under the bracket is a rational Lie
subalgebra. -/
instance : CanLift _ (LieSubalgebra ℚ (M.LieAlg ℚ)) (·.toSubmodule) fun U =>
    Submodule.IsSubalgebra (𝔤 := M.LieAlg ℂ) U.complexSpan where
  prf U hU := U.exists_lieSubalgebra_coe_eq_iff.2 fun a b ha hb => by
    rw [← Submodule.algebraMap_comp_mem_piBaseChange_iff (L := ℂ)] at ha hb ⊢
    exact mem_of_eq_of_mem (LieAlg.map_lie a b _) (hU _ ha _ hb)

variable (M) in
/-- The mixed domain as a period domain in `P_ℂ`, by its Hodge cocharacters and Harish-Chandra
charts. The general theory of `PeriodDomain` applies to it through this definition. -/
abbrev periodDomain : PeriodDomain M.lieBasis M.domain where
  μ := Point.μ
  nonempty := ⟨.mk M.pure.base 0 0, M.pure.base_mem_domain⟩
  isTransversal := Point.isTransversal
  analyticOnNhd_μ p _ := p.analyticAt_μ
  norm o := (M.pure.spectralNorm o.y).comp (LieAlg.x (M := M))
  image_coord := Point.image_coord
  exists_leftInvOn := Point.exists_leftInvOn_coord
  sub_mem {U _ _} (hU : IsStableAt (L := M.LieAlg ℂ) _ _ U.complexSpan _) hp mem := by
    lift U to LieSubalgebra ℚ (M.LieAlg ℚ) using hU.isSubalgebra
    exact (IsNormalizedBy.mem_slice_of_coord_mem hU hp mem).2

instance : HasGlobalChart M.domain Point.coord := M.periodDomain.hasGlobalChart

/-! ### Dimensions of slices -/

/-- The common complex dimension of the slices `slice U p` at the points `p` that normalise `U`. -/
def sliceDim (U : LieSubalgebra ℚ (M.LieAlg ℚ)) : ℕ := M.periodDomain.sliceDim U

/-- The complex dimension of the smallest special subdomain through `p`, the one given by its
Mumford–Tate algebra. -/
def specialDim (p : M.Point) : ℕ := sliceDim (mumfordTateAlgebra p)

theorem sliceDim_mono {V} (le : U ≤ V) : sliceDim U ≤ sliceDim V :=
  PeriodDomain.sliceDim_mono le

/-- That `p` normalises `U` is stability of `U` at `p` in the period domain, by definition. -/
theorem IsNormalizedBy.isStable (hU : IsNormalizedBy U p) : M.periodDomain.IsStable U p := hU

/-- If `p` normalises `U`, the slices of `U` have the dimension of `U_ℂ ∩ P^{-1}` at `p`. -/
theorem IsNormalizedBy.sliceDim_eq (hU : IsNormalizedBy U p) :
    sliceDim U = finrank ℂ ↥(U.complexSpan ⊓ tangent p.μ) :=
  hU.isStable.sliceDim_eq

/-- If `p` normalises `U`, then `slice U p` has a holomorphic parametrisation by a convex open
subset of `ℂ^d`, `d = sliceDim U`. -/
theorem IsNormalizedBy.nonempty_sliceChart (hU : IsNormalizedBy U p) :
    Nonempty (Chart (slice U p) Point.coord (sliceDim U)) :=
  hU.isStable.nonempty_sliceChart

/-- If `p` normalises `U`, then `slice U p` has dimension zero if and only if it is the point
`p`. -/
theorem IsNormalizedBy.sliceDim_eq_zero_iff (hU : IsNormalizedBy U p) :
    sliceDim U = 0 ↔ slice U p = {p} :=
  calc sliceDim U = 0
    _ ↔ U.complexSpan ⊓ tangent p.μ ≤
        (⊥ : LieSubalgebra ℚ (M.LieAlg ℚ)).complexSpan := by
      rw [hU.sliceDim_eq, Submodule.finrank_eq_zero, complexSpan_bot, le_bot_iff]
    _ ↔ slice U p ⊆ slice ⊥ p :=
      (hU.isStable.slice_subset_iff (isNormalizedBy_bot hU.mem).isStable).symm
    _ ↔ slice U p = {p} := by
      rw [slice_bot hU.mem, Set.Nonempty.subset_singleton_iff ⟨p, self_mem_slice hU.mem⟩]

/-- If the rational subspace `B` of `V` is abelian at `y`, then `B_ℂ ∩ V^{-1}`, the tangent space of
its abelian subvariety, has half the dimension of `B`. -/
theorem IsAbelianSubspace.two_mul_finrank_inf_fibreTangent {y B}
    (stable : M.IsAbelianSubspace y B) :
    2 * finrank ℂ ↥(B.complexSpan ⊓ M.fibreTangent y) = finrank ℚ B := by
  -- It consists of the vectors `a + 2 i ρ(y) a` with `a ∈ B_ℝ`.
  have graph (z) : z ∈ B.complexSpan ⊓ M.fibreTangent y ↔
      re ∘ z ∈ B.realSpan ∧ im ∘ z = (2 : ℝ) • M.rep ℝ y *ᵥ re ∘ z := by
    rw [Submodule.mem_inf, mem_fibreTangent_iff_re (rep_mul_self_of_mem_domain stable.mem),
      and_congr_left_iff]
    intro im_eq
    rw [Submodule.mem_piBaseChange_iff_re_im_mem_realSpan, im_eq, and_iff_left_iff_imp]
    exact fun mem => B.realSpan.smul_mem _ (stable.mulVec_mem _ mem)
  rw [← B.finrank_piBaseChange (L := ℝ)]
  exact Submodule.two_mul_finrank_eq_of_mem_iff_re (J := ((2 : ℝ) • M.rep ℝ y *ᵥ ·)) graph

open LieAlg in
/-- **The dimension of a slice.** If `p` normalises `U`, the complex dimension of the slice of `U`
through `p` is that of the slice of the pure part through `p.y`, plus half the rational dimension of
the abelian part, plus the rational dimension of the toric part. -/
theorem IsNormalizedBy.sliceDim_eq_pure_add_abelian_add_toric (hU : IsNormalizedBy U p) :
    sliceDim U = M.pure.sliceDim (PolarizedMixedDatum.purePart U) + finrank ℚ (abelianPart U) / 2 +
      finrank ℚ (toricPart U) := by
  -- Filter the tangent space `T` of the slice by weight, and apply rank and nullity to each step.
  let T := U.complexSpan ⊓ tangent p.μ
  -- In `𝔢`, project a lift to the tangent space. In `V` and `W` every lift of a tangent vector is
  -- tangent, as no condition bears on the component in `W`.
  have pure : T.map x = (PolarizedMixedDatum.purePart U).complexSpan ⊓ M.pure.pMinus p.y := by
    have T_eq : T = U.complexSpan ⊓ t.ker ⊓ tangent p.μ := by
      ext
      simp +contextual [T, Point.mem_tangent_μ_iff hU.mem]
    rw [T_eq, show (PolarizedMixedDatum.purePart U).complexSpan = _ from piBaseChange_parts.1]
    exact (Point.isShort hU.mem).map_inf_tangent (fun a _ => x_lie p.μ a)
      fun a ha => ⟨hU.lie_mem a ha.1, rfl⟩
  have abelian : (T ⊓ x.ker).map v = (abelianPart U).complexSpan ⊓ M.fibreTangent p.y := by
    ext
    simp [T, Point.mem_tangent_μ_iff hU.mem, piBaseChange_parts, LieAlg.exists_iff M]
  have toric : (T ⊓ x.ker ⊓ v.ker).map s = (toricPart U).complexSpan := by
    ext
    simp [T, Point.mem_tangent_μ_iff hU.mem, piBaseChange_parts, LieAlg.exists_iff M]
  have last : T ⊓ x.ker ⊓ v.ker ⊓ s.ker = ⊥ := by
    simp +contextual [T, Point.mem_tangent_μ_iff hU.mem, Submodule.eq_bot_iff, LieAlg.ext_iff]
  rw [hU.sliceDim_eq, ← T.finrank_map_add_finrank_inf_ker x,
    ← (T ⊓ _).finrank_map_add_finrank_inf_ker v,
    ← (T ⊓ _ ⊓ _).finrank_map_add_finrank_inf_ker s, pure, abelian, toric, last, finrank_bot,
    ← hU.isAbelianSubspace_abelianPart.two_mul_finrank_inf_fibreTangent,
    Nat.mul_div_cancel_left _ two_pos, Submodule.finrank_piBaseChange, add_zero, add_assoc,
    hU.purePart.sliceDim_eq]

/-! ### Holomorphic maps -/

/-- A map of points that acts linearly on Hodge cocharacters is real analytic, as a point is an
analytic function of its cocharacter. -/
theorem analyticAt_of_μ_eq {φ : M.Point → M.Point} (A : M.LieAlg ℂ →ₗ[ℂ] M.LieAlg ℂ)
    (μ_eq : ∀ p, (φ p).μ = A p.μ) (p : M.Point) : AnalyticAt ℝ φ p := by
  simpa [← μ_eq, Function.comp_def] using
    (Point.analyticAt_ofCocharacter _).comp ((A.restrictScalars ℝ).analyticAt_comp p.analyticAt_μ)

theorem Aut.analyticAt_smul (a : M.Aut) (p : M.Point) :
    AnalyticAt ℝ (fun q : M.Point => a • q) p :=
  analyticAt_of_μ_eq (M.adjointRep ℂ a).mulVecLin a.μ_smul p

theorem Aut.continuous_const_smul (a : M.Aut) : Continuous fun p : M.Point => a • p :=
  continuous_iff_continuousAt.2 fun p => (a.analyticAt_smul p).continuousAt

/-- A holomorphic map to the domain, followed by an automorphism, is holomorphic. -/
theorem _root_.ChartedSet.IsHolomorphicMap.smul (hf : M.IsHolomorphicMap f Ω) (a : M.Aut) :
    M.IsHolomorphicMap (fun z => a • f z) Ω :=
  hf.linear_comp (fun p _ => a.analyticAt_smul p) (fun p => (a.smul_mem_domain_iff p).2)
    (M.adjointRep ℂ a).mulVecLin.toContinuousLinearMap fun _ ho _ hp => Point.coord_smul ho hp a

/-- A holomorphic map to the domain, followed by a translation along the fibres, is holomorphic. -/
theorem _root_.ChartedSet.IsHolomorphicMap.translate (hf : M.IsHolomorphicMap f Ω) (l m) :
    M.IsHolomorphicMap (fun z => (f z).translate l m) Ω := by
  -- On cocharacters the translation is the automorphism `A` of the Lie algebra `P_ℂ`.
  let A := (M.expAd (ofReal ∘ l) m).toLinearMap
  -- So `A` carries the chart at `o` to the chart at the translate of `o`.
  have chart : ∀ o ∈ M.domain, ∀ p ∈ M.domain,
      (o.translate l m).coord (p.translate l m) = A (o.coord p) := fun o ho p hp => by
    apply (Point.isTransversal ho hp).harishChandraCoord_map A
      (Point.isTransversal (o := o.translate l m) (p := p.translate l m) ho hp) <;>
      -- `A` respects the brackets with `μ o` and with `μ p`, and the difference `μ o - μ p`.
      simp [A, Point.μ_translate, -expAd_apply]
  exact hf.linear_comp (fun p _ => analyticAt_of_μ_eq A (·.μ_translate l m) p) (fun _ => id)
    A.toContinuousLinearMap chart

/-- A holomorphic map to the mixed domain, followed by the projection to the pure domain, is
holomorphic. -/
theorem _root_.ChartedSet.IsHolomorphicMap.pure (hf : M.IsHolomorphicMap f Ω) :
    M.pure.IsHolomorphicMap (Point.y ∘ f) Ω :=
  hf.linear_comp (Point.y.analyticOnNhd _) (fun _ => id) LieAlg.x.toContinuousLinearMap
    fun _ ho _ hp => (Point.x_harishChandraCoord ho hp).symm

/-- A map to the mixed domain is holomorphic if its projection to the pure domain is, and its
coordinates `abelianFibreCoord` and `centralCoord` along the abelian and torus fibres are complex
analytic functions. -/
theorem isHolomorphicMap_of_analyticOnNhd (pure : M.pure.IsHolomorphicMap (Point.y ∘ f) Ω)
    (fibre : AnalyticOnNhd ℂ (fun w => (f w).abelianFibreCoord M.pure.base) Ω)
    (central : AnalyticOnNhd ℂ (fun w => (f w).centralCoord M.pure.base) Ω) :
    M.IsHolomorphicMap f Ω := by
  -- Test `f` in the chart centred at `(b, 0, 0)`, for the base point `b`. The components of this
  -- chart are the Harish-Chandra coordinate at `b`, `abelianFibreCoord b` and `centralCoord b`.
  set b := M.pure.base
  have base := M.pure.base_mem_domain
  have near := pure.eventually_mem
  have components : AnalyticOnNhd ℂ (fun w => LieAlg.mk (M := M) 0
      (M.pure.harishChandraCoord b (f w).y) ((f w).abelianFibreCoord b)
        ((f w).centralCoord b)) Ω := by
    have coord := M.pure.analyticOnNhd_harishChandraCoord_comp base pure
    rw [analyticOnNhd_pi_iff] at coord fibre central ⊢
    simpa [LieAlg.mk, analyticOnNhd_const, fibre] using ⟨coord, central⟩
  refine M.periodDomain.isHolomorphicMap_of_analyticOnNhd (o := .mk b 0 0) base near fun z hz =>
    (components z hz).congr ?_
  filter_upwards [near z hz] with w hw using (Point.coord_mk_zero base hw).symm

/-- For fixed `v`, the point `(y, v, s)` is holomorphic where `y` is a holomorphic map to the pure
domain and `s` is complex analytic. -/
theorem isHolomorphicMap_mk {y : E → Fin n → ℝ} {s : E → β → ℂ} (hy : M.pure.IsHolomorphicMap y Ω)
    (hs : AnalyticOnNhd ℂ s Ω) (v) : M.IsHolomorphicMap (fun w => .mk (y w) v (s w)) Ω := by
  -- It is a translate of `(y, 0, s)`, which has the coordinates `0` and `s`.
  have zero : M.IsHolomorphicMap (fun w => .mk (y w) 0 (s w)) Ω :=
    isHolomorphicMap_of_analyticOnNhd hy
      (by simp [Point.abelianFibreCoord, analyticOnNhd_const]) (by simpa [Point.centralCoord])
  simpa [Point.translate] using zero.translate v 0

/-! ### Holomorphic functions -/

/-- The pull-back of a holomorphic function on the pure domain is holomorphic. -/
theorem isHolomorphic_comp_y {F : (Fin n → ℝ) → ℂ} (hF : M.pure.IsHolomorphic F) :
    M.IsHolomorphic fun p => F p.y :=
  ⟨fun hf => hF.analyticOnNhd_comp hf.pure⟩

/-- For fixed `v` and `s`, a holomorphic function of `(y, v, s)` is a holomorphic function of
`y`. -/
theorem IsHolomorphic.comp_mk {F} (hF : M.IsHolomorphic F) (v s) :
    M.pure.IsHolomorphic fun y => F (.mk y v s) :=
  ⟨fun hy => hF.analyticOnNhd_comp (isHolomorphicMap_mk hy analyticOnNhd_const v)⟩

/-- For fixed `y` and `v`, a holomorphic function on `S` is entire along an entire curve `s` of the
toric fibre that stays in `S`. -/
theorem differentiable_comp_mk {S : Set M.Point} {F : M.Point → ℂ}
    (hF : ChartedSet.IsHolomorphic S Point.coord F) {y v} (hy : y ∈ M.pure.domain) {s : ℂ → β → ℂ}
    (hs : Differentiable ℂ s) (mem : ∀ t, .mk y v (s t) ∈ S) :
    Differentiable ℂ fun t => F (.mk y v (s t)) :=
  have curve : M.IsHolomorphicMap (fun t => .mk y v (s t)) univ :=
    isHolomorphicMap_mk (isHolomorphicMap_const hy) (fun t _ => hs.analyticAt t) v
  differentiableOn_univ.1
    (hF.analyticOnNhd_comp (curve.restrict isOpen_univ fun t _ => mem t)).differentiableOn

/-- The abelian coordinate `ζ`, centred at a point of the pure domain, is holomorphic. -/
theorem Point.isHolomorphic_abelianFibreCoord {y : Fin n → ℝ} (hy : y ∈ M.pure.domain) :
    ChartedSet.IsHolomorphic M.domain coord (abelianFibreCoord y) :=
  ((M.periodDomain.isHolomorphic_coord (o := mk y 0 0) hy).linear_comp LieAlg.v).congr
    fun _ hp => congrArg LieAlg.v (coord_mk_zero hy hp)

/-- The toric coordinate `σ`, centred at a point of the pure domain, is holomorphic. -/
theorem Point.isHolomorphic_centralCoord {y : Fin n → ℝ} (hy : y ∈ M.pure.domain) :
    ChartedSet.IsHolomorphic M.domain coord (centralCoord y) :=
  ((M.periodDomain.isHolomorphic_coord (o := mk y 0 0) hy).linear_comp LieAlg.s).congr
    fun _ hp => congrArg LieAlg.s (coord_mk_zero hy hp)

/-! ### Theta coordinates

A theta coordinate is indexed by a characteristic `c` of level four and a kind `o`, which is a
coordinate of `W` or `none`. The kind selects an endomorphism `M.ε o` of the abelian fibres
and a character of `W`.
-/

section Theta

variable (M) (o : Option β)

/-- A point `p = (y, v, s)` has the same complex coordinates on its abelian fibre whether these are
computed from `v` or from the holomorphic coordinate `ζ = p.abelianFibreCoord`, which is congruent
to `v` modulo the step `F⁰ V` of the Hodge filtration: for the period matrix `τ` at `y`, the map
`(a, b) ↦ τ a + b`, given by the matrix `(τ 1)`, has the same value at `v` and at `ζ`. -/
theorem periodMap_v (hp : p ∈ M.domain) :
    (M.τ p.y).periodMap p.v = (M.τ p.y).bigPeriodMatrix *ᵥ p.abelianFibreCoord M.pure.base := by
  -- We have `v = Re ζ + J Im ζ`, and the period map carries `J` to `i`.
  set ζ := p.abelianFibreCoord M.pure.base
  have real_eq : p.v = re ∘ ζ + (M.τ p.y).complexStructure *ᵥ im ∘ ζ := by
    rw [M.complexStructure_eq hp, smul_mulVec, neg_smul, ← sub_eq_add_neg,
      ← Point.v_eq_re_sub_im M.pure.base_mem_domain hp]
  have parts : ofReal ∘ re ∘ ζ + I • ofReal ∘ im ∘ ζ = ζ := by simp [funext_iff, mul_comm I]
  calc _ = (M.τ p.y).periodMap (re ∘ ζ) + I • (M.τ p.y).periodMap (im ∘ ζ) := by
        rw [real_eq, map_add, SiegelSpace.periodMap_complexStructure_mulVec]
    _ = _ := by simp only [SiegelSpace.periodMap_eq, ← mulVec_smul, ← mulVec_add, parts]

/-- **The theta coordinates in the chart centred at the base point.** Let `ζ` and `σ` be the abelian
and toric coordinates of `p` (`abelianFibreCoord`, `centralCoord`), and `τ` its period matrix. Let
`(ξ₁, ξ₂)` be the image of `ζ` under `M.ε o`, and `z = τ ξ₁ + ξ₂`. The theta coordinate with
index `(o, c)` is `exp (2 π i χ (σ)) θ[c](τ, z) exp (π i ξ₁ ⬝ z)`, where `χ = character ℂ o`. -/
theorem coord_eq_exp_mul_theta (hp : p ∈ M.domain) (c : ThetaChar α 4) :
    let ξ := (M.ε o).map (↑) *ᵥ p.abelianFibreCoord M.pure.base
    let z := (M.τ p.y).bigPeriodMatrix *ᵥ ξ
    M.thetaCoord p (o, c) = exp (2 * π * I * character ℂ o (p.centralCoord M.pure.base)) *
      ((M.τ p.y).theta c.toReal z * exp (π * I * (ξ ∘ .inl ⬝ᵥ z))) := by
  -- The point `q = (y, x, s)` with `x = ε_o v` has the coordinate `ξ`, so `x` has the period `z`.
  intro ξ z
  let τ := M.τ p.y
  let q : M.Point := .mk p.y (M.torusPoint o p) p.s
  let x := ofReal ∘ q.v
  have coord : q.abelianFibreCoord M.pure.base = ξ := M.abelianFibreCoord_torusPoint ..
  have period : τ.periodMap q.v = z := (M.periodMap_v (p := q) hp).trans (congrArg _ coord)
  -- As `τ` is symmetric, the exponents `x₁ ⬝ z` and `ξ₁ ⬝ z` differ by `E (x, ξ)`, which gives the
  -- logarithm of the factor at `q`.
  have symmetric : x ∘ .inl ⬝ᵥ τ.bigPeriodMatrix *ᵥ ξ =
      ξ ∘ .inl ⬝ᵥ τ.bigPeriodMatrix *ᵥ x + bilinForm (-J _ ℤ) x ξ := by
    simp [SiegelSpace.bigPeriodMatrix, fromCols_mulVec, ↓bilinForm_neg_J,
      τ.isSymm.dotProduct_mulVec_comm (x := x ∘ .inl), dotProduct_comm (x ∘ .inr)]
  have exponent_eq : π * I * (x ∘ .inl ⬝ᵥ z) = π * I * (ξ ∘ .inl ⬝ᵥ z) - M.logFactor q := by
    rw [symmetric, ← τ.periodMap_eq, period, logFactor, coord]
    ring
  calc M.thetaCoord p (o, c)
      = exp (M.logFactor p) * (exp (2 * π * I * character ℂ o p.s) *
          (τ.theta c.toReal z * exp (π * I * (x ∘ .inl ⬝ᵥ z)))) := by
        rw [← period]
        rfl
    _ = _ := by
        -- The factors at `p` and `q` differ by `exp (2 π i χ (σ - s))`.
        simp only [exponent_eq, q, logFactor_torusPoint, map_sub, mul_sub, exp_sub]
        field

/-- **The theta coordinates are holomorphic** functions on the mixed domain. -/
theorem isHolomorphic_coord (c : Option β × ThetaChar α 4) :
    M.IsHolomorphic (M.thetaCoord · c) := by
  obtain ⟨o, c⟩ := c
  refine .congr (.of_differentiableOn fun {_ f Ω} hΩ hf => ?_) fun p hp =>
    (M.coord_eq_exp_mul_theta o hp c).symm
  -- The vectors `ξ` and `z` are polynomials in `ζ` and the period matrix.
  let ξ (w) := (M.ε o).map (↑) *ᵥ (f w).abelianFibreCoord M.pure.base
  let z (w) := (M.τ (f w).y).bigPeriodMatrix *ᵥ ξ w
  have period (i j) : DifferentiableOn ℂ (fun w => (M.τ (f w).y).val i j) Ω :=
    ((M.isHolomorphic_τ i j).analyticOnNhd_comp hf.pure).differentiableOn
  have hξ (a) : DifferentiableOn ℂ (ξ · a) Ω :=
    Point.isHolomorphic_abelianFibreCoord M.pure.base_mem_domain |>.linear_comp
      (dotProductBilin ℂ ℂ _)
      |>.analyticOnNhd_comp hf |>.differentiableOn
  have hz (i) : DifferentiableOn ℂ (z · i) Ω := .fun_sum fun j _ =>
    .mul (j.rec (period i) fun _ => differentiableOn_const _) (hξ j)
  have central : DifferentiableOn ℂ (fun w => character ℂ o ((f w).centralCoord M.pure.base)) Ω :=
    Point.isHolomorphic_centralCoord M.pure.base_mem_domain |>.linear_comp _
      |>.analyticOnNhd_comp hf |>.differentiableOn
  -- The theta series is jointly holomorphic in the period matrix and the point.
  have theta : DifferentiableOn ℂ (fun w => (M.τ (f w).y).theta c.toReal (z w)) Ω := by
    simpa using SiegelSpace.differentiableOn_weightedTheta 1 c.toReal hΩ
      (differentiableOn_pi.2 (Sym2.ind period)) (differentiableOn_pi.2 hz)
  have factor : DifferentiableOn ℂ (fun w => ξ w ∘ .inl ⬝ᵥ z w) Ω :=
    .fun_sum fun i _ => (hξ _).mul (hz i)
  exact (central.const_mul _).cexp.mul (theta.mul (factor.const_mul _).cexp)

end Theta

end PolarizedMixedDatum


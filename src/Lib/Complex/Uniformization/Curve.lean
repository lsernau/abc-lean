import Lib.Complex.Holomorphic.Roots
import Lib.Complex.Uniformization.Covering
import Lib.Complex.Variety.Irreducible
import Lib.Curve.Pointed.Embedding

/-!
# Complex curves: plane models, charts and uniformisation

This file makes a complex curve without one point `x` a Riemann surface, uniformly in families, and
uniformises it. Two functions `c`, `a` with poles of coprime orders at `x` alone map the curve onto
a plane curve `G = 0` (`IsWeierstrassPair`). A point is *simple* if the different `∂G / ∂a` is not
zero there. In a box about such a point the plane curve and all curves with nearby equations are
graphs (`IsGraphInBox`). By Euler's lemma the different is a common denominator. So over this box
`c` is a chart of each of these curves, in which all functions are holomorphic
(`IsWeierstrassPair.exists_chart`). Each point is simple for some pair, so these charts are an atlas
(`AffinePoint.exists_chart`). The complement of a finite set is covered by the half plane or by `ℂ`
(`exists_isHolomorphicCovering`).

Reference: Koebe, Poincaré, 1907; D. Marshall, The uniformization theorem, main theorem; Forster,
Lectures on Riemann Surfaces, 1981, §27.
-/

open ComplexPoint Filter LaurentSeries Polynomial Set Topology UpperHalfPlane Weierstrass WithZero
open scoped ContDiff IntermediateField LaurentSeries Manifold MatrixGroups

namespace Weierstrass

variable {q k : ℕ} {e₀ : Term q k → ℂ} {v w : ℂ}

/-- In the open box `N × W` the plane curve `r ^ q + ∑ e (i, j) r ^ i s ^ j = s ^ k` (a generalised
Weierstrass equation) is the graph `r = g s` of a holomorphic function, and the *different*, the
derivative of the equation in `r`, is not zero on it. -/
structure IsGraphInBox (e : Term q k → ℂ) (g : ℂ → ℂ) (N W : Set ℂ) : Prop where
  isOpen_fst : IsOpen N
  isOpen_snd : IsOpen W
  analyticOnNhd : AnalyticOnNhd ℂ g N
  mapsTo : MapsTo g N W
  isRoot_iff : ∀ s ∈ N, ∀ r ∈ W, IsRoot e s r ↔ g s = r
  different_ne_zero : ∀ s ∈ N, ∀ r ∈ W, different e s r ≠ 0

/-- **The implicit function theorem** for Weierstrass equations. Let `(v, w)` solve the equation
`e₀`, with a nonzero different (the derivative in the second variable). Each neighbourhood `V` of
this point contains a product `N ×ˢ W` of neighbourhoods of `v` and `w` in which the solutions
`(s, r)` of each equation near `e₀` form the graph `r = g s` of an analytic function
(`IsGraphInBox`). -/
theorem IsRoot.exists_isGraphInBox (root : IsRoot e₀ v w) (simple : different e₀ v w ≠ 0) {V}
    (hV : V ∈ 𝓝 (v, w)) :
    ∃ N ∈ 𝓝 v, ∃ W ∈ 𝓝 w, N ×ˢ W ⊆ V ∧ ∀ᶠ e in 𝓝 e₀, ∃ g, IsGraphInBox e g N W := by
  -- The left side `G` of the equation is analytic, and its derivative in `r` is the different. So
  -- near the point its zeros are the graph of an analytic function `r = g (e, s)`.
  let G (z : ((Term q k → ℂ) × ℂ) × ℂ) := (polynomial z.1.1).evalEval z.1.2 z.2
  have analytic : AnalyticAt ℂ G ((e₀, v), w) := by
    refine ContDiffAt.analyticAt ?_
    simp [G, polynomial, Term.monomial, evalEval, eval_finsetSum]
    fun_prop
  have slope : HasDerivAt ((polynomial e₀).evalEval v) (different e₀ v w) w := by
    simpa only [different, coe_aevalAeval_eq_evalEval, map_evalRingHom_eval,
      Polynomial.derivative_map] using ((polynomial e₀).map (evalRingHom v)).hasDerivAt w
  rw [← evalEval_polynomial_eq_zero] at root
  obtain ⟨g, hg, centre, graph⟩ :=
    analytic.exists_eq_zero_iff root slope.hasFDerivAt (mul_left_injective₀ simple)
  -- This holds on an open box `O ×ˢ W` whose points are simple and lie in `V`.
  have near : ∀ᶠ z in 𝓝 ((e₀, v), w), different z.1.1 z.1.2 z.2 ≠ 0 ∧ (z.1.2, z.2) ∈ V :=
    .and (ContinuousAt.eventually_ne (by simp only [different_eq]; fun_prop) simple)
      (ContinuousAt.eventually_mem (by fun_prop) hV)
  obtain ⟨O, W, hO, mem, isOpen, hW, box⟩ := mem_nhds_prod_iff'.1 (graph.and near)
  -- On a smaller box `E ×ˢ N` in `O` the function `g` is analytic, with values in `W`.
  have stays : ∀ᶠ z in 𝓝 (e₀, v), AnalyticAt ℂ g z ∧ g z ∈ W ∧ z ∈ O :=
    hg.eventually_analyticAt.and
      ((hg.continuousAt.eventually_mem (isOpen.mem_nhds (centre ▸ hW))).and (hO.mem_nhds mem))
  obtain ⟨E, N, hE, in_E, hN, in_N, subset⟩ := mem_nhds_prod_iff'.1 stays
  choose holomorphic in_W in_O using fun e he s hs ↦ @subset (e, s) ⟨he, hs⟩
  choose root_iff ne in_V using fun e he s hs r hr ↦ @box ((e, s), r) ⟨in_O e he s hs, hr⟩
  refine ⟨N, hN.mem_nhds in_N, W, isOpen.mem_nhds hW, prod_subset_iff.2 (in_V e₀ in_E),
    eventually_of_mem (hE.mem_nhds in_E) fun e he ↦ ⟨fun s ↦ g (e, s), ?_⟩⟩
  exact
    { isOpen_fst := hN
      isOpen_snd := isOpen
      analyticOnNhd s hs := (holomorphic e he s hs).curry_right
      mapsTo := in_W e he
      isRoot_iff := by simpa only [G, evalEval_polynomial_eq_zero] using root_iff e he
      different_ne_zero := ne e he }

end Weierstrass

namespace Curve.Place

variable {L : Type} [Field L] [Algebra ℂ L] [IsFunctionField ℂ L] {x : Place ℂ L}

variable (x) in
/-- The points of the complex curve other than `x`, with the Euclidean topology. They are the
evaluations at the places other than `x` (`character_surjective`). -/
abbrev AffinePoint : Type := ComplexPoint ℂ x.affineRing

omit [IsFunctionField ℂ L] in
/-- Points are closed. Without this shortcut the search for the instance is slow. -/
instance : T1Space x.AffinePoint := T2Space.t1Space

variable {t : L} {c a : x.affineRing} {P Q : x.AffinePoint} {Y : Set x.AffinePoint} {q k : ℕ}
  {e : Term q k → ℂ}

/-! ### Points -/

/-- A function other than zero has finitely many zeros. -/
theorem finite_zeros (ne : a ≠ 0) : {P : x.AffinePoint | P a = 0}.Finite := by
  -- Points are places, and the zeros are among the poles of the inverse.
  have poles : {P : ({x}ᶜ : Set _) | 1 < P.1.1 a.1⁻¹}.Finite :=
    (finite_setOf_one_lt_valuation a.1⁻¹).preimage Subtype.val_injective.injOn
  refine .of_preimage (poles.subset ?_) character_surjective
  rintro ⟨P, off⟩ (zero : P.value a = 0)
  rw [P.value_eq_zero_iff P.deg_eq_one (a.2 P off)] at zero
  exact (P.1.val_lt_one_iff (by simpa)).1 zero

/-- If the complement of `Y` is finite, some function other than zero that is regular away from `x`
vanishes on this complement. -/
theorem exists_ne_zero_forall_eq_zero (finite : Yᶜ.Finite) :
    ∃ a ≠ (0 : x.affineRing), ∀ P ∉ Y, P a = 0 := by
  obtain ⟨s, regular, hs, -⟩ := x.exists_isSeparating_mem_affineRing
  lift s to x.affineRing using regular
  have ne (v) : s - algebraMap ℂ _ v ≠ 0 :=
    Subtype.coe_ne_coe.1 (sub_algebraMap_ne_zero_of_transcendental hs.transcendental v)
  refine ⟨∏ P ∈ finite.toFinset, (s - algebraMap ℂ _ (P s)),
    Finset.prod_ne_zero_iff.2 fun P _ ↦ ne _, fun P hP ↦ ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (i := P) (by simpa) (by simp)

/-- The complement of a finite set is connected, as it contains a set `a ≠ 0`. -/
theorem isConnected_of_finite_compl (finite : Yᶜ.Finite) : IsConnected Y :=
  have ⟨_, ne, zero⟩ := exists_ne_zero_forall_eq_zero finite
  isConnected_of_ne_zero_subset ne fun P ↦ not_imp_comm.1 (zero P)

/-! ### Plane models -/

variable (P c a) in
/-- The image of the point `P` in the plane with the coordinates `c` and `a`. -/
noncomputable abbrev AffinePoint.toPlane : ℂ × ℂ := (P c, P a)

variable (P e c a) in
/-- The different of the equation `e` of `(c, a)` is not zero at `P`: the plane curve is smooth at
the image of `P`, with the coordinate `c`. -/
abbrev AffinePoint.IsSimple : Prop := different e (P c) (P a) ≠ 0

namespace IsWeierstrassPair

variable (h : x.IsWeierstrassPair t c a e)
include h

omit [IsFunctionField ℂ L] in
/-- A point is a homomorphism, so its image in the plane solves the equation. -/
theorem isRoot_apply (P : x.AffinePoint) : IsRoot e (P c) (P a) :=
  have root : IsRoot e c a :=
    .of_map (e := .id ℂ) x.affineRing.val.commutes Subtype.val_injective h.isRoot
  root.algHom P

/-- The solutions of the equation `e` of the plane model `(c, a)` are the images `(P c, P a)` of the
points `P` of the curve. -/
theorem isRoot_iff {v w : ℂ} : IsRoot e v w ↔ ∃ P : x.AffinePoint, P.toPlane c a = (v, w) := by
  constructor
  · -- A solution gives a place at which `c` is finite. It is not `x`, so it defines a point.
    rw [← evalEval_polynomial_eq_zero, h.isMonicPlaneModel.evalEval_eq_zero_iff]
    rintro ⟨P, hv, hw⟩
    have off : P ≠ x := h.isMonic_fst.ne_of_mem h.pos_fst (fibre.valuation_le_one hv)
    exact ⟨character ⟨P, off⟩, Prod.ext (fibre.value_eq hv) (fibre.value_eq hw)⟩
  · rintro ⟨P, ⟨⟩⟩
    exact h.isRoot_apply P

omit [IsFunctionField ℂ L] in
theorem different_ne_zero : different e c a ≠ 0 := by
  rw [← map_ne_zero_iff x.affineRing.val Subtype.val_injective, AlgHom.map_different]
  exact right_ne_zero_of_mul <| x.ne_zero_of_valuation_eq <|
    h.valuation_mul_different (mod_cast h.pos_fst.ne')

/-- **Euler's lemma.** Let `G(c, a) = 0` be the Weierstrass equation of `c` and `a`. The product of
its different `∂G / ∂a` with a function without poles off `x` lies in each algebra that contains `c`
and `a`. -/
theorem different_mul_mem {T : Subalgebra ℂ x.affineRing} (fst : c ∈ T) (snd : a ∈ T) (b) :
    different e c a * b ∈ T := by
  -- The form `b dc` is regular wherever `c` is finite, as `b` and `dc` both are.
  have regular (P : Place ℂ L) (hP : P.1 c ≤ 1) : 0 ≤ P.ordForm (b.1 • diff ℂ c.1) :=
    P.le_ordForm_smul (b.2 P (h.isMonic_fst.ne_of_mem h.pos_fst hP)) le_rfl
      (P.ordForm_diff_nonneg hP)
  -- So Euler's lemma for plane models applies to the image of `T` in the function field.
  have mem : x.affineRing.val (different e c a * b) ∈ T.map x.affineRing.val := by
    rw [map_mul, AlgHom.map_different, different]
    refine h.isMonicPlaneModel.mem_of_smul_form_regular ?_ (pair_subset ⟨c, fst, rfl⟩ ⟨a, snd, rfl⟩)
    simpa only [Subalgebra.coe_val, mul_comm _ b.1, mul_smul,
      IsMonicPlaneModel.derivY_smul_form] using regular
  exact Subtype.val_injective.mem_set_image.1 mem

/-- All points but finitely many are simple and lie outside a given finite set `S`. -/
theorem finite_compl {S : Set x.AffinePoint} (finite : S.Finite) :
    {P | P.IsSimple c a e ∧ P ∉ S}ᶜ.Finite := by
  simpa only [compl_ofPred, not_and_or, not_not, AlgHom.map_different] using!
    (finite_zeros h.different_ne_zero).union finite

/-- A simple point is the only point with its image in the plane. -/
theorem eq_of_isSimple (simple : P.IsSimple c a e) (eq : Q.toPlane c a = P.toPlane c a) :
    Q = P := by
  obtain ⟨fst, snd⟩ := Prod.mk.inj eq
  ext b
  have same : Q (different e c a * b) = P (different e c a * b) :=
    h.different_mul_mem (T := Q.equalizer P) fst snd b
  simpa [AlgHom.map_different, fst, snd, simple] using same

/-- **The coordinate is a chart.** Let the plane curve of the pair `(c, a)` be a graph in the box
`N × W`. Then `c` is a homeomorphism `χ` from the part of the curve over the box onto `N`, and all
functions are holomorphic in the chart `χ`. -/
theorem exists_chart {g N W} (graph : IsGraphInBox e g N W) :
    ∃ χ : OpenPartialHomeomorph x.AffinePoint ℂ, ⇑χ = (· c) ∧
      (∀ Q, Q ∈ χ.source ↔ Q.toPlane c a ∈ N ×ˢ W) ∧ χ.target = N ∧
        ∀ b, AnalyticOnNhd ℂ (χ.symm · b) N := by
  -- Let `σ s` be the point over `(s, g s)`. There is no other point over the box.
  choose! σ hσ using
    fun s hs ↦ h.isRoot_iff.1 ((graph.isRoot_iff s hs _ (graph.mapsTo hs)).2 rfl)
  have fst : EqOn id (σ · c) N := fun s hs ↦ congrArg Prod.fst (hσ s hs).symm
  have snd : EqOn g (σ · a) N := fun s hs ↦ congrArg Prod.snd (hσ s hs).symm
  have inside (s) (hs : s ∈ N) : (σ s).toPlane c a ∈ N ×ˢ W := hσ s hs ▸ ⟨hs, graph.mapsTo hs⟩
  have simple {Q : x.AffinePoint} (hQ : Q.toPlane c a ∈ N ×ˢ W) : Q.IsSimple c a e :=
    graph.different_ne_zero _ hQ.1 _ hQ.2
  have only (Q : x.AffinePoint) (hQ : Q.toPlane c a ∈ N ×ˢ W) : σ (Q c) = Q :=
    have value : g (Q c) = Q a := (graph.isRoot_iff _ hQ.1 _ hQ.2).1 (h.isRoot_apply Q)
    h.eq_of_isSimple (simple hQ) ((hσ _ hQ.1).trans (Prod.ext rfl value))
  -- The ring `T` of the functions that are holomorphic along `σ` contains `c` and `a`. By Euler's
  -- lemma each function is a quotient of members of `T`.
  let T : Subalgebra ℂ x.affineRing :=
    { carrier := {b | AnalyticOnNhd ℂ (σ · b) N}
      mul_mem' hb hb' := by simpa using! hb.mul hb'
      add_mem' hb hb' := by simpa using! hb.add hb'
      algebraMap_mem' := by simp [analyticOnNhd_const] }
  have product (b) : AnalyticOnNhd ℂ (σ · (different e c a * b)) N :=
    h.different_mul_mem (T := T) (analyticOnNhd_id.congr graph.isOpen_fst fst)
      (graph.analyticOnNhd.congr graph.isOpen_fst snd) b
  have unit (s) (hs : s ∈ N) : σ s (different e c a) ≠ 0 :=
    ((σ s).map_different c a).trans_ne (simple (inside s hs))
  have holomorphic (b) : AnalyticOnNhd ℂ (σ · b) N :=
    ((product b).div (product 1) (by simpa using unit)).congr graph.isOpen_fst
      fun s hs ↦ by simp [unit s hs]
  -- In particular `σ` is continuous, so it is a homeomorphism with the inverse `c`.
  let χ : OpenPartialHomeomorph x.AffinePoint ℂ :=
    { toFun := (· c)
      invFun := σ
      source := {Q | Q.toPlane c a ∈ N ×ˢ W}
      target := N
      map_source' _ hQ := hQ.1
      map_target' := inside
      left_inv' := only
      right_inv' := fst.symm
      open_source := (graph.isOpen_fst.prod graph.isOpen_snd).preimage (by fun_prop)
      open_target := graph.isOpen_fst
      continuousOn_toFun := (ComplexPoint.continuous_apply c).continuousOn
      continuousOn_invFun := continuousOn_iff_continuous_domRestrict.2
        (continuous_iff.2 (holomorphic · |>.continuousOn.domRestrict)) }
  exact ⟨χ, rfl, fun _ ↦ .rfl, rfl, holomorphic⟩

end IsWeierstrassPair

/-! ### The Riemann surface -/

variable (P) in
/-- Near each point some function `c` is a chart in which all functions are holomorphic. -/
theorem AffinePoint.exists_chart : ∃ χ : OpenPartialHomeomorph _ ℂ, P ∈ χ.source ∧
    (∃ c : x.affineRing, ⇑χ = (· c)) ∧ ∀ b, AnalyticOnNhd ℂ (χ.symm · b) χ.target := by
  -- Take `a` of an order `k > 2 g`, and `c` of the order `k + 1` such that the equation `e` of
  -- `(c, a)` has no critical point with the value of `a` at `P`.
  let t := x.uniformizer
  obtain ⟨k, large⟩ := exists_gt (2 * genus ℂ L)
  obtain ⟨a, ha : x.IsMonic t k a⟩ := exists_isMonic x.deg_eq_one x.ord_uniformizer
    (mem_poleOrders_of_le x.deg_eq_one large.le)
  lift a to x.affineRing using ha.regular
  obtain ⟨c, e : Term (k + 1) k → ℂ, h : x.IsWeierstrassPair t c a e,
      apart : ∀ r ∈ criticalPoints e, r.2 ≠ P a⟩ :=
    ha.exists_forall_criticalPoints_notMem large.pos (Nat.lt_succ_of_lt large) (by simp)
      (finite_singleton (P a))
  lift c to x.affineRing using h.isMonic_fst.regular
  have root : IsRoot e (P c) (P a) := h.isRoot_apply P
  have simple : P.IsSimple c a e := fun zero ↦ apart (P.toPlane c a) ⟨root, zero⟩ rfl
  -- So the plane curve is a graph in a box about the image of `P`, over which `c` is a chart.
  obtain ⟨N, hN : N ∈ 𝓝 (P c), W, hW : W ∈ 𝓝 (P a), -, graphs⟩ :=
    root.exists_isGraphInBox simple univ_mem
  obtain ⟨g, graph : IsGraphInBox e g N W⟩ := graphs.self_of_nhds
  obtain ⟨χ, eq, source : ∀ Q, Q ∈ χ.source ↔ Q.toPlane c a ∈ N ×ˢ W, rfl, holomorphic⟩ :=
    h.exists_chart graph
  exact ⟨χ, (source P).2 ⟨mem_of_mem_nhds hN, mem_of_mem_nhds hW⟩, ⟨c, eq⟩, holomorphic⟩

/-- The charts of the curve are the functions that are local coordinates in which all functions are
holomorphic. -/
noncomputable instance : ChartedSpace ℂ x.AffinePoint where
  atlas := {χ | (∃ c : x.affineRing, ⇑χ = (· c)) ∧ ∀ b, AnalyticOnNhd ℂ (χ.symm · b) χ.target}
  chartAt P := P.exists_chart.choose
  mem_chart_source P := P.exists_chart.choose_spec.1
  chart_mem_atlas P := P.exists_chart.choose_spec.2

/-- The curve is a Riemann surface. -/
instance : IsManifold 𝓘(ℂ) ω x.AffinePoint := isManifold_of_contDiffOn _ _ _ <| by
  -- A transition is a function `c` read in the chart `χ`, so it is holomorphic.
  rintro χ χ' ⟨-, holomorphic⟩ ⟨⟨c, eq⟩, -⟩
  have transition : AnalyticOnNhd ℂ (χ' ∘ χ.symm) (χ.symm.trans χ').source :=
    eq ▸ (holomorphic c).mono inter_subset_left
  simpa using transition.contDiffOn_of_completeSpace

/-- The functions are holomorphic. -/
theorem contMDiff_apply (a) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun P : x.AffinePoint ↦ P a := by
  intro P
  have inChart : AnalyticAt ℂ ((chartAt ℂ P).symm · a) (chartAt ℂ P P) :=
    (chart_mem_atlas ℂ P).2 a _ (mem_chart_target ℂ P)
  exact contMDiffAt_iff_analyticAt.2 ⟨(ComplexPoint.continuous_apply a).continuousAt, inChart⟩

/-- A map from the upper half plane to the curve is holomorphic if all functions are holomorphic
along it. -/
theorem contMDiff_of_apply {p : ℍ → x.AffinePoint} (hp : ∀ a, CMDiff ω (p · a)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω p := by
  -- The chart at `p z` is a function `c`, so `p` read in this chart is `c` along `p`.
  intro z
  obtain ⟨c, eq : ⇑(chartAt ℂ (p z)) = (· c)⟩ := (chart_mem_atlas ℂ (p z)).1
  have inChart : CMDiffAt ω (chartAt ℂ (p z) ∘ p) z := eq ▸ hp c z
  exact contMDiffAt_iff_target.2 ⟨(continuous_iff.2 (hp · |>.continuous)).continuousAt, inChart⟩

/-- **Uniformisation theorem** for affine curves: the complement of a finite set has a holomorphic
covering by the upper half plane or by the complex plane. -/
theorem exists_isHolomorphicCovering (finite : Yᶜ.Finite) :
    (∃ p : ℍ → _, IsHolomorphicCovering p Y) ∨ ∃ p : ℂ → _, IsHolomorphicCovering p Y := by
  -- Some function separates two points of `Y`.
  have isOpen : IsOpen Y := isClosed_compl_iff.1 finite.isClosed
  have connected : IsConnected Y := isConnected_of_finite_compl finite
  obtain ⟨P, hP⟩ := connected.nonempty
  obtain ⟨Q, hQ, R, hR, ne⟩ := (infinite_of_mem_nhds P (isOpen.mem_nhds hP)).nontrivial
  obtain ⟨a, ne⟩ := DFunLike.exists_ne ne
  exact (contMDiff_apply a).exists_isHolomorphicCovering isOpen connected
    fun constant ↦ ne (constant hQ hR)

end Curve.Place

import Lib.Complex.Variety.Generic
import New.Mixed.Counting.PolynomialArc
import New.Mixed.Heights.LogKodaira

/-!
# Arcs in a fibre over the pure Shimura variety

This file verifies the hypothesis of `LogKodaira` in the fibres of a mixed Shimura variety over the
pure one; `Szpiro` reads it.
A point of the domain is `(y, v, s)`, with `y` in the pure base, `v` a real coordinate on
the abelian fibre and `s` a logarithm on the toric fibre. Its theta coordinates come in blocks
`exp (2 π i χ_o s) • f (ε_o v)`, where `f` is the vector of theta functions of level four and
`ε_o v` a linear image of `v` (`torusPoint`). The index `o`, the *kind*, is `none` or a coordinate
`k` of `s`; we have `ε_o v = v` and `χ_o s = 0` for `o = none`, and `χ_o s = -s k` for `o = k`. So a
fibre lies in a product of cones over the abelian variety.

Let `V` be Zariski closed in the projective model `𝒯`, and let `X`, defined over a number field
`k ⊆ ℂ`, be a subvariety of the fibre of `V` through an optimal point `p`. Main result
(`isNotRuledByParabolas`): no nonzero vector field over `k` moves the points of `X` along arcs with
`v` linear and `s` quadratic in the time. Near `p` the points of the fibre are analytic functions of
their theta coordinates (`exists_analytic_lift_in_fibre`), so integral curves lift to the domain;
and no nonconstant parabola in a fibre of `V` passes near `p`
(`New.Mixed.Counting.PolynomialArc`).
-/

open Complex Filter Matrix Set Topology
open scoped Real

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {p : M.Point} {V : Set M.Point}

variable {𝒯 : M.ThetaTower} (hV : 𝒯.model.IsClosed V) {r}
  (hr : Proportional (𝒯.pureTower.baseModel.θ p.y) r)
include hV hr

/-- **Points of a fibre are analytic functions of their theta coordinates.** The coordinate vector
of `p` is the Segre product of its theta coordinates `y` and the coordinates `r` of its image `p.y`
in the pure Shimura variety. There is a map `q` from vectors to points, analytic at `y`, with
`q y = p` and this property near `y`: if `w ⊗ r` is the coordinate vector of a point of the closed
set `V`, then `q w` is a point of `V` above `p.y` whose theta coordinates are proportional to
`w`. -/
theorem exists_analytic_lift_in_fibre {y} (hy : Proportional (M.thetaCoord p) y)
    (hp : p ∈ M.domain) : ∃ q, AnalyticAt ℝ q y ∧ q y = p ∧ ∀ᶠ w in 𝓝 y,
      segreProduct w r ∈ 𝒯.model.cone V →
        (q w ∈ V ∧ (q w).y = p.y) ∧ Proportional (M.unitaryCoord (q w)) w := by
  -- Apply a local inverse `s` of `θ` to `w ⊗ r`. Near `p` it recovers the points of the domain, and
  -- their pure points are told apart from `p.y` by the pure model.
  let θ₀ := 𝒯.pureTower.baseModel.θ
  let G (w : Option β × ThetaChar α 4 → ℂ) := segreProduct w r
  have hG : AnalyticAt ℝ G y :=
    .pi fun i ↦ (analyticAt_pi_iff.1 analyticAt_id i.1).mul analyticAt_const
  have base_point : Proportional (𝒯.θ p) (G y) := hy.segreProduct hr
  obtain ⟨s, hs, inverse⟩ := 𝒯.isLocalEmbedding.exists_holomorphic_local_leftInverse hp base_point
  have below : Tendsto Point.y (𝓝[M.domain] p) (𝓝[M.pure.domain] p.y) :=
    (Point.y (M := M)).continuous.continuousWithinAt.tendsto_nhdsWithin fun _ mem ↦ mem
  have injective : ∀ᶠ z in 𝓝[M.pure.domain] p.y, Proportional (θ₀ p.y) (θ₀ z) → p.y = z :=
    (𝒯.pureTower.baseModel.isLocalEmbedding.eventually_eq_of_proportional
      hp).curry.self_of_nhdsWithin hp
  let N := {x : M.Point | (∀ w, Proportional (𝒯.θ x) w → s w = x) ∧
    (Proportional (θ₀ p.y) (θ₀ x.y) → p.y = x.y)}
  have near : N ∈ 𝓝[M.domain] p := inverse.and (below.eventually injective)
  refine ⟨s ∘ G, (hs.analyticOnNhd (G y) rfl).comp hG,
    inverse.self_of_nhdsWithin hp _ base_point, ?_⟩
  -- If some `x ∈ V` lies above `w ⊗ r`, so does a point `x'` in the neighbourhood `N` of `p`. It is
  -- the lift.
  let θ (x : M.domain) := 𝒯.θ x
  have close : ∀ᶠ v in 𝓝 (G y), v ∈ coneOver θ univ → v ∈ coneOver θ ((↑) ⁻¹' N) :=
    𝒯.isUniformization.eventually_mem_coneOver ⟨p, hp⟩ _ base_point _
      (preimage_coe_mem_nhds_subtype.2 near)
  filter_upwards [hG.continuousAt.eventually close] with w close ⟨x, hx, above⟩
  obtain ⟨x', ⟨recovers, in_fibre⟩, above' : Proportional (𝒯.θ x') (G w)⟩ :=
    close ⟨⟨x, hV.subset hx⟩, trivial, above⟩
  obtain ⟨fibre, base⟩ : Proportional (M.thetaCoord x') w ∧ Proportional (θ₀ x'.1.y) r :=
    (proportional_segreProduct_iff coord_ne_zero (𝒯.pureTower.baseModel.ne_zero _ x'.2)).1 above'
  have lift : (s ∘ G) w = x' := recovers _ above'
  rw [lift]
  exact ⟨⟨hV.mem_of_proportional hx x'.2 (above.trans above'.symm),
    (in_fibre (hr.trans base.symm)).symm⟩, (M.proportional_unitaryCoord _).trans fibre⟩

/-! ### Integral curves in a fibre

Let `X` be a subvariety through `p` of the fibre of `V` over the pure point `p.y`, which has the
coordinates `r`. Let `X` be defined over a number field `k ⊆ ℂ`; vector fields are derivations over
`k`. Precisely, the ring `R` of an affine chart of `X` holds the coordinates `x`, which generate the
function field `K` over `k`; all complex points of `R` lie in the fibre, and `p` is the complex
point `z`. -/

open FunctionField

variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [Algebra k ℂ]
  {R : Subalgebra k K} [Algebra.FiniteType k R] {x : Option β × ThetaChar α 4 → R}
  (generates : IntermediateField.adjoin k (range (R.val ∘ x)) = ⊤)
  (fibre : ∀ φ : ComplexPoint k R, segreProduct (φ ∘ x) r ∈ 𝒯.model.cone V)
  (z : ComplexPoint k R) (hz : Proportional (M.thetaCoord p) (z ∘ x))
include generates fibre hz

/-- **Existence of lifted curves.** Let `X ∋ p` be the subvariety of the fibre of `V`, defined over
the number field `k`, with affine ring `R`, coordinates `x` and function field `K`. Each vector
field `D` on `X`, a derivation of `K` over `k`, has an integral curve that lifts to an analytic arc
`q` of points of `V` above `p.y`, starting in a given neighbourhood `N` of `p`. The curve is given
by the map `Φ` that takes each element of `K` to the germ of its values along it, and `D` to
`d / dt`. The values of `x` are proportional to the theta coordinates of `q t`, whose block `o` is
an exponential in the toric component of `q t` (`character`) times the theta functions at a linear
image of the abelian component (`torusPoint`); this is `IsLiftedCurve`. -/
theorem exists_isLiftedCurve (hp : p ∈ M.domain) (D : Derivation k K K) {N} (hN : N ∈ 𝓝 p) :
    ∃ Φ q, AnalyticAt ℝ q 0 ∧ q 0 ∈ N ∧ (∀ᶠ t in 𝓝 0, q t ∈ V ∧ (q t).y = p.y) ∧
      IsLiftedCurve (R.val ∘ x) D Φ ((M.τ p.y).unitaryThetaVector 4)
        (fun o t ↦ M.torusPoint o (q t)) fun o t ↦ 2 * π * I * character ℂ o (q t).s := by
  -- Generic points are dense. Take one, `φ`, so close to `z` that the local section `s` lifts the
  -- points of the fibre near it.
  obtain ⟨s, hs, origin, lift⟩ := exists_analytic_lift_in_fibre hV hr hz hp
  have coordinates : Continuous fun φ : ComplexPoint k R ↦ φ ∘ x := by fun_prop
  let IsLifted (w) := (s w ∈ V ∧ (s w).y = p.y) ∧ Proportional (M.unitaryCoord (s w)) w
  have near : ∀ᶠ w₀ in 𝓝 (z ∘ x), s w₀ ∈ N ∧ AnalyticAt ℝ s w₀ ∧
      ∀ᶠ w in 𝓝 w₀, segreProduct w r ∈ 𝒯.model.cone V → IsLifted w :=
    (hs.continuousAt.eventually_mem (origin ▸ hN)).and
      (hs.eventually_analyticAt.and lift.eventually_nhds)
  obtain ⟨φ, generic : Function.Injective φ, start_mem, analytic, lift_near⟩ :=
    ComplexPoint.dense_injective.inter_nhds_nonempty ((coordinates.tendsto z).eventually near)
  -- Take the integral curve `γ` through `φ`. Its coordinates form an analytic arc `g` in the fibre,
  -- which `s ∘ g` lifts. The map `Φ` takes elements of `R` to their values on `γ` (`values`) and
  -- `D` to `d / dt` (`solves`).
  have := Subalgebra.isFractionRing_of_adjoin_eq_top generates (range_subset_iff.2 (x · |>.2))
  obtain ⟨γ, Φ, rfl, values, solves⟩ := D.exists_algHom_germ generic
  let g (t : ℝ) := γ t ∘ x
  have arc : AnalyticAt ℝ g 0 := .pi fun i ↦ (values (x i)).1
  have hq : AnalyticAt ℝ (s ∘ g) 0 := .comp analytic arc
  have lifts : ∀ᶠ t in 𝓝 0, IsLifted (g t) :=
    (arc.continuousAt.eventually lift_near).mono fun t lifted ↦ lifted (fibre (γ t))
  -- The points `ζ_o` and the exponents `u_o` are linear functions of the lift.
  exact ⟨Φ, s ∘ g, hq, start_mem, lifts.mono fun _ ↦ And.left, {
    derivation := solves
    analyticAt_point o := ((M.torusPoint o).analyticAt _).comp hq
    analyticAt_exponent o := analyticAt_const.mul <|
      ((character ℂ o).toContinuousLinearMap.analyticAt _).restrictScalars.comp
        (((Point.s (M := M)).analyticAt _).comp hq)
    ratio i j := by
      -- The values `g t i / g t j` are ratios of unitary coordinates, each of which is by
      -- definition an exponential times a theta function.
      refine (Germ.map_div_eq_ofFun (values (x i)).2 (values (x j)).2).trans (Germ.coe_eq.2 ?_)
      filter_upwards [lifts] with t ⟨⟨_, y_eq⟩, proportional⟩
      simpa [unitaryCoord, y_eq, exp_sub, field] using! proportional.div_eq i j }⟩

/-- **Subvarieties over a number field through an optimal point are not ruled by parabolas.** Let
`p` be an optimal point of `V` (`IsOptimalPoint`). Let `X ∋ p` be the subvariety of the fibre of
`V`, defined over the number field `k`, with affine ring `R` and function field `K`, and let one of
its coordinates `x` be `1`. Then no block of `x` vanishes on `X`, and each nonzero derivation of `K`
over `k` has a lifted integral curve (`IsLiftedCurve`) that is no parabola: it fails to be both
linear in the abelian and quadratic in the toric component (`IsParabola`). -/
theorem isNotRuledByParabolas (optimal : 𝒯.specialStructure.IsOptimalPoint V p) {j}
    (one : x j = 1) :
    IsNotRuledByParabolas k (R.val ∘ x) ((M.τ p.y).unitaryThetaVector 4) := by
  -- No block vanishes on `X`, as none vanishes at `p`.
  choose e ne using M.exists_coord_ne_zero p
  refine ⟨⟨e, fun o ↦ ?_⟩, fun D ↦ ?_⟩
  · simpa using ne_zero_of_map (hz.apply_ne_zero (ne o))
  -- Take a lift `q` that starts so close to `p` that no parabola in the fibre passes through `q 0`.
  obtain ⟨Φ, q, hq, no_parabola, mem, curve⟩ := exists_isLiftedCurve hV hr generates fibre z hz
    (hV.subset optimal.mem) D (eventually_eq_zero_of_parabola_mem hV optimal)
  refine ⟨Φ, _, _, curve, fun ⟨linear, third⟩ ↦ ?_⟩
  obtain ⟨ν, line⟩ := linear none
  -- Let `ε_none v` be linear (`line`), and let the differences of the exponents, among them the
  -- `-2 π i s o`, have the third derivative zero (`third`). Then `q` is a parabola in `V`, so
  -- rests.
  let s (t) := (q t).s
  have analytic : AnalyticAt ℝ s 0 := ((Point.s (M := M)).analyticAt _).comp hq
  have quadratic (o) : iteratedDeriv 3 (s · o) =ᶠ[𝓝 0] 0 :=
    (third (some o) none).mono fun t zero ↦ by simpa [iteratedDeriv_succ, Pi.sub_def] using zero
  let a : M.Point := .mk 0 ν (deriv s 0)
  let b : M.Point := .mk 0 0 ((2⁻¹ : ℝ) • iteratedDeriv 2 s 0)
  have parabola : ∀ᶠ t in 𝓝 0, q t = q 0 + t • a + t ^ 2 • b := by
    filter_upwards [mem, line, analytic.eventually_eq_taylor .proj (fun _ ↦ funext) quadratic]
      with t ⟨_, y_eq⟩ line taylor
    refine Point.ext ?_ ?_ (taylor.trans ?_)
    · -- The component `y` is constant.
      simp [a, b, y_eq, mem.self_of_nhds.2]
    · -- The component `v = ε_none v` is linear.
      simpa [a, b, torusPoint_apply, ε_none] using line
    · -- The component `s` is its Taylor polynomial of degree two.
      simp [a, b, s, Finset.sum_range_succ, smul_smul, div_eq_mul_inv]
  have zero : a = 0 ∧ b = 0 :=
    no_parabola a b rfl rfl ((parabola.and mem).mono fun t ⟨eq, mem, _⟩ ↦ eq ▸ mem)
  have rests : ∀ᶠ t in 𝓝 0, q t = q 0 := by simpa [zero] using parabola
  -- Hence the coordinates `x i = x i / x j` have constant values, and `D` annihilates these
  -- generators.
  have annihilates (i) : D (x i / x j) = 0 :=
    (eq_zero_iff_of_map_eq (curve.derivation (curve.ratio i j))).2 <|
      (EventuallyEq.deriv (rests.mono fun t eq ↦ by rw [eq])).trans (.of_eq (deriv_const' _))
  exact D.ext fun c ↦ D.apply_eq_zero_of_mem_adjoin
    (forall_mem_range.2 (by simpa [one] using annihilates)) (generates.ge trivial)

end PolarizedMixedDatum.ThetaTower

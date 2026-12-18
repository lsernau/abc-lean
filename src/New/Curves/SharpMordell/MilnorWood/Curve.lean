import Lib.Complex.ArcMonodromy
import Lib.Complex.RiemannDomain.Bounded
import New.Curves.SharpMordell.MilnorWood.PoleOrder
import New.Curves.SharpMordell.MilnorWood.Connection

/-!
# The `L²` Milnor–Wood inequality on a curve

This file proves the analytic input of the sharp Mordell inequality: the monodromy of a punctured
curve is bounded by the poles of a square summable section. The curve is presented as a finite cover
`Y / H` of a punctured plane `Y / P`: here `q : Y → ℂ` is a local homeomorphism whose fibres are the
orbits of a group `P`, and `H ⊆ P` has finite index. For `y² = x`, `x ≠ 0`, take `q = exp`,
`P = 2πi ℤ` and `H = 4πi ℤ`. The monodromy is a homomorphism `ρ : H → G` to a group with points
`L g ∈ ℝ` like an orbit of lifted circle homeomorphisms: `g` has *translation number* `r` if
`L (gⁿ) - n r` is bounded. A *section* is a holomorphic map `Φ : Y → ℓ²(G)` with
`Φ (h • y) (ρ h * i) = Φ y i` (`IsHolomorphicSection`).

Let `Y` be connected and `Φ ≠ 0` a section with pole orders at most `b` at the punctures. Then the
translation numbers of the loops round the punctures, whose sum is the Euler number, satisfy
`∑ r ≤ 2 ∑ b` (`IsHolomorphicSection.milnor_wood_inequality`). The 1-form `connectionForm` of `Φ`
descends to the curve with nonnegative curl. So its periods at the punctures have sum at most `0`
(Stokes), and each is at least `r - 2 b - ε`. The inequality is used by `MilnorWood.Variety`, and
the sections also by `MilnorWood.Limit`.

The classical bound is `∑ r ≤ -χ`, if the punctured curve has Euler characteristic `χ ≤ 0`. A cover
of degree `d` has genus at most `1 - d χ / 2`, so for integers `b` Riemann–Roch gives at least
`d (∑ b + χ / 2)` independent functions with poles at most `b`. On the covers given by the finite
quotients of a residually finite `G`, a limit of their vectors of conjugates is a section `Φ ≠ 0`
once `2 ∑ b > -χ` (`MilnorWood.Limit`).
-/

open Complex Filter CircleLiftOrbit Set Topology
open scoped Real lp

namespace RiemannDomain

variable {Y G : Type} [TopologicalSpace Y] [Group G]

/-!
### Sections

In this part `Y` lies over a complex normed space `E`; in the later parts `E` is `ℂ`.
-/

section Sections

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : RiemannDomain Y E} [Group H]
  [MulAction H Y] {ρ : H →* G} {Φ : Y → ℓ²(G, ℂ)}

variable (q ρ Φ) in
/-- `Φ` is a holomorphic map to `ℓ²(G)` that is equivariant for `ρ : H → G`: a holomorphic section
of the flat Hilbert bundle on `Y / H` associated with `ℓ²(G)`. -/
structure IsHolomorphicSection : Prop where
  holomorphic : q.Holomorphic Φ
  /-- Equivariance, coordinate by coordinate. -/
  smul_apply (h : H) (i : G) (z : Y) : Φ (h • z) (ρ h * i) = Φ z i

/-- The norm of a section is invariant. -/
theorem IsHolomorphicSection.norm_smul (hΦ : q.IsHolomorphicSection ρ Φ) (h : H) (z) :
    ‖Φ (h • z)‖ = ‖Φ z‖ :=
  lp.norm_eq_of_apply_mul (hΦ.smul_apply h · z)

/-- Let the path `τ` be moved by an element of `H` under `ζ ↦ ζ + 2πi`, and be holomorphic on the
half plane `re ζ ≤ a`. There a section is holomorphic along `τ`, and its norm has the period
`2πi`. -/
theorem IsHolomorphicSection.hasPeriodicNorm (hΦ : q.IsHolomorphicSection ρ Φ) {τ : ℂ → Y} {h : H}
    {a : ℝ} (turn : ∀ ζ, τ (ζ + 2 * π * Complex.I) = h • τ ζ)
    (hτ : ∀ ⦃ζ : ℂ⦄, ζ.re ≤ a → q.IsHolomorphicAt τ ζ) : HasPeriodicNorm (Φ ∘ τ) a where
  analyticAt _ hζ := hΦ.holomorphic.analyticAt_comp (hτ hζ)
  periodic ζ := by simp [turn, hΦ.norm_smul]

end Sections

/-!
### The trace of the connection form

The *connection form* of a holomorphic map to `ℓ²(G) ∖ 0` is a `G`-invariant real 1-form with
nonnegative curl, built in `MilnorWood.Connection`. To apply Stokes' theorem we push it forward from
the curve to the plane.
-/

variable {q : RiemannDomain Y ℂ} {P : Type} [Group P] [MulAction P Y] [ContinuousConstSMul P Y]
  {H : Subgroup P} [Fintype (P ⧸ H)] {ρ : H →* G} (L : CircleLiftOrbit G) {Φ : Y → ℓ²(G, ℂ)}
  [ConnectedSpace Y]

variable (q H Φ) in
/-- The 1-form on the plane to which the proof of the Milnor–Wood inequality applies Stokes'
theorem: the *trace of the connection form*, from the curve `Y / H` to the plane, for the section
`Φ` and the orbit on the line `L`. Choose a point above `ξ`, move it by one element of each coset
of `H`, and add the forms `connectionForm` of `Φ` on the *sheets* (local inverses of `q`) through
these points. It has nonnegative curl, and its periods bound translation numbers. -/
noncomputable def connectionFormTrace (ξ : ℂ) : ℂ →L[ℝ] ℝ :=
  ∑ c : P ⧸ H, L.connectionForm (Φ ∘ q.sheet (c.out⁻¹ • Function.invFun q ξ)) ξ

variable (fibres : ∀ {y z}, q y = q z ↔ y ∈ MulAction.orbit P z)
include fibres

omit [ContinuousConstSMul P Y] [ConnectedSpace Y] in
/-- A map `τ` to `Y` and its translates lift the same map to the plane. -/
theorem comp_smul_eq {X : Type} (γ : P) (τ : X → Y) : q ∘ (γ • τ) = q ∘ τ :=
  funext fun _ ↦ fibres.2 ⟨γ, rfl⟩

namespace IsHolomorphicSection

variable (hΦ : q.IsHolomorphicSection ρ Φ)
include hΦ

omit [Fintype (P ⧸ H)] [ConnectedSpace Y] in
/-- The translates of a section by members of `P` are holomorphic. -/
theorem holomorphic_comp_smul (γ : P) : q.Holomorphic (Φ ∘ (γ • id)) :=
  hΦ.holomorphic.comp (continuous_const_smul γ) <| by
    rw [q.comp_smul_eq fibres]
    exact q.holomorphic_proj

section Lift

variable {ψ : ℂ → ℂ} {ζ : ℂ} {τ : ℂ → Y} (hψ : DifferentiableAt ℝ ψ ζ) (hτ : ContinuousAt τ ζ)
  (lifts : q ∘ τ =ᶠ[𝓝 ζ] ψ)
include hψ hτ lifts

omit [Fintype (P ⧸ H)] [ConnectedSpace Y] in
/-- **The connection form descends to the curve.** Let `τ` lift a map `ψ` near `ζ`, and let `Φ` be
analytic and nonzero along `τ` at `ζ`. Its connection form along `τ` is the pull-back along `ψ` of
the form on the sheet through any point `h • τ ζ` with `h ∈ H`. -/
theorem connectionForm_comp (regular : IsNonzeroAnalyticAt (Φ ∘ τ) ζ) (h : H) :
    L.connectionForm (Φ ∘ τ) ζ = pullbackForm (L.connectionForm (Φ ∘ q.sheet (h • τ ζ))) ψ ζ := by
  -- The lift `h • τ` of `ψ` runs on the sheet `s`.
  set s := q.sheet (h • τ ζ)
  have moved : q ∘ (h.1 • τ) =ᶠ[𝓝 ζ] ψ := by rwa [q.comp_smul_eq fibres]
  have on_sheet : ∀ᶠ η in 𝓝 ζ, h • τ η = s (ψ η) :=
    q.eventuallyEq_sheet_comp (hτ.const_smul h.1) moved
  -- So `Φ ∘ s ∘ ψ` is the left translate of `Φ ∘ τ` by `ρ h`, which keeps the form.
  have translate : ∀ᶠ η in 𝓝 ζ, ∀ i, Φ (s (ψ η)) (ρ h * i) = Φ (τ η) i := by
    filter_upwards [on_sheet] with η on_sheet i
    rw [← on_sheet, hΦ.smul_apply]
  have analytic : AnalyticAt ℂ (Φ ∘ s) (ψ ζ) := by
    rw [← moved.eq_of_nhds]
    exact hΦ.holomorphic _
  have ne : Φ (s (ψ ζ)) ≠ 0 := by
    rw [← on_sheet.self_of_nhds, ← norm_ne_zero_iff, hΦ.norm_smul, norm_ne_zero_iff]
    exact regular.ne_zero
  exact IsNonzeroAnalyticAt.connectionForm_eq_pullbackForm L ⟨analytic, ne⟩ hψ regular translate

/-- **The pull-back of the trace.** Let `τ` lift a map `ψ` near `ζ`, and let the translates of `Φ`
be analytic and nonzero along `τ` at `ζ`. Then the pull-back of the trace along `ψ` is the sum of
the connection forms of the translates along `τ`. -/
theorem pullbackForm_connectionFormTrace
    (regular : ∀ c : P ⧸ H, IsNonzeroAnalyticAt (Φ ∘ (c.out⁻¹ • τ)) ζ) :
    pullbackForm (q.connectionFormTrace H L Φ) ψ ζ =
      ∑ c : P ⧸ H, L.connectionForm (Φ ∘ (c.out⁻¹ • τ)) ζ := by
  -- The point chosen above `ψ ζ` is some `γ • τ ζ`, and `γ` permutes the cosets. Let `ω y` be the
  -- pull-back of the form on the sheet through `y`.
  have same_fibre : q (Function.invFun q (ψ ζ)) = q (τ ζ) :=
    lifts.eq_of_nhds ▸ Function.invFun_eq ⟨_, rfl⟩
  obtain ⟨γ, eq : γ • τ ζ = Function.invFun q (ψ ζ)⟩ := fibres.1 same_fibre
  let ω (y : Y) := pullbackForm (L.connectionForm (Φ ∘ q.sheet y)) ψ ζ
  calc _ = ∑ c : P ⧸ H, ω (c.out⁻¹ • γ • τ ζ) := by
        rw [pullbackForm, connectionFormTrace, ← eq, ContinuousLinearMap.finsetSum_comp]
    _ = ∑ c : P ⧸ H, ω ((γ • c).out⁻¹ • γ • τ ζ) :=
        (Equiv.sum_comp (MulAction.toPerm γ) _).symm
    _ = _ := Fintype.sum_congr _ _ fun c ↦ ?_
  -- The point for `γ • c` differs by a member of `H` from that of the lift `τ' = c⁻¹ • τ`.
  let τ' := c.out⁻¹ • τ
  have lifts' : q ∘ τ' =ᶠ[𝓝 ζ] ψ := by rwa [q.comp_smul_eq fibres]
  obtain ⟨h, out_eq⟩ : ∃ h : H, (γ • c).out = γ * c.out * h := by
    rw [← MulAction.Quotient.mk_smul_out]
    exact QuotientGroup.mk_out_eq_mul H (γ • c.out)
  calc ω ((γ • c).out⁻¹ • γ • τ ζ) = ω (h⁻¹ • τ' ζ) := by
        simp [τ', out_eq, mul_smul, Subgroup.smul_def]
    _ = L.connectionForm (Φ ∘ τ') ζ :=
        (hΦ.connectionForm_comp L fibres hψ (hτ.const_smul _) lifts' (regular c) h⁻¹).symm

end Lift

/-- Where no translate of `Φ` vanishes, the trace is continuously differentiable and has nonnegative
curl. -/
theorem curl_connectionFormTrace_nonneg {y} (ne : ∀ c : P ⧸ H, Φ (c.out⁻¹ • y) ≠ 0) :
    ContDiffAt ℝ 1 (q.connectionFormTrace H L Φ) (q y) ∧
      0 ≤ curl (q.connectionFormTrace H L Φ) (q y) := by
  -- Near `q y` it is the sum of the connection forms on the sheet through `y`.
  let f (c : P ⧸ H) := Φ ∘ (c.out⁻¹ • ⇑(q.sheet y))
  have nonzero (c : P ⧸ H) : IsNonzeroAnalyticAt (f c) (q y) :=
    ⟨hΦ.holomorphic_comp_smul fibres _ y, by simpa [f] using ne c⟩
  have sum_eq : q.connectionFormTrace H L Φ =ᶠ[𝓝 (q y)] fun ξ ↦ ∑ c, L.connectionForm (f c) ξ := by
    filter_upwards [(q.eventually_apply_sheet y).eventually_nhds, q.sheet_source_mem_nhds y,
      eventually_all.2 fun c ↦ (nonzero c).eventually] with ξ lifts mem nonzero
    simpa [pullbackForm] using hΦ.pullbackForm_connectionFormTrace L fibres differentiableAt_id
      ((q.sheet y).continuousAt mem) lifts nonzero
  choose smooth nonneg using fun c ↦ (nonzero c).curl_connectionForm_nonneg L
  rw [curl_congr sum_eq, curl_sum fun c _ ↦ (smooth c).differentiableAt one_ne_zero]
  exact ⟨(ContDiffAt.sum fun c _ ↦ smooth c).congr_of_eventuallyEq sum_eq,
    Finset.sum_nonneg fun c _ ↦ nonneg c⟩

/-!
### The inequality

The *ends* of the curve over a point `e` of `ℙ¹` are its branches over a punctured disc about `e`.
As in Puiseux expansions, write the local parameter at `e` as `s ^ N`, with one `N` that removes all
ramification; then the cosets of `H` index the ends at every `e`, puncture or not. A point of the
completed curve with ramification index `m` gives `m` ends, each of which winds `N / m` times round
it, so every point counts `N` times. For `y² = x` take `N = 2`: the ends are `y = ± s` at `0` (one
point), and `y = ± √(e + s²)` at `e ∈ ℂˣ` (two points).

The point of the plane with local parameter `w` at `e` is `endParam e w`, which is `e + w`, or
`1 / w` for `e = ∞`. Lifts to `Y` are functions of `ζ = log s`, and `s → 0` is `re ζ → -∞`. The
hypothesis `IsArcLift q (fun s ↦ endParam e (s ^ N)) h τ` says that `τ` is continuous, that
`τ (ζ + 2πi) = h • τ ζ`, and that for `re ζ` small `q (τ ζ)` is
`endLogParam e N ζ = endParam e (exp (N ζ))`. The letter `I` is `√(-1)`.
-/

omit fibres [Fintype (P ⧸ H)] [ContinuousConstSMul P Y] in
/-- **The period at an end.** Let `τ` lift the punctured disc at `e ∈ ℙ¹` with local parameter
`s ^ N`, in the coordinate `ζ = log s`, and let the turn `ζ ↦ ζ + 2π I` act on it through `h`. Let
`ρ h` have the translation number `r`, and let the section `Φ ≠ 0` be `O(|s| ^ (-b))` along `τ`.
Then `Φ ∘ τ` has no zeros near the end, that is, for `re ζ` small. And the *period*, the integral of
its connection form from `x` to `x + 2π I`, has a lower limit of at least `r - 2 b` as `x → -∞`. -/
theorem eventually_le_lineIntegral (ne : Φ ≠ 0) {e : Option ℂ} {N : ℕ+} {h : H} {τ : ℂ → Y}
    {b r : ℝ} (lift : IsArcLift q (fun s ↦ endParam e (s ^ (N : ℕ))) h τ)
    (pole : (Φ ∘ τ) =O[atBot.comap re] fun ζ ↦ ‖exp ζ‖ ^ (-b))
    (translates : L.HasTranslationNumber (ρ h) r) :
    (∀ᶠ ζ in atBot.comap re, IsNonzeroAnalyticAt (Φ ∘ τ) ζ) ∧
      ∀ a < r - 2 * b, ∀ᶠ x in atBot, a ≤ lineIntegral (L.connectionForm (Φ ∘ τ)) x := by
  -- The map `Φ ∘ τ` has a periodic norm. It is not zero, so it has an order `β ≤ b`.
  obtain ⟨c, -, lifts : ∀ ⦃ζ : ℂ⦄, ζ.re ≤ c → q ∘ τ =ᶠ[𝓝 ζ] endLogParam e N⟩ :=
    (atBot_basis.comap re).eventually_iff.1 (eventually_nhds_of_comap_re lift.lifts)
  have periodic : HasPeriodicNorm (Φ ∘ τ) c := hΦ.hasPeriodicNorm lift.turn fun ζ far ↦
    ⟨lift.continuous.continuousAt, (analyticAt_endLogParam e N ζ).congr (lifts far).symm⟩
  obtain ⟨w, hw, w_ne⟩ : ∃ w, w.re < c ∧ Φ (τ w) ≠ 0 := by
    -- The lift is open at a point `x`, so its image meets the dense set where `Φ ≠ 0`.
    obtain ⟨x, lt⟩ := exists_lt c
    have image : τ '' {w | w.re < c} ∈ 𝓝 (τ x) :=
      q.nhds_le_map_of_lifts lift.continuous.continuousAt (lifts lt.le) (isOpenMap_endLogParam e N)
        (image_mem_map ((continuous_re.tendsto x).eventually_lt_const lt))
    obtain ⟨_, w_ne, w, hw, rfl⟩ := (hΦ.1.dense_ne_zero ne).inter_nhds_nonempty image
    exact ⟨w, hw, w_ne⟩
  obtain ⟨β, β_le, nonzero, order⟩ := periodic.exists_isLittleO_deriv_add pole hw w_ne
  -- So `f = Φ ∘ τ` has no zeros far to the left, where `f' + β f = o(f)` bounds the period.
  have regular : ∀ᶠ ζ in atBot.comap re, IsNonzeroAnalyticAt (Φ ∘ τ) ζ := by
    filter_upwards [tendsto_comap.eventually_le_atBot c, nonzero] with ζ far ne
    exact ⟨periodic.analyticAt far, ne⟩
  have turn (ζ i) : Φ (τ (ζ + 2 * π * I)) (ρ h * i) = Φ (τ ζ) i := by
    rw [lift.turn, hΦ.smul_apply]
  exact ⟨regular, fun a lt ↦
    translates.eventually_le_lineIntegral_connectionForm turn regular order (by linarith)⟩

variable {L} in
/-- **`L²` Milnor–Wood inequality.** Let `Φ ≠ 0` be a section, and let translation numbers in `G` be
measured by the orbit `L`. An end is a pair `(e, c)` of a point `e ∈ ℙ¹` (a term of `Option ℂ`, with
`none` for `∞`) and a coset `c` of `H`. For each `e` the map `τ e` lifts the punctured disc with
local parameter `s ^ N`, in the coordinate `ζ = log s`, and the arc of the end `(e, c)` is its
translate `c.out⁻¹ • τ e`. At this end:
* `h e c ∈ H` is the loop: a turn of `s` acts on the arc through it (`lift`);
* `b e c` bounds the pole order: `Φ = O(|s| ^ (-b e c))` along the arc as `s → 0` (`poles`);
* `r e c` is the translation number of `ρ (h e c)` (`translates`).

For every large enough finite set `B ⊆ ℂ` the sum of the `r e c` over `e ∈ B ∪ {∞}`
(`B.insertNone`) and all `c` is at most twice the sum of the `b e c`.

Large sets `B` stand in for a list of the punctures. An end at an ordinary point of the curve has
`r = 0` and allows `b = 0`, or a negative `b` at a zero of `Φ`. Both `r` and `b` are measured in
`s`, so each point of the completed curve counts `N` times on both sides. On the curve `ℂˣ` the
loops at `0` and `∞` have opposite translation numbers, and the inequality says `0 ≤ ∑ b`: a section
has no more zeros than poles. -/
theorem milnor_wood_inequality (ne : Φ ≠ 0) {N : ℕ+} {τ : Option ℂ → ℂ → Y}
    {h : Option ℂ → P ⧸ H → H} {r b : Option ℂ → P ⧸ H → ℝ}
    (lift : ∀ e c, IsArcLift q (fun s ↦ endParam e (s ^ (N : ℕ))) (h e c) (c.out⁻¹ • τ e))
    (poles : ∀ e c, (Φ ∘ (c.out⁻¹ • τ e)) =O[atBot.comap re] fun ζ ↦ ‖exp ζ‖ ^ (-b e c))
    (translates : ∀ e c, L.HasTranslationNumber (ρ (h e c)) (r e c)) :
    ∀ᶠ B : Finset ℂ in atTop,
      ∑ e ∈ B.insertNone, ∑ c, r e c ≤ 2 * ∑ e ∈ B.insertNone, ∑ c, b e c := by
  -- The translates of `Φ` have no zeros over small punctured discs about the points `e`. These
  -- discs cover the plane up to a finite set.
  choose regular period using fun e c ↦
    hΦ.eventually_le_lineIntegral L ne (lift e c) (poles e c) (translates e c)
  let f (e) (c : P ⧸ H) := Φ ∘ (c.out⁻¹ • τ e)
  replace regular (e) : ∀ᶠ ζ in atBot.comap re, ∀ c, IsNonzeroAnalyticAt (f e c) ζ :=
    eventually_all.2 (regular e)
  let ω := q.connectionFormTrace H L Φ
  have hτ (e) : Continuous (τ e) := (continuous_const_smul_iff _).1 (lift e default).continuous
  have lifts (e) : ∀ᶠ ζ in atBot.comap re, q ∘ τ e =ᶠ[𝓝 ζ] endLogParam e N :=
    eventually_nhds_of_comap_re ((lift e default).lifts.mono fun _ ↦ (fibres.2 ⟨_, rfl⟩).symm.trans)
  have smooth : ∀ᶠ B : Finset ℂ in atTop, ∀ ξ ∉ B, ContDiffAt ℝ 1 ω ξ ∧ 0 ≤ curl ω ξ := by
    refine eventually_forall_notMem_of_endLogParam N fun e ↦ ?_
    filter_upwards [regular e, lifts e] with ζ nonzero near
    exact near.eq_of_nhds ▸ hΦ.curl_connectionFormTrace_nonneg L fibres (nonzero · |>.ne_zero)
  filter_upwards [smooth] with B smooth
  -- The period of the trace at `e` is the sum of the periods along the lifts.
  have pullback (e) : ∀ᶠ ζ in atBot.comap re,
      pullbackForm ω (endLogParam e N) ζ = ∑ c, L.connectionForm (f e c) ζ := by
    filter_upwards [lifts e, regular e] with ζ
    exact hΦ.pullbackForm_connectionFormTrace L fibres
      ((analyticAt_endLogParam e N ζ).differentiableAt.restrictScalars ℝ) (hτ e).continuousAt
  replace period {ε} (hε : 0 < ε) (e) : ∀ᶠ x in atBot,
      ∑ c, (r e c - 2 * b e c - ε) ≤ lineIntegral (pullbackForm ω (endLogParam e N)) x := by
    filter_upwards [eventually_comap.1 (pullback e), eventually_comap.1 (regular e),
      eventually_all.2 (period e · _ (sub_lt_self _ hε))] with x pullback regular le
    rw [lineIntegral_eq_sum pullback fun c ζ hζ ↦
      ((regular ζ hζ c).curl_connectionForm_nonneg L).1.continuousAt]
    exact Finset.sum_le_sum fun c _ ↦ le c
  -- By Stokes' inequality these periods have nonpositive sum. Let `ε` tend to zero.
  let total (ε : ℝ) := ∑ e ∈ B.insertNone, ∑ c, (r e c - 2 * b e c - ε)
  have bound (ε) (hε : 0 < ε) : total ε ≤ 0 := by
    obtain ⟨x, stokes, le⟩ :=
      ((eventually_sum_lineIntegral_nonpos smooth N).and
        (B.insertNone.eventually_all.2 fun e _ ↦ period hε e)).exists
    exact (Finset.sum_le_sum le).trans stokes
  have limit : total 0 ≤ 0 := le_of_tendsto (x := 𝓝[>] 0)
    (Continuous.continuousWithinAt (by fun_prop)) (eventually_mem_nhdsWithin.mono bound)
  simpa [total, ← Finset.mul_sum, -Finset.sum_insertNone] using limit

end IsHolomorphicSection

end RiemannDomain

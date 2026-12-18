import New.GeneralType.Hyperbolic.LogVectorField.Discs
import Lib.Complex.Holomorphic.Kobayashi

/-!
# Equicontinuity of discs above a hyperbolic variety

On a Kobayashi hyperbolic manifold the holomorphic discs with a given centre are equicontinuous at
`0` (one direction of Royden's criterion; Royden, Remarks on the Kobayashi metric, 1971, Thm 2). The
proof that hyperbolic varieties are of logarithmic general type needs this on another model of the
variety, to bound the speed `|X'(0)|` of discs, and this file carries it over. Let `C` be a
`LogVectorFieldModel`, the affine cone over this model, with coordinates `C.x`. The coordinates `x`
of the given variety are regular on its chart `0`, and one of them is `1`. A point `p` of the chart
is a homomorphism from its ring to `ℂ`, so `p ∘ C.coord` are its homogeneous coordinates and `p ∘ x`
is its image. A cone `S` contains the points of the given variety that correspond to points off the
boundary of the model (`image_mem`). If the inner charts, which cover the complement of the
boundary, miss the common zeros of some forms `B j`, these points miss them too
(`isProjectiveSpecialization_of_mem_closure_graph`).

Main result (`hasEquicontinuousDiscsAt_of_hyperbolicModulo`): let only finitely many points of the
chart have the same image as `p`, and let `S` be Kobayashi hyperbolic modulo a set that misses this
image. Then discs are *equicontinuous* at `p`: those centred at `p` that miss the boundary of the
model stay in a bounded part of the chart for a fixed time (`HasEquicontinuousDiscsAt`). If not,
discs cross a sphere with these points inside at times that tend to `0`, at points `u` that tend to
some `q`. Their images, with common zeros divided out, are discs from `p` to `u`; they lie in `S`,
as disc and image stay in the closure of the graph of `x`. So short chains from `p` come near `q`,
which contradicts hyperbolicity. `Hyperbolic.Theorem` uses this.
-/

open MvPolynomial SeveralVariables FunctionField Filter Topology Metric Set

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n N : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} {C : LogVectorFieldModel M} {x : Fin N → M.ring} {p q : M.Point}
  {S Δ : Set (Fin N → ℂ)}

/-! ### The graph of the map to the given variety -/

variable (C x) in
/-- The graph of `x` over the chart `0`: the pairs of homogeneous coordinates of a point of the
chart and of its image. Its closure is the correspondence between the model and the given
variety. -/
def graph : Set (C.AmbientSpace × (Fin N → ℂ)) :=
  {u | ∃ q : M.Point, Proportional (q ∘ C.coord) u.1 ∧ Proportional (q ∘ x) u.2}

section Graph

variable {y : C.AmbientSpace} {w : Fin N → ℂ} (limit : (y, w) ∈ closure (C.graph x))
include limit

/-- Let `G` and `H` be forms of one degree whose quotient `f = G (x) / H (x)` is a rational function
on the model, and let `(y, w)` be in the closure of the graph. If `y` lies in a chart `y c ≠ 0` on
which `f` is regular, then `H (w) = 0` implies `G (w) = 0`. -/
theorem aeval_eq_zero_of_mem_closure_graph {G H : MvPolynomial (Fin N) k} {d c f}
    (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d) (hf : f ∈ chart k C.x c)
    (multiple : aeval (x · : _ → K) G = f * aeval (x · : _ → K) H) (ne : y c ≠ 0)
    (zero : aeval w H = 0) : aeval w G = 0 := by
  -- Write `f = Q / X_c ^ a`. The identity `X_c ^ a G = Q H` holds between regular functions, so it
  -- holds on the graph, and by continuity on its closure.
  obtain ⟨a, Q, hQ, quotient : aeval C.x Q = C.x c ^ a * f⟩ :=
    (eventually_exists_isHomogeneous (C.x_ne c) hf).exists
  have regular : C.coord c ^ a * aeval x G = aeval C.coord Q * aeval x H := Subtype.ext <| by
    simpa [C.coe_aeval_coord, quotient, mul_assoc, ProjectiveModel.coord]
      using congr(C.x c ^ a * $multiple)
  have on_graph : EqOn (fun u ↦ u.1 c ^ a * aeval u.2 G) (fun u ↦ aeval u.1 Q * aeval u.2 H)
      (C.graph x) := by
    rintro ⟨_, _⟩ ⟨q, ⟨s, -, rfl⟩, t, -, rfl⟩
    have values : q (C.coord c) ^ a * aeval (q ∘ x) G =
        aeval (q ∘ C.coord) Q * aeval (q ∘ x) H := by
      simpa only [map_mul, map_pow, comp_aeval_apply _ q] using! congrArg q regular
    simp only [hG.aeval_smul_eq_pow_mul, hH.aeval_smul_eq_pow_mul,
      hQ.aeval_smul_eq_pow_mul, Pi.smul_apply, Function.comp, smul_eq_mul]
    linear_combination s ^ a * t ^ d * values
  -- At `(y, w)` the right side is zero.
  simpa [zero, ne] using on_graph.closure (by fun_prop) (by fun_prop) limit

/-- Points off the boundary of the model correspond to points off the common zeros of the forms
`B j`. On each of the charts that cover the complement of the boundary let all `x l ^ e j / B j (x)`
be regular, for some `j`. Let `(y, w)` be in the closure of the graph, with `y` off the boundary and
`w ≠ 0`. Then `w` is a point of the given variety with some `B j (w) ≠ 0`. -/
theorem isProjectiveSpecialization_of_mem_closure_graph {ρ : Type} {B : ρ → MvPolynomial (Fin N) k}
    {e : ρ → ℕ} (hB : ∀ j, (B j).IsHomogeneous (e j))
    (charts : ∀ c ∈ C.inner, ∃ j, aeval (x · : _ → K) (B j) ≠ 0 ∧
      ∀ l, (x l : K) ^ e j / aeval (x · : _ → K) (B j) ∈ chart k C.x c)
    (mem : y ∈ C.interior) (ne : w ≠ 0) :
    IsProjectiveSpecialization k (x · : _ → K) w ∧ ∃ j, aeval w (B j) ≠ 0 := by
  obtain ⟨-, c, inner, hc : y c ≠ 0⟩ := mem
  -- An equation of `x` is a multiple of the form `0`.
  have equations (G : MvPolynomial _ k) (d) (hG : G.IsHomogeneous d)
      (zero : aeval (x · : _ → K) G = 0) : aeval w G = 0 :=
    aeval_eq_zero_of_mem_closure_graph limit hG (isHomogeneous_zero ..) (zero_mem _)
      (by simp [zero]) hc (map_zero _)
  -- On the chart `c` some `B j` divides powers of all coordinates, and these do not all vanish.
  obtain ⟨j, B_ne, regular⟩ := charts c inner
  obtain ⟨l, hl : w l ≠ 0⟩ := Function.ne_iff.1 ne
  refine ⟨⟨ne, equations⟩, j, fun zero ↦ pow_ne_zero (e j) hl ?_⟩
  simpa using aeval_eq_zero_of_mem_closure_graph limit (isHomogeneous_X_pow l _) (hB j)
    (regular l) (by rw [div_mul_cancel₀ _ B_ne, map_pow, aeval_X]) hc zero

end Graph

/-! ### Discs and chains -/

variable (image_mem : ∀ {y w}, (y, w) ∈ closure (C.graph x) → y ∈ C.interior → w ≠ 0 → w ∈ S)
  {o : Fin N} (x_o : x o = 1)
include image_mem x_o

/-- A disc in the model gives a Kobayashi chain between images. Let `S` contain the points that
correspond to points off the boundary (`image_mem`), and let `x o = 1`. Let `X` be a holomorphic map
from the closed unit disc to the cone, off the boundary, with the centre `p` (`IsDiscThrough`). Let
it pass through `q` at the time `a`, `|a| < 1`: `X a` is a multiple of the coordinates of `q`. Then
a chain in `S` leads from `p ∘ x` to `q ∘ x`, and its length is `log ((1 + |a|) / (1 - |a|))`, the
hyperbolic distance from `0` to `a` in the open unit disc. -/
theorem chain_comp_of_isDiscThrough {X} (hX : C.IsDiscThrough p X) {a} (ha : ‖a‖ < 1)
    (through : Proportional (q ∘ C.coord) (X a)) :
    KobayashiChain S (Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (p ∘ x) (q ∘ x) := by
  -- Write `x` by forms `P` of one degree. In the chart `0` the image of `X` is `Z = P(X)`.
  obtain ⟨d, forms⟩ := (eventually_all.2 fun l ↦
    eventually_exists_isHomogeneous (C.x_ne 0) (C.ring_eq.le (x l).2)).exists
  choose P hP value using forms
  replace value (l) : x l = aeval C.coord (P l) :=
    Subtype.ext (by simp [C.coe_aeval_coord, value, C.x_zero])
  let Z (z) := aeval (X z) ∘ P
  have hZ : AnalyticOnNhd ℂ Z (closedBall 0 1) :=
    .pi fun l ↦ .aeval_mvPolynomial (analyticOnNhd_pi_iff.1 hX.analyticOnNhd) (P l)
  have image {z} {q : M.Point} (on : Proportional (q ∘ C.coord) (X z)) :
      Proportional (q ∘ x) (Z z) := by
    obtain ⟨s, hs, eq : X z = s • q ∘ C.coord⟩ := on
    refine ⟨s ^ d, pow_ne_zero d hs, funext fun l ↦ ?_⟩
    simp [Z, eq, (hP l).aeval_smul_eq_pow_mul, value, comp_aeval_apply _ q, Function.comp_def]
  have ne (q : M.Point) : q ∘ x ≠ 0 := Function.ne_iff.2 ⟨o, by simp [x_o]⟩
  have center : Proportional (p ∘ C.coord) (X 0) := hX.center ▸ .rfl
  -- Divide the zeros out of `Z`. The quotient `Y` is still the image of `X` in the chart.
  obtain ⟨Y, hY, factor⟩ := SeveralVariables.exists_analyticOnNhd_proportional isClosed_closedBall
    isPreconnected_closedBall (mem_closedBall_self zero_le_one) ((image center).ne_zero (ne p))
    fun z hz ↦ ⟨Z, hZ z hz, .of_forall fun _ ↦ .rfl⟩
  have line {z} {q : M.Point} (hz : z ∈ closedBall 0 1)
      (on : Proportional (q ∘ C.coord) (X z)) : Proportional (q ∘ x) (Y z) :=
    (image on).trans ((factor z hz).2 ((image on).ne_zero (ne q)))
  -- By the identity theorem `X` leaves the chart only at isolated times. So `(X, Y)` stays in the
  -- closure of the graph, and `Y` lies in `S`.
  have mem : MapsTo Y (ball 0 1) S := fun z inside ↦ by
    have hz : z ∈ closedBall 0 1 := ball_subset_closedBall inside
    have chart : ∀ᶠ t in 𝓝[≠] z, X t 0 ≠ 0 := not_frequently.1 fun often ↦ hX.chart <|
      (analyticOnNhd_pi_iff.1 hX.analyticOnNhd 0).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_closedBall hz often (by simp)
    have near : ∀ᶠ t in 𝓝[≠] z, (X t, Y t) ∈ C.graph x := by
      filter_upwards [chart, nhdsWithin_le_nhds (closedBall_mem_nhds_of_mem inside)] with t chart ht
      exact (exists_proportional_comp_coord (hX.mem t ht).1 chart).imp fun q on ↦ ⟨on, line ht on⟩
    have limit : (X z, Y z) ∈ closure (C.graph x) := mem_closure_of_tendsto
      (hX.analyticOnNhd.prod hY z hz).continuousAt.continuousWithinAt near
    exact image_mem limit (hX.mem z hz) (factor z hz).1
  -- It is a chain from the image of `p` to that of `q`.
  obtain ⟨s, hs, start : Y 0 = s • p ∘ x⟩ := line (by simp) center
  obtain ⟨t, ht, finish : q ∘ x = t • Y a⟩ := (line (mem_closedBall_zero_iff.2 ha.le) through).symm
  have stay : KobayashiChain S 0 (p ∘ x) (Y 0) := by simpa only [start] using .refl _ s hs
  simpa [finish] using stay.step 0 _ Y a t (hY.differentiableOn.mono ball_subset_closedBall)
    mem ha ht

variable (hyperbolic : IsHyperbolicModulo S Δ) (off : p ∘ x ∉ Δ)
include hyperbolic off

/-- Let the cone `S` be hyperbolic modulo `Δ`, let the image `p ∘ x` of the point `p` lie outside
`Δ`, and let `q ∘ x ≠ p ∘ x`. As `x o = 1`, both images have the coordinate `1` at `o`, so they are
not proportional. Let `S` satisfy `image_mem`. Then for all lengths `L = u.1` near `0` and all
points `q' = u.2` near `q`, no chain of length `L` in `S` leads from `p ∘ x` to `q' ∘ x`. -/
theorem eventually_not_chain_comp (ne : q ∘ x ≠ p ∘ x) :
    ∀ᶠ u : ℝ × M.Point in 𝓝 0 ×ˢ 𝓝 q, ¬KobayashiChain S u.1 (p ∘ x) (u.2 ∘ x) := by
  -- The images of all points lie in `S`, and those of `p` and `q` lie on different lines.
  have mem (q : M.Point) : q ∘ x ∈ S :=
    image_mem (subset_closure ⟨q, .rfl, .rfl⟩) (C.comp_coord_mem_interior q)
      (Function.ne_iff.2 ⟨o, by simp [x_o]⟩)
  have apart (t : ℂ) (line : q ∘ x = t • p ∘ x) : False := by
    obtain rfl : 1 = t := by simpa [x_o] using congrFun line o
    exact ne (by rw [line, one_smul])
  -- The images of the points near `q` form a holomorphic family `χ`.
  let χ (t) := M.etale.domain.sheet q t ∘ x
  have analytic : AnalyticAt ℂ χ (M.etale.domain q) := M.holomorphic_comp x q
  have unreached : ∀ᶠ u : ℝ × _ in 𝓝 0 ×ˢ 𝓝 (M.etale.domain q),
      ¬KobayashiChain S u.1 (p ∘ x) (χ u.2) :=
    hyperbolic.eventually_not_chain (mem p) off analytic (fun _ ↦ mem _) (by simpa [χ] using apart)
  rwa [← M.etale.domain.map_sheet_nhds q, prod_map_right]

/-- **Royden's criterion on the model**, one direction, at one centre. Let the coordinates `x` of
the given variety be regular on the chart `0`, with `x o = 1` (`x_o`). Let the cone `S` contain the
points that correspond, under the closure of the graph of `x`, to points off the boundary of the
model (`image_mem`). Let `S` be hyperbolic modulo a set `Δ` that misses the image of `p`
(`hyperbolic`, `off`), and let only finitely many points of the chart have this image. Then discs
are equicontinuous at `p` (`HasEquicontinuousDiscsAt`): the holomorphic discs off the boundary with
the centre `p` map one neighbourhood of `0` into one ball of the chart `0`. -/
theorem hasEquicontinuousDiscsAt_of_hyperbolicModulo
    (finite : {q : M.Point | q ∘ x = p ∘ x}.Finite) : C.HasEquicontinuousDiscsAt p := by
  -- Take a sphere with these points inside. It is compact, so no short chain from the image of `p`
  -- meets its image, and so no disc does up to some time `r`.
  obtain ⟨R, inside⟩ : ∃ R, ∀ q : M.Point, q ∘ x = p ∘ x → ‖q ∘ C.coord‖ < R :=
    (finite.eventually_all.2 fun q _ ↦ eventually_gt_atTop ‖q ∘ C.coord‖).exists
  have unreached : ∀ᶠ L in 𝓝 0, ∀ q : M.Point, q ∘ C.coord ∈ sphere 0 R →
      ¬KobayashiChain S L (p ∘ x) (q ∘ x) :=
    (C.isClosedEmbedding_comp_coord.isCompact_preimage (isCompact_sphere 0 R)).eventually_forall_mem
      fun q hq ↦ eventually_not_chain_comp image_mem x_o hyperbolic off fun same ↦
        (inside q same).ne (by simpa using hq)
  obtain ⟨r, hr, early⟩ := nhds_basis_closedBall.eventually_iff.1
    ((KobayashiChain.tendsto_length.eventually unreached).and (ball_mem_nhds 0 one_pos))
  choose unreached disc using @early
  -- A disc that is outside the sphere by that time crosses it at some time `w`.
  use R
  filter_upwards [closedBall_mem_nhds 0 hr] with a ha X hX
  by_contra! outside : R * ‖X a 0‖ ≤ ‖X a‖
  have start : ‖X 0‖ ≤ R * ‖X 0 0‖ := by simpa [hX.center] using (inside p rfl).le
  have continuous : ContinuousOn X (closedBall 0 r) :=
    hX.analyticOnNhd.continuousOn.mono fun _ hw ↦ (disc hw).le
  obtain ⟨w, hw, crossing : ‖X w‖ = R * ‖X w 0‖⟩ := isPreconnected_closedBall.intermediate_value₂
    (mem_closedBall_self hr.le) ha continuous.norm
    ((continuousOn_pi.1 continuous 0).norm.const_mul R) start outside
  -- There it is at a point `q` of the chart, and it gives a short chain to the image of `q`.
  have mem : X w ∈ C.cone := (hX.mem w (disc hw).le).1
  have chart : X w 0 ≠ 0 := fun off ↦ mem.1 (by simpa [off] using crossing)
  obtain ⟨q, s, hs, eq : X w = s • q ∘ C.coord⟩ := exists_proportional_comp_coord mem chart
  exact unreached hw q (by simpa [eq, norm_smul, hs, mul_comm R] using crossing)
    (chain_comp_of_isDiscThrough image_mem x_o hX (mem_ball_zero_iff.1 (disc hw)) ⟨s, hs, eq⟩)

end Hyperbolic.LogVectorFieldModel

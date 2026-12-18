import Lib.Combinatorics.TranslationNumber
import Lib.Complex.ArcMonodromy
import Lib.Group.Cusped

/-!
# Translation numbers for the monodromy of a family of Fuchsian groups with a cusp

This file is the group theory behind `Monodromy.Main`, which reads the cotangent line off the
monodromy: it attaches translation numbers to the monodromy of a family of Fuchsian groups, and
finds them for small loops. Write `T a` for the translation `z ↦ z + a`. Let the groups
`Γ y ⊆ SL(2, ℝ)`, for `y` in a simply connected, locally path connected Hausdorff space `Y`, have a
*cusp of width one*: the translations are the `T n`, `n ∈ ℤ`, and no element is elliptic
(`HasWidthOneCusp`). Let them vary continuously, with generators
of locally bounded size (`IsContinuousFamily`). Each element continues to a *section* over `Y`. A
group `H` that acts on `Y` and preserves the family permutes the sections (`monodromy`). A matrix
`γ` with the first column `(a, c)`, `c > 0`, has the *position* `a / c = γ ∞`. Two cusps `γ ∞`
cannot cross modulo one as `y` moves. So the monodromy moves the positions like lifts of circle
homeomorphisms (`lineOrbit`), and it has translation numbers.

**Results.** Let a continuous `τ : ℂ → Y` satisfy `τ (ζ + 2 π i) = h • τ ζ` for some `h ∈ H`, like
the lift of an arc `s = exp ζ` about a puncture. Fix a real `r`, *turn back* the groups, that is,
conjugate `Γ (τ ζ)` by `T (-r im ζ / (2 π))`, and let the *cluster points* (limits of elements as
`re ζ → -∞`) be countably many. If one has `c > 0`, then `h` has the translation number `r`
(`hasTranslationNumber_of_turn`). If `r = 0` and the groups have generators of bounded size, then
`h` fixes all sections (`monodromy_eq_one_of_turn`). Example: `Y = ℝ`, `h y = y + 1`,
`τ ζ = im ζ / (2 π)` and `Γ y = T (r y) Γ₀(4) T (-r y)` with `r ∈ ℤ`. The turned groups are
all `Γ₀(4)`, and `h` replaces `γ` by `T (-r) γ T r`, whose position is smaller by `r`;
`lineOrbit` reverses this sign.
-/

open Filter Function Matrix Set Topology Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise Real

namespace Subgroup

/-!
### Limits along an arc

The punctured disc has the parameter `s = exp ζ`, and the filter `atBot.comap re` is `re ζ → -∞`,
that is, `s → 0`. If the cluster points are countably many, some small sphere about a given matrix
contains none. An element inside it, followed along the arc, stays inside; so its position stays
bounded.
-/

open Complex Metric in
/-- **Elements near a matrix stay near it.** Let the groups `Γ ζ` have only countably many cluster
points as `re ζ → -∞`, and let `V` be a neighbourhood of a matrix `γ`. For `ζ₀` far to the left and
`δ` close to `γ`, a continuous choice of elements of the `Γ ζ` with the value `δ` at `ζ₀` stays in
`V` on the line `re ζ = re ζ₀`. Here `q` is `(ζ₀, δ)`. -/
theorem eventually_forall_mem_of_countable {Γ : ℂ → Subgroup SL(2, ℝ)}
    (countable : (clusterPoints Γ (atBot.comap re)).Countable) {γ V} (hV : V ∈ 𝓝 γ) :
    ∀ᶠ q in atBot.comap re ×ˢ 𝓝 γ, ∀ {ρ : ℂ → SL(2, ℝ)}, Continuous ρ → (∀ ζ, ρ ζ ∈ Γ ζ) →
      ρ q.1 = q.2 → ∀ ζ, ζ.re = q.1.re → ρ ζ ∈ V := by
  -- Measure distances by the entries. Some small sphere about `γ` has no cluster point.
  let e (δ : SL(2, ℝ)) : Fin 2 → Fin 2 → ℝ := δ.1
  have he : IsClosedEmbedding e := isClosedEmbedding_val
  let := he.isEmbedding.comapMetricSpace e
  obtain ⟨ε, pos, small : ball γ ε ⊆ V⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨a, free : a ∉ (dist · γ) '' clusterPoints _ _, a_pos : 0 < a, a_lt : a < ε⟩ :=
    ((countable.image (dist · γ)).dense_compl ℝ).exists_between pos
  -- The sphere is compact, so on the lines far to the left the groups do not meet it.
  have compact : IsCompact (sphere γ a) := he.isCompact_preimage (isCompact_sphere (e γ) a)
  have avoids : ∀ᶠ ζ in atBot.comap re, ¬∃ δ ∈ Γ ζ, δ ∈ sphere γ a :=
    not_frequently.1 (mt (exists_mem_clusterPoints compact) free)
  filter_upwards [(tendsto_comap.eventually (eventually_comap.1 avoids)).prod_mk
    (ball_mem_nhds γ a_pos)] with ⟨ζ₀, δ⟩ ⟨far, inside⟩ ρ continuous mem eq ζ hζ
  obtain rfl : ρ ζ₀ = δ := eq
  -- An element inside the sphere stays there, as the line is connected.
  have ne (ζ) (hζ : ζ.re = ζ₀.re) : dist (ρ ζ) γ ≠ a := fun eq ↦ far ζ hζ ⟨_, mem ζ, eq⟩
  have stays : dist (ρ ζ) γ < a :=
    (convex_hyperplane reLm.isLinear ζ₀.re).isPreconnected.gt_of_ne
      (continuous.dist continuous_const).continuousOn ne ⟨ζ₀, rfl, inside⟩ hζ
  exact small (stays.trans a_lt)

/-!
### Translation numbers

The family `Γ` is invariant under `H` (`invariant`) and continuous (`limit`). The section `t₀` has
`c > 0` everywhere (`pos`), and `y₀` is a base point.
-/

variable {Y H : Type} [TopologicalSpace Y] [Group H] [MulAction H Y] [ContinuousConstSMul H Y]
  {Γ : Y → Subgroup SL(2, ℝ)} (invariant : ∀ (h : H) y, Γ (h • y) = Γ y)

/-- The monodromy of `h` moves a section along with the points. -/
theorem monodromy_apply_smul (h : H) (t : sections Γ) (y : Y) :
    (monodromy invariant h t).1 (h • y) = t.1 y :=
  congrArg t.1 (inv_smul_smul h y)

variable [SimplyConnectedSpace Y] (limit : IsContinuousFamily Γ)
  {t₀ : sections Γ} (pos : ∀ y, 0 < t₀.1 y 1 0) (y₀ : Y)

/-- The orbit of the monodromy group on the real line, which defines its translation numbers. A
matrix with the first column `(a, c)` has the position `a / c` (`cuspPosition`). Fix a point `y₀`
and a section `t₀`, a continuous choice of elements of the groups, with `c > 0`. Send `g` to
minus the position of `g t₀` at `y₀`; the sign is there because the monodromy of `h` pulls a
section back by `h⁻¹`. For two sections with `c > 0` the integer part of the difference of the
positions is the same at all points. So these integer parts are left invariant, as in an orbit under
lifts of circle homeomorphisms (`CircleLiftOrbit`). -/
noncomputable def lineOrbit : CircleLiftOrbit (monodromy invariant).range where
  toFun g := -cuspPosition ((g.1 t₀).1 y₀)
  floor_sub := by
    rintro ⟨_, g, rfl⟩ ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    simp only [neg_sub_neg]
    exact floor_cuspPosition_sub limit.hasWidthOneCusp (g⁻¹ • y₀) y₀
      (s := monodromy invariant j t₀) (t := monodromy invariant i t₀) (fun _ ↦ pos _) fun _ ↦ pos _

variable [T2Space Y] [LocallyPathConnectedSpace Y]

open Complex

variable {h : H} {τ : ℂ → Y} (hτ : Continuous τ) (turn : ∀ ζ, τ (ζ + 2 * π * I) = h • τ ζ)
include hτ turn

/-- **The translation number at a puncture.** Let `τ : ℂ → Y` be continuous with
`τ (ζ + 2 π i) = h • τ ζ`. Let `Δ ζ` be the group `Γ (τ ζ)` turned back at the rate `r`: conjugated
by the translation by `-r im ζ / (2 π)`, that is, by `-r` for each turn of `exp ζ` about the
puncture. Suppose that the `Δ ζ` have countably many cluster points as `re ζ → -∞`, among them one
with a positive lower left entry. Then the monodromy of `h` has the translation number `r`. -/
theorem hasTranslationNumber_of_turn {r : ℝ} {Δ : ℂ → Subgroup SL(2, ℝ)}
    (turned : ∀ ζ, Δ ζ = MulAut.conj (translation (-(r * ζ).im / (2 * π))) • Γ (τ ζ))
    (countable : (clusterPoints Δ (atBot.comap re)).Countable)
    (moves : ∃ γ ∈ clusterPoints Δ (atBot.comap re), 0 < γ 1 0) :
    (lineOrbit invariant limit pos y₀).HasTranslationNumber
      ((monodromy invariant).rangeRestrict h) r := by
  -- The conjugates `ρ ζ` of the values of the sections are the elements of the turned groups.
  let θ (ζ : ℂ) := -(r * ζ).im / (2 * π)
  let ρ (ζ) (t : sections Γ) := translation (θ ζ) * t.1 (τ ζ) * (translation (θ ζ))⁻¹
  have mem_iff {ζ δ} : δ ∈ Δ ζ ↔ ∃ t, ρ ζ t = δ := by
    rw [turned, ← limit.range_evalSection]
    exact exists_range_iff
  -- On a vertical line some `ρ ζ t` stays near the cluster point `γ`, so its position `p` has a
  -- bound `M`.
  obtain ⟨γ, hγ, γ_pos⟩ := moves
  let p := cuspPosition
  let M := |p γ| + 1
  have entry (i) : ContinuousAt (fun δ : SL(2, ℝ) ↦ δ i 0) γ :=
    Continuous.continuousAt (by fun_prop)
  have continuous : ContinuousAt p γ := (entry 0).div (entry 1) γ_pos.ne'
  have near : ∀ᶠ δ in 𝓝 γ, 0 < δ 1 0 ∧ |p δ| ≤ M :=
    ((entry 1).eventually_const_lt γ_pos).and (continuous.abs.eventually_le_const (lt_add_one _))
  obtain ⟨⟨ζ₀, δ⟩, mem, stays⟩ :=
    (hγ.and_eventually (eventually_forall_mem_of_countable countable near)).exists
  obtain ⟨t, rfl : ρ ζ₀ t = δ⟩ := mem_iff.1 mem
  replace stays : ∀ ζ : ℂ, ζ.re = ζ₀.re → 0 < ρ ζ t 1 0 ∧ |p (ρ ζ t)| ≤ M :=
    stays (by fun_prop) (fun ζ ↦ mem_iff.2 ⟨t, rfl⟩) rfl
  have t_pos (y) : 0 < t.1 y 1 0 := lowerLeft_pos_of_pos limit.hasWidthOneCusp _ y t
    ((stays ζ₀ rfl).1.trans_eq (conj_translation ..).1)
  -- After `n` turns from the real point `ξ` we have `θ = -n r`.
  let ξ : ℂ := ζ₀.re
  refine ⟨|p (t.1 y₀) + p (t₀.1 (τ ξ))| + 1 + M, fun n ↦ ?_⟩
  let ζ := ξ + n • (2 * π * I)
  have on_arc : |p (t.1 (τ ζ)) - n * r| ≤ M := by
    rw [sub_eq_add_neg, show -(n * r) = θ ζ by simp [θ, ζ, ξ, field],
      ← (conj_translation ..).2 (t_pos _).ne']
    exact (stays ζ (by simp [ζ, ξ])).2
  -- There the section `s = hⁿ t₀` has the value of `t₀` at `τ ξ`. The difference of the positions
  -- of `s` and `t` changes by less than one from this point to `y₀`.
  let s := monodromy invariant (h ^ n) t₀
  have back : s.1 (τ ζ) = t₀.1 (τ ξ) := by
    rw [show τ ζ = h ^ n • τ ξ by simpa [ζ] using Function.Semiconj.iterate_right turn n ξ,
      monodromy_apply_smul]
  have close : |p (s.1 y₀) - p (t.1 y₀) - (p (t₀.1 (τ ξ)) - p (t.1 (τ ζ)))| < 1 :=
    back ▸ Int.abs_sub_lt_one_of_floor_eq_floor
      (floor_cuspPosition_sub limit.hasWidthOneCusp y₀ (τ ζ) (fun _ ↦ pos _) t_pos)
  rw [← map_pow]
  -- The triangle inequality adds the two bounds.
  show |-p (s.1 y₀) - n * r| ≤ _
  grind

include limit in
/-- **Loops without monodromy.** Let `τ : ℂ → Y` be continuous with `τ (ζ + 2 π i) = h • τ ζ`. As
`re ζ → -∞` let the groups `Γ (τ ζ)` have countably many cluster points (`clusterPoints`), and let
them eventually be generated by their elements that move the point `√-1` of the upper half-plane by
a hyperbolic distance at most a fixed `R` (`IsGeneratedWithin`). Then `h` fixes each section, that
is, each continuous choice of elements of the `Γ y`. -/
theorem monodromy_eq_one_of_turn (countable : (clusterPoints (Γ ∘ τ) (atBot.comap re)).Countable)
    {R} (generated : ∀ᶠ ζ in atBot.comap re, (Γ (τ ζ)).IsGeneratedWithin R) :
    monodromy invariant h = 1 := by
  -- Far to the left, a section `t` with its value near a matrix `γ` stays near it for one turn. So
  -- the monodromy `g` fixes `t`, by discreteness.
  let g := monodromy invariant h
  have member (t : sections Γ) (ζ) : t.1 (τ ζ) ∈ Γ (τ ζ) := t.2 _ trivial
  have near (γ) : ∀ᶠ q in atBot.comap re ×ˢ 𝓝 γ, ∀ t : sections Γ, t.1 (τ q.1) = q.2 → g t = t := by
    obtain ⟨V, hV, unique⟩ := uniformly_discrete_of_hasWidthOneCusp γ
    filter_upwards [eventually_forall_mem_of_countable countable hV] with ⟨ζ, δ⟩ stays t eq
    replace stays : ∀ ζ' : ℂ, ζ'.re = ζ.re → t.1 (τ ζ') ∈ V :=
      stays (t.1.continuous.comp hτ) (member t) eq
    -- After the turn `g t` has the value that `t` had before.
    let ζ' := ζ + 2 * π * I
    have after : (g t).1 (τ ζ') ∈ V := by
      rw [turn, monodromy_apply_smul]
      exact stays ζ rfl
    exact limit.evalSection_injective _ (unique (limit.hasWidthOneCusp _)
      ⟨member (g t) ζ', after⟩ ⟨member t ζ', stays ζ' (by simp [ζ'])⟩)
  -- So at some point `τ ζ` the fixed sections include those whose value moves `√-1` by at most `R`,
  -- and these generate.
  obtain ⟨ζ, generated, fixed⟩ := (generated.and (eventually_forall_smul_mem near R)).exists
  refine MulEquiv.toMonoidHom_injective <| MonoidHom.eq_of_eqOn_dense
    (limit.closure_preimage_evalSection generated) fun t short ↦ ?_
  exact (fixed (t.1 (τ ζ)) short.2 t rfl : g t = t)

end Subgroup

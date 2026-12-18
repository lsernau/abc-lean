import New.Mixed.ThetaModel.DiscGrowth
import Lib.MixedDomain.Model.SpecialStructure
import Lib.AxSchanuel.OptimalPoint

/-!
# No parabola passes through an optimal point

This file supplies the functional transcendence for the height bound (`New.Mixed.Heights.FibreArcs`)
in the proof of Zilber–Pink for mixed Shimura varieties, and two hypotheses of the point count in
`Points` (`Point.isPoly_μ`, `hasSpecialSubdomains`). A theta
tower `𝒯` embeds the variety in projective space, and subvarieties are identified with their
preimages in the domain. Let `d p` be the dimension of the special closure of `p`. A point `p` of a
Zariski closed set `Y` is *optimal* (`IsOptimalPoint`) if `dim S - dim Z > d p` for each subvariety
`Z ∋ p` of `Y` of positive dimension and each special subvariety `S ⊇ Z`. So each such `Z` has a
larger *defect*, the codimension in the special closure, than the point `p`, as in Habegger–Pila.
Otherwise `p` *jumps* in `Y`. A curve in `𝔾ₘ²` that is not a torsion coset has defect one, so its
optimal points are the torsion points.

The Hodge cocharacter `μ p` is a vector of the complexified Lie algebra of the datum, and the
special subvarieties are given by conditions `μ p ∈ U_ℂ` with `U` rational. Main result
(`eq_zero_of_parabola_mem`): if a curve `p + t a + t² b` in the real coordinates `(y, v, s)` lies in
`Y` and `p` is optimal, then `a = b = 0`. Such curves include the orbits of one-parameter subgroups
of the unipotent radical. As `μ` is a polynomial in the point (`Point.isPoly_μ`), it is a polynomial
in `t`. By Ax–Lindemann (`IsModerateEmbedding.axLindemann`) the curve meets a weakly special
subdomain through `p` infinitely often, and the Zariski closure of that contains a subvariety
`Z ∋ p` of `Y` of no smaller dimension. Adding the Mumford–Tate algebra of `p` to its direction
gives a special `S ⊇ Z` with `dim S ≤ d p + dim Z` (`coord_mem_of_liesOverSlice`), so `p` jumps. By
compactness no parabola in a fibre over the pure variety passes near `p` either
(`eventually_eq_zero_of_parabola_mem`).

Reference: Daw, Ren, Applications of the hyperbolic Ax-Schanuel conjecture, arXiv 1703.08967, Lemma
14.1 and proofs of Thms 14.2, 14.3; Habegger, Pila, O-minimality and certain atypical intersections,
arXiv 1409.0771, §9; from mixed Ax-Schanuel (Gao, arXiv 1806.01408, Thm 1.1 for the universal
abelian variety).
-/

open Complex Filter Khovanskii Matrix Module MvPolynomial Set Topology
open scoped Pointwise

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {Y : Set M.Point}

/-- The Hodge cocharacter `μ` is a polynomial of degree at most three in the point. -/
theorem Point.isPoly_μ : IsPoly ∅ 3 fun p : M.Point => p.μ := by
  -- Its components are `-1 / 2`, `-i y`, `v / 2 + i ρ(y) v` and `s + i ψ (v, ρ(y) v) / 2`.
  have y : IsPoly ∅ 1 fun p : M.Point => p.y := isPoly_linear (Point.y (M := M)).toLinearMap
  have v : IsPoly ∅ 1 fun p : M.Point => p.v := isPoly_linear (Point.v (M := M)).toLinearMap
  have s : IsPoly ∅ 1 fun p : M.Point => p.s := isPoly_linear (Point.s (M := M)).toLinearMap
  have ρv : IsPoly ∅ 2 fun p : M.Point => M.rep ℝ p.y *ᵥ p.v :=
    y.bilinear v (mulVecBilin ℝ ℝ ∘ₗ M.rep ℝ)
  have ψ : IsPoly ∅ 3 fun p : M.Point => M.pairing ℝ p.v (M.rep ℝ p.y *ᵥ p.v) :=
    v.bilinear ρv (M.pairing ℝ)
  have scale {ι} {u : M.Point → ι → ℝ} (c : ℂ) (hu : IsPoly ∅ 3 u) :
      IsPoly ∅ 3 fun p => c • ofReal ∘ u p :=
    hu.map (c • ofRealAm.toLinearMap.compLeft ι)
  refine (IsPolyIn.const _).sumElim (.sumElim ?pure (.sumElim ?abelian ?toric))
  case pure => exact scale (-I) (y.mono (by norm_num))
  case abelian => exact (scale (1 / 2) (v.mono (by norm_num))).add (scale I (ρv.mono (by norm_num)))
  case toric => exact (s.mono (by norm_num)).add (scale (I / 2) ψ)

namespace ThetaTower

variable {𝒯 : M.ThetaTower}

variable (𝒯) in
/-- The subdomain `{x | x.μ ∈ U_ℂ}` of a rational subalgebra `U`, if not empty, lies in a special
subvariety of the model of no larger dimension, its image.
Here `M.periodDomain` is the domain with the map `μ`, and
`𝒯.specialStructure` is the family of special subvarieties of the projective model `𝒯.model`. -/
theorem hasSpecialSubdomains : M.periodDomain.HasSpecialSubdomains 𝒯.specialStructure := by
  intro U p hU hp mem
  lift U to LieSubalgebra ℚ (M.LieAlg ℚ) using hU
  have origin : p ∈ specialSubdomain U := ⟨hp, mem⟩
  exact ⟨Zariski.orbit 𝒯.Γ (specialSubdomain U), ⟨U, ⟨p, origin⟩, rfl⟩, Zariski.subset_orbit,
    (dim_smul_specialSubdomain origin).le⟩

/-- **No parabola passes through an optimal point.** Let `p` be an optimal point of the Zariski
closed set `Y`. If `p + t a + t² b` lies in `Y` for all real `t`, then `a = b = 0`. -/
theorem eq_zero_of_parabola_mem {p} (hY : 𝒯.model.IsClosed Y)
    (optimal : 𝒯.specialStructure.IsOptimalPoint Y p) {a b : M.Point}
    (mem : ∀ t : ℝ, p + t • a + t ^ 2 • b ∈ Y) : a = 0 ∧ b = 0 := by
  -- The point `c t` is a polynomial in the time `t ∈ ℝ ^ 1`, so its Hodge cocharacter is one.
  let c (t : Unit → ℝ) := p + t () • a + t () ^ 2 • b
  have time : IsPoly ∅ 1 fun t : Unit → ℝ ↦ t () := isPolyIn_pi_iff.1 (isPoly_linear .id) ()
  have parabola : IsPoly ∅ 2 c :=
    ((IsPolyIn.const p).add (time.smul (IsPolyIn.const (d := 1) a))).add
      ((time.pow 2).smul (IsPolyIn.const (d := 0) b))
  -- The time lies on the line, which is a curve. Each neighbourhood of `0` holds uncountably many
  -- times, as countable sets have dense complements.
  have line : ZerosDimLE (vanishingIdeal ℝ (univ : Set (Unit → ℝ))) 1 :=
    fun _ _ _ ξ _ ↦ pointDim_le_fintypeCard ξ
  have uncountable : (𝓝 (0 : Unit → ℝ) ⊓ cocountable).NeBot := inf_neBot_iff.2 fun _ hN _ hG ↦ by
    simpa [inter_comm] using ((mem_cocountable.1 hG).dense_compl ℝ).inter_nhds_nonempty hN
  have many : ∃ᶠ t in 𝓝 0 ⊓ cocountable, c t ∈ Y ∧ t ∈ univ := .of_forall fun t ↦ ⟨mem _, trivial⟩
  -- By Ax–Lindemann infinitely many `c t` lie on a slice through `p = c 0`.
  have start : c 0 = p := by simp [c]
  have origin := hY.subset optimal.mem
  obtain ⟨W, U, lies : M.periodDomain.LiesOverSlice 𝒯.model Y W U (c 0) ⊥,
      infinite : {t ∈ univ | c t ∈ M.periodDomain.slice U (c 0)}.Infinite⟩ :=
    𝒯.isModerateEmbedding.axLindemann hY line (by fun_prop)
      (Point.isPoly_μ.comp_of_empty parabola) (start ▸ origin) many
  rw [start] at lies infinite
  -- The subdomain of the Mumford–Tate algebra is no larger than the hull of the optimal point `p`.
  -- So the slice is a point, and `a + t b = 0` at two times `t ≠ 0`.
  have cuts : M.periodDomain.CutsOutSubdomain p _ (𝒯.specialStructure.hullDim p) :=
    ⟨(mem_specialSubdomain_mumfordTateAlgebra origin).2, isSubalgebra_complexSpan, _,
      isSubalgebra_complexSpan, le_rfl, (𝒯.dim_hull origin).ge⟩
  have time_ne {t t' : Unit → ℝ} : t ≠ t' → t () ≠ t' () := mt (funext fun _ ↦ ·)
  have returns (t) (on : c t ∈ M.periodDomain.slice U p) (ne : t ≠ 0) : a + t () • b = 0 := by
    have eq : c t = p := (PeriodDomain.coord_eq_zero_iff origin on.1).1
      (𝒯.hasSpecialSubdomains.coord_mem_of_liesOverSlice optimal cuts lies bot_le on)
    exact (smul_eq_zero_iff_right (time_ne ne)).1 (by linear_combination (norm := module) eq)
  obtain ⟨t, ⟨on, ne⟩, t', ⟨on', ne'⟩, distinct⟩ := (infinite.sdiff (finite_singleton 0)).nontrivial
  obtain rfl : b = 0 := (smul_eq_zero_iff_right (sub_ne_zero.2 (time_ne distinct))).1
    (by linear_combination (norm := module) returns t on.2 ne - returns t' on'.2 ne')
  simpa using returns t on.2 ne

/-- **No parabola in a fibre passes near an optimal point.** Let `p` be an optimal point of the
Zariski closed set `Y`, and `q` near `p`. If the pure components of `a` and `b` are zero and
`q + t a + t² b` lies in `Y` for all small real `t`, then `a = b = 0`. -/
theorem eventually_eq_zero_of_parabola_mem {p} (hY : 𝒯.model.IsClosed Y)
    (optimal : 𝒯.specialStructure.IsOptimalPoint Y p) :
    ∀ᶠ q in 𝓝 p, ∀ a b : M.Point, a.y = 0 → b.y = 0 →
      (∀ᶠ t : ℝ in 𝓝 0, q + t • a + t ^ 2 • b ∈ Y) → a = 0 ∧ b = 0 := by
  have analytic := 𝒯.isModerateEmbedding.isAnalytic hY
  have closed : IsClosed Y := analytic.isClosed hY.subset isClosed_domain
  -- The parabolas through `p` with `(a, b)` on the unit sphere leave `Y`. By compactness so do
  -- those through `q`.
  have leaves : ∀ᶠ q in 𝓝 p, ∀ w ∈ Metric.sphere (0 : M.Point × M.Point) 1,
      ∃ t : ℝ, q + t • w.1 + t ^ 2 • w.2 ∉ Y := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually
      fun w unit ↦ IsOpen.mem_nhds ?_ ?_
    · rw [ofPred_exists]
      exact isOpen_iUnion fun t ↦ closed.isOpen_compl.preimage (by fun_prop)
    · by_contra! mem
      simp [Prod.norm_def, eq_zero_of_parabola_mem hY optimal (by simpa using mem)] at unit
  -- A parabola in a fibre stays in the domain, so it lies in `Y` at all times.
  filter_upwards [leaves] with q leaves a b ha hb near
  have start : q.y ∈ M.pure.domain := hY.subset (by simpa using near.self_of_nhds)
  have mem : ∀ t : ℝ, q + t • a + t ^ 2 • b ∈ Y :=
    analytic.mem_of_eventually_mem (fun _ ↦ by fun_prop) (by simp [domain, ha, hb, start]) near
  -- A change of speed never takes it to the sphere, so by continuity it stays inside.
  have inside (s : ℝ) : ‖(s • a, s ^ 2 • b)‖ < 1 := by
    by_contra! le
    obtain ⟨r, unit⟩ := intermediate_value_univ 0 s (f := fun r : ℝ ↦ ‖(r • a, r ^ 2 • b)‖)
      (by fun_prop) ⟨by simp, le⟩
    obtain ⟨t, off⟩ := leaves _ (mem_sphere_zero_iff_norm.2 unit)
    exact off (by simpa [smul_smul, mul_pow] using mem (t * r))
  constructor <;> by_contra ne
  · simpa [norm_smul, ne] using inside ‖a‖⁻¹
  · simpa [norm_smul, ne] using inside (√‖b‖)⁻¹

end ThetaTower

end PolarizedMixedDatum


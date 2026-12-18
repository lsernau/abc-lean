import Lib.Hermitian.BoundedDomain.ChartAction
import New.Shimura.SmallForms.Deformation.Cones

/-!
# The moved graphs along an arc of constants

This file is the first analytic step of the rigidity proof: a holomorphic variation of the
coefficients in the equations of the Hecke correspondences deforms these correspondences.
(`Rigidity` shows that the deformation does not move the values of the `θ_i` at Hecke translates of
the base point, and `SmallForms.Main` concludes that these are algebraic.) Let `Θ = (a, x, G)` list
numbers `a` (the *constants*), cusp forms `x_l ⊇ θ_i` of weight `k` on a hermitian symmetric domain
of dimension `N` with base point `y₀`, and multiples `G_I` of the `k`-th powers of the Wronskians of
`x_(I 0), …, x_(I N)` (`HeckeCoordinates`). An *arc* (`IsArc`) is a holomorphic map `γ` with
`γ 0 = a` such that for small `s` the vectors `γ s` and `a` have the same integer relations of
bounded *size* (degree and logarithmic `ℓ¹`-norm). Put `γ s` for `a` in the equations of the graph
of a *Hecke map* `b`, a rational automorphism of bounded denominator, as if one moved the
coefficients of the modular polynomial `Φ_p`. The solutions with `θ ≠ 0` form the *moved graph*
(`IsOnMovedGraph b (γ s)`); for `b = 1` its diagonal is the deformed variety `fibre (γ s)`. In the
statements `value b i` is the index of the constant `(Θ_i ∣ b)(y₀)`.

Main results: take a point of the graph with `G_I ≠ 0`. For `s` near `0`, a germ of a holomorphic
map to the moved graphs that starts at this point and has given entries `x_(I l)` exists
(`exists_section`). Such a germ is determined by its starting point and these entries
(`eventuallyEq_of_isOnMovedGraph`). This is a form of the implicit function theorem: over these
entries the graph is open there and the moved graphs are unramified (`Cones`), and the surplus
equations stay solvable as the arc keeps the bounded relations of `a`. Used in `Family`, which
deforms the forms.
-/

open Matrix Set Topology Filter Metric Size Function
open MvPolynomial hiding funext_iff

namespace HermitianDatum.HeckeCoordinates

variable {n k u : ℕ} {D : HermitianDatum n} {κ : Type} [Fintype κ] {θ : (Fin n → ℝ) → κ → ℂ}
  {Λ σ} {𝓒 : D.HeckeCoordinates Λ k θ σ u} {γ : ℂ → 𝓒.constants → ℂ} {b : D.autDenLE (σ (u + 300))}
  {I : Fin (D.dim + 1) → 𝓒.ν}

/-- The chart of the domain, chosen once and for all. -/
local notation "𝐜" => fixedChart D

/-- **The base point `y₀` moves with the constants.** The values `Θ_i(y₀)` and `(Θ_i ∣ b)(y₀)` of
the coordinates are constants `a_j`, with the indices `j` given by `value`. Along an arc `γ`, for
`s` near `0`, the entries of `γ s` with these indices solve the equations of the graph of `b` with
the constants `γ s` (`IsOnMovedGraph`). -/
theorem eventually_isOnMovedGraph_value (arc : IsArc (σ.exp 2 (u + 1420)) ∅ 𝓒.a γ) :
    ∀ᶠ s in 𝓝 0, 𝓒.IsOnMovedGraph b (γ s) (γ s ∘ 𝓒.value 1 ⊕ᵥ γ s ∘ 𝓒.value b) := by
  have base : 𝓒.IsOnMovedGraph b 𝓒.a (𝓒.a ∘ (𝓒.value 1 ⊕ᵥ 𝓒.value b)) := by
    simpa [Sum.comp_elim, comp_value] using
      isOnMovedGraph_of_mem_graph (translate_mem_graph (b := b) isRealAut_one base_mem_domain)
  -- The equations of the graph at the values are equations of `a`, so they hold at `γ s`. The
  -- constants are all entries of `a` and `γ s`.
  filter_upwards [arc.eventually_sameSmallRelations, eventually_hasCopies arc] with s alike copies
  simpa only [Sum.comp_elim] using isOnMovedGraph_of_sameSmallRelations
    (alike.mono (by small) subset_rfl) _ base (comp_id 𝓒.a) (comp_id (γ s)) copies

/-! ### Existence of sections -/

/-- **The graph is open over `N + 1` forms with nonzero Wronskian.** Let `x` be a point of the graph
of the Hecke map `b`, a scaled pair of vectors `(Θ(y), (Θ ∣ b)(y))`. Let its first vector have
`G_I ≠ 0`, so that the Wronskian of the forms `x_(I l)` is not zero at `y`. Then the entries
`x_(I l)` of the first vector map each neighbourhood of `x` in the graph onto a neighbourhood in
`ℂ^(N + 1)`. -/
theorem nhds_le_map_nhdsWithin_graph {x} (mem : x ∈ 𝓒.graph b)
    (ne : x (.inl (𝓒.wronskianPower I)) ≠ 0) :
    𝓝 (x ∘ .inl ∘ 𝓒.form ∘ I) ≤ map (· ∘ .inl ∘ 𝓒.form ∘ I) (𝓝[𝓒.graph b] x) := by
  -- The point is `ξ (t, z)`, with the scale `t` over the point `z` of the chart. Move both.
  obtain ⟨t, ht, y, hy, rfl⟩ := mem
  obtain ⟨z, hz, rfl⟩ := 𝐜.bijOn_point.surjOn hy
  let ξ (p : ℂ × _) := weightedSMul (𝓒.deg ⊕ᵥ 𝓒.deg) p.1 (𝓒.pair b (𝐜.point p.2))
  -- The entries of the pair are forms, so `ξ` is continuous. It stays on the graph.
  have hξ : ContinuousAt ξ (t, z) := continuousAt_pi.2 fun i ↦ (continuousAt_fst.pow _).mul
    (𝐜.isHolomorphic_iff.1 (pair_mem i).1 z hz).continuousAt.snd'
  have near : ∀ᶠ p in 𝓝 (t, z), ξ p ∈ 𝓒.graph b := by
    filter_upwards [(eventually_ne_nhds ht).prod_nhds (𝐜.isOpen_target.eventually_mem hz)]
      with p ⟨ne, mem⟩
    exact ⟨_, ne, _, 𝐜.point_mem mem, rfl⟩
  -- On the coordinates `x_(I l)`, of degree one, `ξ` is the cone over a projective immersion `v`,
  -- so an open map.
  let v (w) := 𝓒.Θ (𝐜.point w) ∘ 𝓒.form ∘ I
  have immersion : IsProjectiveImmersionAt v z :=
    𝐜.coord_point hz ▸ isProjectiveImmersionAt hy (right_ne_zero_of_mul ne)
  have cone (p) : ξ p ∘ .inl ∘ 𝓒.form ∘ I = p.1 • v p.2 :=
    funext fun _ ↦ by simp [ξ, v, pair, weightedSMul]
  calc 𝓝 (ξ (t, z) ∘ .inl ∘ 𝓒.form ∘ I) = map (ξ · ∘ .inl ∘ 𝓒.form ∘ I) (𝓝 (t, z)) := by
        rw [funext cone, immersion.map_smul_nhds (by simp) ht, cone]
    _ ≤ _ := map_mono (m := (· ∘ _)) (tendsto_nhdsWithin_iff.2 ⟨hξ, near⟩)

/-- **Local sections.** Let the arc `γ` through the constants `a` keep their integer relations of
size `2 ^ σ (u + 1420)` (`IsArc`). This exceeds the size `2 ^ σ (u + 1340)` of the equations of the
graph of the Hecke map `b`, whose solutions with the constants `γ s` and `θ ≠ 0` form the *moved
graph* (`IsOnMovedGraph`). Let `U (s, z)` be holomorphic near `0`, with `z ∈ ℂ ^ N` a further
parameter, and let the pair of vectors `(U 0, z')` be a point of the graph where the power `G_I` of
the Wronskian of the forms `x_(I l)` is not zero at `U 0`. Then there are maps `X`, `X'`,
holomorphic near `0` with `X 0 = U 0` and `X' 0 = z'`, such that near `0` the pair `(X, X') (s, z)`
lies on the moved graph over `γ s` and `X` has the coordinates `x_(I l)` of `U`. -/
theorem exists_section (arc : IsArc (σ.exp 2 (u + 1420)) ∅ 𝓒.a γ)
    {U : ℂ × (Fin D.dim → ℂ) → 𝓒.ι → ℂ} {z'} (start : U 0 ⊕ᵥ z' ∈ 𝓒.graph b)
    (hU : AnalyticAt ℂ U 0) (ne : U 0 (𝓒.wronskianPower I) ≠ 0) :
    ∃ X X', (AnalyticAt ℂ X 0 ∧ X 0 = U 0) ∧ (AnalyticAt ℂ X' 0 ∧ X' 0 = z') ∧
      ∀ᶠ t in 𝓝 0, 𝓒.IsOnMovedGraph b (γ t.1) (X t ⊕ᵥ X' t) ∧
        X t ∘ 𝓒.form ∘ I = U t ∘ 𝓒.form ∘ I := by
  -- This is a form of the implicit function theorem with the parameter `s`.
  -- As `G_I ≠ 0`, the graph is unramified at the start over the constants and the `x_(I l)`, and
  -- open over the latter. So for `(s, q)` near `(0, q₀)` the equations with the constants `γ s`
  -- have a holomorphic solution `ψ (s, q)` with the coordinates `q = (x_(I l))`. Insert those of
  -- `U`.
  have on_graph : 𝓒.IsOnMovedGraph b 𝓒.a (U 0 ⊕ᵥ z') := isOnMovedGraph_of_mem_graph start
  obtain ⟨ψ, hψ, through, solves⟩ := (arc.mono (by small)).exists_analyticAt_mem_spread
    (τ := σ.exp 2) (u := u + 1340) (𝓒.card_le.trans (σ.mono (by omega)))
    (const := fun _ hz ↦ (isOnMovedGraph_of_mem_graph hz).comp_const) start
    (unramified := unramifiedOver on_graph ne) (onto := nhds_le_map_nhdsWithin_graph start ne)
  let q (t : ℂ × _) := (t.1, U t ∘ 𝓒.form ∘ I)
  have hq : AnalyticAt ℂ q 0 := analyticAt_fst.prod (.pi fun _ ↦ analyticAt_pi_iff.1 hU _)
  let φ := ψ ∘ q
  have hφ : AnalyticAt ℂ φ 0 := hψ.comp_of_eq hq rfl
  have φ_zero : φ 0 = U 0 ⊕ᵥ z' := through
  -- The first vector of `φ` has `θ ≠ 0` at `0`, so near `0`.
  have θ_ne : ∀ᶠ t in 𝓝 0, φ t ∘ .inl ∘ 𝓒.form ∘ 𝓒.f ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simpa only [φ_zero] using on_graph.ne_zero)
  -- Let `X` and `X'` be the two vectors of `φ`.
  have part (e : 𝓒.ι → _) : AnalyticAt ℂ (φ · ∘ e) 0 ∧ φ 0 ∘ e = (U 0 ⊕ᵥ z') ∘ e :=
    ⟨.pi fun _ ↦ analyticAt_pi_iff.1 hφ _, by rw [φ_zero]⟩
  refine ⟨(φ · ∘ .inl), (φ · ∘ .inr), part _, part _, ?_⟩
  simp only [Sum.elim_comp_inl_inr]
  filter_upwards
    [hq.continuousAt.eventually solves, θ_ne, continuousAt_fst (eventually_hasCopies arc)]
    with t ⟨mem_spread, comp_const, forms_eq⟩ ne_zero copies
  exact ⟨{ mem_spread, comp_const, ne_zero, copies }, forms_eq⟩

variable (b)

/-! ### Uniqueness of sections -/

/-- **Uniqueness on a moved graph.** Let `v`, `v'` be holomorphic maps to pairs of vectors with the
same value at `0`, whose first vector has `G_I ≠ 0`. Suppose that for `t` near `0` the points `v t`
and `v' t` lie on the moved graph of the Hecke map `b` over `a t` and have the same coordinates
`x_(I l)` in the first vector. Then `v = v'` near `0`. -/
theorem eventuallyEq_of_isOnMovedGraph {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    {v v' : T → 𝓒.ι ⊕ 𝓒.ι → ℂ} (a : T → 𝓒.constants → ℂ) (hv : AnalyticAt ℂ v 0)
    (hv' : AnalyticAt ℂ v' 0) (start : v 0 = v' 0) (ne : v 0 (.inl (𝓒.wronskianPower I)) ≠ 0)
    (eq : ∀ᶠ t in 𝓝 0, 𝓒.IsOnMovedGraph b (a t) (v t) ∧ 𝓒.IsOnMovedGraph b (a t) (v' t) ∧
      v t ∘ .inl ∘ 𝓒.form ∘ I = v' t ∘ .inl ∘ 𝓒.form ∘ I) : v =ᶠ[𝓝 0] v' := by
  -- At the start the graph is unramified over the constants and the `x_(I l)`. So nearby these
  -- coordinates determine its points.
  obtain ⟨N, hN, injOn⟩ := (unramifiedOver eq.self_of_nhds.1 ne).exists_injOn
  filter_upwards [hv.continuousAt hN, hv'.continuousAt (start ▸ hN), eq]
    with t near near' ⟨on_graph, on_graph', forms_eq⟩
  refine injOn ⟨near, on_graph.mem_spread⟩ ⟨near', on_graph'.mem_spread⟩ ?_
  simp only [Sum.comp_elim, on_graph.comp_const, on_graph'.comp_const, forms_eq]

end HermitianDatum.HeckeCoordinates

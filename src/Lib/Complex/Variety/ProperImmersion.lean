import Lib.Complex.Holomorphic.VanishingConditions
import Lib.Complex.Holomorphic.ZeroSet
import Lib.Complex.Variety.ZeroLocus
import Lib.Elimination.Variety.Component
import Lib.Elimination.Ideal.Relation
import Lib.Field.PointSpecialization
import Lib.Projective.Cone.BoundedEquations

/-!
# When an immersed set is algebraic up to a hypersurface

This file gives a condition under which the image of an analytic map is an algebraic set, up to a
hypersurface.

Let `C ⊆ ℂ^κ` be immersed of dimension `n` (`Set.IsImmersed`): the image of a connected open set of
dimension `n` under an analytic immersion. Its Zariski closure is irreducible, of dimension at least
`n`. Let any `n + 1` linear forms satisfy a homogeneous relation of one degree `D` on `C`
(`ProjectsToDegree`), so that this closure is a cone of dimension `n`. If `C` contains its limit
points outside a hypersurface that does not contain `C`, then `C` is dense in its Zariski closure in
the Euclidean topology (`IsImmersed.zeroLocus_subset_closure`). Indeed, `C` meets a connected dense
open part of that variety in a non-empty open and closed set. If `C` is itself a cone, the equations
of degree at most `D` cut out the Zariski closure (`IsImmersed.isCutOutBy_forms`), and density
passes to its linear projections (`zeroLocus_subset_closure_coneOver_of_linear`). This is used for
the projective embeddings by theta functions and by automorphic forms.

Reference: Chow, On compact complex analytic varieties, 1949; for the degrees cf. Mumford, Varieties
defined by quadratic equations, 1970.
-/

open Filter Module MvPolynomial Set Topology
open Function hiding eval

variable {A κ : Type} [Fintype κ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {C : Set (κ → ℂ)} {n : ℕ} {x : κ → ℂ} {h : MvPolynomial κ ℂ}

/-- **Density passes to linear projections.** Let the cone over `η(S)` be dense in its Zariski
closure for the Euclidean topology, and let this closure be irreducible. Let the functions `g_l`
have no common zero, and let all products `θ_i g_l` be linear forms in `η`. Then the cone over
`θ(S)` is dense in its Zariski closure too. -/
theorem zeroLocus_subset_closure_coneOver_of_linear {ι L : Type} [Fintype ι] [Fintype L] {S : Set A}
    {η : A → ι → ℂ} (prime : (vanishingIdeal ℂ (coneOver η S)).IsPrime)
    (dense : zeroLocus ℂ (vanishingIdeal ℂ (coneOver η S)) ⊆ closure (coneOver η S))
    {θ : A → κ → ℂ} {g : A → L → ℂ} (ne : ∀ y ∈ S, g y ≠ 0)
    (linear : ∀ l i, ∃ α, ∀ y ∈ S, θ y i * g y l = α ⬝ᵥ η y) :
    zeroLocus ℂ (vanishingIdeal ℂ (coneOver θ S)) ⊆ closure (coneOver θ S) := by
  -- The images of the cone over `η` under the linear maps `F l` cover the cone over `θ`. So a point
  -- `x` of its Zariski closure, whose ideal is prime, solves all equations of one of the images.
  choose α expand using linear
  let F (l) := (Matrix.of (α l)).toMvPolynomial
  have value (l) (a : ℂ) {y} (hy : y ∈ S) : eval (a • η y) ∘ F l = (a * g y l) • θ y := by
    ext i
    simp [F, Matrix.toMvPolynomial_eval_eq_apply, Matrix.mulVec, ← expand l i y hy, mul_assoc,
      mul_comm (g y l)]
  let I (l) := vanishingIdeal ℂ ((eval · ∘ F l) '' coneOver η S)
  have common : Finset.univ.inf I ≤ vanishingIdeal ℂ (coneOver θ S) := by
    rintro Q hQ _ ⟨y, hy, t, ht, rfl⟩
    obtain ⟨l, ne : g y l ≠ 0⟩ := ne_iff.1 (ne y hy)
    rw [← div_mul_cancel₀ t ne, ← value l _ hy]
    exact Finset.inf_le (f := I) (Finset.mem_univ l) hQ _
      (mem_image_of_mem _ ⟨y, hy, _, div_ne_zero ht ne, rfl⟩)
  intro x hx
  obtain ⟨l, -, solves : x ∈ zeroLocus ℂ (I l)⟩ :=
    (RingHom.ker_isPrime (aeval x)).inf_le'.1 (common.trans hx)
  -- This image is dense in its Zariski closure. Its points `a g_l(y) θ(y)` are limits of nonzero
  -- multiples of `θ(y)`.
  refine closure_minimal ?_ isClosed_closure (zeroLocus_image_subset_closure prime dense _ solves)
  rintro _ ⟨_, ⟨y, hy, a, -, rfl⟩, rfl⟩
  exact mem_of_eq_of_mem (value l a hy) <| map_mem_closure (f := (· • θ y)) (by fun_prop)
    (dense_compl_singleton 0 _) fun t ht ↦ ⟨y, hy, t, ht, rfl⟩

variable (C n) in
/-- `C` is immersed of dimension `n`: it is the image of a connected open subset `U` of a complex
vector space of dimension `n` under an analytic map `Φ` whose differential is injective at every
point of `U`. The map `Φ` itself need not be injective. -/
inductive Set.IsImmersed : Prop
  | intro {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → κ → ℂ) (U : Set E) (isOpen : IsOpen U) (isConnected : IsConnected U)
    (analytic : AnalyticOnNhd ℂ Φ U) (injective : ∀ w ∈ U, Injective (fderiv ℂ Φ w))
    (image_eq : Φ '' U = C) (finrank_eq : finrank ℂ E = n)

/-- Let `g` be analytic and nonvanishing on a connected open set `U ⊆ E`, and induce an immersion of
`U` in projective space. Then the cone of the nonzero multiples of the vectors `g w`, `w ∈ U`, is
immersed of dimension `dim E + 1`, by the map `(s, w) ↦ s • g w`. -/
theorem isImmersed_coneOver {g : E → κ → ℂ} {U : Set E} (hU : IsOpen U) (connected : IsConnected U)
    (immersion : ∀ w ∈ U, IsProjectiveImmersionAt g w) :
    (coneOver g U).IsImmersed (finrank ℂ E + 1) := by
  let Φ (z : ℂ × E) := z.1 • g z.2
  have punctured : IsConnected {(0 : ℂ)}ᶜ := isConnected_compl_singleton_of_one_lt_rank (by simp) 0
  have image_eq : Φ '' ({0}ᶜ ×ˢ U) = coneOver g U :=
    Set.ext fun _ => ⟨fun ⟨z, hz, eq⟩ => ⟨_, hz.2, _, hz.1, eq.symm⟩,
      fun ⟨w, hw, s, hs, eq⟩ => ⟨(s, w), ⟨hs, hw⟩, eq.symm⟩⟩
  exact .intro Φ ({0}ᶜ ×ˢ U) (isOpen := isOpen_compl_singleton.prod hU)
    (isConnected := punctured.prod connected)
    (analytic := fun z hz => (immersion _ hz.2).analyticAt_smul _)
    (injective := fun z hz => (immersion _ hz.2).injective_fderiv_smul hz.1)
    image_eq (finrank_eq := by simp [add_comm])

/-- A chart of the Zariski closure of `C` contains a point of `C`. -/
theorem MvPolynomial.EtaleChart.nonempty_preimage_coords (c : EtaleChart (vanishingIdeal ℂ C)) :
    (c.φ.coords ⁻¹' C).Nonempty := by
  obtain ⟨v, hv, ne⟩ : ∃ v ∈ C, eval v (rename c.j c.Δ) ≠ 0 := by simpa using c.rename_notMem
  obtain ⟨z, rfl⟩ := c.range_eq.ge ⟨zeroLocus_vanishingIdeal_le C hv, ne⟩
  exact ⟨z, hv⟩

omit [FiniteDimensional ℂ E] in
/-- The ideal of the polynomials that vanish on the image of a connected open set under an analytic
map is prime, that is, the Zariski closure of the image is irreducible. -/
theorem AnalyticOnNhd.isPrime_vanishingIdeal_image {Φ : E → κ → ℂ} {U : Set E}
    (hΦ : AnalyticOnNhd ℂ Φ U) (hU : IsOpen U) (connected : IsConnected U) :
    (vanishingIdeal ℂ (Φ '' U)).IsPrime := by
  -- This is the identity theorem on `U`.
  obtain ⟨⟨w, hw⟩, connected⟩ := connected
  have analytic (F : MvPolynomial κ ℂ) : AnalyticOnNhd ℂ (fun v => eval (Φ v) F) U :=
    (AnalyticOnNhd.eval_mvPolynomial F).comp hΦ (mapsTo_univ _ _)
  refine ⟨(Ideal.ne_top_iff_one _).2 fun one => by simpa using one _ ⟨w, hw, rfl⟩, fun {F G} => ?_⟩
  simpa [EqOn] using SeveralVariables.eqOn_zero_or_eqOn_zero_of_mul_eqOn_zero hU connected
    (analytic F) (analytic G)

namespace Set.IsImmersed

variable (immersed : C.IsImmersed n)
include immersed

/-- The Zariski closure of an immersed set is irreducible. -/
theorem isPrime_vanishingIdeal : (vanishingIdeal ℂ C).IsPrime := by
  obtain ⟨Φ, U, hU, connected, hΦ, -, rfl, -⟩ := immersed
  exact hΦ.isPrime_vanishingIdeal_image hU connected

/-- Let `C` be immersed of dimension `n`, and let `c` be a chart (`EtaleChart`) of its Zariski
closure: the complement of a hypersurface, as a finite unramified cover of an open part of `ℂ^d`.
If a point `z` of the chart lies in `C`, then `n ≤ d`; and if `d ≤ n`, all points near `z` lie in
`C`. -/
theorem le_and_preimage_coords_mem_nhds (c : EtaleChart (vanishingIdeal ℂ C))
    {z : ComplexPoint ℂ c.B} (hz : c.φ.coords z ∈ C) :
    n ≤ c.d ∧ (c.d ≤ n → c.φ.coords ⁻¹' C ∈ 𝓝 z) := by
  obtain ⟨Φ, U, hU, -, hΦ, immersion, rfl, rfl⟩ := immersed
  obtain ⟨w, hw, centre⟩ := hz
  -- Near `w` the immersion `Φ` is the sheet `σ` through `z` at the projection `ψ` of `Φ`.
  let σ := c.φ.coords ∘ c.domain.sheet z
  let ψ (v) := Φ v ∘ c.j
  have above : ψ w = c.domain z := congr($centre ∘ c.j)
  have mem : ∀ᶠ v in 𝓝 w, Φ v ∈ Φ '' U := (hU.eventually_mem hw).mono fun _ => mem_image_of_mem Φ
  have tendsto : Tendsto Φ (𝓝 w) (𝓝[zeroLocus ℂ (vanishingIdeal ℂ (Φ '' U))] c.φ.coords z) :=
    tendsto_nhdsWithin_iff.2
      ⟨centre ▸ (hΦ w hw).continuousAt, mem.mono fun _ hv => zeroLocus_vanishingIdeal_le _ hv⟩
  have factor : σ ∘ ψ =ᶠ[𝓝 w] Φ := tendsto.eventually (c.eventually_coords_sheet_eq z)
  -- By the chain rule `ψ` is an immersion too.
  have hψ : AnalyticAt ℂ ψ w := .pi fun i => analyticAt_pi_iff.1 (hΦ w hw) (c.j i)
  have hσ : AnalyticAt ℂ σ (ψ w) :=
    above ▸ .pi fun i => ComplexPoint.holomorphic_apply c.finiteEtale.etale _ _
  have chain : fderiv ℂ Φ w = fderiv ℂ σ (ψ w) ∘L fderiv ℂ ψ w := by
    rw [← factor.fderiv_eq, fderiv_comp w hσ.differentiableAt hψ.differentiableAt]
  have injective : Injective (fderiv ℂ ψ w) :=
    .of_comp (f := fderiv ℂ σ (ψ w)) (by simpa only [chain] using! immersion w hw)
  refine ⟨by simpa using LinearMap.finrank_le_finrank_of_injective injective, fun le => ?_⟩
  -- If `d ≤ n`, it is open for reasons of dimension.
  have isOpen : Filter.map ψ (𝓝 w) = 𝓝 (ψ w) := hψ.map_nhds_eq_of_injective injective (by simpa)
  -- So the sheet lies in the image of `Φ`.
  have image_mem : ∀ᶠ ξ in 𝓝 (c.domain z), σ ξ ∈ Φ '' U := by
    rw [← above, ← isOpen]
    exact factor.symm.rw (fun _ u => u ∈ Φ '' U) mem
  exact c.domain.eventually_nhds_iff_eventually_sheet.2 image_mem

/-- The Zariski closure of a set `C` immersed of dimension `n` has dimension at least `n`: a point
`w` whose equations vanish on `C` has transcendence degree at least `n`. -/
theorem le_pointDim {K : Type*} [Field K] [Algebra ℂ K] {w : κ → K}
    (le : RingHom.ker (aeval w) ≤ vanishingIdeal ℂ C) : n ≤ pointDim ℂ w := by
  -- A chart of the closure has dimension `d ≥ n`.
  have := immersed.isPrime_vanishingIdeal
  obtain ⟨c, -⟩ := exists_etaleChart this.one_notMem
  obtain ⟨z, hz⟩ := c.nonempty_preimage_coords
  exact (immersed.le_and_preimage_coords_mem_nhds c hz).1.trans (c.d_le_pointDim le)

variable {D : ℕ} (related : (vanishingIdeal ℂ C).ProjectsToDegree n D)
include related

/-- **Density in the Zariski closure.** Let `C` be immersed of dimension `n`, and let any `n + 1`
linear forms satisfy a homogeneous relation of degree `D` on `C` (`related`). Let `C` contain its
limit points with `h ≠ 0`, for a polynomial `h` that does not vanish identically on `C`. Then the
Zariski closure of `C` lies in its Euclidean closure. -/
theorem zeroLocus_subset_closure (closed : ∀ u ∈ closure C, eval u h ≠ 0 → u ∈ C)
    (hh : h ∉ vanishingIdeal ℂ C) : zeroLocus ℂ (vanishingIdeal ℂ C) ⊆ closure C := by
  -- On a chart that avoids `h = 0` the set `C` is non-empty, closed and open. The chart is
  -- connected and dense.
  have := immersed.isPrime_vanishingIdeal
  obtain ⟨c, unit⟩ := exists_etaleChart hh
  have := ComplexPoint.connectedSpace c.finiteEtale
  have isClosed : IsClosed (c.φ.coords ⁻¹' C) := isClosed_of_closure_subset fun z hz =>
    closed _ (c.isEmbedding.continuous.closure_preimage_subset C hz)
      ((c.φ.eval_coords z h).trans_ne (unit.map z).ne_zero)
  have le : c.d ≤ n := not_lt.1 fun lt => by
    -- Otherwise the coordinates of the chart satisfy a relation.
    obtain ⟨Q, ne, -, relation⟩ := related.exists_rename_mem c.j (by simpa)
    exact ne (c.eq_zero relation)
  have isOpen : IsOpen (c.φ.coords ⁻¹' C) :=
    isOpen_iff_mem_nhds.2 fun z hz => (immersed.le_and_preimage_coords_mem_nhds c hz).2 le
  have range_subset : range c.φ.coords ⊆ C :=
    preimage_eq_univ_iff.1 (IsClopen.eq_univ ⟨isClosed, isOpen⟩ c.nonempty_preimage_coords)
  exact (MvPolynomial.zeroLocus_subset_closure c.rename_notMem).trans
    (closure_mono (c.range_eq.ge.trans range_subset))

end Set.IsImmersed

variable {f : A → κ → ℂ} {S : Set A} {D : ℕ} (immersed : (coneOver f S).IsImmersed n)
  (related : (vanishingIdeal ℂ (coneOver f S)).ProjectsToDegree n D)
include immersed related

/-- **Equations of bounded degree.** On an immersed cone of dimension `n` let any `n + 1` linear
forms satisfy a homogeneous relation of degree `D`. Then the forms of degree at most `D` that vanish
on the cone cut out its Zariski closure. -/
theorem Set.IsImmersed.isCutOutBy_forms :
    (vanishingIdeal ℂ (coneOver f S)).IsCutOutBy {F | ∃ d ≤ D, F.IsHomogeneous d} := by
  -- The closure is irreducible, with a generic point `w` of dimension at least `n`.
  have := immersed.isPrime_vanishingIdeal
  obtain ⟨_, _, _, w, -, ker_eq⟩ := (vanishingIdeal ℂ (coneOver f S)).exists_ker_aeval_eq
  have n_le : n ≤ pointDim ℂ w := immersed.le_pointDim ker_eq.le
  -- A common zero `x` of these forms is a zero of all equations of degree at most `D`. We show that
  -- `w` specializes to it.
  intro x equations
  replace equations (P) := eval_eq_zero_of_mem_vanishingIdeal_coneOver (F := P) equations
  rw [← ker_eq] at related equations ⊢
  refine specializesOver_of_relations (fun _ _ y linear many => ?_)
    fun P root => equations P (root w rfl)
  -- There are more than `n` linear forms `y`, so they have a relation of degree `D`.
  obtain ⟨Q, Q_ne, hQ, root⟩ := related.exists_aeval_eq_zero linear (n_le.trans_lt many)
  exact ⟨Q, Q_ne, hQ.totalDegree_le, root⟩

/-- **Filling.** Let the cone be immersed of dimension `n`, and let any `n + 1` linear forms satisfy
a homogeneous relation of degree `D` on it. Let `f` be continuous, nowhere zero, and semiproper
where `h ≠ 0`, for a polynomial `h` that does not vanish identically on the cone. Then the cone
contains each point of its Zariski closure at which `f` is semiproper. -/
theorem Set.IsImmersed.mem_coneOver_of_isSemiproperAt [TopologicalSpace A]
    (continuous : ContinuousOn f S) (ne : ∀ p ∈ S, f p ≠ 0)
    (proper : ∀ y, eval y h ≠ 0 → IsSemiproperAt f S y) (hh : h ∉ vanishingIdeal ℂ (coneOver f S))
    (at_x : IsSemiproperAt f S x) (mem : x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver f S))) :
    x ∈ coneOver f S :=
  at_x.mem_coneOver_of_mem_closure continuous ne <| immersed.zeroLocus_subset_closure related
    (fun y limit off => (proper y off).mem_coneOver_of_mem_closure continuous ne limit) hh mem

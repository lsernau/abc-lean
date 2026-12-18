import Lib.Complex.Holomorphic.Section
import New.Shimura.SmallForms.Deformation.Existence

/-!
# Deforming automorphic forms together with all their Hecke translates

This file deforms all Hecke translates of a vector of forms, with one bound, for the proof that a
Shimura variety is rigid together with its Hecke correspondences. Think of `j(z)` and `j(p z)`: vary
the coefficients of their equation `Φ_p = 0`, keep `j(z)`, and solve for a deformation of `j(p z)`;
then repeat with it in place of `j(z)`. In general let `θ_i` be forms of weight `k` on a hermitian
symmetric domain of dimension `N` with base point `y₀`. The vector `Θ = (a, x, G)` lists *constants*
`a`, forms `x_l` that include the `θ_i`, and `G_I = ω W_I ^ k`, with `W_I` the Wronskians of `N + 1`
of the `x_l` and `ω ∈ ℂ` (`HeckeCoordinates`). For `b` in a set `H ∋ 1` of rational automorphisms
(*Hecke maps*) the cone over the pairs `(Θ, Θ ∣ b)` has equations with coefficients in `ℤ[a]`. With
`γ s` for `a`, on a holomorphic arc `γ` that keeps the bounded relations of `a` (`IsArc`), they
define the *moved graph* (`IsOnMovedGraph`).

Main results: each *word* `w` in the free group on `H` has a *family*, a holomorphic map
`V w (s, z)` on one disc times one ball in a chart, with `(V w, V (b w))` on the moved graph of `b`
(`exists_isFamily`). To fix the coordinate `z`, keep the `N + 1` forms `θ_(J l)` unchanged in `V 1`.
A moved graph is proper and unramified over its first factor, so `V w` lifts to `V (b w)` as along a
covering. Such lifts are unique (`IsJoinedByGraphs.eqOn`), so `V w` is `Θ ∣ w` at `s = 0`. The
equations `G_I = ω W_I ^ k` persist up to one factor, and the `G_I` bound the other coordinates. So
a Schwarz lemma for volume forms bounds the entries that deform the `θ_i ∣ w`, uniformly in `w`
(`IsFamily.exists_uniform_bound`). `Transition` uses these results.
-/

open Matrix Set Topology Filter Metric Size Function

/-- **Induction on a free group**: a property of words that holds for `1`, and passes in both
directions between `w` and `b w` for each generator `b`, holds for all words. -/
theorem FreeGroup.induction_on_left {α : Type} {P : FreeGroup α → Prop} (w) (one : P 1)
    (mul : ∀ b w, P w → P (of b * w)) (cancel : ∀ b w, P (of b * w) → P w) : P w := by
  induction (closure_range_of α).ge (Subgroup.mem_top w) using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left _ mem v _ ih =>
    obtain ⟨b, rfl⟩ := mem
    exact mul b v ih
  | inv_mul_cancel _ mem v _ ih =>
    obtain ⟨b, rfl⟩ := mem
    exact cancel b _ (by simpa)

/-- **Recursion along reduced words of a free group** (a standard fact). Suppose that each `x` with
`P w x` has, for each generator `b`, a successor `x'` with `P (b w) x'` and `R b x x'`, and a
predecessor `x'` with `P (b⁻¹ w) x'` and `R b x' x`. Given `x` with `P 1 x`, one can choose `V w`
with `P w (V w)` for all `w` such that `V 1 = x` and `R b (V w) (V (b w))` for all `b` and `w`. -/
theorem FreeGroup.exists_forall_rel {α X : Type} {P : FreeGroup α → X → Prop} {R : α → X → X → Prop}
    (succ : ∀ b w x, P w x → ∃ x', P (of b * w) x' ∧ R b x x')
    (pred : ∀ b w x, P w x → ∃ x', P ((of b)⁻¹ * w) x' ∧ R b x' x) {x} (one : P 1 x) :
    ∃ V : FreeGroup α → X, V 1 = x ∧ (∀ w, P w (V w)) ∧ ∀ b w, R b (V w) (V (of b * w)) := by
  -- Walk along the reduced word. That of `b w` gains the letter `b` or loses the letter `b⁻¹`.
  classical
  choose! succ succ_mem succ_rel using succ
  choose! pred pred_mem pred_rel using pred
  -- Start at `x` and take one step for each letter, from the right.
  let U (L : List (α × Bool)) : X := L.rec x fun a L ↦ cond a.2 succ pred a.1 (mk L)
  have hU (L) : P (mk L) (U L) :=
    L.rec one fun ⟨b, sign⟩ L ↦ sign.rec (pred_mem b _ _) (succ_mem b _ _)
  refine ⟨(U ·.toWord), rfl, fun w ↦ by simpa only [mk_toWord] using hU w.toWord, fun b w ↦ ?_⟩
  simp only [toWord_mul, toWord_of, List.singleton_append, reduce.cons, reduce_toWord]
  obtain _ | ⟨⟨a, sign⟩, L⟩ := w.toWord
  · -- The word `w` is empty.
    exact succ_rel b _ _ one
  dsimp only
  split_ifs with cancel
  · -- It starts with `b⁻¹`, so `V w` is the predecessor of `V (b w)`.
    obtain ⟨rfl, rfl : sign = false⟩ := by simpa using cancel
    exact pred_rel b _ _ (hU L)
  · -- Otherwise `V (b w)` is the successor of `V w`.
    exact succ_rel b _ _ (hU _)

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (S : Set (GL (Fin n) ℚ))

/-- The homomorphism from the free group on a set of Hecke maps to real matrices that sends a word
to the product of its letters. Through it words act on the domain and on forms. -/
def wordProd : FreeGroup S →* Matrix (Fin n) (Fin n) ℝ :=
  (Rat.castHom ℝ).mapMatrix.toMonoidHom.comp <| (Units.coeHom _).comp (FreeGroup.lift (↑))

@[simp] theorem wordProd_of (b : S) : wordProd S (.of b) = b.1.1.map (↑) := by simp [wordProd]

/-- A word in rational automorphisms of the domain acts as an automorphism of the domain. -/
theorem isRealAut_wordProd {D : HermitianDatum n} {N} (w : FreeGroup (D.autDenLE N)) :
    D.IsRealAut (wordProd _ w) :=
  -- The letters lie in the group of rational automorphisms, so their product does.
  have mem : FreeGroup.lift (↑) w ∈ D.rationalGroup :=
    FreeGroup.range_lift_le (range_subset_iff.2 (·.2.1)) ⟨w, rfl⟩
  mem

namespace HeckeCoordinates

variable {k u : ℕ} {σ : GrowthScale} {D : HermitianDatum n} {κ : Type} [Fintype κ]
  {θ : (Fin n → ℝ) → κ → ℂ} {Λ} {𝓒 : D.HeckeCoordinates Λ k θ σ u}
  {γ : ℂ → 𝓒.constants → ℂ} {a' : 𝓒.constants → ℂ} {ρ : ℝ}
  {b : D.autDenLE (σ (u + 300))} {I : Fin (D.dim + 1) → 𝓒.ν}

/-- The Hecke maps: the rational automorphisms of denominator at most `σ (u + 300)`. -/
local notation "H" => autDenLE D (σ (u + 300))
/-- The chart of the domain, chosen once and for all. -/
local notation "𝐜" => fixedChart D
/-- The ball of the pairs `(s, z)` of a parameter and a point in the chart. The norm is the maximum
norm, so it is a disc times a ball. -/
local notation "B" => ball (0 : ℂ × (Fin D.dim → ℂ)) ρ

/-- In the maximum norm, `‖(s, z)‖ < ρ` if and only if `‖s‖ < ρ` and `‖z‖ < ρ`. -/
theorem mk_mem_ball_iff {s : ℂ} {z : Fin D.dim → ℂ} : (s, z) ∈ B ↔ s ∈ ball 0 ρ ∧ z ∈ ball 0 ρ := by
  simp

/-! ### Lifting along a Hecke correspondence

A *lift* of a vector `z` along the Hecke map `b` is a solution `e` of the equations of the graph of
`b` whose first vector is `z`.

A vector `z : 𝓒.ι → ℂ` has the entries `z ∘ form` for the `x_l`, `z ∘ form ∘ f` for the `θ_i` and
`z (wronskianPower I)` for `G_I`. Further, `translate g y` is `(Θ ∣ g)(y)`, `value b i` is the
index of the constant `(Θ_i ∣ b)(y₀)`, and `fibre a'`, the *moved cone*, consists of the `z` with
`(z, z)` on the moved graph of `b = 1` over `a'`. The equations of the graphs have degree and
logarithmic height at most `σ.exp 2 (u + 1340) = 2 ^ σ (u + 1340)`, where `σ (u + 300)` bounds the
denominators in `H`.
-/

section Lift

variable {U : ℂ × (Fin D.dim → ℂ) → 𝓒.ι → ℂ}

variable (𝓒) in
/-- **The moved graphs are proper over their first factor.** Let the pair `e = (z, z')` solve the
equations of the graph of a Hecke map, with coefficients `a'` near the true ones `a`
(`IsOnMovedGraph`). Then `‖e‖ ≤ M z`, for one function `M` that is continuous where the entries
`θ_i` of `z` are not all zero. -/
theorem exists_continuousOn_norm_le :
    ∃ M : (𝓒.ι → ℂ) → ℝ, ContinuousOn M {z | z ∘ 𝓒.form ∘ 𝓒.f ≠ 0} ∧
      ∀ᶠ a' in 𝓝 𝓒.a, ∀ b e, 𝓒.IsOnMovedGraph b a' e → ‖e‖ ≤ M (e ∘ .inl) := by
  -- The coordinate `i` is at most `R = C ‖G‖ ^ 2 / ‖θ‖ ^ q`, where `q` makes the degrees equal.
  obtain ⟨C, -, near⟩ := 𝓒.exists_norm_product_le
  choose q _ mem using 𝓒.exists_pow_mul_mem_products
  let R (z : 𝓒.ι → ℂ) (i) := C * ‖z ∘ 𝓒.wronskianPower‖ ^ 2 / ‖z ∘ 𝓒.form ∘ 𝓒.f‖ ^ q i
  have hR : ContinuousOn R {z | z ∘ 𝓒.form ∘ 𝓒.f ≠ 0} := continuousOn_pi.2 fun i ↦
    .div₀ (by fun_prop) (by fun_prop) fun _ ne ↦ pow_ne_zero _ (norm_ne_zero_iff.2 ne)
  refine ⟨(‖R ·‖), hR.norm, near.mono fun a' bounded b e he ↦ ?_⟩
  -- Read the bound at the product `θ_l ^ q e_i`, for the largest `θ_l`.
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
  have := (ne_iff.1 he.ne_zero).nonempty
  obtain ⟨l, largest⟩ := (IsGreatest.pi_norm (e ∘ .inl ∘ 𝓒.form ∘ 𝓒.f)).1
  have bound : ‖e ∘ .inl ∘ 𝓒.form ∘ 𝓒.f‖ ^ q i * ‖e i‖ ≤ C * ‖e ∘ .inl ∘ 𝓒.wronskianPower‖ ^ 2 := by
    simpa [← largest] using bounded b e he _ (mem i l)
  calc ‖e i‖ ≤ R (e ∘ .inl) i := (le_div_iff₀' (pow_pos (norm_pos_iff.2 he.ne_zero) _)).2 bound
    _ ≤ ‖R (e ∘ .inl)‖ := (Real.le_norm_self _).trans (norm_le_pi_norm _ i)

/-- **Lifts are unramified**: a moved graph is unramified over its first vector. -/
theorem IsOnMovedGraph.unramifiedOver_inl {e} (he : 𝓒.IsOnMovedGraph b a' e) :
    UnramifiedOver (σ.exp 2 (u + 1340)) (𝓒.graph b) .inl e := by
  -- It is so already over the constants and the `x_(I l)` with `G_I ≠ 0`. These are entries of the
  -- first vector, so they vanish for a tangent vector `v` whose first vector is zero.
  obtain ⟨I, ne⟩ := he.exists_ne_zero
  rintro v ⟨solves, zero : v ∘ .inl = 0⟩
  have entries : v ∘ (.inl ∘ 𝓒.const ⊕ᵥ .inl ∘ 𝓒.form ∘ I) = 0 := by
    simp [Sum.comp_elim, ← comp_assoc, zero]
  exact unramifiedOver he ne v ⟨solves, entries⟩

variable (arc : IsArc (σ.exp 2 (u + 1420)) ∅ 𝓒.a γ)
include arc

/-- **Lifts exist locally.** Let `U (s, z)` be holomorphic near `0` and lie in the deformed variety
`fibre (γ s)`, and let `(U 0, z')` be a point of the graph of `b`. Then near `0` some holomorphic
`U'` starts at `z'` and has `(U (s, z), U' (s, z))` on the moved graph of `b`. -/
theorem exists_local_lift {z'} (start : U 0 ⊕ᵥ z' ∈ 𝓒.graph b) (hU : AnalyticAt ℂ U 0)
    (mem : ∀ᶠ t in 𝓝 0, U t ∈ 𝓒.fibre (γ t.1)) :
    ∃ U', AnalyticAt ℂ U' 0 ∧ U' 0 = z' ∧ ∀ᶠ t in 𝓝 0,
    𝓒.IsOnMovedGraph b (γ t.1) (U t ⊕ᵥ U' t) := by
  -- Take a local section `(X, U')` of the graph such that `X` has the coordinates `x_(I l)` of `U`.
  obtain ⟨I, ne : U 0 (𝓒.wronskianPower I) ≠ 0⟩ := mem.self_of_nhds.exists_ne_zero
  obtain ⟨X, U', ⟨hX, first⟩, ⟨hU', second⟩, near⟩ := exists_section arc start hU ne
  -- Both `U` and `X` lie in the fibres, so they agree by uniqueness.
  have agree : (fun t ↦ U t ⊕ᵥ U t) =ᶠ[𝓝 0] fun t ↦ X t ⊕ᵥ X t := by
    refine eventuallyEq_of_isOnMovedGraph 1 (γ ·.1) (hU.sumElim hU) (hX.sumElim hX)
      (start := by rw [first]) ne ?_
    filter_upwards [mem, near] with t mem ⟨on_graph, forms_eq⟩
    exact ⟨mem, on_graph.left_mem, forms_eq.symm⟩
  refine ⟨U', hU', second, ?_⟩
  filter_upwards [near, agree] with t ⟨on_graph, _⟩ eq
  rwa [(Sum.elim_eq_iff.1 eq).1]

/-- **Lifting along all Hecke maps, on one ball.** Let the coefficients of the Hecke correspondences
move on the holomorphic curve `γ` (`IsArc`), which gives the moved graphs over `γ s`. For all small
`ρ > 0` the following holds. Let `U (s, z)` be holomorphic on the ball of radius `ρ` and lie in the
deformed variety `fibre (γ s)`, and let `(U 0, z')` be a point of the graph of a Hecke map `b`. Then
some holomorphic `U'` on the same ball starts at `z'` and has `(U (s, z), U' (s, z))` on the moved
graph of `b`. -/
theorem eventually_exists_lift : ∀ᶠ ρ in 𝓝 0, 0 < ρ → ∀ b z' (U : ℂ × (Fin D.dim → ℂ) → _),
    U 0 ⊕ᵥ z' ∈ 𝓒.graph b → AnalyticOnNhd ℂ U (ball 0 ρ) → (∀ t ∈ ball 0 ρ, U t ∈ 𝓒.fibre (γ t.1)) →
    ∃ U', AnalyticOnNhd ℂ U' (ball 0 ρ) ∧ U' 0 = z' ∧
      ∀ t ∈ ball 0 ρ, 𝓒.IsOnMovedGraph b (γ t.1) (U t ⊕ᵥ U' t) := by
  -- Take `ρ` so small that the moved graphs over the disc are proper over their first factor.
  obtain ⟨M, hM, proper⟩ := 𝓒.exists_continuousOn_norm_le
  filter_upwards [eventually_ball_subset (arc.tendsto.eventually proper)]
    with ρ proper pos b z' U start hU mem
  replace proper : ∀ s ∈ ball 0 ρ, ∀ e, 𝓒.IsOnMovedGraph b (γ s) e → ‖e‖ ≤ M (e ∘ .inl) :=
    fun s hs ↦ proper hs b
  -- The lifts of `U t` are the solutions of `F e = (0, U t)`. They lie on the moved graph.
  let F := equationMap (σ.exp 2 (u + 1340)) (𝓒.graph b) .inl
  have graph {t} (ht : t ∈ ball 0 ρ) {e} (lifts : F e = (0, U t)) : 𝓒.IsOnMovedGraph b (γ t.1) e :=
    have ⟨solves, left⟩ := equationMap_eq.1 lifts
    have first : e ∘ .inl ∈ 𝓒.fibre (γ t.1) := left ▸ mem t ht
    ⟨solves, first.comp_const, first.ne_zero, first.copies⟩
  -- So over `U` the projection to the first vector is unramified and proper.
  have covering (t) (ht : t ∈ ball 0 ρ) (e) (lifts : F e = (0, U t)) :
      Injective (fderiv ℂ F e) ∧ ‖e‖ ≤ M (U t) :=
    have he := graph ht lifts
    ⟨he.unramifiedOver_inl.injective_fderiv,
      (equationMap_eq.1 lifts).2 ▸ proper _ (mk_mem_ball_iff.1 ht).1 e he⟩
  have bound : ContinuousOn (M ∘ U) (ball 0 ρ) :=
    hM.comp hU.continuousOn fun t ht ↦ (mem t ht).ne_zero
  -- Hence the lift `(U, φ)` near the centre extends to a lift `E` on the convex domain.
  have centre := mem_ball_self (x := (0 : ℂ × (Fin D.dim → ℂ))) pos
  obtain ⟨φ, hφ, through, near⟩ :=
    exists_local_lift arc start (hU 0 centre) (eventually_of_mem (ball_mem_nhds 0 pos) mem)
  have germ : ∀ᶠ t in 𝓝 0, F (U t ⊕ᵥ φ t) = (0, U t) :=
    near.mono fun _ he ↦ equationMap_eq.2 ⟨he.mem_spread, rfl⟩
  obtain ⟨E, hE, same : E 0 = U 0 ⊕ᵥ φ 0, lifts : ∀ t ∈ ball 0 ρ, F (E t) = (0, U t)⟩ :=
    ((hU 0 centre).sumElim hφ).exists_analyticOnNhd_lift isOpen_ball
      (fun _ ↦ analyticAt_equationMap) (analyticOnNhd_const.prod hU) bound covering germ
      centre (convex_ball ..)
  -- The first vector of `E` is `U`. Let `U'` be the second.
  refine ⟨(E · ∘ .inr), .pi fun _ ↦ analyticOnNhd_pi_iff.1 hE _,
    congr($same ∘ .inr).trans through, fun t ht ↦ ?_⟩
  have first : E t ∘ .inl = U t := (equationMap_eq.1 (lifts t ht)).2
  simpa [← first] using graph ht (lifts t ht)

end Lift

/-! ### Families for all words -/

section Words

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] {a : T → 𝓒.constants → ℂ}
  {X Y : FreeGroup (D.autDenLE (σ (u + 300))) → T → 𝓒.ι → ℂ}

variable (𝓒 a ρ X) in
/-- The holomorphic maps `X w` on the ball of radius `ρ`, one for each word `w` in the Hecke maps,
are joined by the moved graphs over the constants `a t`. The model is `X w = Θ ∣ w`. -/
structure IsJoinedByGraphs : Prop where
  /-- Each map is holomorphic on the ball. -/
  analyticOnNhd (w) : AnalyticOnNhd ℂ (X w) (ball 0 ρ)
  /-- The pair `(X w, X (b w))` lies on the moved graph of `b`; this deforms
  `Θ ∣ b w = (Θ ∣ b) ∣ w`. -/
  isOnMovedGraph (b w) : ∀ t ∈ ball 0 ρ, 𝓒.IsOnMovedGraph b (a t) (X w t ⊕ᵥ X (.of b * w) t)

/-- The point `X w t` lies in the fibre over `a t`. -/
theorem IsJoinedByGraphs.mem (hX : 𝓒.IsJoinedByGraphs ρ a X) (w t) (ht : t ∈ ball 0 ρ) :
    X w t ∈ 𝓒.fibre (a t) :=
  (hX.isOnMovedGraph 1 w t ht).left_mem

/-- **Uniqueness along words.** Let the holomorphic maps `X w` on a ball about `0`, for the words
`w` in the Hecke maps, be joined by the moved graphs over `a t` (`IsJoinedByGraphs`), and likewise
the `Y w`. Let `X w` and `Y w` have the same value at `0`. If `X 1` and `Y 1` have the same
coordinates `x_(I l)`, with `G_I ≠ 0` at `0`, then `X w = Y w` on the ball for all `w`. -/
theorem IsJoinedByGraphs.eqOn (hX : 𝓒.IsJoinedByGraphs ρ a X) (hY : 𝓒.IsJoinedByGraphs ρ a Y)
    (pos : 0 < ρ) (start : ∀ w, X w 0 = Y w 0) (ne : X 1 0 (𝓒.wronskianPower I) ≠ 0)
    (first : ∀ t ∈ ball 0 ρ, X 1 t ∘ 𝓒.form ∘ I = Y 1 t ∘ 𝓒.form ∘ I) (w) :
    EqOn (X w) (Y w) (ball 0 ρ) := by
  -- If the pairs for `v` and `w` lie on a graph, and `X v` and `Y v` agree in local coordinates,
  -- then `X w = Y w` near `0`, so on the ball.
  obtain ⟨⟨hX, graphX⟩, hY, graphY⟩ := hX, hY
  have centre : (0 : T) ∈ ball 0 ρ := mem_ball_self pos
  have step {b v w I} (ne : X v 0 (𝓒.wronskianPower I) ≠ 0)
      (eq : ∀ t ∈ ball 0 ρ, 𝓒.IsOnMovedGraph b (a t) (X v t ⊕ᵥ X w t) ∧
        𝓒.IsOnMovedGraph b (a t) (Y v t ⊕ᵥ Y w t) ∧ X v t ∘ 𝓒.form ∘ I = Y v t ∘ 𝓒.form ∘ I) :
      EqOn (X w) (Y w) (ball 0 ρ) := by
    have near : (fun t ↦ X v t ⊕ᵥ X w t) =ᶠ[𝓝 0] fun t ↦ Y v t ⊕ᵥ Y w t :=
      eventuallyEq_of_isOnMovedGraph b a ((hX v 0 centre).sumElim (hX w 0 centre))
        ((hY v 0 centre).sumElim (hY w 0 centre)) (start := by simp only [start]) ne
        (eventually_of_mem (ball_mem_nhds 0 pos) eq)
    exact (hX w).eqOn_of_preconnected_of_eventuallyEq (hY w) isPreconnected_ball centre
      (near.fun_comp (· ∘ .inr))
  induction w using FreeGroup.induction_on_left with
  | one =>
    -- The pairs `(X 1, X 1)` and `(Y 1, Y 1)` lie on the graph of the identity.
    exact step ne fun t ht ↦ ⟨(graphX 1 1 t ht).left_mem, (graphY 1 1 t ht).left_mem, first t ht⟩
  | mul b w ih =>
    obtain ⟨I, ne⟩ := (graphX b w 0 centre).exists_ne_zero
    exact step ne fun t ht ↦ ⟨graphX b w t ht, graphY b w t ht, by rw [ih ht]⟩
  | cancel b w ih =>
    -- The graph of `b⁻¹` is the mirror image of that of `b`.
    obtain ⟨I, ne⟩ := (graphX b w 0 centre).swap.exists_ne_zero
    exact step ne fun t ht ↦ ⟨(graphX b w t ht).swap, (graphY b w t ht).swap, by rw [ih ht]⟩

end Words

/-- **Lifting along all words.** Let the coefficients of the Hecke correspondences move on the arc
`γ`, and let `ρ > 0` be small. Let `U (s, z)` be holomorphic on the ball of radius `ρ`, lie in the
deformed variety `fibre (γ s)` and start at `Θ(y₀)`. Then `U = V 1` for maps `V w` that are joined
by the moved graphs (`IsJoinedByGraphs`) and start at `(Θ ∣ w)(y₀)`. -/
theorem eventually_exists_isJoinedByGraphs (arc : IsArc (σ.exp 2 (u + 1420)) ∅ 𝓒.a γ) :
    ∀ᶠ ρ in 𝓝 0, 0 < ρ → ∀ U : ℂ × (Fin D.dim → ℂ) → _, AnalyticOnNhd ℂ U (ball 0 ρ) →
      U 0 = 𝓒.Θ D.base → (∀ t ∈ ball 0 ρ, U t ∈ 𝓒.fibre (γ t.1)) →
      ∃ V, V 1 = U ∧ 𝓒.IsJoinedByGraphs ρ (γ ·.1) V ∧
        ∀ w, V w 0 = 𝓒.translate (wordProd H w) D.base := by
  filter_upwards [eventually_exists_lift arc] with ρ lifts pos U hU start mem
  -- A map `X` with the property `P w` has a lift `X'` along any Hecke map `b`.
  let P (w) (X : ℂ × (Fin D.dim → ℂ) → _) := AnalyticOnNhd ℂ X (ball 0 ρ) ∧
    X 0 = 𝓒.translate (wordProd H w) D.base ∧ ∀ t ∈ ball 0 ρ, X t ∈ 𝓒.fibre (γ t.1)
  let Lifts (b) (X X' : ℂ × (Fin D.dim → ℂ) → _) :=
    ∀ t ∈ ball 0 ρ, 𝓒.IsOnMovedGraph b (γ t.1) (X t ⊕ᵥ X' t)
  have lift (b : H) {v} (letter : wordProd H v = b.1.1.map (↑)) (w X) :
      P w X → ∃ X', P (v * w) X' ∧ Lifts b X X' := by
    rintro ⟨hX, X_zero, X_mem⟩
    have point : X 0 ⊕ᵥ 𝓒.translate (wordProd H (v * w)) D.base ∈ 𝓒.graph b := by
      rw [X_zero, map_mul, letter]
      exact translate_mem_graph (isRealAut_wordProd w) base_mem_domain
    obtain ⟨X', hX', X'_zero, graph⟩ := lifts pos b _ X point hX X_mem
    exact ⟨X', ⟨hX', X'_zero, fun t ht ↦ (graph t ht).swap.left_mem⟩, graph⟩
  -- It is also a lift along `b`: lift along `b⁻¹` and take the mirror image.
  have back (b w X) (hX : P w X) : ∃ X', P ((.of b)⁻¹ * w) X' ∧ Lifts b X' X := by
    obtain ⟨X', hX', graph⟩ := lift b⁻¹ (v := (.of b)⁻¹) (by simp [wordProd]) w X hX
    exact ⟨X', hX', fun t ht ↦ by simpa using (graph t ht).swap⟩
  have first : P 1 U := ⟨hU, by rwa [map_one, translate_one base_mem_domain], mem⟩
  obtain ⟨V, one : V 1 = U, hV : ∀ w, P w (V w), graph⟩ :=
    FreeGroup.exists_forall_rel (fun b ↦ lift b (by simp)) back first
  choose analytic V_zero _ using hV
  exact ⟨V, one, ⟨analytic, graph⟩, V_zero⟩

/-- The Wronskian `W_I` of the coordinates `x_(I l)` of a map `v` from `ℂ^N` to the space of
coordinates. -/
local notation "𝒲(" v ", " I ", " z ")" => wronskianAt (fun l x ↦ v x (𝓒.form (I l))) z

/-- **The `G_I` transform as powers of Wronskians.** Let the pair `(v, v')` of holomorphic maps on
`ℂ^N` lie, near `z`, on one moved graph (`IsOnMovedGraph`). Then `W_I' ^ k G_I = W_I ^ k G_I'` at
`z` for all `I` and `I'`. Here `W_I` is the Wronskian of the entries `x_(I l)` of `v` and `G_I` the
entry that deforms `ω W_I ^ k`; `W_I'` and `G_I'` belong to `v'`. So both vectors have one ratio
`G : W ^ k`. -/
theorem wronskianAt_pow_mul {v v' z} (hv : AnalyticAt ℂ v z) (hv' : AnalyticAt ℂ v' z)
    (graph : ∀ᶠ x in 𝓝 z, 𝓒.IsOnMovedGraph b a' (v x ⊕ᵥ v' x)) (I I') :
    𝒲(v', I', z) ^ k * v z (𝓒.wronskianPower I) = 𝒲(v, I, z) ^ k * v' z (𝓒.wronskianPower I') := by
  -- The pair `p` stays on one moved graph, so its partial derivatives are tangent.
  let p (x) := v x ⊕ᵥ v' x
  have hp : DifferentiableAt ℂ p z := (hv.sumElim hv').differentiableAt
  have tangent (ξ) : 𝓒.IsTangent b (p z) fun i ↦ fderiv ℂ (p · i) z ξ := by
    simpa only [fderiv_apply hp] using!
      isTangentToFibre_fderiv hp (graph.mono fun _ mem ↦ ⟨mem.mem_spread, mem.comp_const⟩) ξ
  -- With `p z` they are the columns of the matrix of first jets, whose minors are the Wronskians.
  exact det_pow_mul_wronskianPower_eq (firstJetsAt (fun i x ↦ p x i) z) graph.self_of_nhds
    (fun _ ↦ tangent _) I' I

/-- **One ratio for all words.** Let the holomorphic maps `X w` on a ball in `ℂ^N` be joined by the
moved graphs over fixed constants (`IsJoinedByGraphs`). Let `W_I` be the Wronskian of the entries
`x_(I l)`, and `G_I` the entry with the index `wronskianPower I`, which on `Θ` is `ω W_I ^ k` for
the weight `k`. If `G_I = m W_I ^ k ≠ 0` at `z` for `X 1`, one `I` and a number `m`, then
`G_I' = m W_I' ^ k` at `z` for all `X w` and `I'`. -/
theorem IsJoinedByGraphs.wronskianPower_eq {X z m} (hX : 𝓒.IsJoinedByGraphs ρ (fun _ ↦ a') X)
    (hz : z ∈ ball 0 ρ) (ne : X 1 z (𝓒.wronskianPower I) ≠ 0)
    (first : X 1 z (𝓒.wronskianPower I) = m * 𝒲(X 1, I, z) ^ k) (w I') :
    X w z (𝓒.wronskianPower I') = m * 𝒲(X w, I', z) ^ k := by
  -- The equation spreads in both directions along the moved graphs, where `W ^ k : G` is one ratio.
  have ratio {b v w} (graph : ∀ x ∈ ball 0 ρ, 𝓒.IsOnMovedGraph b a' (X v x ⊕ᵥ X w x)) :=
    wronskianAt_pow_mul (hX.analyticOnNhd v z hz) (hX.analyticOnNhd w z hz)
      (eventually_of_mem (isOpen_ball.mem_nhds hz) graph)
  have spreads {W W' G G' : ℂ} (ratio : W' * G = W * G') (ne : G ≠ 0) (eq : G = m * W) :
      G' = m * W' := mul_right_cancel₀ ne (by linear_combination G' * eq - m * ratio)
  induction w using FreeGroup.induction_on_left generalizing I' with
  | one => exact spreads (ratio (hX.mem 1) I I') ne first
  | mul b w ih =>
    obtain ⟨I, ne⟩ := (hX.mem w z hz).exists_ne_zero
    exact spreads (ratio (hX.isOnMovedGraph b w) I I') ne (ih I)
  | cancel b w ih =>
    obtain ⟨I, ne⟩ := (hX.mem (.of b * w) z hz).exists_ne_zero
    exact spreads (ratio (hX.isOnMovedGraph b w) I' I).symm ne (ih I)

/-- The places of the forms `θ_(J l)` among the `x_l`. -/
local notation "𝒥" => 𝓒.f ∘ 𝓒.J

variable (𝓒 γ ρ) in
/-- A compatible system of deformations of all Hecke translates of `Θ`, along the arc `γ` of
constants. For each word `w` in the Hecke maps and their inverses, the *family* `V w (s, z)` is
holomorphic for `s` in the disc and `z` in the ball of radius `ρ` in the chart, and starts at
`(Θ ∣ w)(y₀)`. The pair `(V w, V (b w))` lies on the moved graph of the letter `b` over `γ s`. For
the modular curve think of local solutions of modular equations `Φ_p = 0` whose coefficients vary
with `s`. The `N + 1` forms `θ_(J l)`, with nonzero Wronskian, are local coordinates on the moved
cone. To fix the parameter `z` and the scale, these entries of `V 1` are kept at rest: they do not
depend on `s`. -/
structure IsFamily (V : FreeGroup H → ℂ × (Fin D.dim → ℂ) → 𝓒.ι → ℂ) : Prop
    extends IsArc (σ.exp 2 (u + 1420)) ∅ 𝓒.a γ, 𝓒.IsJoinedByGraphs ρ (γ ·.1) V where
  /-- The radius is positive. -/
  pos : 0 < ρ
  /-- The ball lies in the image of the domain under the chart. -/
  subset : ball 0 ρ ⊆ 𝐜.target
  /-- The family of `w` starts at `(Θ ∣ w)(y₀)`. -/
  start (w) : V w 0 = 𝓒.translate (wordProd H w) D.base
  /-- The coordinates `θ_(J l)` of the family of the empty word do not depend on `s`. -/
  rests : ∀ t ∈ B, V 1 t ∘ 𝓒.form ∘ 𝒥 = 𝓒.Θ (𝐜.point t.2) ∘ 𝓒.form ∘ 𝒥
  /-- The coordinate `G_J` of the family of the empty word has no zero. -/
  ne_zero : ∀ t ∈ B, V 1 t (𝓒.wronskianPower 𝒥) ≠ 0

/-- **All Hecke translates of the forms deform together.** Move the coefficients `a` of the Hecke
correspondences on a holomorphic curve `γ` that keeps their integer relations of bounded degree and
height (`IsArc`; the offset `1420` only leaves room above the sizes of the equations). Let `Θ` be
the vector of the constants, the forms and the powers of their Wronskians. Then there is one radius
`ρ` such that for each word `w` in the Hecke maps the translate `Θ ∣ w` extends to a holomorphic map
`V w (s, z)` on the disc times the ball of this radius, with `(V w, V (b w))` on the moved graph of
each letter `b` (`IsFamily`). -/
theorem exists_isFamily (arc : IsArc (σ.exp 2 (u + 1420)) ∅ 𝓒.a γ) :
    ∃ ρ V, 𝓒.IsFamily γ ρ V := by
  -- Let `Ξ (s, z)` be `Θ` at the point `z`. Take a map to the moved graphs of `b = 1` whose
  -- first vector `U` has the coordinates `θ_(J l)` of `Ξ`.
  let Ξ (t : ℂ × _) := 𝓒.Θ (𝐜.point t.2)
  have hΞ : AnalyticAt ℂ Ξ 0 :=
    (𝓒.analyticOnNhd_Θ 0 (mem_of_mem_nhds 𝐜.target_mem_nhds)).comp_of_eq analyticAt_snd rfl
  have origin : Ξ 0 = 𝓒.Θ D.base := by simp [Ξ]
  have ne : 𝓒.Θ D.base (𝓒.wronskianPower 𝒥) ≠ 0 := ne_zero_of_eq_one 𝓒.one
  have diagonal : Ξ 0 ⊕ᵥ Ξ 0 ∈ 𝓒.graph 1 := by
    simpa [origin, translate_one base_mem_domain] using
      𝓒.translate_mem_graph (b := 1) isRealAut_one base_mem_domain
  obtain ⟨U, _, ⟨hU, through⟩, -, solves⟩ := exists_section arc diagonal hΞ (origin ▸ ne)
  have start : U 0 = 𝓒.Θ D.base := through.trans origin
  have U_ne : ∀ᶠ t in 𝓝 0, U t (𝓒.wronskianPower 𝒥) ≠ 0 :=
    (continuousAt_pi.1 hU.continuousAt _).eventually_ne (by rwa [start])
  -- Every small `ρ` serves: what holds near `0` holds on the ball of radius `ρ`.
  suffices ∀ᶠ ρ in 𝓝 0, 0 < ρ → ∃ V, 𝓒.IsFamily γ ρ V from
    this.exists_gt.imp fun _ ⟨pos, family⟩ ↦ family pos
  filter_upwards [eventually_ball_subset 𝐜.target_mem_nhds, eventually_exists_isJoinedByGraphs arc,
    eventually_ball_subset solves, eventually_ball_subset U_ne,
    eventually_ball_subset hU.eventually_analyticAt] with ρ subset lifts solves U_ne hU pos
  -- The other families are the lifts of `U`.
  obtain ⟨V, rfl, joined, start⟩ := lifts pos U hU start fun t ht ↦ (solves ht).1.left_mem
  exact ⟨V, { arc, joined with
    pos, subset, start
    rests t ht := (solves ht).2
    ne_zero t ht := U_ne ht }⟩

/-! ### Properties of the families -/

namespace IsFamily

variable {V} (h : 𝓒.IsFamily γ ρ V)
include h

/-- The origin of any normed group lies in the ball of radius `ρ`. -/
theorem zero_mem {E : Type} [NormedAddCommGroup E] : (0 : E) ∈ ball 0 ρ := mem_ball_self h.pos

/-- For each `s` the maps `V w (s, ·)` are joined by the moved graphs over `γ s`. -/
theorem slice {s} (hs : s ∈ ball 0 ρ) : 𝓒.IsJoinedByGraphs ρ (fun _ ↦ γ s) (V · ⟨s, ·⟩) where
  analyticOnNhd w _ hz := (h.analyticOnNhd w _ (mk_mem_ball_iff.2 ⟨hs, hz⟩)).curry_right
  isOnMovedGraph b w _ hz := h.isOnMovedGraph b w _ (mk_mem_ball_iff.2 ⟨hs, hz⟩)

/-- At `s = 0` the family of each word `w` is the translate `Θ ∣ w`, read in the chart. -/
theorem apply_zero (w) {z} (hz : z ∈ ball 0 ρ) :
    V w (0, z) = 𝓒.translate (wordProd H w) (𝐜.point z) := by
  -- Both sides lie on the graphs over `γ 0` as `w` runs through the words.
  let Y (w z) := 𝓒.translate (wordProd H w) (𝐜.point z)
  have hY : 𝓒.IsJoinedByGraphs ρ (fun _ ↦ γ 0) Y :=
    { analyticOnNhd w := (𝓒.analyticOnNhd_translate (isRealAut_wordProd w)).mono h.subset
      isOnMovedGraph b w _ hz := by
        simpa [Y, h.zero] using isOnMovedGraph_of_mem_graph
          (translate_mem_graph (isRealAut_wordProd w) (𝐜.point_mem (h.subset hz))) }
  have start (w) : V w (0, 0) = Y w 0 := by simpa [Y] using! h.start w
  have first (z) (hz : z ∈ ball 0 ρ) : V 1 (0, z) ∘ 𝓒.form ∘ 𝒥 = Y 1 z ∘ 𝓒.form ∘ 𝒥 := by
    simpa [Y, translate_one (𝐜.point_mem (h.subset hz))] using h.rests (0, z) (by simpa using hz)
  exact (h.slice h.zero_mem).eqOn hY h.pos start (h.ne_zero _ h.zero_mem) first w hz

/-! ### The equations of the Wronskians, and the uniform bound -/

/-- **The equations `G_I = ω W_I ^ k` persist.** Before the deformation the coordinate `G_I` is a
fixed number `ω` times the `k`-th power of the Wronskian `W_I` of the coordinates `x_(I l)`. On all
families the same holds with one holomorphic function `μ (s, z)` in place of `ω`, the Wronskians
being taken in `z`. So a bound by the `G_I` is a bound by derivatives (`exists_uniform_bound`). -/
theorem exists_wronskianPower_eq_mul_pow : ∃ μ, AnalyticOnNhd ℂ μ B ∧
    ∀ t ∈ B, ∀ w I, V w t (𝓒.wronskianPower I) = μ t * 𝒲((V w ⟨t.1, ·⟩), I, t.2) ^ k := by
  -- The factor compares the coordinate `G = G_J` of `V 1` with its value at `s = 0`.
  let G (t) := V 1 t (𝓒.wronskianPower 𝒥)
  have inside (t) (ht : t ∈ B) : (0, t.2) ∈ B := by simpa using (mk_mem_ball_iff.1 ht).2
  have hG : AnalyticOnNhd ℂ G B := analyticOnNhd_pi_iff.1 (h.analyticOnNhd 1) _
  have ratio : AnalyticOnNhd ℂ (fun t ↦ G t / G (0, t.2)) B :=
    hG.div (hG.comp (analyticOnNhd_const.prod analyticOnNhd_snd) inside)
      fun t ht ↦ h.ne_zero _ (inside t ht)
  refine ⟨fun t ↦ G t / G (0, t.2) * 𝓒.ω, ratio.mul analyticOnNhd_const, fun t ht ↦ ?_⟩
  obtain ⟨hs, hz⟩ := mk_mem_ball_iff.1 ht
  -- The Wronskian `W = W_J` of `V 1` is that of `Θ`, as they have the same coordinates `θ_(J l)`.
  let W := 𝒲((V 1 ⟨t.1, ·⟩), 𝒥, t.2)
  have at_zero : G (0, t.2) = 𝓒.ω * W ^ k := by
    have hy := 𝐜.point_mem (h.subset hz)
    simp only [G, h.apply_zero 1 hz, map_one, translate_one hy, 𝓒.Θ_wronskianPower,
      𝐜.wronskian_eq_wronskianAt hy, 𝐜.coord_point (h.subset hz)]
    congr 2
    refine wronskianAt_congr fun l ↦ ?_
    filter_upwards [isOpen_ball.eventually_mem hz] with z hz
    exact congrFun (h.rests (t.1, z) (mk_mem_ball_iff.2 ⟨hs, hz⟩)).symm l
  have first : G t = G t / G (0, t.2) * 𝓒.ω * W ^ k := by
    rw [mul_assoc, ← at_zero, div_mul_cancel₀ _ (h.ne_zero _ (inside t ht))]
  exact (h.slice hs).wronskianPower_eq hz (h.ne_zero t ht) first

/-- **One bound for all words.** There is a number `M` such that, for all `t = (s, z)` near `0` and
all words `w`, the entries of `V w t` that deform the translates `θ_i ∣ w` are at most `M`.

The reason is negative curvature. On a curve let `u` be the vector of the products `θ_i x_l`, for
one `i`. The bound `exists_norm_product_le` gives `|u| ^ (4 k + 1) ≤ C' max |W| ^ (2 k)`, with `W`
the Wronskians of two entries of `u`, while `∂∂̄ log |u|² = ∑ |W|² / |u|⁴` in the Euclidean norm. So
the metric `|u| ^ (1 / k) |dz|²` has curvature at most a negative constant, and the Ahlfors–Schwarz
lemma bounds `u` on discs. This is the picture only: the proof uses, in any dimension, Cauchy's
estimate on a ball from Hofer's lemma (`exists_norm_apply_le_of_mul_pow_le_wronskianAt`). -/
theorem exists_uniform_bound : ∃ M, ∀ᶠ t in 𝓝 0, ∀ w, ‖V w t ∘ 𝓒.form ∘ 𝓒.f‖ ≤ M := by
  -- On a closed ball the products are at most `C |G| ^ 2`, and `G_I = μ W_I ^ k` with `|μ| ≤ C'`.
  obtain ⟨C, C_pos, bound⟩ := 𝓒.exists_norm_product_le
  obtain ⟨μ, hμ, power⟩ := h.exists_wronskianPower_eq_mul_pow
  obtain ⟨C', bounded : ∀ᶠ t in 𝓝 0, ‖μ t‖ ≤ C'⟩ :=
    (hμ 0 h.zero_mem).continuousAt.norm.tendsto.isBoundedUnder_le
  obtain ⟨R, pos, near⟩ := nhds_basis_closedBall.eventually_iff.1 <|
    (isOpen_ball.eventually_mem h.zero_mem).and <|
      bounded.and ((h.tendsto.eventually bound).prod_inl_nhds 0)
  choose subset μ_le hyperbolic using near
  -- Let `x` be the vector of the deformed `x_l`. We bound its entry for `θ_i` at `z` by Schwarz's
  -- lemma for volumes on the ball of radius `R / 2` about `z`.
  obtain ⟨M, nonneg, schwarz⟩ := exists_norm_apply_le_of_mul_pow_le_wronskianAt D.dim
    (mul_pos two_pos 𝓒.embeds.pos) (half_pos pos) (C * C' ^ 2)
  refine ⟨M, eventually_of_mem (ball_mem_nhds 0 (half_pos pos)) fun ⟨s, z⟩ ht w ↦
    (pi_norm_le_iff_of_nonneg nonneg).2 fun i ↦ ?_⟩
  have inside {y} (hy : y ∈ closedBall z (R / 2)) : (s, y) ∈ closedBall 0 R :=
    closedBall_subset_closedBall' (by linarith [mem_ball.1 ht]) (dist_prod_same_left.trans_le hy)
  let x (y) := V w (s, y) ∘ 𝓒.form
  have hx : AnalyticOnNhd ℂ x (closedBall z (R / 2)) := .pi fun _ y hy ↦
    analyticAt_pi_iff.1 (h.analyticOnNhd w _ (subset (inside hy))).curry_right _
  refine schwarz (i := 𝓒.f i) hx fun y hy ↦ ?_
  -- Take the largest coordinates `x_l` and `G_I = μ W ^ k` at `y`.
  have mem := subset (inside hy)
  obtain ⟨l, x_eq⟩ := (IsGreatest.pi_norm (x y)).1
  obtain ⟨I, G_eq⟩ := (IsGreatest.pi_norm (V w (s, y) ∘ 𝓒.wronskianPower)).1
  let W := wronskianAt (fun l z ↦ x z (I l)) y
  replace G_eq : ‖V w (s, y) ∘ 𝓒.wronskianPower‖ = ‖μ (s, y) * W ^ k‖ :=
    G_eq.symm.trans congr(‖$(power _ mem w I)‖)
  -- Read the bound on the fibre at the product `θ_i x_l ^ p`.
  use I
  set p := (D.dim + 1) * (2 * k) + 1
  calc ‖x y (𝓒.f i)‖ * ‖x y‖ ^ p ≤ C * ‖V w (s, y) ∘ 𝓒.wronskianPower‖ ^ 2 := by
        simpa [← x_eq] using! hyperbolic (inside hy) 1 _ (h.mem w _ mem) _
          (𝓒.mem_products i (.inl (𝓒.form l)) (p := p) one_pos (by lia) (by simp; lia))
    _ ≤ C * (C' * ‖W‖ ^ k) ^ 2 := by grw [G_eq, norm_mul, norm_pow, μ_le (inside hy)]
    _ = C * C' ^ 2 * ‖W‖ ^ (2 * k) := by ring

/-! ### The values at the base point -/

/-- **At the base point the families take the values on the arc.** For a Hecke map `b` the number
`(Θ_i ∣ b)(y₀)` is one of the constants; `value b i` is its index, so `γ s (value b i)` is its moved
value on the arc `γ`. For `‖s‖ < ρ` this is the coordinate `i` of `V b (s, 0)`, the family of the
one-letter word `b` at the base point `z = 0`. Likewise `γ s (value 1 i)` is the coordinate `i` of
`V 1 (s, 0)`, the family of the empty word. -/
theorem apply_base (b : H) {s} (hs : s ∈ ball 0 ρ) :
    V 1 (s, 0) = γ s ∘ 𝓒.value 1 ∧ V (.of b) (s, 0) = γ s ∘ 𝓒.value b := by
  -- Both pairs are holomorphic in `s`, so it is enough to compare them near `0`. There both lie on
  -- the moved graph of `b` and have constant entries `θ_(J l)`, which determine them.
  let v (s) := V 1 (s, 0) ⊕ᵥ V (.of b) (s, 0)
  let v' (s) := γ s ∘ 𝓒.value 1 ⊕ᵥ γ s ∘ 𝓒.value b
  have mem {s} (hs : s ∈ ball 0 ρ) : (s, 0) ∈ B := by simpa using hs
  have family (w s) (hs : s ∈ ball 0 ρ) : AnalyticAt ℂ (V w ⟨·, 0⟩) s :=
    (h.analyticOnNhd w _ (mem hs)).curry_left
  have arc (j) : AnalyticOnNhd ℂ (γ · j) (ball 0 ρ) :=
    (analyticOnNhd_pi_iff.1 (family 1) (𝓒.const j)).congr isOpen_ball
      fun s hs ↦ congrFun (h.mem 1 _ (mem hs)).comp_const j
  have hv : AnalyticOnNhd ℂ v (ball 0 ρ) := fun s hs ↦ (family 1 s hs).sumElim (family _ s hs)
  have hv' : AnalyticOnNhd ℂ v' (ball 0 ρ) := .pi (Sum.rec (fun _ ↦ arc _) fun _ ↦ arc _)
  suffices v =ᶠ[𝓝 0] v' from Sum.elim_eq_iff.1
    (hv.eqOn_of_preconnected_of_eventuallyEq hv' isPreconnected_ball h.zero_mem this hs)
  -- They start at one point. The values `θ_i(y₀)` are small algebraic numbers, so the arc does
  -- not move them.
  have start : v 0 = v' 0 := by simp [v, v', h.apply_zero _ h.zero_mem, h.zero, comp_value]
  let x (i) := 𝓒.value 1 (𝓒.form (𝓒.f i))
  have small (i) : 𝓒.a (x i) ∈ smallPolyRoots (σ.exp 2 (u + 1420)) ∅ := by
    simpa [x, 𝓒.Θ_f, slash_one base_mem_domain] using
      mem_smallPolyRoots_of_le (𝓒.tested.base_mem_smallPolyRoots i) le_self_add
  -- So near `0` both pairs lie on the graph of `b` and have the same entries for the `θ_(J l)`.
  refine eventuallyEq_of_isOnMovedGraph b γ (hv 0 h.zero_mem) (hv' 0 h.zero_mem) start
    (h.ne_zero _ (mem h.zero_mem)) ?_
  filter_upwards [ball_mem_nhds 0 h.pos, eventually_isOnMovedGraph_value h.toIsArc, h.eventually_eq]
    with s hs values fixed
  have forms_eq : V 1 (s, 0) ∘ 𝓒.form ∘ 𝒥 = γ s ∘ x ∘ 𝓒.J :=
    (h.rests _ (mem hs)).trans
      (funext fun l ↦ by simp [fixed _ (small _), x, slash_one base_mem_domain])
  exact ⟨h.isOnMovedGraph b 1 _ (mem hs), values, forms_eq⟩

end IsFamily

end HeckeCoordinates

end HermitianDatum

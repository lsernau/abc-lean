import Lib.Complex.Germ.Curve
import Lib.Complex.Germ.Ultrapower
import Lib.Complex.Holomorphic.Section
import Lib.Elimination.Specialization.Evaluation
import Lib.Elimination.Specialization.Spread

/-!
# Deforming points together with their constants

This file deforms the complex constants of a system of integer equations along holomorphic arcs,
with bounds. An integer polynomial has *size* `g` if its degree is at most `g` and its `ℓ¹`-norm at
most `2 ^ g`; `spread g C` is the zero set of those that vanish on `C`. A *small root* over `S` is a
root of a nonzero one-variable polynomial of size `g` with constants from `S`. Sizes are terms `τ u`
of a fast growing sequence (`GrowthScale`); bounds lose a fixed number of steps in `u`. An *arc*
(`IsArc`) is a holomorphic curve germ through a point `a` on which the same polynomials of size `g`
over `S` vanish as at `a`.

Main results, for finite `S` and points with at most `τ.dim u` coordinates. A coordinate of `a` that
is constant on every arc is a small root over `S` (`mem_smallPolyRoots_of_forall_isArc`), by curve
selection. So unramified solutions are small. If some coordinates of the points of `C` have the
constant value `a`, the spread is a family over them. Points over nearby solutions of the small
equations of `a`, such as the points of an arc, have copies over `a` with the same small equations
(`eventually_exists_sameSmallRelations`), and local coordinates on the fibre over `a` remain local
coordinates on the fibres over an arc (`IsArc.exists_analyticAt_mem_spread`). The reason is that the
limit along an ultrafilter is a place that creates no small equation, and points can be copied and
lifted along such a place. Used in
`Lib.Definable.SmallSet` and in `New.Shimura.SmallForms.Deformation`, to deform automorphic forms.

Reference: cf. Peters, Rigidity of spreadings and fields of definition, 2017, Prop. 1.6, §2 (no
bounds).
-/

open Set Topology Filter MvPolynomial

/-- Two analytic maps to `ℂ^α` and `ℂ^β` combine to an analytic map to `ℂ^(α ⊕ β)`. -/
theorem AnalyticAt.sumElim {E α β : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype α]
    [Fintype β] {f : E → α → ℂ} {f' : E → β → ℂ} {t} (hf : AnalyticAt ℂ f t)
    (hf' : AnalyticAt ℂ f' t) : AnalyticAt ℂ (fun x ↦ Sum.elim (f x) (f' x)) t :=
  .pi (Sum.rec (analyticAt_pi_iff.1 hf) (analyticAt_pi_iff.1 hf'))

namespace Size

variable {μ ι κ : Type} [Fintype μ] [Fintype ι] [Fintype κ] {τ : GrowthScale} {u g g' : ℕ}
  {S : Set ℂ} {a : μ → ℂ} {x : ι → ℂ} {γ : ℂ → μ → ℂ} {i : μ}

/-! ### Copies along a specialization -/

/-- **General points are dense.** Let `S` be a finite set of complex numbers. The points that are
zeros of no nonzero polynomial of size `g` over `S` are dense. -/
theorem dense_not_hasSmallRelation (finite : S.Finite) (g : ℕ) :
    Dense {x : κ → ℂ | ¬ HasSmallRelation g S x} := by
  -- The other points lie on one hypersurface `Q = 0`.
  obtain ⟨Q, ne, -, vanishes⟩ := exists_common_equation_of_hasSmallRelation (τ := κ) finite le_rfl g
  refine (dense_eval_ne_zero ne).mono ?_
  exact fun x off relation ↦ off (vanishes ℂ x (by simpa))

omit [Fintype μ] [Fintype κ] in
/-- **General coordinates are free.** Let `b` have the integer equations of size `g` of `a`, and let
`c` be a zero of no nonzero polynomial of size `g` over `a`. Then `(b, q)` solves the equations of
size `g` of `(a, c)`, for all `q`. -/
theorem SameSmallRelations.elim_mem_spread {b} (alike : SameSmallRelations g (pairs a b))
    {c : κ → ℂ}
    (free : ¬ HasSmallRelation g (range a) c) (q) : Sum.elim b q ∈ spread g {Sum.elim a c} := by
  -- An equation `P` gives the polynomial `Q = (P(a, ·), P(b, ·))`, which is small over the pairs.
  intro P ⟨size, root⟩
  let Q : MvPolynomial κ (ℂ × ℂ) := aeval (Sum.elim (fun j ↦ C (a j, b j)) X) P
  have small : Q ∈ smallPolysOver g (pairs a b) κ := by
    simpa [smallPolysOver, pairs, ← range_comp'] using!
      size.aeval_mem (Sum.elim (fun j ↦ C (a j, b j)) X)
  have value (φ : ℂ × ℂ →+* ℂ) (y) :
      eval y (map φ Q) = aeval (Sum.elim (fun j ↦ φ (a j, b j)) y) P := by
    rw [RingHom.map_aeval, RingHom.map_aeval]
    congr 2 with (j | j) <;> simp
  -- As `P(a, ·)` vanishes at `c`, it is zero. So `P(b, ·)` is zero.
  have over_a : map (.fst ℂ ℂ) Q = 0 := by_contra fun ne ↦ free
    ⟨_, by simpa using (image_map_smallPolysOver (.fst ℂ ℂ)).le ⟨Q, small, rfl⟩, ne,
      (value ..).trans (root _ rfl)⟩
  have over_b : map (.snd ℂ ℂ) Q = 0 := (alike.map_eq_zero_iff small).1 over_a
  simpa [over_b] using (value (.snd ℂ ℂ) q).symm

open FunctionField in
/-- **A general specialization of some coordinates extends to a point with the same small
equations.** *Size* bounds the degree and logarithmic height of integer equations, by terms of a
fast growing sequence `τ`, and `τ.dim u` bounds the number of coordinates of the point `y` over `K`.
Let `z` be a homomorphism to `ℂ` that creates no new small equation on the coordinates `y ∘ e`: it
is defined on all roots of equations of the larger size `τ (u + 22)` over them (`IsGenericUpTo`).
Then some point `y'` with `y' ∘ e = z ∘ y ∘ e` satisfies the same equations of size `τ u` as `y`. -/
theorem _root_.FunctionField.Specialization.IsGenericUpTo.exists_sameSmallRelations {K : Type}
    [Field K] {z : Specialization K ℂ} {y : ι → K} {e : μ → ι}
    (tame : z.IsGenericUpTo (τ (u + 22)) (range (y ∘ e))) (card : Fintype.card ι ≤ τ.dim u) :
    ∃ y', y' ∘ e = z ∘ y ∘ e ∧ SameSmallRelations (τ u) (pairs y y') := by
  -- Replace `y` by a point `w` that is small over `B` and independent parameters `T`.
  set B := range (y ∘ e)
  obtain ⟨L, _, -, _, w, family, same⟩ := exists_isSmallFamily_aeval_eq_zero_iff card B y
  have over_B : SameSmallRelations (τ u) (graphOn (algebraMap K L) B ∪ pairs y w) :=
    (sameSmallRelations_image_union_pairs_iff (.id _) _).2 same
  have alike : SameSmallRelations (τ u) (pairs y w) := over_B.mono le_rfl subset_union_right
  have constant (j) : w (e j) = algebraMap K L (y (e j)) :=
    (over_B.eq_iff_eq (.inr ⟨e j, rfl⟩) (.inl ⟨_, ⟨j, rfl⟩, rfl⟩)).1 rfl
  obtain ⟨n, T, free : AlgebraicIndependent K T, -,
    small : range w ⊆ smallPolyRoots (τ (u + 10)) (algebraMap K L '' B ∪ range T)⟩ :=
    family.exists_parameters
  -- An extension `π` of `z` gives general values `c` to the parameters. It is generic on `w`.
  obtain ⟨c, general⟩ : ∃ c, ¬ HasSmallRelation (τ (u + 21)) (algebraMap ℂ ℂ '' (z '' B)) c :=
    (dense_not_hasSmallRelation (κ := Fin n) (toFinite _) _).nonempty
  obtain ⟨π, above : π.LiesOver z, -, on_T : π.IsGenericUpTo _ (algebraMap K L '' B ∪ range T)⟩ :=
    tame.exists_liesOver_of_not_hasSmallRelation free general
  have on_w : π.IsGenericUpTo (τ (u + 10)) (algebraMap K L '' B ∪ range T ∪ range w) :=
    on_T.union (finite_range w) (by small) small
  -- So the value `y'` of `w` has the small equations of `w`, which are those of `y`.
  let y' := π ∘ w
  have values : SameSmallRelations (τ u) (pairs w y') :=
    on_w.sameSmallRelations_pairs subset_union_right
  have extends_z (j) : y' (e j) = z (y (e j)) := calc
    _ = π (algebraMap K L (y (e j))) := congrArg _ (constant j)
    _ = _ := (above _ (tame.subset ⟨j, rfl⟩)).2
  simp only [sameSmallRelations_pairs_iff_aeval_eq_zero] at alike values ⊢
  exact ⟨y', funext extends_z, fun P size ↦ (alike P size).trans (values P size)⟩

/-! ### Arcs -/

variable (g S a γ) in
/-- An *arc* through `a`: the map `γ` is holomorphic near `0` with `γ 0 = a`, and near `0` the same
polynomials of size `g` over the constants `S` vanish at `γ s` as at `a`. It imitates a curve on the
variety over `ℚ(S)` with generic point `a`, and serves to deform objects whose equations have
coefficients in `ℤ[a]`. -/
structure IsArc : Prop where
  analyticAt : AnalyticAt ℂ γ 0
  zero : γ 0 = a
  /-- For `s` near `0`, a polynomial of size `g` over `S` vanishes at `a` if and only if it vanishes
  at `γ s`. -/
  keeps : ∀ᶠ s in 𝓝 0, SameSmallRelations g (graphOn id S ∪ pairs a (γ s))

namespace IsArc

variable (arc : IsArc g S a γ)
include arc

theorem tendsto : Tendsto γ (𝓝 0) (𝓝 a) := arc.zero ▸ arc.analyticAt.continuousAt

theorem mono (le : g' ≤ g) : IsArc g' S a γ :=
  ⟨arc.analyticAt, arc.zero, arc.keeps.mono fun _ alike ↦ alike.mono le subset_rfl⟩

/-- For `s` near `0` the same integer polynomials of size `g` vanish at `a` and at `γ s`. -/
theorem eventually_sameSmallRelations : ∀ᶠ s in 𝓝 0, SameSmallRelations g (pairs a (γ s)) :=
  arc.keeps.mono fun _ alike ↦ alike.mono le_rfl subset_union_right

/-- An arc tends to `a` within the zero set of the integer equations of size `g` of `a`. -/
theorem tendsto_nhdsWithin_spread : Tendsto γ (𝓝 0) (𝓝[spread g {a}] a) :=
  tendsto_nhdsWithin_iff.2 ⟨arc.tendsto, arc.eventually_sameSmallRelations.mono fun _ alike ↦
    (alike.mem_spread_iff le_rfl).1 (subset_spread rfl)⟩

/-- If `c` is a zero of no nonzero polynomial of size `g` over `a`, then `(γ s, q)` tends to
`(a, c)` within the zero set of the integer equations of size `g` of `(a, c)`. -/
theorem tendsto_sumElim {c : κ → ℂ} (free : ¬ HasSmallRelation g (range a) c) :
    Tendsto (fun p : ℂ × _ ↦ Sum.elim (γ p.1) p.2) (𝓝 (0, c))
      (𝓝[spread g {Sum.elim a c}] Sum.elim a c) :=
  have analytic := (arc.analyticAt.comp_of_eq analyticAt_fst rfl).sumElim analyticAt_snd
  tendsto_nhdsWithin_iff.2 ⟨arc.zero ▸ analytic.continuousAt,
    (continuousAt_fst.eventually arc.eventually_sameSmallRelations).mono
      fun p alike ↦ alike.elim_mem_spread free p.2⟩

/-- A coordinate that stays in a countable set along an arc is constant near `0`. -/
theorem eventually_eq_of_countable {Z : Set ℂ} (countable : Z.Countable)
    (mem : ∀ᶠ s in 𝓝 0, γ s i ∈ Z) : ∀ᶠ s in 𝓝 0, γ s i = a i := by
  -- If it moved, it would take all values near `a i`, uncountably many.
  obtain rests | opens :=
    (analyticAt_pi_iff.1 arc.analyticAt i).eventually_constant_or_nhds_le_map_nhds
  · rwa [arc.zero] at rests
  · simpa using (countable.dense_compl ℝ).inter_nhds_nonempty (opens mem)

/-- The coordinates of `a` that are roots of nonzero integer polynomials of size `g` are constant
near `0` on an arc of size `g`, as they stay in the finite set of such roots. -/
theorem eventually_eq : ∀ᶠ s in 𝓝 0, ∀ i, a i ∈ smallPolyRoots g ∅ → γ s i = a i := by
  refine eventually_all.2 fun i ↦ eventually_imp_distrib_left.2 fun small ↦ ?_
  refine arc.eventually_eq_of_countable (finite_smallPolyRoots (g := g) finite_empty).countable
    (arc.keeps.mono fun s alike ↦ ?_)
  -- The coordinate `γ s i` satisfies the small equations of `a i`, so it is a small root too.
  exact alike.mem_smallPolyRoots (.inr ⟨i, rfl⟩) (by simp) small

end IsArc

/-- **A rigid coordinate is algebraic of bounded degree and height.** Let `a` have at most `τ.dim u`
coordinates, and let `S` be a finite set of constants. If the `i`-th coordinate is constant near `0`
on each arc of size `τ u` through `a` over `S` (`IsArc`), then `a i` is a root of a nonzero
polynomial of size `τ (u + 8)` over `S`. -/
theorem mem_smallPolyRoots_of_forall_isArc (hS : S.Finite) (card : Fintype.card μ ≤ τ.dim u)
    (rigid : ∀ γ, IsArc (τ u) S a γ → ∀ᶠ s in 𝓝 0, γ s i = a i) :
    a i ∈ smallPolyRoots (τ (u + 8)) S := by
  -- Read `a` and `S` as a point `c` and a set `T` over a countable field `k`.
  let k := Subfield.closure (S ∪ range a)
  have : Countable k := Subfield.countable_closure (hS.countable.union (countable_range a))
  let c (j) : k := ⟨a j, Subfield.subset_closure (.inr ⟨j, rfl⟩)⟩
  obtain ⟨T, image⟩ : ∃ T, algebraMap k ℂ '' T = S :=
    subset_range_iff_exists_image_eq.1 fun z hz ↦ ⟨⟨z, Subfield.subset_closure (.inl hz)⟩, rfl⟩
  suffices c i ∈ smallPolyRoots (τ (u + 8)) T by
    rwa [← map_mem_smallPolyRoots_iff (algebraMap k ℂ).injective, image] at this
  -- It suffices that `w i = c i` if `w` has the small equations of `c` and specializes to it.
  refine mem_smallPolyRoots_of_forall_isAlgebraic card fun Ω _ _ w solves below ↦ ?_
  suffices w i = algebraMap k Ω (c i) from this ▸ isAlgebraic_algebraMap (c i)
  -- Otherwise some curve `γ` through `a` has the equations of `w`. So it solves the small equations
  -- of `a`, and by continuity it gains none: it is an arc.
  by_contra moves
  obtain ⟨γ, analytic, start : γ 0 = a, same⟩ :=
    below.exists_analyticAt (ne_of_apply_ne (· i) moves)
  have keeps (P) (hP : P ∈ smallPolysOver (τ u) S μ) :
      ∀ᶠ s in 𝓝 0, eval a P = 0 ↔ eval (γ s) P = 0 := by
    by_cases root : eval a P = 0
    · rw [← image, ← image_map_smallPolysOver] at hP
      obtain ⟨Q, hQ, rfl⟩ := hP
      have zero : eval c Q = 0 := Subtype.ext ((map_eval (algebraMap k ℂ) c Q).trans root)
      simpa only [root, true_iff, eval_map] using! (same Q).1 (solves Q hQ zero)
    · have limit : Tendsto γ (𝓝 0) (𝓝 a) := start ▸ analytic.continuousAt
      simpa [root] using limit.eventually (P.continuous_eval.continuousAt.eventually_ne root)
  have arc : IsArc (τ u) S a γ := ⟨analytic, start,
    ((finite_smallPolysOver hS).eventually_all.2 keeps).mono
      fun _ ↦ sameSmallRelations_graph_id_union_pairs_iff.2⟩
  have rests : ∀ᶠ s in 𝓝 0, γ s i = algebraMap k ℂ (c i) := rigid γ arc
  simpa [sub_eq_zero, moves, rests] using (same (X i - C (c i)) :)

/-- **Unramified solutions are small.** Let the zero set `spread (τ u) C` of some integer
polynomials of size `τ u`, in at most `τ.dim u` variables, be unramified at `x` over the coordinates
`e`. Then each coordinate of each point `y` of this set near `x` is a root of a nonzero polynomial
of size `τ (u + 8)` over `y ∘ e`. -/
theorem UnramifiedOver.eventually_mem_smallPolyRoots {C : Set (ι → ℂ)} {e : μ → ι}
    (unramified : UnramifiedOver (τ u) C e x) (card : Fintype.card ι ≤ τ.dim u) :
    ∀ᶠ y in 𝓝 x, y ∈ spread (τ u) C → ∀ i, y i ∈ smallPolyRoots (τ (u + 8)) (range (y ∘ e)) := by
  -- The points of the zero set near `x` are determined by their coordinates `e`. An arc through `y`
  -- over the constants `y ∘ e` stays in the zero set and keeps these coordinates, so it rests.
  obtain ⟨N, hN, injOn⟩ := unramified.exists_injOn
  filter_upwards [eventually_mem_nhds_iff.2 hN] with y hN hy i
  refine mem_smallPolyRoots_of_forall_isArc (finite_range _) card fun γ arc ↦ ?_
  filter_upwards
    [arc.tendsto hN, arc.keeps, arc.eventually_sameSmallRelations] with s near keeps alike
  have solves : γ s ∈ spread (τ u) C := (alike.mem_spread_iff le_rfl).1 hy
  have fixed : γ s ∘ e = y ∘ e :=
    funext fun j ↦ (keeps.eq_iff_eq (.inr ⟨e j, rfl⟩) (.inl ⟨_, ⟨j, rfl⟩, rfl⟩)).1 rfl
  rw [injOn ⟨near, solves⟩ ⟨mem_of_mem_nhds hN, hy⟩ fixed]

/-! ### Points over nearby constants -/

open Ultrafilter Ultraproduct FunctionField

omit [Fintype μ] in
/-- **The limit creates no small equation.** Let an ultrafilter tend to `a` within the zero set of
the integer polynomials of size `g` (degree and logarithmic height) that vanish at `a`, and let `c`
be the class of the coordinates in the ultrapower of `ℂ`. The limit along the ultrafilter, a place
of the ultrapower (`Ultrafilter.limit`), sends `c` to `a`, and the roots of polynomials of size `g`
over `c` have a limit too (`IsGenericUpTo`). -/
theorem isGenericUpTo_limit {𝒰 : Ultrafilter (μ → ℂ)} (converges : ↑𝒰 ≤ 𝓝[spread g {a}] a) {c}
    (hc : c = 𝒰.classOf ∘ fun j b ↦ b j) :
    𝒰.limit.toSpecialization ∘ c = a ∧ 𝒰.limit.toSpecialization.IsGenericUpTo g (range c) := by
  obtain ⟨finite, value⟩ : (∀ j, c j ∈ 𝒰.limit.ring) ∧ 𝒰.limit.toSpecialization ∘ c = a :=
    hc ▸ tendsto_pi_iff_limit.1 (converges.trans nhdsWithin_le_nhds)
  -- A small element `P(c)` with value `P(a) = 0` is zero, as almost all points `b` are zeros of
  -- `P`.
  refine ⟨value, 𝒰.limit.isGenericUpTo fun _ mem zero ↦ ?_⟩
  obtain ⟨P, size, rfl⟩ := mem_smallPolyValues_range.1 mem
  rw [𝒰.limit.toSpecialization_aeval finite, value] at zero
  rw [hc, ← RingHom.map_aeval, classOf_eq_zero_iff]
  filter_upwards [converges self_mem_nhdsWithin] with b solves
  exact ((Pi.evalRingHom (fun _ ↦ ℂ) b).map_aeval _ P).trans (solves P ⟨size, by simpa⟩)

variable {C : Set (ι → ℂ)} {e : μ → ι} {J : κ → ι} (card : Fintype.card ι ≤ τ.dim u)
include card

variable (e) in
/-- **A point over nearby constants has the small equations of a point over `a`.** Let `b` be near
`a` and solve its integer equations of size (degree and logarithmic `ℓ¹`-norm) `τ (u + 22)`. Then
each point `z` with at most `τ.dim u` coordinates, of which those selected by `e` are `b`, has the
same equations of size `τ u` as some point `w` with `w ∘ e = a`. -/
theorem eventually_exists_sameSmallRelations : ∀ᶠ b in 𝓝[spread (τ (u + 22)) {a}] a,
    ∀ z, z ∘ e = b → ∃ w, w ∘ e = a ∧ SameSmallRelations (τ u) (pairs z w) := by
  -- It is enough to treat one point `z b` for each `b`, along an ultrafilter `𝒰` that tends to `a`.
  refine mem_iff_ultrafilter.2 fun 𝒰 converges ↦ eventually_forall_iff_forall_pi_eventually.2
    fun z ↦ eventually_imp.2 fun above : ∀ᶠ b in 𝒰, z b ∘ e = b ↦ ?_
  show ∀ᶠ b in 𝒰, ∃ w, w ∘ e = a ∧ SameSmallRelations (τ u) (pairs (z b) w)
  -- The class `y` of the family lies over the class of `b`. There the limit has the value `a` and
  -- creates no small equation, so `y` has a copy `w` over `a`.
  let y := 𝒰.classOf ∘ fun i b ↦ z b i
  obtain ⟨value, generic⟩ :=
    isGenericUpTo_limit converges (c := y ∘ e) (classOf_comp_eq_iff.2 above)
  obtain ⟨w, lies, alike : SameSmallRelations (τ u) (pairs y w)⟩ :=
    generic.exists_sameSmallRelations card
  -- By Łoś's theorem almost all `z b` have the small equations of `w`.
  filter_upwards
    [sameSmallRelations_classOf_iff.1 alike] with b same using ⟨w, lies.trans value, same⟩

/-- **Solutions of small equations move continuously with parameters.** *Size* bounds the degree and
logarithmic `ℓ¹`-norm of an integer polynomial, by terms of a fast growing sequence `τ`. Let each of
the at most `τ.dim u` coordinates of `x` be a root of a nonzero polynomial of size `τ u` over the
coordinates `x ∘ e`. If `b` is near `x ∘ e` and solves its equations of size `τ (u + 11)`, then some
point `z` near `x` with `z ∘ e = b` has the same equations of size `τ u` as `x`. -/
theorem eventually_exists_near_sameSmallRelations
    (root : ∀ i, x i ∈ smallPolyRoots (τ u) (range (x ∘ e)))
    {N} (hN : N ∈ 𝓝 x) : ∀ᶠ b in 𝓝[spread (τ (u + 11)) {x ∘ e}] (x ∘ e),
      ∃ z ∈ N, SameSmallRelations (τ u) (pairs z x) ∧ z ∘ e = b := by
  -- Argue along an ultrafilter. The limit `π` creates no small equation on the class `c` of `b`.
  refine mem_iff_ultrafilter.2 fun 𝒰 converges ↦ ?_
  let π := 𝒰.limit.toSpecialization
  let c := 𝒰.classOf ∘ fun j b ↦ b j
  obtain ⟨base : π ∘ c = x ∘ e, on_base⟩ := isGenericUpTo_limit converges (c := c) rfl
  -- So `x` is the value of a point `z` above `c` that has the small equations of `x`.
  obtain ⟨z, above : z ∘ e = c, value : π ∘ z = x, small : ∀ i,
      z i ∈ smallPolyRoots (τ u) (range c)⟩ :=
    on_base.exists_point_comp_eq le_rfl base (by rwa [← range_comp, base])
  have generic : π.IsGenericUpTo (τ (u + 1)) (range c ∪ range z) :=
    on_base.union (finite_range z) (by small)
      (subset_smallPolyRoots_of_le (range_subset_iff.2 small) le_self_add)
  have alike : SameSmallRelations (τ u) (pairs z x) :=
    value ▸ generic.sameSmallRelations_pairs subset_union_right
  -- Its terms `y` tend to `x`, and almost all of them have these properties.
  obtain ⟨y, rfl : 𝒰.classOf ∘ y = z⟩ := (classOf_surjective 𝒰).comp_left z
  have tends : Tendsto (fun b i ↦ y i b) 𝒰 (𝓝 x) :=
    tendsto_pi_iff_limit.2 ⟨fun _ ↦ generic.subset (by simp), value⟩
  filter_upwards [tends hN, sameSmallRelations_classOf_iff.1 alike, classOf_comp_eq_iff.1 above]
    with b near alike above using ⟨_, near, alike, above⟩

/-- **Local coordinates persist in a deformation.** Let `Z` be the zero set of the integer
polynomials of *size* (degree and logarithmic `ℓ¹`-norm) `τ u` that vanish on a set `C` of points
with at most `τ.dim u` coordinates, on which the coordinates `e` have the constant value `a`. Let
`Z` be unramified at a point `x` of `C` over `e` and further coordinates `J`, and let the
coordinates `J` map each neighbourhood of `x` in `C` onto a neighbourhood. Let `γ` be a holomorphic
curve through `a` on which the same polynomials of the larger size `τ (u + 19)` vanish (`IsArc`).
Then the conditions `z ∈ Z`, `z ∘ e = γ s`, `z ∘ J = q` have a solution `z` that is holomorphic in
`(s, q)` and equals `x` at `(0, x ∘ J)`. -/
theorem IsArc.exists_analyticAt_mem_spread (arc : IsArc (τ (u + 19)) ∅ a γ)
    (const : ∀ z ∈ C, z ∘ e = a) (hx : x ∈ C) (unramified : UnramifiedOver (τ u) C (Sum.elim e J) x)
    (onto : 𝓝 (x ∘ J) ≤ map (· ∘ J) (𝓝[C] x)) :
    ∃ ψ, AnalyticAt ℂ ψ (0, x ∘ J) ∧ ψ (0, x ∘ J) = x ∧
      ∀ᶠ p in 𝓝 (0, x ∘ J), ψ p ∈ spread (τ u) C ∧ ψ p ∘ e = γ p.1 ∧ ψ p ∘ J = p.2 := by
  -- We must lift `w (s, q) = (γ s, q)` through an immersion. By the identity theorem it is enough
  -- to solve the equations near points that come arbitrarily close to `x`. We take the points `y`
  -- of `C` whose coordinates `J` have no small relation over `a`.
  let w (p : ℂ × (κ → ℂ)) := Sum.elim (γ p.1) p.2
  have analytic : AnalyticAt ℂ w (0, x ∘ J) :=
    (arc.analyticAt.comp_of_eq analyticAt_fst rfl).sumElim analyticAt_snd
  have general : ∃ᶠ y in 𝓝[C] x, ¬ HasSmallRelation (τ (u + 19)) (range a) (y ∘ J) :=
    (mem_closure_iff_frequently.1 (dense_not_hasSmallRelation (finite_range a) _ _)).filter_mono
      onto
  have often : ∃ᶠ q in 𝓝 ((0, x ∘ J), x),
      SolvableNear (equationMap (τ u) C (Sum.elim e J)) (0, w ·) q.1 q.2 := by
    -- Take `q = ((0, y ∘ J), y)` for such a `y` near `x`.
    have limit : Continuous fun y : ι → ℂ ↦ (((0 : ℂ), y ∘ J), y) :=
      (continuous_const.prodMk (Pi.continuous_precomp J)).prodMk continuous_id
    refine (limit.tendsto x).frequently ((frequently_nhdsWithin_iff.1 general).mp ?_)
    filter_upwards [unramified.eventually_mem_smallPolyRoots card] with y small
    rintro ⟨free, hy⟩
    obtain rfl := const y hy
    -- The small equations of the coordinates `b` of `y` hold at `w p` for `p` near `(0, y ∘ J)`.
    let b := y ∘ Sum.elim e J
    have follows : Tendsto w (𝓝 (0, y ∘ J)) (𝓝[spread (τ (u + 19)) {b}] b) := by
      simpa only [b, Sum.comp_elim] using arc.tendsto_sumElim free
    -- The point `y` is small over `b`, so each neighbourhood `N` of `y` has a point above `w p`.
    refine le_map fun N hN ↦ mem_map.2 ?_
    have moves : ∀ᶠ p in 𝓝 (0, y ∘ J),
        ∃ z ∈ N, SameSmallRelations (τ (u + 8)) (pairs z y) ∧ z ∘ Sum.elim e J = w p :=
      follows (eventually_exists_near_sameSmallRelations (by small) (small (subset_spread hy)) hN)
    filter_upwards [moves] with p ⟨z, close, alike, above⟩
    have on_Z : z ∈ spread (τ u) C := (alike.mem_spread_iff (by small)).2 (subset_spread hy)
    exact ⟨z, close, equationMap_eq.2 ⟨on_Z, above⟩⟩
  have base : equationMap (τ u) C (Sum.elim e J) x = (0, w (0, x ∘ J)) :=
    equationMap_eq.2 ⟨subset_spread hx, by simp [w, arc.zero, Sum.comp_elim, const x hx]⟩
  obtain ⟨ψ, hψ, through, solves⟩ := analyticAt_equationMap.exists_lift unramified.injective_fderiv
    (analyticAt_const.prod analytic) base often
  refine ⟨ψ, hψ, through, solves.mono fun p eq ↦ ?_⟩
  simpa only [w, Sum.comp_elim, Sum.elim_eq_iff] using equationMap_eq.1 eq

end Size

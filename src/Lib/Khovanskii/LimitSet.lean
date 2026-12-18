import Lib.Topology.Condensation
import Lib.Khovanskii.BoxPrinciple
import Lib.Khovanskii.TameImage

/-!
# Limits of tame sets, and the number of their isolated points

This file bounds the number of isolated points of a set that is approximated by *tame sets*
(`IsTameSet`). Like a sub-Pfaffian set, a tame set is the image of a zero set in a real vector
space, both given by polynomials in functions such as `exp`. Its *degree* bounds their degrees, and
its *format* the number of variables. A set `A₀` is a *tame limit* in `A`, of degree `α`
(`IsTameLimit`), if for each compact `K` disjoint from `A` each finite `P ⊆ A₀` is covered by at
most `α` tame sets of degree `α` that avoid `K`. This survives proper correspondences that send tame
sets to tame sets of bounded degree and format (`IsTameLimit.image_rel`). It also survives adding
unknowns and equations and taking a linear image, which is made proper by cutting with a large ball
(`IsTameLimit.image_inter`). Adding a small ball is proper too, so it passes to limits
(`IsTameLimit.of_tendsto`).

Bounds are terms of a *scale* `σ` (`GrowthScale`), a sequence with `σ s ^ 2 ≤ σ (s + 1)`; the tactic
`small` compares them. The main result (`IsTameLimit.card_le_of_countable`) is that a finite tame
limit in `A` of degree `σ s` and small format, near whose points `A` is countable, has at most
`σ (s + 14)` points, provided that one step of `σ.dim` absorbs `2 ^ ·`. Take for `K` small spheres
about the points. One covering tame set holds many of the points; it is the image of the zeros of
some `g ≥ 0`. A perturbed multiple of `g` has nondegenerate minima that map inside the spheres about
these points, and a Bézout-type bound counts them.
`New.Shimura.ZilberPink.Counting.Hypersurface` uses the file.
-/

open Set Function Module Filter Topology Metric MeasureTheory

namespace Khovanskii

variable {E X Y V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : GrowthScale} {α α' c c' s : ℕ}
  {A₀ A₁ A A' : Set X}

/-! ### Limits of tame sets -/

/-- `A₀` is a tame limit in `A`, of degree `α` and format `c`: for every compact set `K` disjoint
from `A`, every finite subset of `A₀` is covered by at most `α` tame sets of that degree and format
that are disjoint from `K`. This imitates Gabrielov's limit sets, and replaces definability in point
counting. It is true when `α` tame subsets of `A` of that degree and format cover `A₀`. -/
def IsTameLimit (α c : ℕ) (A₀ A : Set X) : Prop :=
  ∀ K ⊆ Aᶜ, IsCompact K → ∀ P ⊆ A₀, P.Finite →
    ∃ 𝒮 : Set (Set X), 𝒮.encard ≤ α ∧ (∀ B ∈ 𝒮, B ⊆ Kᶜ ∧ IsTameSet α c B) ∧ P ⊆ ⋃₀ 𝒮

/-- A tame set of degree `σ s` is a tame limit in itself, of the same degree and format. -/
theorem IsTameSet.isTameLimit (h : IsTameSet (σ s) c A) : IsTameLimit (σ s) c A A :=
  fun _ hK _ _ hP _ =>
    ⟨{A}, by simpa using σ.one_le s, by simpa using ⟨subset_compl_comm.1 hK, h⟩, by simpa⟩

namespace IsTameLimit

/-- A tame limit is one of any larger degree and format. -/
theorem mono (h : IsTameLimit α c A₀ A) (degree : α ≤ α') (format : c ≤ c') :
    IsTameLimit α' c' A₀ A := fun K hK compact P hP finite =>
  have ⟨𝒮, few, tame, covers⟩ := h K hK compact P hP finite
  ⟨𝒮, few.trans (mod_cast degree), fun B hB => (tame B hB).imp_right (·.mono degree format), covers⟩

/-- A subset of a tame limit in `A` is a tame limit in any set that contains `A`. -/
theorem of_subset (h : IsTameLimit α c A₀ A) (left : A₁ ⊆ A₀) (right : A ⊆ A') :
    IsTameLimit α c A₁ A' := fun K hK compact P hP =>
  h K (hK.trans (compl_subset_compl.2 right)) compact P (hP.trans left)

/-- **Images of tame limits under proper correspondences.** Let `R` be a relation between `X` and
`Y`. Let the images of the tame sets of degree `α` and format `c` be tame of degree `α' ≥ α` and
format `c'`, and let the preimages of compact sets be compact. Then the images of tame limits are
tame limits, with the same change of degree and format. -/
theorem image_rel (h : IsTameLimit α c A₀ A) (R : SetRel X Y) (degree : α ≤ α')
    (forth : ∀ B, IsTameSet α c B → IsTameSet α' c' (R.image B))
    (back : ∀ K, IsCompact K → IsCompact (R.preimage K)) :
    IsTameLimit α' c' (R.image A₀) (R.image A) := by
  -- Choose partners `ξ y` of the given points `y`. Cover them off the preimage of `K`, and take the
  -- images of the covering sets.
  intro K hK compact P hP finite
  choose! ξ mem related using hP
  have outside : R.preimage K ⊆ Aᶜ := fun x ⟨y, in_K, hxy⟩ in_A => hK in_K ⟨x, in_A, hxy⟩
  obtain ⟨𝒮, few, tame, covers⟩ :=
    h _ outside (back K compact) (ξ '' P) (forall_mem_image.2 mem) (finite.image ξ)
  refine ⟨R.image '' 𝒮, (encard_image_le ..).trans (few.trans (mod_cast degree)),
    forall_mem_image.2 fun B hB => ⟨?misses, forth B (tame B hB).2⟩, fun y hy => ?covers⟩
  case misses => exact fun y ⟨x, in_B, hxy⟩ in_K => (tame B hB).1 in_B ⟨y, in_K, hxy⟩
  case covers =>
    obtain ⟨B, hB, in_B⟩ := covers (mem_image_of_mem ξ hy)
    exact ⟨_, mem_image_of_mem _ hB, _, in_B, related hy⟩

/-- Tame limits do not depend on the linear coordinates: degree and format are unchanged, as the
coefficients of the polynomials are free. -/
theorem preimage (h : IsTameLimit α c A₀ A) (L : Y ≃L[ℝ] X) :
    IsTameLimit α c (L ⁻¹' A₀) (L ⁻¹' A) := by
  -- Take the graph of `L⁻¹`.
  simp only [← L.image_symm_eq_preimage]
  refine h.image_rel (graph L.symm) le_rfl ?_ fun K compact => ?_
  · rintro _ ⟨dim, chain, map, system⟩
    simpa [SetRel.image] using! IsTameSet.image dim chain (map.map L.symm.toLinearMap) system
  · simpa [SetRel.preimage] using! L.symm.toHomeomorph.isCompact_preimage.2 compact

/-- A set that is covered by at most `σ s` tame limits in `A` of degree `σ s` is a tame limit in `A`
of degree `σ (s + 1)` and the same format: take all the covering sets, and use
`σ s ^ 2 ≤ σ (s + 1)`. -/
theorem of_cover {κ : Type} {𝒞 : Set κ} {B : κ → Set X}
    (h : ∀ k ∈ 𝒞, IsTameLimit (σ s) c (B k) A) (card : 𝒞.encard ≤ σ s)
    (cover : ∀ x ∈ A₀, ∃ k ∈ 𝒞, x ∈ B k) : IsTameLimit (σ (s + 1)) c A₀ A := by
  intro K hK compact P hP finite
  choose! 𝒮 few tame covers using fun k hk =>
    h k hk K hK compact (P ∩ B k) inter_subset_right (finite.inter_of_left _)
  refine ⟨⋃ k ∈ 𝒞, 𝒮 k, σ.encard_biUnion_le card few le_rfl, ?tame, fun x hx => ?covers⟩
  case tame =>
    exact forall_mem_iUnion₂.2 fun k hk B hB =>
      (tame k hk B hB).imp_right (·.mono (by small) le_rfl)
  case covers =>
    obtain ⟨k, hk, mem⟩ := cover x (hP hx)
    exact sUnion_mono (subset_biUnion_of_mem hk) (covers k hk ⟨hx, mem⟩)

variable [FiniteDimensional ℝ X]

/-- **Algebraic operations keep tame limits tame.** Let `A₀` be a tame limit in `A` of degree `σ s`.
Let `f` be an ordinary polynomial map, of degree at most `σ s`, in a point `x` and further unknowns
`t`. Then the image under a linear map `ψ` of the zeros `(x, t)` of `f` with `x ∈ A₀` is a tame
limit in the image of those with `x ∈ A`, of degree `σ (s + 2)`. The format grows by one more than
the number of coordinates of `t`. -/
theorem image_inter [FiniteDimensional ℝ V] (h : IsTameLimit (σ s) c A₀ A) (ψ : X × E →ₗ[ℝ] Y)
    {f : X × E → V} (hf : IsPoly ∅ (σ s) f) :
    IsTameLimit (σ (s + 2)) (c + finrank ℝ E + 1)
      (ψ '' {z | z.1 ∈ A₀ ∧ f z = 0}) (ψ '' {z | z.1 ∈ A ∧ f z = 0}) := by
  -- The given points are the images of zeros that lie in a ball `q ≤ R`.
  intro K hK compact P hP finite
  obtain ⟨Z, zeros, finite_Z, rfl⟩ := finite.exists_subset_finite_image_eq hP
  obtain ⟨q, poly, -, proper⟩ := exists_isPoly_two_isCompact_sublevel (∅ : FunctionFamily (X × E))
  obtain ⟨R, le⟩ := (finite_Z.image q).bddAbove
  -- The zeros `z` in that ball are a compact set. So the relation `Γ` between `z.1` and `ψ z` is
  -- proper.
  have cut : IsPoly ∅ (σ s) fun z => R - q z := ((IsPolyIn.const R).sub poly).mono (σ.two_le s)
  have ball : IsCompact {z | f z = 0 ∧ 0 ≤ R - q z} := by
    simpa using! (proper 0 R).inter_left (isClosed_eq hf.continuous continuous_const)
  let Γ : SetRel X Y := (fun z => (z.1, ψ z)) '' {z | f z = 0 ∧ 0 ≤ R - q z}
  have forth (B) (tame : IsTameSet (σ s) c B) :
      IsTameSet (σ (s + 2)) (c + finrank ℝ E + 1) (Γ.image B) := by
    simpa [Γ, SetRel.image, Set.image, and_assoc] using tame.image_inter ψ hf cut
  have back (K) (compact : IsCompact K) : IsCompact (Γ.preimage K) := by
    have closed : IsClosed (ψ ⁻¹' K) := compact.isClosed.preimage ψ.continuous_of_finiteDimensional
    simpa [Γ, SetRel.preimage, Set.image] using (ball.inter_left closed).image continuous_fst
  -- The image of `A` misses `K`, and that of `A₀` contains the given points.
  have misses : K ⊆ (Γ.image A)ᶜ := fun _ in_K ⟨_, mem, z, ⟨zero, _⟩, eq⟩ => by
    cases eq
    exact hK in_K ⟨z, ⟨mem, zero⟩, rfl⟩
  have contains : ψ '' Z ⊆ Γ.image A₀ := forall_mem_image.2 fun z hz =>
    ⟨z.1, (zeros hz).1, z, ⟨(zeros hz).2, sub_nonneg.2 (le ⟨z, hz, rfl⟩)⟩, rfl⟩
  exact h.image_rel Γ (by small) forth back K misses compact _ contains finite

/-- Let `A₀` be a tame limit in `A` of degree `σ s`, and `f` an ordinary polynomial map of degree
at most `σ s`. Then `A₀ ∩ {f = 0}` is a tame limit in `A ∩ {f = 0}` of degree `σ (s + 2)`. The
format grows by one. -/
theorem inter [FiniteDimensional ℝ V] (h : IsTameLimit (σ s) c A₀ A) {f : X → V}
    (hf : IsPoly ∅ (σ s) f) :
    IsTameLimit (σ (s + 2)) (c + 1) {x ∈ A₀ | f x = 0} {x ∈ A | f x = 0} := by
  -- This is `image_inter` with no further unknowns (`E = Unit`) and `ψ` the projection to `X`.
  have lift : IsPoly ∅ (σ s) fun z : X × Unit => f z.1 := by
    simpa using hf.comp_of_empty (isPoly_linear (.fst ℝ X Unit))
  have limit := h.image_inter (.fst ..) lift
  rw [finrank_zero_of_subsingleton, add_zero] at limit
  -- The projection of `{(x, ⋆) | x ∈ A ∧ f x = 0}` is `{x ∈ A | f x = 0}`.
  simpa [Set.image] using limit

open MvPolynomial in
/-- Tame limits can be cut with a variety. Let `A₀` be a tame limit in `A` of degree `σ s`, let `x`
be real or complex linear coordinates, and let `𝓔` be any set of polynomials of degree at most
`σ s`. Then the points of `A₀` whose coordinates are zeros of `𝓔` are a tame limit of degree
`σ (s + 2)` in the points of `A` with this property. The format grows by one. -/
theorem inter_zeroLocus {Λ 𝕜 : Type} [Finite Λ] [RCLike 𝕜] (h : IsTameLimit (σ s) c A₀ A)
    (x : X →ₗ[ℝ] Λ → 𝕜) {𝓔 : Set (MvPolynomial Λ 𝕜)} (degree : ∀ G ∈ 𝓔, G.totalDegree ≤ σ s) :
    IsTameLimit (σ (s + 2)) (c + 1)
      {z ∈ A₀ | x z ∈ zeroLocus 𝕜 (.span 𝓔)} {z ∈ A | x z ∈ zeroLocus 𝕜 (.span 𝓔)} := by
  -- Finitely many of the polynomials generate the same ideal. They form one polynomial map.
  obtain ⟨ℱ, subset, span : Ideal.span 𝓔 = .span ℱ⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset 𝓔).1 (Ideal.fg_of_isNoetherianRing _)
  have system : IsPoly ∅ (σ s) fun z (G : ℱ) => G.1.eval (x z) := isPolyIn_pi_iff.2 fun G => by
    simpa using IsPolyIn.eval_mvPolynomial (isPolyIn_pi_iff.1 (isPoly_linear x))
      (degree G (subset G.2))
  simpa [span, zeroLocus_span, funext_iff] using h.inter system

/-- **Limits of tame limits.** Let each `B₀ k` be a tame limit in `B k` of degree `σ s` and format
`c`. Along the proper filter `l`, let each point of `A₀` be a limit of points of the `B₀ k`, and let
each point outside `A` have a neighbourhood that is eventually disjoint from the `B k`. Then `A₀` is
a tame limit in `A` of degree `σ (s + 2)` and format `c + dim X + 1`. -/
theorem of_tendsto {κ : Type} {l : Filter κ} [l.NeBot] {B₀ B : κ → Set X}
    (h : ∀ k, IsTameLimit (σ s) c (B₀ k) (B k))
    (lower : ∀ x ∈ A₀, ∃ u, Tendsto u l (𝓝 x) ∧ ∀ᶠ k in l, u k ∈ B₀ k)
    (upper : ∀ x ∉ A, ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∉ B z.1) :
    IsTameLimit (σ (s + 2)) (c + finrank ℝ X + 1) A₀ A := by
  -- By compactness the sets `B k` eventually avoid a neighbourhood `N` of `K`, which contains the
  -- points within some distance `ε` of `K`.
  intro K hK compact P hP finite
  obtain ⟨_, late, N, hN, apart⟩ :=
    eventually_prod_iff.1 (compact.mem_prod_nhdsSet_of_forall fun x hx => upper x (hK hx))
  obtain ⟨ε, pos, thick : cthickening ε K ⊆ {x | N x}⟩ :=
    (hasBasis_nhdsSet_cthickening compact).mem_iff.1 hN
  -- Eventually `B₀ k` has points near the `y ∈ P`, as measured by a quadratic `q ≥ ‖·‖ ^ 2`.
  obtain ⟨q, poly, ⟨zero, norm_le⟩, proper⟩ :=
    exists_isPoly_two_isCompact_sublevel (∅ : FunctionFamily X)
  have near (y) (hy : y ∈ P) : ∀ᶠ k in l, ∃ x ∈ B₀ k, q (y - x) ≤ ε ^ 2 := by
    obtain ⟨u, limit, mem⟩ := lower y (hP hy)
    filter_upwards [mem, ((poly.continuous.tendsto _).comp (limit.const_sub y))
      |>.eventually_le_const (by simpa [zero] using pow_pos pos 2)] with k mem close
    exact ⟨u k, mem, close⟩
  obtain ⟨k, hk, close⟩ := (late.and (finite.eventually_all.2 near)).exists
  -- Thicken `B₀ k` and `B k` by the proper correspondence `q (y - x) ≤ ε ^ 2`. This gives a tame
  -- limit that contains `P`, in a set that misses `K`.
  have point : IsPoly ∅ 1 fun z : X × X => z := isPoly_linear .id
  have cut : IsPoly ∅ 2 fun ((x, y) : X × X) => ε ^ 2 - q (y - x) :=
    (IsPolyIn.const _).sub (poly.comp_of_empty (point.snd.sub point.fst))
  let Γ : SetRel X X := {(x, y) | q (y - x) ≤ ε ^ 2}
  have forth (C) (tame : IsTameSet (σ s) c C) :
      IsTameSet (σ (s + 2)) (c + finrank ℝ X + 1) (Γ.image C) := by
    simpa [Set.image] using!
      tame.image_inter (.snd ..) (.const (0 : ℝ)) (cut.mono (σ.two_le s))
  have back (K) (compact : IsCompact K) : IsCompact (Γ.preimage K) := by
    simpa [Set.image, sub_eq_iff_comm] using! (compact.prod (proper 0 (ε ^ 2))).image continuous_sub
  have misses : K ⊆ (Γ.image (B k))ᶜ := fun y hy ⟨x, hx, inside⟩ =>
    have dist_le : ‖y - x‖ ≤ ε := le_of_sq_le_sq ((norm_le _).trans inside) pos.le
    apart hk (thick (mem_cthickening_of_dist_le x y ε K hy (by rwa [dist_eq_norm']))) hx
  exact (h k).image_rel Γ (by small) forth back K misses compact P close finite

end IsTameLimit

/-! ### Regular solutions inside spheres -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Let `g ≥ 0` be continuous, with a zero `p` in the set `O` and no zero on its frontier. Let `q`
be continuous with `{x | q x ≤ q p}` compact. Then for all large `k` the function `k g + q` has a
local minimum in `O`. -/
theorem eventually_exists_isLocalMin {g q : E → ℝ} {p : E} {O : Set E} (hg : Continuous g)
    (nonneg : ∀ x, 0 ≤ g x) (hq : Continuous q) (compact : IsCompact {x | q x ≤ q p})
    (mem : p ∈ O) (zero : g p = 0) (ne : ∀ x ∈ frontier O, g x ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∃ x ∈ O, IsLocalMin (fun x => k * g x + q x) x := by
  -- On the frontier `q p - q` is at most a multiple of `g`: only the compact set `q ≤ q p` matters.
  obtain ⟨M, le⟩ := (compact.inter_right isClosed_frontier).bddAbove_image
    (((continuous_const (y := q p)).fun_sub hq).continuousOn.div hg.continuousOn fun x hx =>
      ne x hx.2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop M] with k large
  -- Off that set the function exceeds its value `q p` at `p`. So it has a minimum `x` on the
  -- closure of `O`, which is not on the frontier.
  have above (x) : q x ≤ k * g x + q x := le_add_of_nonneg_left (by positivity [nonneg x])
  have far : ∀ᶠ x in cocompact E, k * g p + q p ≤ k * g x + q x := by
    filter_upwards [compact.compl_mem_cocompact] with x hx
    simpa [zero] using (le_of_not_ge hx).trans (above x)
  obtain ⟨x, hx, isMin⟩ := ((hg.const_mul k).add hq).continuousOn.exists_isMinOn' isClosed_closure
    (subset_closure mem) (far.filter_mono inf_le_left)
  have value : k * g x + q x ≤ q p := by simpa [zero] using isMin (subset_closure mem)
  have inside : x ∈ interior O := by_contra fun outside => by
    have boundary : x ∈ frontier O := ⟨hx, outside⟩
    have quotient : (q p - q x) / g x < k :=
      (le ⟨x, ⟨(above x).trans value, boundary⟩, rfl⟩).trans_lt large
    linarith [(div_lt_iff₀ ((nonneg x).lt_of_ne' (ne x boundary))).1 quotient]
  exact ⟨x, interior_subset inside,
    (isMin.of_subset subset_closure).isLocalMin (mem_interior_iff_mem_nhds.1 inside)⟩

variable [FiniteDimensional ℝ V]

/-- Let `𝒢` be a Noetherian chain of degree `σ s` on `E × V`: a family of functions whose
derivatives are polynomials in `𝒢` and the coordinates, of degree at most the weight plus `σ s`.
Let `g` be a system of such polynomials of degree at most `σ s`. For finitely many `i`, let
`g (·, v i)` have a zero in the set `O i` and none
on its frontier. Then there is one system `H` of `dim E` equations, of degree at most `σ (s + 2)` in
the chain, such that each `H (·, v i) = 0` has a regular solution in `O i`. -/
theorem IsNoetherianChain.exists_regular_zero_of_frontier_ne_zero {W ι : Type} [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] {𝒢 : FunctionFamily (E × V)}
    (chain : IsNoetherianChain 𝒢 (σ s)) {g : E × V → W} (poly_g : IsPoly 𝒢 (σ s) g)
    {I : Finset ι} {v : ι → V} {O : ι → Set E} (meets : ∀ i ∈ I, ∃ x ∈ O i, g (x, v i) = 0)
    (misses : ∀ i ∈ I, ∀ x ∈ frontier (O i), g (x, v i) ≠ 0) :
    ∃ H : E × V → E →L[ℝ] ℝ, IsPoly 𝒢 (σ (s + 2)) H ∧
      ∀ i ∈ I, ∃ x ∈ O i, x ∈ regularFiber (H ⟨·, v i⟩) 0 := by
  -- Let `f` be the sum of the squares of the equations. By Sard's theorem some linear form `c` is a
  -- regular value, along all the fibres, of the derivatives `H k` of the functions `G k = k f + q`.
  obtain ⟨f, poly_f, nonneg, zero_iff⟩ := poly_g.exists_nonneg_eq_zero_iff
  simp only [ne_eq, ← zero_iff] at meets misses
  obtain ⟨q, poly_q, -, proper⟩ := exists_isPoly_two_isCompact_sublevel (∅ : FunctionFamily E)
  let G (k : ℕ) z := k * f z + q z.1
  let H k z := fderiv ℝ (G k) z ∘L .inl ℝ E V
  have poly_G (k) : IsPoly 𝒢 (2 * σ s) (G k) := (poly_f.const_smul _).add <|
    (poly_q.comp_of_empty (isPoly_linear (.fst ℝ E V))).mono (by grind [σ.one_le s])
  have poly_H (k) : IsPoly 𝒢 (σ (s + 2)) (H k) :=
    (((poly_G k).fderiv chain).mono (by small)).clm_comp (.const (d := 0) _)
  have hH (k) := chain.differentiable (poly_H k)
  borelize (E →L[ℝ] ℝ)
  have sard : ∀ᵐ c ∂Measure.addHaar, ∀ k, ∀ i ∈ I, ∀ x, H k (x, v i) = c →
      Bijective (fderiv ℝ (H k ⟨·, v i⟩) x) :=
    ae_all_iff.2 fun k => I.eventually_all.2 fun i _ => ae_forall_bijective_fderiv _ (by fun_prop)
      (by simp [← LinearMap.toContinuousLinearMap.finrank_eq])
  obtain ⟨c, generic⟩ := sard.exists
  -- For a large `k` the function `G k - c` has a local minimum in `O i` on the fibre over `v i`.
  have eventually_minima (i) (hi : i ∈ I) : ∀ᶠ k in atTop, ∃ x ∈ O i,
      IsLocalMin (fun x => G k (x, v i) - c x) x := by
    obtain ⟨x, mem, zero⟩ := meets i hi
    simpa only [G, add_sub_assoc] using! eventually_exists_isLocalMin
      ((chain.differentiable poly_f).continuous.comp (.prodMk_left _)) (fun _ => nonneg _)
      (poly_q.continuous.sub c.continuous) (proper ..) mem zero (misses i hi)
  obtain ⟨k, minima⟩ := (I.eventually_all.2 eventually_minima).exists
  -- The minima solve `H k = c`.
  refine ⟨fun z => H k z - c, (poly_H k).sub (IsPolyIn.const c), fun i hi => ?_⟩
  obtain ⟨x, hx, isMin⟩ := minima i hi
  have deriv : HasFDerivAt (fun x => G k (x, v i) - c x) (H k (x, v i) - c) x :=
    ((chain.differentiable (poly_G k) _).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x _)).sub
      c.hasFDerivAt
  have value := isMin.hasFDerivAt_eq_zero deriv
  exact ⟨x, hx, value, by
    simpa only [fderiv_sub_const] using generic k i hi x (sub_eq_zero.1 value)⟩

variable [FiniteDimensional ℝ X]

/-- **Approximation by regular solutions of one system.** Where a tame limit has countable fibres
over `V`, a share of any given points is close to one manifold of dimension `dim V`, with equations
of small degree. Precisely, let `σ` be a growth scale, and let the points `p i`, for `i` in the
nonempty finite set `I`, form a tame limit in `A ⊆ X` (`IsTameLimit`) of degree `σ s` and format
`c`. Let `π : X → V` be linear, let `U i` be a neighbourhood of `p i`, and let the fibre of `π`
through `p i` meet `A` in a countable set near `p i`. Then there are a real space `E`, a family `𝒢`
of functions on `E × V`, a map `φ : E × V → X`, a system `H` of `dim E` equations on `E × V` (its
values are linear forms on `E`) and a set `I'` of indices such that:
* `dim E ≤ c`;
* `𝒢` is a Khovanskii chain (a Noetherian chain with a Bézout-type bound) of degree `σ s` and
  format `c`;
* `φ` and `H` are polynomial in `𝒢`, of degree at most `σ (s + 2)`;
* `I' ⊆ I` holds at least the proportion `1 / σ s` of `I`;
* for `i ∈ I'` some `z` over `π (p i)` with `φ z ∈ U i` solves `H z = 0` with invertible Jacobian
  along `E`. -/
theorem IsTameLimit.exists_regular_solutions_of_countable {ι : Type} {I : Finset ι} {p : ι → X}
    (limit : IsTameLimit (σ s) c (p '' I) A) (π : X →ₗ[ℝ] V) {U : ι → Set X}
    (nonempty : I.Nonempty) (mem_nhds : ∀ i ∈ I, U i ∈ 𝓝 (p i))
    (countable : ∀ i ∈ I, ∀ᶠ x in 𝓝 (p i) ⊓ cocountable, π x = π (p i) → x ∉ A) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (𝒢 : FunctionFamily (E × V)) (φ : E × V → X) (H : E × V → E →L[ℝ] ℝ) (I' : Finset ι),
      finrank ℝ E ≤ c ∧
      IsKhovanskiiChain 𝒢 (σ s) c ∧
      IsPoly 𝒢 (σ (s + 2)) (fun z => (φ z, H z)) ∧
      IsShare (σ s) I' I ∧
      ∀ i ∈ I', ∃ z ∈ regularFiber (fun z => (H z, z.2)) (0, π (p i)), φ z ∈ U i := by
  -- Few tame sets cover the points and miss small spheres `K i` around them in their fibres. One of
  -- them, the image of `g = 0` under `φ`, contains a share of the points.
  choose! r pos ball_subset misses_A using fun i hi =>
    (countable i hi).exists_sphere (mem_nhds i hi)
  let K i := sphere (p i) (r i) ∩ {x | π x = π (p i)}
  have compact (i) : IsCompact (K i) := (isCompact_sphere _ _).inter_right
    (isClosed_eq π.continuous_of_finiteDimensional continuous_const)
  have K_subset (i) (hi : i ∈ I) : K i ⊆ Aᶜ :=
    fun x ⟨on_sphere, fibre⟩ => misses_A i hi x on_sphere fibre
  obtain ⟨𝒮, few, tame, covers⟩ := limit _ (iUnion₂_subset K_subset)
    (I.isCompact_biUnion fun i _ => compact i) _ subset_rfl (I.finite_toSet.image p)
  obtain ⟨B, hB, I', share, contains : ∀ i ∈ I', p i ∈ B⟩ :=
    exists_share_common_label_of_cover (fun i hi => covers ⟨i, hi, rfl⟩) nonempty few
  obtain ⟨avoids, @⟨E, _, _, _, _, _, _, _, 𝒢, φ, g, dim, chain, poly_φ, poly_g⟩⟩ :=
    tame B hB
  have continuous := (chain.isNoetherianChain.differentiable poly_φ).continuous
  -- The system `G (z, v) = 0` says that `g z = 0` and that `φ z` lies over `v`.
  let ρ := ContinuousLinearMap.fst ℝ E V
  let G (z : E × V) := (g z.1, π (φ z.1) - z.2)
  have poly_G : IsPoly (comap ρ 𝒢) (σ s) G := (poly_g.comap ρ).prodMk <|
    ((poly_φ.map π).comap ρ).sub ((isPoly_linear (.snd ℝ E V)).mono (σ.one_le _))
  -- Over `π (p i)`, the zero set of `G` meets the preimage of the ball but not its boundary.
  let O i : Set E := φ ⁻¹' closedBall (p i) (r i)
  have meets (i) (hi : i ∈ I') : ∃ z ∈ O i, G (z, π (p i)) = 0 := by
    obtain ⟨z, root : g z = 0, eq⟩ := contains i hi
    exact ⟨z, by simp [O, eq, (pos i (share.subset hi)).le], by simp [G, root, eq]⟩
  have misses (i) (hi : i ∈ I') (z) (boundary : z ∈ frontier (O i)) : G (z, π (p i)) ≠ 0 := by
    intro zero
    obtain ⟨root, fibre⟩ : g z = 0 ∧ π (φ z) = π (p i) := by simpa [G, sub_eq_zero] using zero
    exact avoids ⟨z, root, rfl⟩ <| mem_biUnion (share.subset hi)
      ⟨frontier_closedBall_subset_sphere (continuous.frontier_preimage_subset _ boundary), fibre⟩
  -- So these preimages contain regular solutions of one system `H`.
  obtain ⟨H, poly_H, regular⟩ : ∃ H : E × V → E →L[ℝ] ℝ, IsPoly (comap ρ 𝒢) (σ (s + 2)) H ∧
      ∀ i ∈ I', ∃ x ∈ O i, x ∈ regularFiber (H ⟨·, π (p i)⟩) 0 :=
    (chain.isNoetherianChain.comap ρ).exists_regular_zero_of_frontier_ne_zero poly_G meets misses
  refine ⟨E, _, _, ‹_›, comap ρ 𝒢, fun z => φ z.1, H, I', dim, chain.comap ρ Prod.fst_surjective,
    ((poly_φ.comap ρ).mono (by small)).prodMk poly_H, share, fun i hi => ?_⟩
  -- Make the parameter an unknown, with the equation `v = π (p i)`.
  obtain ⟨x, near, hx⟩ := regular i hi
  refine ⟨(x, π (p i)), ?_, ball_subset i (share.subset hi) near⟩
  have lifted : (x, π (p i)) ∈ regularFiber (fun z => (z.2, H z)) (π (p i), 0) :=
    mem_regularFiber_of_simple_root (differentiable_const _) differentiable_snd
      ((chain.1.comap ρ).differentiable poly_H)
      (fun _ => mem_regularFiber_of_bijective (.id ..) bijective_id rfl) hx
  exact (regularFiber_comp (.prodComm ..)).le lifted

/-- **The bound for the number of isolated points.** Let the finite set `P` be a tame limit in `A`
(`IsTameLimit`, the substitute for a definable set) of degree `σ s` and format at most `σ.dim s`,
for a growth scale `σ` in which one step of `σ.dim` absorbs `2 ^ ·` (`hσ`). Let each point of `P`
have a neighbourhood that meets `A` in a countable set. Then `P` has at most `σ (s + 14)` points. -/
theorem IsTameLimit.card_le_of_countable {P : Finset X} (h : IsTameLimit (σ s) c P A)
    (hσ : σ.DimAbsorbs (2 ^ ·)) (format : c ≤ σ.dim s)
    (countable : ∀ p ∈ P, ∀ᶠ x in 𝓝 p ⊓ cocountable, x ∉ A) : P.card ≤ σ (s + 14) := by
  -- For a proportion `1 / σ s` of the points, disjoint neighbourhoods each contain the image of a
  -- regular solution of one system of degree `σ (s + 2)`. It has at most `σ (s + 13)` of these.
  obtain rfl | nonempty := P.eq_empty_or_nonempty
  · simp
  obtain ⟨U, hU, disjoint⟩ := (Set.pairwiseDisjoint_nhds _).exists_mem_filter P.finite_toSet
  -- There are no parameters here, so the map `π` is zero, with values in `Unit`.
  obtain ⟨E, _, _, _, 𝒢, φ, H, P', dim, chain, poly, share, solvable⟩ :=
    (h.of_subset (image_id _).le subset_rfl).exists_regular_solutions_of_countable
      (0 : X →ₗ[ℝ] Unit) nonempty (fun p _ => hU p) (by simpa using countable)
  have distinct : (P' : Set X).encard ≤ (regularFiber (fun z => (H z, z.2)) 0).encard :=
    PairwiseDisjoint.encard_le_of_nonempty_inter (O := (φ ⁻¹' U ·))
      (fun p hp q hq ne => (disjoint (share.subset hp) (share.subset hq) ne).preimage φ) solvable
  -- The Bézout-type bound of the chain counts these solutions. It costs `c` steps, so apply it in
  -- a finer scale `τ`.
  obtain ⟨τ, le_τ, τ_le : ∀ r ≤ σ.dim (s + 3), τ r ≤ σ (s + 13)⟩ :=
    hσ.exists_growthScale_between_levels (s + 3)
  replace le_τ : σ (s + 2) ≤ τ c := (le_τ c).trans' (by small)
  have dim_le : finrank ℝ (E × Unit) ≤ τ.dim c := by
    simpa [finrank_zero_of_subsingleton] using by small
  have bezout : P'.card ≤ τ (c + c) := by
    simpa using distinct.trans <| chain.encard_regularFiber_le (le_τ.trans' (by small)) dim_le
      ((poly.snd.mono le_τ).prodMk (IsPolyIn.const ())) 0
  calc P.card ≤ σ s * τ (c + c) := by grw [share.card_le, bezout]
    _ ≤ σ s * σ (s + 13) := by grw [τ_le _ (by small)]
    _ ≤ σ (s + 14) := by small

end Khovanskii



import Lib.Definable.SmallSet
import Lib.Complex.Holomorphic.Rigidity
import Lib.Hermitian.Model.Image

/-!
# Rigidity of maps to an arithmetic quotient

This file shows that a linear map between two projective models of a hermitian domain `X` takes
points of bounded degree and height to such points, with no bound on the entries of the map. Here
`φ = P.θ` and `θ = Q.θ` are the coordinates of models `P` and `Q` of arithmetic quotients of `X`.
The linear map is a family `a` of matrices: at every `x`, each of them takes `θ x` to a
multiple of `φ x`, and at least one to a nonzero multiple; that is, the vectors `a l *ᵥ θ x` span
the line through `φ x`.

Suppose that the images of `θ` and `φ` in projective space are defined by polynomials of bounded
degree and height. If the coordinates of `θ y` are algebraic of bounded degree and height, then so
are those of the projective point `φ y` (`Model.hasSmallRatios_of_local_projection`). The idea
is to move `a` on an arc among the lists that map one image into the other. The arc lifts to
self-maps of the bounded domain `X`, so by Cartan's iteration argument the image of `θ y` does not
move. Hence each coordinate ratio of `φ y` is constant near `a` among the solutions of conditions
of bounded degree and height. This is used to compare models of Shimura varieties in
`New.Shimura.CanonicalTower.SpecialEquations`.

Reference: Borel, Narasimhan, Uniqueness conditions for certain holomorphic mappings, 1967; Peters,
Rigidity of spreadings and fields of definition, 2017.
-/

open Filter Matrix Metric Set Size Submodule Topology

variable {ι κ ρ : Type}

/-! ### Maps given by families of matrices -/

variable [Fintype ι] [Fintype κ]

/-- The span of the images of a vector `v` under a family `a` of matrices. Where it is a line, the
family defines a map of projective spaces, and this line is the image of the point `v`. -/
abbrev imageSpan (a : ρ → Matrix ι κ ℂ) (v : κ → ℂ) : Submodule ℂ (ι → ℂ) :=
  span ℂ (range (a · *ᵥ v))

/-- The family `a` of matrices defines a map from the points of `C` to those of `C'`: the images of
each vector of `C` span the line through a vector of `C'`. -/
def MapsLines (a : ρ → Matrix ι κ ℂ) (C : Set (κ → ℂ)) (C' : Set (ι → ℂ)) : Prop :=
  ∀ v ∈ C, ∃ v' ∈ C', imageSpan a v = ℂ ∙ v'

/-- Any family of matrices can be replaced by a list of at most `card ι * card κ` matrices with the
same spans of images. -/
theorem exists_imageSpan_eq_of_le_card (c : ρ → Matrix ι κ ℂ) :
    ∃ r ≤ Fintype.card ι * Fintype.card κ, ∃ a : Fin r → Matrix ι κ ℂ,
      imageSpan a = imageSpan c := by
  -- Take a basis `a` of the span of the family, and apply the linear map `m ↦ m *ᵥ v`.
  obtain ⟨a, -, spans : span ℂ (range a) = span ℂ (range c), -⟩ :=
    exists_fun_fin_finrank_span_eq ℂ (range c)
  refine ⟨_, (finrank_le _).trans (by simp [Module.finrank_matrix]), a, funext fun v => ?_⟩
  simpa [map_span, ← range_comp'] using congrArg (Submodule.map ((mulVecBilin ℂ ℂ).flip v)) spans

/-! ### Rigidity -/

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {σ : GrowthScale} {s : ℕ}

namespace Model

variable (P Q : D.Model) (hy : y ∈ D.domain)
include hy

/-- **Rigidity.** Let `P` and `Q` be models of arithmetic quotients of the domain. Let the matrices
`a t l` be holomorphic in `t` near `0`. Suppose that the family `a t` maps the image of `Q` to that
of `P`, and that `a 0` takes `Q.θ x` to the line through `P.θ x` for each `x`. Then for each point
`y` of the domain the vectors `a t l *ᵥ Q.θ y` span the line through `P.θ y` for all `t` near
`0`. -/
theorem eventually_span_mulVec_eq {a : ℂ → ρ → Matrix P.κ Q.κ ℂ}
    (ha : ∀ᶠ t in 𝓝 0, ∀ l i m, AnalyticAt ℂ (a · l i m) t)
    (start : ∀ x ∈ D.domain, imageSpan (a 0) (Q.θ x) = ℂ ∙ P.θ x)
    (maps : ∀ᶠ t in 𝓝 0, MapsLines (a t) Q.cone P.cone) :
    ∀ᶠ t in 𝓝 0, imageSpan (a t) (Q.θ y) = ℂ ∙ P.θ y := by
  -- The lists `a t` induce a holomorphic family of maps from the domain to the quotient. Lift it to
  -- self-maps `β` of the domain that start at the identity, and apply Cartan's argument. Take `t`
  -- in a disc of radius `r` and `v` in a chart `c`, and write `p = (t, v)`.
  obtain ⟨r, pos, disc⟩ := eventually_nhds_iff_ball.1 (ha.and maps)
  let c := D.fixedChart
  let S := ball (0 : ℂ) r ×ˢ c.target
  have analytic (l) : AnalyticOnNhd ℂ (fun p => a p.1 l *ᵥ Q.θ (c.point p.2)) S :=
    fun p hp => .pi fun i => Finset.analyticAt_fun_sum _ fun m _ => .mul
      (((disc p.1 hp.1).1 l i m).comp analyticAt_fst)
      ((c.isHolomorphic_iff.1 (Q.isHolomorphic m) _ hp.2).comp analyticAt_snd)
  -- Write `y = c.point v₀`. As `S` is convex, there is a lift `β` with `β (0, v₀) = y`.
  have mem {v} (hv : v ∈ c.target) : (0, v) ∈ S := ⟨mem_ball_self pos, hv⟩
  obtain ⟨v₀, hv₀, rfl⟩ : ∃ v ∈ c.target, c.point v = y := ⟨_, c.coord_mem hy, c.point_coord hy⟩
  have convex : Convex ℝ S := (convex_ball 0 r).prod c.convex_target
  obtain ⟨β, hβ, through, lift⟩ : ∃ β, D.IsHolomorphicMap β S ∧ β (0, v₀) = c.point v₀ ∧
      ∀ p ∈ S, imageSpan (a p.1) (Q.θ (c.point p.2)) = ℂ ∙ P.θ (β p) :=
    P.isLocalEmbedding.exists_lift P.isUniformization (isOpen_ball.prod c.isOpen_target) convex
      analytic (fun p hp => (disc p.1 hp.1).2 _ ⟨_, c.point_mem hp.2, .rfl⟩) (mem hv₀)
      (p := ⟨_, c.point_mem hv₀⟩) (start _ (c.point_mem hv₀))
  -- At `t = 0` the lift and the chart have the same image and agree at `v₀`. So they are equal, by
  -- the uniqueness of lifts through a covering.
  have identity (v) (hv : v ∈ c.target) : β (0, v) = c.point v := by
    have := Subtype.preconnectedSpace c.convex_target.isPreconnected
    have continuous {f} (hf : D.IsHolomorphicMap f c.target) : Continuous hf.mapsTo.restrict :=
      hf.continuousOn.mapsToRestrict _
    have slice : D.IsHolomorphicMap (fun v => β (0, v)) c.target :=
      hβ.comp (analyticOnNhd_const.prod analyticOnNhd_id) fun _ => mem
    have same (v : c.target) : Proportional (P.θ (β (0, v))) (P.θ (c.point v)) :=
      proportional_iff_span_eq.2 ((lift _ (mem v.2)).symm.trans (start _ (c.point_mem v.2)))
    have unique := P.isUniformization.eq_of_proportional (continuous slice)
      (continuous c.isHolomorphicMap_point) same (z₀ := ⟨v₀, hv₀⟩) (Subtype.ext through)
    exact congr($unique ⟨v, hv⟩)
  -- By Cartan's argument for the self-maps `ψ t` of the bounded chart, `β` does not move `y`.
  let ψ (t : ℂ) (v) := c.coord (β (t, v))
  have holomorphic : DifferentiableOn ℂ ψ.uncurry S :=
    (c.isHolomorphic_coord.analyticOnNhd_comp hβ).differentiableOn
  have ψ_maps (t) (ht : t ∈ ball 0 r) : MapsTo (ψ t) c.target c.target :=
    fun v hv => c.coord_mem (hβ.mapsTo ⟨ht, hv⟩)
  have ψ_zero (v) (hv : v ∈ c.target) : ψ 0 v = v := by
    simp only [ψ, identity v hv, c.coord_point hv]
  have fixed : ∀ᶠ t in 𝓝 0, ψ t v₀ = v₀ := eventually_eq_of_mapsTo_isBounded c.isOpen_target
    c.isBounded_target pos holomorphic ψ_maps ψ_zero hv₀
  filter_upwards [fixed, ball_mem_nhds 0 pos] with t fixed ht
  have hp : (t, v₀) ∈ S := ⟨ht, hv₀⟩
  have β_eq : β (t, v₀) = c.point v₀ :=
    (c.point_coord (hβ.mapsTo hp)).symm.trans (congrArg c.point fixed)
  simpa only [β_eq] using lift _ hp

/-- **A linear map between two projective embeddings preserves bounded degree and height**, however
large its entries. Let `P.θ` be locally a linear projection of `Q.θ`: at each point `x` the images
of `Q.θ x` under a family `c` of matrices span the line through `P.θ x`. Let the affine cones of `Q`
and `P` be constructible by polynomials of *size* (degree and logarithmic height) `σ s`, and let
`σ s` bound the number of all coordinates. If the entries of `Q.θ y` are algebraic of
size `σ s`, then the ratios of the entries of `P.θ y` are algebraic of size `σ (s + 400)`. The
sequence `σ` grows so fast (`hσ`) that `400` steps cover the elimination of quantifiers. -/
theorem hasSmallRatios_of_local_projection (hσ : σ.Absorbs id) {c : ρ → Matrix P.κ Q.κ ℂ}
    (lies : ∀ x ∈ D.domain, imageSpan c (Q.θ x) = ℂ ∙ P.θ x)
    (cone : IsSmallConstructible (σ s) Q.cone)
    (cone' : IsSmallConstructible (σ s) P.cone)
    (card : Fintype.card P.κ + Fintype.card Q.κ ≤ σ s)
    (small : ∀ j, Q.θ y j ∈ smallPolyRoots (σ s) ∅) :
    HasRatiosIn (smallPolyRoots (σ (s + 400)) ∅) (P.θ y) := fun i j => by
  -- Replace the family by a list `a` of few matrices.
  obtain ⟨r, few, a, same⟩ := exists_imageSpan_eq_of_le_card c
  rw [← same] at lies
  replace few : r ≤ σ (s + 1) := few.trans (σ.mul_le (by omega) (by omega))
  -- Regard a vector `b` as a pair of a list `M b` and a number `b none`. Let `S` be the small set
  -- where the list maps one cone to the other, and the number is the ratio at the image of `y`.
  let M (b : Option (Fin r × P.κ × Q.κ) → ℂ) (l) : Matrix P.κ Q.κ ℂ := fun i m => b (some (l, i, m))
  let S := {b | MapsLines (M b) Q.cone P.cone ∧
    ∃ w, imageSpan (M b) (Q.θ y) = ℂ ∙ w ∧ b none = w i / w j}
  have S_small : IsSmallConstructible (σ (s + 200)) S := by
    -- An equality of spans says that each vector is a multiple of the point and that the point is
    -- a combination of the vectors. So `S` is given by a first order formula in the two cones and
    -- in polynomial equations. The tactic `corresponds` eliminates its quantifiers one at a time.
    refine .of_agree hσ (finite_smallPolyRoots finite_empty) ?_
    simp only [S, M, MapsLines, imageSpan, le_antisymm_iff (α := Submodule ℂ _), span_le,
      range_subset_iff, singleton_subset_iff, SetLike.mem_coe, mem_span_singleton,
      mem_span_range_iff_exists_fun, funext_iff, Finset.sum_apply]
    unfold mulVec dotProduct
    corresponds
  -- The list `a` and the ratio at `P.θ y` give a member `b₀` of `S`.
  let b₀ (o : Option (Fin r × P.κ × Q.κ)) := o.elim (P.θ y i / P.θ y j) fun (l, i, m) => a l i m
  have maps : MapsLines a Q.cone P.cone := by
    rintro _ ⟨x, hx, t, ht, rfl⟩
    refine ⟨P.θ x, ⟨x, hx, .rfl⟩, ?_⟩
    simp only [imageSpan, mulVec_smul, ← smul_set_range, span_smul_eq_of_isUnit _ t ht.isUnit,
      lies x hx]
  have mem : b₀ ∈ S := ⟨maps, _, lies y hy, rfl⟩
  -- It is enough that the ratio rests on each arc `b` through `b₀` over the small numbers.
  suffices b₀ none ∈ smallPolyRoots (σ (s + 200 + 8)) (smallPolyRoots (σ (s + 200)) ∅) from
    mem_smallPolyRoots_of_subset_smallPolyRoots hσ this subset_rfl
  refine mem_smallPolyRoots_of_forall_isArc (finite_smallPolyRoots finite_empty)
    (by small) fun b arc => ?_
  -- Such an arc stays in `S`, so by rigidity its lists send `Q.θ y` to the line through `P.θ y`.
  have inside : ∀ᶠ t in 𝓝 0, b t ∈ S := arc.keeps.mono fun t alike => S_small _ _ alike mem
  have fixed : ∀ᶠ t in 𝓝 0, imageSpan (M (b t)) (Q.θ y) = ℂ ∙ P.θ y :=
    P.eventually_span_mulVec_eq Q hy (a := M ∘ b)
      (arc.analyticAt.eventually_analyticAt.mono fun _ hb _ _ _ => analyticAt_pi_iff.1 hb _)
      (by simpa [arc.zero]) (inside.mono fun _ => And.left)
  -- So the number is a ratio of coordinates of a multiple `w` of `P.θ y`.
  filter_upwards [fixed, inside] with t fixed ⟨_, w, spans, (ratio : b t none = w i / w j)⟩
  have multiple : Proportional (P.θ y) w := proportional_iff_span_eq.2 (fixed.symm.trans spans)
  exact ratio.trans (multiple.div_eq i j)

end Model

end HermitianDatum

import Lib.Elimination.Size
import Lib.Complex.Holomorphic.LeftInverse
import Lib.Elimination.Ideal.ProjectiveNullstellensatz
import Lib.Projective.Cone.Segre

/-!
# Cones over parametrised subsets of projective space

This file studies the affine cone `coneOver f S` over the image of a map `f` from a set `S` of
parameters to complex projective space, given in homogeneous coordinates. The ideal of the cone is
homogeneous (`mem_vanishingIdeal_coneOver_iff`).

The map is *semiproper* at `x ≠ 0` if, near `x`, the cone already comes from a compact set of
parameters (`IsSemiproperAt`), as for a map that factors through a compact quotient. If it is also
continuous and nowhere zero, compactness shows that the cone is closed at `x`
(`IsSemiproperAt.mem_coneOver_of_mem_closure`). A *boundary* is a set of
monomials without common zero on the cone, off which the map is semiproper (`IsBoundary`). Neither
notion depends on how `S` is parametrised (`IsInducing.isSemiproperAt_comp_iff`).

A differentiable map of lines preserves the directions in which a point of projective space is
stationary (`fderiv_mem_span_of_mapsTo`); so a map through which an immersion factors is an
immersion, and so is the Segre map. At an immersion the parameter is locally an
analytic function of the image point
(`IsProjectiveImmersionAt.exists_analyticAt_local_leftInverse`). These facts are used for the
projective embeddings by theta functions and by automorphic forms.
-/

open Filter MvPolynomial Set Submodule Topology

variable {A κ : Type} {f : A → κ → ℂ} {S V : Set A} {x : κ → ℂ} {p : A}

theorem coneOver_image {B : Type} (c : B → A) (T : Set B) :
    coneOver f (c '' T) = coneOver (f ∘ c) T := by
  simp [coneOver]

theorem Proportional.mem_coneOver {y} (h : Proportional x y) (mem : x ∈ coneOver f S) :
    y ∈ coneOver f S :=
  have ⟨p, hp, above⟩ := mem
  ⟨p, hp, above.trans h⟩

theorem coneOver_mono (subset : V ⊆ S) : coneOver f V ⊆ coneOver f S :=
  fun _ ⟨p, hp, proportional⟩ => ⟨p, subset hp, proportional⟩

/-! ### The ideal of a cone -/

section Ideal

variable {F : MvPolynomial κ ℂ}

/-- A homogeneous polynomial vanishes on the cone over `f(S)` if and only if it vanishes on
`f(S)`. -/
theorem MvPolynomial.IsHomogeneous.mem_vanishingIdeal_coneOver_iff {k : ℕ}
    (hF : F.IsHomogeneous k) :
    F ∈ vanishingIdeal ℂ (coneOver f S) ↔ ∀ p ∈ S, eval (f p) F = 0 := by
  constructor
  · exact fun mem p hp => mem _ ⟨p, hp, .rfl⟩
  · rintro vanish _ ⟨p, hp, s, -, rfl⟩
    simp [hF.eval_smul, vanish p hp]

/-- A polynomial vanishes on the cone over `f(S)` if and only if all its homogeneous components
vanish on `f(S)`. -/
theorem mem_vanishingIdeal_coneOver_iff : F ∈ vanishingIdeal ℂ (coneOver f S) ↔
    ∀ k, ∀ p ∈ S, eval (f p) (homogeneousComponent k F) = 0 := by
  refine ⟨fun hF k p hp => ?_, fun components => ?_⟩
  · exact eval_homogeneousComponent_eq_zero_of_smul (fun s hs => hF _ ⟨p, hp, s, hs, rfl⟩) k
  · rw [← F.sum_homogeneousComponent]
    exact sum_mem fun k _ =>
      (homogeneousComponent_isHomogeneous k F).mem_vanishingIdeal_coneOver_iff.2 (components k)

/-- The ideal of a cone is homogeneous. -/
theorem homogeneousComponent_mem_vanishingIdeal_coneOver (hF : F ∈ vanishingIdeal ℂ (coneOver f S))
    (k : ℕ) : homogeneousComponent k F ∈ vanishingIdeal ℂ (coneOver f S) :=
  (homogeneousComponent_isHomogeneous k F).mem_vanishingIdeal_coneOver_iff.2
    (mem_vanishingIdeal_coneOver_iff.1 hF k)

/-- Let `x` be a zero of all forms of degree at most `D` that vanish on the cone. Then it is a zero
of every polynomial of degree at most `D` that vanishes there, as this is a sum of such forms. -/
theorem eval_eq_zero_of_mem_vanishingIdeal_coneOver {D : ℕ}
    (forms : ∀ G ∈ vanishingIdeal ℂ (coneOver f S), (∃ k ≤ D, G.IsHomogeneous k) → eval x G = 0)
    (hF : F ∈ vanishingIdeal ℂ (coneOver f S)) (degree : F.totalDegree ≤ D) : eval x F = 0 := by
  rw [← F.sum_homogeneousComponent, map_sum]
  exact Finset.sum_eq_zero fun k hk => forms _
    (homogeneousComponent_mem_vanishingIdeal_coneOver hF k)
    ⟨k, by grind, homogeneousComponent_isHomogeneous k F⟩

/-- A point lies in the Zariski closure of the cone over `f(S)` if and only if it is a zero of every
homogeneous polynomial that vanishes on `f(S)`. -/
theorem mem_zeroLocus_vanishingIdeal_coneOver_iff :
    x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver f S)) ↔ ∀ (k : ℕ) (F : MvPolynomial κ ℂ),
      F.IsHomogeneous k → (∀ p ∈ S, eval (f p) F = 0) → eval x F = 0 :=
  ⟨fun mem _ F hF vanish => mem F (hF.mem_vanishingIdeal_coneOver_iff.2 vanish),
    fun forms _ hF => eval_eq_zero_of_mem_vanishingIdeal_coneOver
      (fun G mem ⟨k, _, hG⟩ => forms k G hG (hG.mem_vanishingIdeal_coneOver_iff.1 mem)) hF le_rfl⟩

end Ideal

/-! ### Semiproper maps -/

section Proper

variable [TopologicalSpace A]

/-- Read `f : S → ℂ^κ` as a map to projective space. It is semiproper at the point with the
coordinates `x ≠ 0` if the points of the image near this point are images of points of one compact
part `K` of `S`. Unlike for a proper map the fibres may be noncompact, as for the map from `ℂ^g`
onto a complex torus in projective space. -/
@[mk_iff]
structure IsSemiproperAt (f : A → κ → ℂ) (S : Set A) (x : κ → ℂ) : Prop where
  point_ne_zero : x ≠ 0
  /-- If the line of `f p` passes near `x`, it is the line of `f q` for some `q ∈ K`. -/
  exists_isCompact :
    ∃ K ⊆ S, IsCompact K ∧ ∀ᶠ v in 𝓝 x, ∀ p ∈ S, v ∈ ℂ ∙ f p → f p ∈ coneOver f K

/-- Let `f` be continuous, nowhere zero and semiproper at `x`. If `x` is a limit of points of the
cone over the image, it lies in the cone. -/
theorem IsSemiproperAt.mem_coneOver_of_mem_closure (h : IsSemiproperAt f S x)
    (continuous : ContinuousOn f S) (ne : ∀ p ∈ S, f p ≠ 0) (mem : x ∈ closure (coneOver f S)) :
    x ∈ coneOver f S := by
  -- Let `v` tend to `x` in the cone, along an ultrafilter. It lies over a point `q v` of `K`.
  obtain ⟨K, subset, compact, near⟩ := h.exists_isCompact
  obtain ⟨𝒰, cone, tends⟩ := mem_closure_iff_ultrafilter.1 mem
  have over_K : ∀ᶠ v in 𝒰, v ∈ coneOver f K := by
    filter_upwards [tends near, cone] with v near ⟨p, hp, line⟩
    exact line.mem_coneOver (near p hp line.mem_span)
  obtain ⟨q, hq⟩ := over_K.choice
  obtain ⟨inside, under : ∀ᶠ v in 𝒰, Proportional (f (q v)) v⟩ := eventually_and.1 hq
  -- These points have a limit `r`, and `x` lies over it as projective space is Hausdorff.
  obtain ⟨r, hr, converges⟩ := compact.ultrafilter_le_nhds' (𝒰.map q) inside
  have limit : Tendsto q 𝒰 (𝓝[K] r) := tendsto_nhdsWithin_iff.2 ⟨converges, inside⟩
  exact ⟨r, subset hr, .of_tendsto (ne r (subset hr)) h.point_ne_zero
    ((continuous.mono subset r hr).tendsto.comp limit) tends under⟩

/-- The complement of the common zeros of monomials is Zariski open: with `x ∘ e` it contains the
`v ∘ e` for all `v` off a hypersurface that misses `x`, that of one of the monomials. -/
theorem IsOffZeroLocus.exists_eval_ne_zero {ι : Type} {𝓑 : Set (Finset ι)} (e : ι → κ)
    (off : IsOffZeroLocus 𝓑 (x ∘ e)) :
    ∃ F, eval x F ≠ 0 ∧ ∀ v : κ → ℂ, eval v F ≠ 0 → IsOffZeroLocus 𝓑 (v ∘ e) :=
  have ⟨T, hT, ne⟩ := off
  ⟨∏ i ∈ T, X (e i), by simpa [Finset.prod_eq_zero_iff] using ne,
    fun v ne => ⟨T, hT, by simpa [Finset.prod_eq_zero_iff] using ne⟩⟩

/-- The monomials `∏_{i ∈ T} x_i`, `T ∈ 𝓑`, cut out the boundary of the image of `S`. -/
@[mk_iff]
structure IsBoundary (f : A → κ → ℂ) (S : Set A) (𝓑 : Set (Finset κ)) : Prop where
  /-- The monomials have no common zero on the image. -/
  isOffZeroLocus : ∀ p ∈ S, IsOffZeroLocus 𝓑 (f p)
  /-- The map is semiproper where one of them does not vanish. -/
  isSemiproperAt : ∀ x, IsOffZeroLocus 𝓑 x → IsSemiproperAt f S x

namespace IsBoundary

variable {𝓑 : Set (Finset κ)} (h : IsBoundary f S 𝓑)
include h

/-- None of the monomials is constant. -/
theorem nonempty (T) (hT : T ∈ 𝓑) : T.Nonempty :=
  T.nonempty_iff_ne_empty.2 fun empty =>
    (h.isSemiproperAt 0 ⟨T, hT, by simp [empty]⟩).point_ne_zero rfl

/-- The cone does not meet the boundary. -/
theorem isOffZeroLocus_of_mem (hx : x ∈ coneOver f S) : IsOffZeroLocus 𝓑 x :=
  have ⟨p, hp, above⟩ := hx
  (h.isOffZeroLocus p hp).of_mem_span above.symm.mem_span

/-- A vector lies off the boundary if its coordinates are nonzero where those of a vector of the
cone are. -/
theorem isOffZeroLocus_of_forall (hx : x ∈ coneOver f S) {y : κ → ℂ}
    (ne : ∀ i, x i ≠ 0 → y i ≠ 0) : IsOffZeroLocus 𝓑 y :=
  have ⟨T, hT, off⟩ := h.isOffZeroLocus_of_mem hx
  ⟨T, hT, fun i hi => inChart_univ.2 (ne i (off i hi).1)⟩

/-- Each point of the cone lies off a hypersurface, off which the map is semiproper. -/
theorem exists_isSemiproperAt_off_hypersurface (x) (hx : x ∈ coneOver f S) :
    ∃ F, eval x F ≠ 0 ∧ ∀ v, eval v F ≠ 0 → IsSemiproperAt f S v :=
  have ⟨F, ne, off⟩ := (h.isOffZeroLocus_of_mem hx).exists_eval_ne_zero id
  ⟨F, ne, fun v hv => h.isSemiproperAt v (off v hv)⟩

end IsBoundary

namespace Topology.IsInducing

variable {B : Type} [TopologicalSpace B] {e : B → A} {T : Set B} (he : IsInducing e)
  (image : e '' T = S)
include he image

/-- **Change of the parameter.** Let `e` map `T` onto `S` and induce the topology of its source, as
a homeomorphism or the inclusion of a subspace does. Then `f ∘ e` is semiproper on `T` if and only
if `f` is semiproper on `S`. -/
theorem isSemiproperAt_comp_iff : IsSemiproperAt (f ∘ e) T x ↔ IsSemiproperAt f S x := by
  -- The compact parts of `S` are the images of the compact parts of `T`, and have the same cones.
  simp only [isSemiproperAt_iff, ← image, exists_subset_image_iff, ← he.isCompact_iff,
    forall_mem_image, coneOver_image, Function.comp_apply]

/-- The same monomials cut out the boundary after such a change of the parameter. -/
theorem isBoundary_comp_iff {𝓑} : IsBoundary (f ∘ e) T 𝓑 ↔ IsBoundary f S 𝓑 := by
  simp [isBoundary_iff, he.isSemiproperAt_comp_iff image, ← image]

end Topology.IsInducing

end Proper

/-! ### Immersions -/

section Immersion

variable [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → κ → ℂ} {w : E}

/-- The vector-valued map `g` is analytic and nonzero at `w`, and the map to projective space that
it induces has injective differential at `w`. -/
structure IsProjectiveImmersionAt (g : E → κ → ℂ) (w : E) : Prop where
  analyticAt : AnalyticAt ℂ g w
  ne_zero : g w ≠ 0
  /-- The differential sends no nonzero tangent vector into the line of `g w`. -/
  eq_zero : ∀ v, fderiv ℂ g w v ∈ ℂ ∙ g w → v = 0

/-- An analytic map is an immersion into projective space at `w` if and only if the linear map
`(a, v) ↦ a g(w) + dg(v)` has a trivial kernel. -/
theorem AnalyticAt.isProjectiveImmersionAt_iff (analytic : AnalyticAt ℂ g w) :
    IsProjectiveImmersionAt g w ↔ ∀ (a : ℂ) v, a • g w + fderiv ℂ g w v = 0 → a = 0 ∧ v = 0 := by
  constructor
  · intro immersion a v relation
    obtain rfl : v = 0 := immersion.eq_zero v <| mem_span_singleton.2
      ⟨-a, by linear_combination (norm := module) -relation⟩
    simpa [immersion.ne_zero] using relation
  · intro independent
    have ne_zero : g w ≠ 0 := fun zero => one_ne_zero (independent 1 0 (by simp [zero])).1
    refine ⟨analytic, ne_zero, fun v radial => ?_⟩
    obtain ⟨μ, radial⟩ := mem_span_singleton.1 radial
    exact (independent (-μ) v (by simp [← radial])).2

/-- **A map of lines preserves stationary directions.** For `u` near `w` let the map `Φ` send the
line of `z u` into the line of `g u`, and let it be complex differentiable and nonzero at `z w`. If
the derivative of `z` along `v` is a multiple of its value, so that it is zero in projective space,
then the same holds for `g`. -/
theorem fderiv_mem_span_of_mapsTo {ι : Type} [Fintype ι] {z : E → ι → ℂ} {v : E}
    (hz : DifferentiableAt ℂ z w) (hg : DifferentiableAt ℂ g w) {Φ : (ι → ℂ) → κ → ℂ}
    (line : ∀ᶠ u in 𝓝 w, MapsTo Φ (ℂ ∙ z u) (ℂ ∙ g u)) (hΦ : DifferentiableAt ℂ Φ (z w))
    (ne : Φ (z w) ≠ 0) (radial : fderiv ℂ z w v ∈ ℂ ∙ z w) : fderiv ℂ g w v ∈ ℂ ∙ g w := by
  -- Let `dz v = μ • z w`. Then the differential of `γ (c, u) = Φ (c • z u)` at `(1, w)` kills
  -- `(-μ, v)`.
  obtain ⟨μ, radial⟩ := mem_span_singleton.1 radial
  obtain ⟨i, hi : Φ (z w) i ≠ 0⟩ := Function.ne_iff.1 ne
  let γ (p : ℂ × E) := Φ (p.1 • z p.2)
  have hγ : HasFDerivAt γ _ (1, w) := (one_smul ℂ (z w) ▸ hΦ).hasFDerivAt.comp (1, w) <|
    hasFDerivAt_fst.fun_smul (hz.hasFDerivAt.comp (1, w) hasFDerivAt_snd)
  have hg' : HasFDerivAt (fun p : ℂ × E => g p.2) _ (1, w) :=
    hg.hasFDerivAt.comp (1, w) hasFDerivAt_snd
  -- Differentiate the relation `γ i • g = g i • γ` in this direction.
  have minors : (fun p => γ p i • g p.2) =ᶠ[𝓝 (1, w)] fun p => g p.2 i • γ p := by
    filter_upwards [line.prod_inr_nhds 1] with p line
    obtain ⟨c, eq : _ = γ p⟩ := mem_span_singleton.1 (line (mem_span_singleton.2 ⟨p.1, rfl⟩))
    simp [← eq, smul_smul, mul_comm]
  have product := ((hasFDerivAt_pi'.1 hγ i).fun_smul hg').unique
    (((hasFDerivAt_pi'.1 hg' i).fun_smul hγ).congr_of_eventuallyEq minors)
  have relation : Φ (z w) i • fderiv ℂ g w v = fderiv ℂ g w v i • Φ (z w) := by
    simpa [← radial, γ] using congr($product (-μ, v))
  rw [← smul_mem_iff _ hi, relation]
  exact smul_mem _ _ (line.self_of_nhds (mem_span_singleton_self _))

/-- **The Segre map is an immersion.** Let `f` and `g` be differentiable and nonzero at `w`. If the
derivative of their Segre product along `v` is a multiple of its value, then the same holds for `f`
and for `g`. -/
theorem fderiv_mem_span_of_segreProduct {ι : Type} [Fintype ι] {f : E → ι → ℂ} {v : E}
    (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) (f_ne : f w ≠ 0) (g_ne : g w ≠ 0)
    (radial : fderiv ℂ (fun u => segreProduct (f u) (g u)) w v ∈ ℂ ∙ segreProduct (f w) (g w)) :
    fderiv ℂ f w v ∈ ℂ ∙ f w ∧ fderiv ℂ g w v ∈ ℂ ∙ g w := by
  -- The column and the row through a nonzero entry are multiples of `f` and `g`.
  obtain ⟨⟨i, j⟩, ne⟩ := Function.ne_iff.1 (segreProduct_ne_zero.2 ⟨f_ne, g_ne⟩)
  have product : DifferentiableAt ℂ (fun u => segreProduct (f u) (g u)) w := by
    fun_prop [segreProduct]
  constructor
  · exact fderiv_mem_span_of_mapsTo product hf (Φ := (· ∘ (·, j)))
      (.of_forall fun _ _ mem => (column_and_row_mem_span mem).1 j)
      (by fun_prop) (Function.ne_iff.2 ⟨i, ne⟩) radial
  · exact fderiv_mem_span_of_mapsTo product hg (Φ := (· ∘ (i, ·)))
      (.of_forall fun _ _ mem => (column_and_row_mem_span mem).2 i)
      (by fun_prop) (Function.ne_iff.2 ⟨j, ne⟩) radial

namespace IsProjectiveImmersionAt

variable (hg : IsProjectiveImmersionAt g w)
include hg

/-- The parametrisation `(s, v) ↦ s • g v` of the cone is analytic at `(s, w)`. -/
theorem analyticAt_smul (s : ℂ) : AnalyticAt ℂ (fun z : ℂ × E => z.1 • g z.2) (s, w) :=
  analyticAt_fst.smul (hg.analyticAt.comp_of_eq analyticAt_snd rfl)

/-- The parametrisation `(s, v) ↦ s • g v` of the cone has injective differential at `(s, w)` for
`s ≠ 0`. -/
theorem injective_fderiv_smul {s : ℂ} (hs : s ≠ 0) :
    Function.Injective (fderiv ℂ (fun z : ℂ × E => z.1 • g z.2) (s, w)) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨a, v⟩ zero => ?_
  have snd : HasFDerivAt (fun z : ℂ × E => g z.2) _ (s, w) :=
    hg.analyticAt.differentiableAt.hasFDerivAt.comp (s, w) hasFDerivAt_snd
  replace zero : a • g w + fderiv ℂ g w (s • v) = 0 := by
    simpa [(hasFDerivAt_fst.fun_smul snd).fderiv, add_comm] using zero
  simpa [hs] using hg.analyticAt.isProjectiveImmersionAt_iff.1 hg a _ zero

/-- **Immersions pass back along a map of lines.** Let `Φ` fix the origin and send the line of `z u`
into the line of the projective immersion `g u`, for `u` near `w`. If `z` is analytic at `w` and `Φ`
is complex differentiable and nonzero at `z w`, then `z` is a projective immersion at `w`. -/
theorem of_mapsTo_span {ι : Type} [Fintype ι] {z : E → ι → ℂ} (hz : AnalyticAt ℂ z w)
    {Φ : (ι → ℂ) → κ → ℂ} (origin : Φ 0 = 0)
    (line : ∀ᶠ u in 𝓝 w, MapsTo Φ (ℂ ∙ z u) (ℂ ∙ g u)) (hΦ : DifferentiableAt ℂ Φ (z w))
    (ne_zero : Φ (z w) ≠ 0) : IsProjectiveImmersionAt z w :=
  ⟨hz, fun zero => ne_zero (by rwa [zero]), fun v => hg.eq_zero v ∘
    fderiv_mem_span_of_mapsTo hz.differentiableAt hg.analyticAt.differentiableAt line hΦ ne_zero⟩

/-- **Immersions with more coordinates.** An analytic map `z` is a projective immersion at `w` if
some of its coordinates `z ∘ j` are not all zero at `w` and are, near `w`, a multiple of a
projective immersion `g`. -/
theorem of_refines {ι : Type} [Fintype ι] {z : E → ι → ℂ} (hz : AnalyticAt ℂ z w) (j : κ → ι)
    (ne_zero : z w ∘ j ≠ 0) (multiple : ∀ᶠ u in 𝓝 w, z u ∘ j ∈ ℂ ∙ g u) :
    IsProjectiveImmersionAt z w :=
  hg.of_mapsTo_span hz rfl (multiple.mono fun _ => mapsTo_comp_span) (by fun_prop) ne_zero

variable [FiniteDimensional ℂ E]

/-- If there are `dim E + 1` coordinates, the vectors `s • g v` with `(s, v)` near `(t, w)` fill a
neighbourhood of `t • g w`, for `t ≠ 0`. -/
theorem map_smul_nhds (card : Module.finrank ℂ E + 1 = Fintype.card κ) {t : ℂ} (ht : t ≠ 0) :
    map (fun z : ℂ × E => z.1 • g z.2) (𝓝 (t, w)) = 𝓝 (t • g w) :=
  (hg.analyticAt_smul t).map_nhds_eq_of_injective (hg.injective_fderiv_smul ht)
    (by simp [← card, add_comm])

/-- **Local inverse of a projective immersion.** There is a map `ψ` on projective space, analytic at
every nonzero multiple of `g w`, that sends the nonzero multiples of `g v` to `v` for all `v` near
`w`. -/
theorem exists_analyticAt_local_leftInverse : ∃ ψ : (κ → ℂ) → E,
    (∀ x y, Proportional x y → ψ x = ψ y) ∧ (∀ x, Proportional (g w) x → AnalyticAt ℂ ψ x) ∧
      ∀ᶠ v in 𝓝 w, ∀ x, Proportional (g v) x → ψ x = v := by
  -- In an affine chart `x i ≠ 0` the map `g` has injective differential, so a left inverse `Ψ`.
  obtain ⟨i, hi⟩ : ∃ i, g w i ≠ 0 := Function.ne_iff.1 hg.ne_zero
  let chart (x : κ → ℂ) := (x i)⁻¹ • x
  have congr {x y} (h : Proportional x y) : chart y = chart x := by
    obtain ⟨s, hs, rfl⟩ := h
    simp [chart, smul_smul, hs]
  have analytic {x : κ → ℂ} (ne : x i ≠ 0) : AnalyticAt ℂ chart x :=
    have entry : AnalyticAt ℂ (· i) x := analyticAt_pi_iff.1 analyticAt_id i
    (entry.inv ne).smul analyticAt_id
  have immersion : IsProjectiveImmersionAt (chart ∘ g) w :=
    hg.of_refines ((analytic hi).comp hg.analyticAt) id (by simp [chart, hi, hg.ne_zero])
      (.of_forall fun _ => mem_span_singleton.2 ⟨_, rfl⟩)
  obtain ⟨Ψ, hΨ, inverse⟩ := immersion.analyticAt.exists_leftInverse <|
    (injective_iff_map_eq_zero _).2 fun v zero => immersion.eq_zero v (by simp [zero])
  exact ⟨Ψ ∘ chart, fun _ _ h => congrArg Ψ (congr h).symm,
    fun _ h => hΨ.comp_of_eq (analytic (h.apply_ne_zero hi)) (congr h),
    inverse.mono fun _ eq _ h => (congrArg Ψ (congr h)).trans eq⟩

/-- **Local coordinates on the cone.** Let the immersion `g` go to a projective space of the same
dimension. Then each vector `x` near `g w` is a multiple `χ x • g (ψ x)`, where `χ` and `ψ` are
analytic. The map `ψ` inverts `g` near `w`, and `ψ x` depends only on the line of `x`. -/
theorem exists_analyticAt_eq_smul (card : Module.finrank ℂ E + 1 = Fintype.card κ) :
    ∃ ψ χ, (∀ x y, Proportional x y → ψ x = ψ y) ∧ ψ ∘ g =ᶠ[𝓝 w] id ∧ AnalyticAt ℂ ψ (g w) ∧
      AnalyticAt ℂ χ (g w) ∧ ∀ᶠ x in 𝓝 (g w), x = (χ x : ℂ) • g (ψ x) := by
  -- The parametrisation `(a, v) ↦ a • g v` has a left inverse `Ψ`. Let `χ` be its first component.
  obtain ⟨ψ, congr, analytic, inverse⟩ := hg.exists_analyticAt_local_leftInverse
  obtain ⟨Ψ, hΨ, left⟩ :=
    (hg.analyticAt_smul 1).exists_leftInverse (hg.injective_fderiv_smul one_ne_zero)
  refine ⟨ψ, Prod.fst ∘ Ψ, congr, inverse.mono fun _ eq => eq _ .rfl, analytic _ .rfl,
    analyticAt_fst.comp (by simpa using hΨ), ?_⟩
  -- Each `x` near `g w` is `a • g v` with `(a, v)` near `(1, w)`, and then `χ x = a`, `ψ x = v`.
  rw [← one_smul ℂ (g w), ← hg.map_smul_nhds card one_ne_zero, eventually_map]
  filter_upwards [left, (eventually_ne_nhds one_ne_zero).prod_nhds inverse]
    with ⟨a, v⟩ left ⟨ne, inverse⟩
  rw [Function.comp_apply, left, inverse _ (.smul .rfl ne)]

end IsProjectiveImmersionAt

end Immersion

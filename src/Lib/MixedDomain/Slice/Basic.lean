import Lib.MixedDomain.Graded
import Lib.LinearAlgebra.Rank.Basic

/-!
# Weakly special subdomains of a mixed domain

This file gives the equations of a weakly special subdomain. Let `M` be a mixed Shimura
datum with Lie algebra `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W` and domain `X × V_ℝ × W_ℂ`, and let `U` be a
rational subalgebra of `P`. Its graded pieces in `𝔢`, `V` and `W` are its pure, abelian and toric
parts. The slice of `U` through `p` is the set of points whose Hodge cocharacter differs from that
of `p`, written `p.μ`, by an element of `U_ℂ`. It is weakly special if `p.μ` normalises `U_ℂ`
(`IsNormalizedBy`). The first properties (monotonicity, intersections, closedness) do not need this.

A weakly special slice lies over the slice in `X` of the pure part, and in each fibre it is given by
linear equations, one for the abelian and one for the toric part (`IsNormalizedBy.mem_slice_iff`).
The equations follow by translating `p` to the origin of its fibre, where the part of `U_ℂ` in
`(𝔢 ⊕ V ⊕ W)_ℂ` becomes the direct sum of these three pieces. The other files of
`Lib.MixedDomain.Slice` and the charts of `Lib.MixedDomain.Analytic` build on this.

Reference: Gao, Towards the André–Oort conjecture for mixed Shimura varieties, 2017, Rem. 5.3, Prop.
7.2, (4.1), (4.2).
-/

open Matrix Complex Module Cocharacter

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {U V : LieSubalgebra ℚ (M.LieAlg ℚ)} {p q : M.Point}

/-! ### First properties -/

theorem self_mem_slice (hp : p ∈ M.domain) : p ∈ slice U p :=
  ⟨hp, by simp⟩

theorem slice_subset_domain : slice U p ⊆ M.domain := fun _ hq => hq.1

theorem slice_mono (le : U ≤ V) : slice U p ⊆ slice V p :=
  fun _ ⟨hq, sub_mem⟩ ↦ ⟨hq, Submodule.piBaseChange_mono le sub_mem⟩

theorem specialSubdomain_mono (le : U ≤ V) : specialSubdomain U ⊆ specialSubdomain V :=
  fun _ ⟨hq, μ_mem⟩ ↦ ⟨hq, Submodule.piBaseChange_mono le μ_mem⟩

/-- The slice of `U` through a point of the special subdomain of `U` is that subdomain. -/
theorem slice_eq_specialSubdomain (hp : p ∈ specialSubdomain U) :
    slice U p = specialSubdomain U := by
  ext q
  exact and_congr_right fun _ ↦ Submodule.sub_mem_iff_left _ hp.2

@[simp] theorem specialSubdomain_top :
    specialSubdomain (⊤ : LieSubalgebra ℚ (M.LieAlg ℚ)) = M.domain := by
  simp [specialSubdomain, domain]

@[simp] theorem slice_top : slice ⊤ p = M.domain := by
  simp [sliceOf, domain]

theorem specialSubdomain_inf :
    specialSubdomain (U ⊓ V) = specialSubdomain U ∩ specialSubdomain V := by
  simp only [specialSubdomain, complexSpan_inf, Submodule.mem_inf, Set.sep_and]

theorem slice_inf : slice (U ⊓ V) p = slice U p ∩ slice V p := by
  simp only [sliceOf, complexSpan_inf, Submodule.mem_inf, Set.sep_and]

theorem isClosed_domain : IsClosed M.domain :=
  M.pure.isClosed_domain.preimage continuous_fst

theorem isClosed_slice : IsClosed (slice U p) :=
  isClosed_domain.inter
    (U.complexSpan.isClosed_of_finiteDimensional.preimage
      (Point.continuous_μ.sub continuous_const))

theorem slice_bot (hp : p ∈ M.domain) : slice ⊥ p = {p} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨self_mem_slice hp, fun q hq => Point.μ_injective ?_⟩
  simpa [sub_eq_zero] using hq.2

/-! ### Equations -/

/-- Let `q = (y, v, s)`, let `B` be an abelian subspace at `y`, with brackets in `L`. The
components in `V` and `W` of the Hodge cocharacter of `q` lie in `B_ℂ` and `L_ℂ` if and only if
`v ∈ B_ℝ` and `s ∈ L_ℂ`. -/
theorem IsAbelianSubspace.μ_mem_iff {B} {L : Submodule ℚ (β → ℚ)}
    (stable : M.IsAbelianSubspace q.y B) (pairs : Submodule.map₂ (M.pairing ℚ) B B ≤ L) :
    q.μ.v ∈ B.complexSpan ∧ q.μ.s ∈ L.complexSpan ↔ q.v ∈ B.realSpan ∧ q.s ∈ L.complexSpan := by
  -- The component in `W` is `s + i ψ(v, ρ(y) v) / 2`.
  have central (hv : q.v ∈ B.realSpan) :
      ofReal ∘ M.pairing ℝ q.v (M.rep ℝ q.y *ᵥ q.v) ∈ L.complexSpan :=
    Submodule.ofReal_mem_piBaseChange_iff.2
      (pairing_mem_piBaseChange pairs hv (stable.mulVec_mem _ hv))
  rw [stable.v_μ_mem_iff]
  exact and_congr_right fun hv => Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ (central hv))

/-- **The equations of a slice.** Let `p` normalise `U`. A point `q` lies on the slice of `U`
through `p` if and only if `q.y` lies on the slice of the pure part through `p.y`, `q.v - p.v` lies
in the real span of the abelian part, and `q.s - p.s - ψ(p.v, q.v) / 2` lies in the complex span of
the toric part. -/
theorem IsNormalizedBy.mem_slice_iff (hU : IsNormalizedBy U p) :
    q ∈ slice U p ↔ q.y ∈ M.pure.slice (PolarizedMixedDatum.purePart U) p.y ∧
      q.v - p.v ∈ (abelianPart U).realSpan ∧
      q.s - p.s - (1 / 2 : ℂ) • ofReal ∘ M.pairing ℝ p.v q.v ∈ (toricPart U).complexSpan := by
  -- Undo the translation `τ` by `(p.v, p.s)`. Then the part of `U_ℂ` without `w` becomes the sum
  -- of the three parts, and `p` becomes `(p.y, 0, 0)`. So membership can be read off the
  -- components of the cocharacter.
  let τ (r : M.Point) := r.translate p.v p.s
  have normal : p.deligneGrading ∈ U.normalizer.complexSpan :=
    deligneGrading_mem_complexSpan (isNormalizedBy_iff_mem_specialSubdomain_normalizer.1 hU)
  have components (r : M.Point) : τ r ∈ slice U p ↔
      r.y ∈ M.pure.slice (PolarizedMixedDatum.purePart U) p.y ∧
      r.μ.v ∈ (abelianPart U).complexSpan ∧ r.μ.s ∈ (toricPart U).complexSpan := by
    -- `μ₀` is the cocharacter of `(p.y, 0, 0)`.
    let μ₀ : M.LieAlg ℂ := .mk (-1 / 2) (-I • ofReal ∘ p.y) 0 0
    have translate : (τ r).μ - p.μ = M.expAd (ofReal ∘ p.v) p.s (r.μ - μ₀) := by
      rw [Point.μ_translate, p.μ_eq_expAd, map_sub]
    rw [slice, sliceOf, Set.mem_sep_iff, translate,
      expAd_mem_iff normal (by simp [μ₀]), ← and_assoc]
    exact and_congr (and_congr_right' HermitianDatum.hodgeCocharacter_sub_mem_iff) (by simp [μ₀])
  -- Write `q = τ r`. The abelian part is an abelian subspace at `r.y`, if `τ (r.y, 0, 0)` lies on
  -- the slice.
  obtain ⟨r, rfl⟩ : ∃ r, τ r = q :=
    ⟨q.translate (-p.v) (-p.s), by ext1 <;> simp [τ, Point.translate, add_assoc]⟩
  have stable (hy : r.y ∈ M.pure.slice (PolarizedMixedDatum.purePart U) p.y) :
      M.IsAbelianSubspace r.y (abelianPart U) := by
    have origin : IsNormalizedBy U (τ (.mk r.y 0 0)) :=
      hU.of_mem_slice ((components _).2 ⟨hy, by simp [Point.μ]⟩)
    simpa [τ, Point.translate] using origin.isAbelianSubspace_abelianPart
  -- The right side reads `q.y`, `q.v - p.v` and the last difference as `r.y`, `r.v` and `r.s`.
  suffices τ r ∈ slice U p ↔ r.y ∈ M.pure.slice (PolarizedMixedDatum.purePart U) p.y ∧
      r.v ∈ (abelianPart U).realSpan ∧ r.s ∈ (toricPart U).complexSpan by
    simpa [τ, Point.translate, add_assoc]
  rw [components]
  exact and_congr_right fun hy => (stable hy).μ_mem_iff map₂_pairing_le_toricPart

/-- The special subdomain of `U` has the equations of the slice of `U` through any of its points. -/
theorem mem_specialSubdomain_iff_of_mem (hp : p ∈ specialSubdomain U) :
    q ∈ specialSubdomain U ↔ q.y ∈ M.pure.slice (purePart U) p.y ∧
      q.v - p.v ∈ (abelianPart U).realSpan ∧
      q.s - p.s - (1 / 2 : ℂ) • ofReal ∘ M.pairing ℝ p.v q.v ∈ (toricPart U).complexSpan := by
  rw [← slice_eq_specialSubdomain hp, (isNormalizedBy_of_mem_specialSubdomain hp).mem_slice_iff]

/-- If `p` normalises `U`, every point of the slice of the pure part of `U` through `p.y` lies below
a point of the slice of `U` through `p`. -/
theorem IsNormalizedBy.surjOn_y_slice (hU : IsNormalizedBy U p) :
    Set.SurjOn Point.y (slice U p) (M.pure.slice (PolarizedMixedDatum.purePart U) p.y) :=
  fun y hy => ⟨.mk y p.v p.s, by simp [hU.mem_slice_iff, hy], rfl⟩

end PolarizedMixedDatum

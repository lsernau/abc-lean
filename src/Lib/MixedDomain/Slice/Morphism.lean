import Lib.LinearAlgebra.Rank.Basic
import Lib.MixedDomain.Slice.Special

/-!
# Weakly special subdomains under morphisms

This file proves a dimension formula for weakly special subdomains under a morphism. Let
`φ : M → M'` be a morphism of mixed Shimura data and `U` a rational subalgebra of the Lie algebra of
`M`. If a point `p` normalises `U` (its Hodge cocharacter normalises `U_ℂ`), the slice of `U`
through `p` (`slice`) is a weakly special subdomain, of complex dimension `sliceDim U`. Its image
lies in a slice of `φ U`. On the special subdomain of `U` the fibres of `φ` are slices of
`U ∩ ker φ`.

The dimensions of the slices of `φ U` and of the fibres (`Hom.fibreDim`) add up to that of the slice
(`IsNormalizedBy.sliceDim_map_add_fibreDim`), by rank–nullity on the tangent space. From this
follow comparisons of `d(p)` and `d(φ p)`, where `d` (`specialDim`) is the dimension of the least
special subdomain through a point. `Lib.MixedDomain.Model.Projection` and
`New.Mixed.Descent.Basic` build on this file.
-/

open Matrix Module Complex Cocharacter

noncomputable section

namespace PolarizedMixedDatum

variable {n n' : ℕ} {α α' β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M : PolarizedMixedDatum n α β}
  {M' : PolarizedMixedDatum n' α' β'} {U : LieSubalgebra ℚ (M.LieAlg ℚ)}
  {U' : LieSubalgebra ℚ (M'.LieAlg ℚ)} {p q : M.Point}

/-- As a subalgebra, the kernel of a morphism is the preimage of zero. -/
theorem Hom.coe_ker (φ : M.Hom M') :
    φ.lie.ker = (⊥ : LieSubalgebra ℚ (M'.LieAlg ℚ)).comap φ.lie := rfl

/-- The fibres of `φ` on the special subdomain of `U` are the slices of `U ∩ ker φ`. -/
theorem Hom.mem_slice_inf_ker_iff (φ : M.Hom M') (hp : p ∈ specialSubdomain U) :
    q ∈ slice (U ⊓ φ.lie.ker) p ↔ q ∈ specialSubdomain U ∧ φ q = φ p := by
  simpa [coe_ker, slice_inf, slice_eq_specialSubdomain hp, slice_comap, slice_bot (φ.mapsTo hp.1)]
    using fun mem _ => mem.1

/-- A morphism maps the slice of `U` into the slice of the image of `U`. -/
theorem Hom.mapsTo_slice (φ : M.Hom M') : Set.MapsTo φ (slice U p) (slice (U.map φ.lie) (φ p)) :=
  fun _ hq => (φ.slice_comap.le (slice_mono (LieSubalgebra.map_le_iff_le_comap.1 le_rfl) hq)).2

/-- A morphism maps the normaliser of `U` into the normaliser of the image of `U`. -/
theorem Hom.map_normalizer_le (φ : M.Hom M') :
    U.normalizer.map φ.lie ≤ (U.map φ.lie).normalizer := by
  simp only [IsConcreteLE.le_iff, LieSubalgebra.mem_normalizer_iff]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨z, hz, rfl⟩
  exact ⟨_, (LieSubalgebra.mem_normalizer_iff ..).1 ha z hz, φ.lie.map_lie a z⟩

/-- If `p` normalises `U`, then `φ p` normalises `φ U`. -/
theorem IsNormalizedBy.map (hU : IsNormalizedBy U p) (φ : M.Hom M') :
    IsNormalizedBy (U.map φ.lie) (φ p) := by
  rw [isNormalizedBy_iff_mem_specialSubdomain_normalizer] at hU ⊢
  exact specialSubdomain_mono φ.map_normalizer_le (φ.mapsTo_specialSubdomain hU)

/-- If `p` lies in the domain and `φ p` normalises `U'`, then `p` normalises `φ⁻¹ U'`. -/
theorem IsNormalizedBy.comap {φ : M.Hom M'} (hU : IsNormalizedBy U' (φ p)) (hp : p ∈ M.domain) :
    IsNormalizedBy (U'.comap φ.lie) p where
  mem := hp
  isSubalgebra := isSubalgebra_complexSpan
  lie_mem := by
    rw [φ.complexSpan_comap]
    intro a ha
    simpa [φ.μ_toFun p] using hU.lie_mem _ ha

/-- If `p` normalises `U`, it normalises `U ∩ ker φ`. -/
theorem IsNormalizedBy.inf_ker (hU : IsNormalizedBy U p) (φ : M.Hom M') :
    IsNormalizedBy (U ⊓ φ.lie.ker) p :=
  hU.inf ((isNormalizedBy_bot (φ.mapsTo hU.mem)).comap hU.mem)

/-! ### Dimensions -/

/-- The dimension of the fibres of `φ` on the weakly special subdomains in the direction of `U`, in
particular on the special subdomain of `U`. The fibres are slices of `U ∩ ker φ`. -/
def Hom.fibreDim (φ : M.Hom M') (U : LieSubalgebra ℚ (M.LieAlg ℚ)) : ℕ := sliceDim (U ⊓ φ.lie.ker)

theorem Hom.fibreDim_mono (φ : M.Hom M') {G} (le : G ≤ U) : φ.fibreDim G ≤ φ.fibreDim U :=
  sliceDim_mono (inf_le_inf_right _ le)

/-- **Dimensions of image and fibre.** If `p` normalises `U`, the dimension of the slices of `U` is
that of the slices of `φ U` plus that of the fibres of `φ` on them. -/
theorem IsNormalizedBy.sliceDim_map_add_fibreDim (hU : IsNormalizedBy U p) (φ : M.Hom M') :
    sliceDim (U.map φ.lie) + φ.fibreDim U = sliceDim U := by
  -- The dimensions count the tangent vectors in `φ U_ℂ` at `φ p`, and in `U_ℂ ∩ ker φ` and `U_ℂ` at
  -- `p`. Apply rank and nullity for tangent vectors.
  have intertwines (a) : φ.complex ⁅p.μ, a⁆ = ⁅(φ p).μ, φ.complex a⁆ := by simp [φ.μ_toFun]
  have kernel : (U ⊓ φ.lie.ker).complexSpan = U.complexSpan ⊓ φ.complex.toLinearMap.ker := by
    rw [complexSpan_inf, φ.coe_ker, φ.complexSpan_comap, complexSpan_bot, Submodule.comap_bot]
  rw [Hom.fibreDim, (hU.map φ).sliceDim_eq, (hU.inf_ker φ).sliceDim_eq, hU.sliceDim_eq,
    φ.complexSpan_map, kernel]
  exact (Point.isShort hU.mem).finrank_map_inf_tangent_add (fun a _ => intertwines a) hU.lie_mem

/-- Let `p` normalise `G ⊆ U` and let `φ` map `G` into `U'`. The dimension of the slices of `G`
is at most that of the slices of `U'` plus that of the fibres of `φ` on the slices of `U`. -/
theorem IsNormalizedBy.sliceDim_le_add {G} (hG : IsNormalizedBy G p) (φ : M.Hom M') (le : G ≤ U)
    (maps : G.map φ.lie ≤ U') :
    sliceDim G ≤ sliceDim U' + φ.fibreDim U := by
  grw [← hG.sliceDim_map_add_fibreDim φ, sliceDim_mono maps, φ.fibreDim_mono le]

namespace Hom

variable (φ : M.Hom M')

/-- `d(p)` is `d(φ p)` plus the dimension of the fibre of `φ` on the least special subdomain through
`p`. -/
theorem specialDim_add_fibreDim_mumfordTateAlgebra (hp : p ∈ M.domain) :
    specialDim (φ p) + φ.fibreDim (mumfordTateAlgebra p) = specialDim p := by
  rw [specialDim, φ.mumfordTateAlgebra_apply]
  exact (isNormalizedBy_mumfordTateAlgebra hp).sliceDim_map_add_fibreDim φ

/-- At each point `p` of a special subdomain `X_U`, the special closure of `φ p` has dimension at
most that of the image of `X_U`, which is `dim X_U` less the dimension of a fibre of `φ`. -/
theorem specialDim_add_fibreDim_le (hp : p ∈ specialSubdomain U) :
    specialDim (φ p) + φ.fibreDim U ≤ sliceDim U := by
  grw [← (isNormalizedBy_of_mem_specialSubdomain hp).sliceDim_map_add_fibreDim φ,
    ← sliceDim_mono (mumfordTateAlgebra_le (φ.mapsTo_specialSubdomain hp)), specialDim]

/-- **A correspondence does not raise the codimension in the special closure.** Let `p` lie on the
special subdomain of `U`, and let `φ`, `ψ` be morphisms, in use the projections of a product. Let
the slice `S` of `N` through `ψ p` be weakly special and lie in the least special subdomain through
`ψ p` (`IsSliceInClosure`). Carry `N` over to `N' = φ (U ∩ ψ⁻¹ N)`, and let `S'` be the slice
through `φ p` of the part of `N'` in the Mumford–Tate algebra of `φ p`. Then
`d(φ p) - dim S' ≤ d(ψ p) - dim S`, where `d` is the dimension of the least special subdomain. -/
theorem specialDim_add_sliceDim_le {m γ δ} [Fintype γ] [DecidableEq γ] [Fintype δ]
    [DecidableEq δ] {M'' : PolarizedMixedDatum m γ δ} (ψ : M.Hom M'') (hp : p ∈ specialSubdomain U)
    {N} (inside : IsSliceInClosure N (ψ p)) :
    specialDim (φ p) + sliceDim N ≤
      specialDim (ψ p) + sliceDim (mumfordTateAlgebra (φ p) ⊓ (U ⊓ N.comap ψ.lie).map φ.lie) := by
  -- Compare rank and nullity of the two maps on `mt p` and on its part `G` over `N`.
  obtain ⟨hN, subset⟩ := inside
  set N' := mumfordTateAlgebra (φ p) ⊓ (U ⊓ N.comap ψ.lie).map φ.lie
  let G := mumfordTateAlgebra p ⊓ N.comap ψ.lie
  have stable : IsNormalizedBy G p := (isNormalizedBy_mumfordTateAlgebra hp.1).inf (hN.comap hp.1)
  have φ_le : G.map φ.lie ≤ N' := by
    rintro _ ⟨a, ⟨ha, in_N⟩, rfl⟩
    exact ⟨φ.mumfordTateAlgebra_apply.ge ⟨a, ha, rfl⟩, a, ⟨mumfordTateAlgebra_le hp ha, in_N⟩, rfl⟩
  have ψ_eq : G.map ψ.lie = mumfordTateAlgebra (ψ p) ⊓ N := by
    rw [ψ.mumfordTateAlgebra_apply]
    exact LieSubalgebra.toSubmodule_injective Submodule.map_inf_eq_map_inf_comap.symm
  have kernel : ψ.fibreDim G = ψ.fibreDim (mumfordTateAlgebra p) := by
    rw [fibreDim, fibreDim, inf_assoc, coe_ker,
      inf_eq_right.2 (LieSubalgebra.gc_map_comap.monotone_u bot_le)]
  -- The slice of `N` keeps its dimension when `N` is cut with `mt (ψ p)`.
  have keeps : sliceDim N ≤ sliceDim (mumfordTateAlgebra (ψ p) ⊓ N) :=
    (hN.slice_subset_specialSubdomain_iff (mem_specialSubdomain_mumfordTateAlgebra hN.mem)).1 subset
  have on_G := calc sliceDim N + ψ.fibreDim (mumfordTateAlgebra p)
    _ ≤ sliceDim (G.map ψ.lie) + ψ.fibreDim G := by grw [keeps, ψ_eq, kernel]
    _ = sliceDim G := stable.sliceDim_map_add_fibreDim ψ
    _ ≤ sliceDim N' + φ.fibreDim (mumfordTateAlgebra p) :=
      stable.sliceDim_le_add φ inf_le_left φ_le
  -- On `mt p` the fibres of `φ` and `ψ` have the dimensions `d(p) - d(φ p)` and `d(p) - d(ψ p)`.
  linarith [φ.specialDim_add_fibreDim_mumfordTateAlgebra hp.1,
    ψ.specialDim_add_fibreDim_mumfordTateAlgebra hp.1]

/-- For `p` in the special subdomain of `U`, the fibres of `φ` on it have dimension zero if and only
if `p` is its only point with the image `φ p`. -/
theorem fibreDim_eq_zero_iff (hp : p ∈ specialSubdomain U) :
    φ.fibreDim U = 0 ↔ ∀ q ∈ specialSubdomain U, φ q = φ p → q = p := by
  simp [fibreDim, ((isNormalizedBy_of_mem_specialSubdomain hp).inf_ker φ).sliceDim_eq_zero_iff,
    Set.eq_singleton_iff_unique_mem, φ.mem_slice_inf_ker_iff hp, hp]

end Hom

end PolarizedMixedDatum

import Lib.GradedDatum.Leaf
import Lib.Hermitian.SymmetricSpace.HodgeBound
import Lib.Lie.ShortGrading.Basic

/-!
# The Harish-Chandra chart of the domain of a graded Shimura datum

This file maps the domain of a graded Shimura datum `D`, with Lie algebra `P`, injectively to its
tangent space at the base point. A point `μ` of the domain is an element of `P_ℂ` such that `ad μ`
is semisimple with eigenvalues among `-1, 0, 1` (`isShort`). The eigenspace for `-1` is the *tangent
space* at `μ`, and the sum of the other two is the step `F⁰` of the *Hodge filtration* of `μ`.

The tangent space at any point is a complement of `F⁰` at any other (`isTransversal`). So there is a
unique tangent vector `Z = harishChandraCoord D.basePoint μ` at the base point, the *Harish-Chandra
coordinate* of `μ`, such that `exp (ad Z)` carries `F⁰` of the base point to `F⁰` of `μ`. It
determines `μ` (`injOn_harishChandraCoord`), and it is bounded on the points in the reductive part
`P₀` of `P` (`exists_isCompact_harishChandraCoord_mem`). Each fact is pulled back along an
`Embedding` of `D` into a mixed datum in explicit coordinates, the *ambient datum*. Weakly
special sets, the traces of cosets of subalgebras, map onto slices of the ambient domain
(`IsWeaklySpecial.exists_image_eq`), and every point lies in a least special subvariety
(`Embedding.exists_isSpecialHull`).
`Lib.GradedDatum.Frame` uses the chart to take determinants of cotangent frames.

Reference: Pink, *Arithmetical compactification of mixed Shimura varieties*, 1990, 1.7; Gao,
*Towards the André-Oort conjecture for mixed Shimura varieties*, 2017, Prop. 4.1.
-/

open Matrix Complex Set
open Cocharacter (tangent filtrationZero mem_tangent_iff harishChandraCoord)

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} (D : GradedShimuraDatum n)

/-- The matrix of the projection of `P_ℂ` onto the tangent space at the base point, along the step
`F⁰` of the Hodge filtration of `μ` (`mulVecLin_chartProj`). The Hodge projection
`D.hodgeProj μ` is along the same space but onto the tangent space at `μ`. A fixed image lets one
compare covectors at `μ` with covectors at the base point. -/
def chartProj (μ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  D.hodgeProj (D.basePoint + harishChandraCoord D.basePoint μ)

/-- The *pure locus*: the points `-i J - w / 2` of the domain, those that lie in the part `P₀` of
degree zero. It is a copy of the hermitian symmetric domain of `P₀`. -/
abbrev pureLocus : Set (Fin n → ℂ) := D.domain ∩ D.gradedPiece ℂ 0

variable {D} {μ ν Z : Fin n → ℂ}

/-! ### Transversality -/

/-- For `μ` in the domain, `ad μ` is semisimple with eigenvalues among `-1, 0, 1`. -/
theorem isShort (hμ : μ ∈ D.domain) : Cocharacter.IsShort μ := by
  obtain ⟨e⟩ := D.nonempty_embedding
  intro (x : Fin n → ℂ)
  change ⁅μ, ⁅μ, ⁅μ, x⁆⁆⁆ = ⁅μ, x⁆
  -- The identity holds for the images, from which the brackets with `μ` are mapped back.
  have back (y) : e.mapBack ℂ (e.hom ℂ ⁅μ, y⁆) = ⁅μ, y⁆ :=
    e.mapBack_hom_lie (e.kernel_mulVec_of_mem_domain hμ) y
  have image : e.hom ℂ ⁅μ, ⁅μ, ⁅μ, x⁆⁆⁆ = e.hom ℂ ⁅μ, x⁆ := by
    simpa only [e.hom_lie hμ] using PolarizedMixedDatum.Point.isShort (e.mapsTo hμ) (e.hom ℂ x)
  rw [← back, image, back]

/-- The part of degree two is tangent at every point. -/
theorem gradedPiece_two_le_tangent (hμ : μ ∈ D.domain) : D.gradedPiece ℂ 2 ≤ tangent μ :=
  fun s hs => by
    rw [mem_tangent_iff, ← lie_skew,
      lie_eq_left_of_mem_gradedPiece_two (domain_subset_periodPoints hμ) hs]

/-- On the tangent space at `μ`, the map back `e.mapBack` is a left inverse of the embedding. -/
theorem Embedding.mapBack_hom_of_tangent (e : D.Embedding) (hμ : μ ∈ D.domain)
    (hZ : Z ∈ tangent μ) : e.mapBack ℂ (e.hom ℂ Z) = Z := by
  simpa [mem_tangent_iff.1 hZ] using e.mapBack_hom_lie (e.kernel_mulVec_of_mem_domain hμ) Z

/-- Any two points of the domain are transversal: the tangent space at each meets `F⁰` of the other
only in zero. -/
theorem isTransversal (hμ : μ ∈ D.domain) (hν : ν ∈ D.domain) :
    Cocharacter.IsTransversal μ ν := by
  obtain ⟨e⟩ := D.nonempty_embedding
  have disjoint {μ ν} (hμ : μ ∈ D.domain) (hν : ν ∈ D.domain) :
      Disjoint (tangent μ) (filtrationZero ν) := by
    refine Submodule.disjoint_def.2 fun Z tangent filtration ↦ ?_
    have image_eq : e.hom ℂ Z = 0 := Submodule.disjoint_def.1
      (PolarizedMixedDatum.Point.disjoint_tangent_filtrationZero (e.mapsTo hμ) (e.mapsTo hν)) _
      (Cocharacter.map_mem_tangent (e.hom_lie hμ) tangent)
      (Cocharacter.map_mem_filtrationZero (e.hom_lie hν) filtration)
    simpa [image_eq] using! (e.mapBack_hom_of_tangent hμ tangent).symm
  exact ⟨isShort hμ, isShort hν, disjoint hμ hν, disjoint hν hμ⟩

/-! ### The projections onto the tangent space -/

section Point

variable (hμ : μ ∈ D.domain)
include hμ

/-- `D.chartProj μ` is the matrix of the projection onto the tangent space at the base point along
`F⁰` of `μ`. -/
theorem mulVecLin_chartProj : (D.chartProj μ).mulVecLin =
    (tangent D.basePoint).projection _ (isTransversal basePoint_mem hμ).isCompl :=
  (LinearMap.ext (D.hodgeProj_mulVec _)).trans
    (isTransversal basePoint_mem hμ).tangentProj_add_harishChandraCoord

/-- `D.chartProj μ` is a projection onto the tangent space at the base point. -/
theorem isProj_chartProj : LinearMap.IsProj (tangent D.basePoint) (D.chartProj μ).mulVecLin :=
  mulVecLin_chartProj hμ ▸
    ⟨Submodule.projection_apply_mem _, fun _ ↦ Submodule.projection_apply_of_mem_left _⟩

/-- A matrix factors through `D.chartProj μ` if and only if it vanishes on `F⁰` of `μ`, the kernel
of this projection. -/
theorem mul_chartProj_eq_self_iff {ι : Type} {A : Matrix ι (Fin n) ℂ} :
    A * D.chartProj μ = A ↔ filtrationZero μ ≤ A.mulVecLin.ker := by
  have ker : (D.chartProj μ).mulVecLin.ker = filtrationZero μ := by
    rw [mulVecLin_chartProj hμ, Submodule.ker_projection]
  rw [← ker, ← LinearMap.IsIdempotentElem.comp_eq_left_iff (isProj_chartProj hμ).isIdempotentElem]
  simp [ext_iff_mulVec, LinearMap.ext_iff]

/-- The Hodge projection of `μ` factors through `D.chartProj μ`, which has the same kernel. -/
theorem hodgeProj_mul_chartProj : D.hodgeProj μ * D.chartProj μ = D.hodgeProj μ :=
  (mul_chartProj_eq_self_iff hμ).2 fun x ↦ by
    simp [D.hodgeProj_mulVec, (isShort hμ).tangentProj_eq_zero_iff]

/-- The transpose of `D.chartProj μ` fixes the columns of `B` if and only if the transpose of `ad μ`
acts on them as `-1`: both say that these covectors vanish on `F⁰` of `μ`, which by definition is
the image of `ad μ + 1`. -/
theorem transpose_chartProj_mul_eq_self_iff {ι : Type} {B : Matrix (Fin n) ι ℂ} :
    (D.chartProj μ)ᵀ * B = B ↔ (D.ad ℂ μ)ᵀ * B = -B := calc
  _ ↔ filtrationZero μ ≤ Bᵀ.mulVecLin.ker := by
    rw [← mul_chartProj_eq_self_iff hμ, ← transpose_inj, transpose_mul, transpose_transpose]
  _ ↔ ∀ x, (⁅μ, x⁆ + x) ᵥ* B = 0 := by
    simp [filtrationZero, LinearMap.range_le_ker_iff, LinearMap.ext_iff, add_vecMul]
  _ ↔ _ := by
    simp [ext_iff_vecMul, ← vecMul_vecMul, vecMul_transpose, vecMul_neg, add_vecMul,
      add_eq_zero_iff_eq_neg]

/-- The dimension of the domain is the codimension of `F⁰` at any of its points. -/
theorem dim_eq_sub_rank : D.dim = n - (D.ad ℂ μ + 1).rank := by
  rw [rank, mulVecLin_add, mulVecLin_one]
  have complement := Submodule.finrank_add_eq_of_isCompl (isTransversal basePoint_mem hμ).isCompl
  exact Nat.eq_sub_of_add_eq (complement.trans (Module.finrank_fin_fun ℂ))

end Point

/-! ### The coordinate in an ambient datum -/

namespace Embedding

variable (e : D.Embedding)

/-- An embedding maps the coordinate of `μ` centred at `o` to the coordinate of the image of `μ` in
the ambient chart centred at the image of `o`. -/
theorem hom_harishChandraCoord {o} (ho : o ∈ D.domain) (hμ : μ ∈ D.domain) :
    e.hom ℂ (harishChandraCoord o μ) = (e o).coord (e μ) :=
  ((isTransversal ho hμ).harishChandraCoord_map (e.hom ℂ)
    (PolarizedMixedDatum.Point.isTransversal (e.mapsTo ho) (e.mapsTo hμ))
    (e.hom_lie ho) (e.hom_lie hμ) (e.hom_sub_eq_μ_sub_μ ho hμ)).symm

/-- The map back `e.mapBack` takes the ambient coordinate of the image of `μ` to the coordinate of
`μ`. -/
theorem mapBack_harishChandraCoord {o} (ho : o ∈ D.domain) (hμ : μ ∈ D.domain) :
    e.mapBack ℂ ((e o).coord (e μ)) = harishChandraCoord o μ := by
  rw [← e.hom_harishChandraCoord ho hμ,
    e.mapBack_hom_of_tangent ho (isTransversal ho hμ).harishChandraCoord_mem_tangent]

end Embedding

/-! ### Weakly special sets -/

variable {U : Submodule ℚ (Fin n → ℚ)} {S : Set (Fin n → ℂ)} {d : ℕ}

variable (D) in
/-- The *weakly special* subsets of the domain, with their dimensions. Let a point `μ` of the domain
normalise a rational subalgebra `U`. The points of the domain in `μ + U_ℂ` form a weakly special
set, whose dimension is that of the part of `U_ℂ` in the tangent space at `μ`. -/
inductive IsWeaklySpecial : Set (Fin n → ℂ) → ℕ → Prop
  | inter_coset {U : Submodule ℚ (Fin n → ℚ)} {μ} (hU : U.IsSubalgebra) (hμ : μ ∈ D.domain)
    (normalizes : ∀ x ∈ U.complexSpan, ⁅μ, x⁆ ∈ U.complexSpan) :
    IsWeaklySpecial (D.domain ∩ coset U μ) (Module.finrank ℂ ↥(U.complexSpan ⊓ tangent μ))

theorem IsWeaklySpecial.subset (hS : D.IsWeaklySpecial S d) : S ⊆ D.domain := by
  cases hS
  exact inter_subset_left

theorem IsWeaklySpecial.nonempty (hS : D.IsWeaklySpecial S d) : S.Nonempty := by
  obtain @⟨_, μ, -, hμ, -⟩ := hS
  exact ⟨μ, hμ, by simp [coset]⟩

theorem isWeaklySpecial_subdomain (hU : U.IsSubalgebra) (hμ : μ ∈ D.subdomain U) :
    D.IsWeaklySpecial (D.subdomain U) (Module.finrank ℂ ↥(U.complexSpan ⊓ tangent μ)) := by
  simpa only [coset, U.complexSpan.sub_mem_iff_left hμ.2] using!
    IsWeaklySpecial.inter_coset hU hμ.1 (hU.piBaseChange ℂ μ hμ.2)

/-- The domain is weakly special of dimension `D.dim`. -/
theorem isWeaklySpecial_domain : D.IsWeaklySpecial D.domain D.dim := by
  have slice := IsWeaklySpecial.inter_coset Submodule.isSubalgebra_top D.basePoint_mem (by simp)
  rw [Submodule.complexSpan, Submodule.piBaseChange_top, top_inf_eq] at slice
  simpa [coset] using! slice

/-- A coset of a subspace `U` of the part of degree two is weakly special of dimension `dim U`, as
this part is abelian and tangent at every point. -/
theorem isWeaklySpecial_coset (hU : U ≤ D.gradedPiece ℚ 2) (hμ : μ ∈ D.domain) :
    D.IsWeaklySpecial (coset U μ) (Module.finrank ℚ U) := by
  have tangent : U.complexSpan ≤ tangent μ :=
    (piBaseChange_le_gradedPiece hU).trans (gradedPiece_two_le_tangent hμ)
  have abelian : U.IsSubalgebra := fun x hx y hy => by
    simp [lie_eq_zero_of_two_lt (hU hx) (hU hy)]
  have slice := IsWeaklySpecial.inter_coset abelian hμ fun x hx => by
    rwa [mem_tangent_iff.1 (tangent hx), neg_mem_iff]
  rwa [inter_eq_right.2 (coset_subset_domain hU hμ), inf_eq_left.2 tangent,
    Submodule.finrank_piBaseChange] at slice

/-- A translate of a weakly special set by an integral automorphism is weakly special, of the same
dimension. -/
theorem IsWeaklySpecial.smul (hS : D.IsWeaklySpecial S d) (γ : D.aut) :
    D.IsWeaklySpecial (γ • S) d := by
  obtain @⟨U, μ, hU, hμ, normalizes⟩ := hS
  have aut := isAutomorphism_intCast γ ℂ
  -- The linear automorphism `g` maps `U_ℂ` onto `(γ U)_ℂ`, and the tangent space at `μ` onto that
  -- at `γ μ`. So it maps their intersections onto each other, and keeps the dimension.
  let g := DistribMulAction.toLinearEquiv ℂ (Fin n → ℂ) γ
  have span : (γ • U).complexSpan = U.complexSpan.map g.toLinearMap := complexSpan_smul γ
  have tangent_eq : tangent (γ • μ) = (tangent μ).map g.toLinearMap := aut.tangent_mulVec
  have dim_eq : Module.finrank ℂ ↥((γ • U).complexSpan ⊓ tangent (γ • μ)) =
      Module.finrank ℂ ↥(U.complexSpan ⊓ tangent μ) := by
    rw [span, tangent_eq, ← Submodule.map_inf _ g.injective, g.finrank_map_eq]
  rw [smul_inter_coset, ← dim_eq]
  refine .inter_coset (isSubalgebra_smul γ hU) (act_mem_domain γ hμ) ?_
  -- It preserves brackets, so `γ μ` normalises `γ U`.
  rw [span]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, normalizes x hx, aut.isHom.mulVec_lie μ x⟩

/-- The dimension of a slice of the ambient domain, computed in `P`. Let `V` be a subalgebra of
`e.imageAlgebra` that the cocharacter of `e μ` normalises. Then the slice through `e μ` in the
direction `V` has the dimension of the space of tangent vectors at `μ` in the image of `V_ℂ` under
`e.mapBack`. -/
theorem Embedding.sliceDim_eq (e : D.Embedding) (hμ : μ ∈ D.domain) {V} (le : V ≤ e.imageAlgebra)
    (stable : PolarizedMixedDatum.IsNormalizedBy V (e μ)) : PolarizedMixedDatum.sliceDim V =
      Module.finrank ℂ ↥(V.complexSpan.map (e.mapBack ℂ) ⊓ tangent μ) := by
  -- On `V_ℂ` the map back intertwines `ad (e μ)` and `ad μ`, so it maps tangent vectors onto
  -- tangent vectors. It is injective on them, as `e.hom` inverts it.
  have span_le := Submodule.piBaseChange_mono (L := ℂ) (V := V.toSubmodule) le
  have intertwines (b) (hb : b ∈ V.complexSpan) :
      e.mapBack ℂ ⁅(e μ).μ, b⁆ = ⁅μ, e.mapBack ℂ b⁆ := e.mapBack_lie_μ hμ (span_le hb)
  rw [stable.sliceDim_eq,
    ← (PolarizedMixedDatum.Point.isShort stable.mem).map_inf_tangent intertwines stable.lie_mem]
  refine (Submodule.finrank_map_of_forall_eq_zero fun b hb zero => ?_).symm
  rw [← hom_mapBack (span_le hb.1)
    ((PolarizedMixedDatum.Point.mem_tangent_μ_iff stable.mem).1 hb.2).1, zero,
    map_zero]

/-- An embedding maps a weakly special set onto a slice of the same dimension of the ambient domain:
the slice through a point `p` in the direction of a rational subalgebra `V` that the Hodge
cocharacter of `p` normalises. -/
theorem IsWeaklySpecial.exists_image_eq (hS : D.IsWeaklySpecial S d) (e : D.Embedding) :
    ∃ V p, PolarizedMixedDatum.IsNormalizedBy V p ∧ e '' S = PolarizedMixedDatum.slice V p ∧
      PolarizedMixedDatum.sliceDim V = d := by
  -- The direction is the preimage `V` of `U` in the algebra of the leaf, on which `e μ` acts as `μ`
  -- does.
  obtain @⟨U, μ, hU, hμ, normalizes⟩ := hS
  let V := e.map hU
  obtain ⟨mem, leaf⟩ := e.toFun_mem_specialSubdomain_imageAlgebra hμ
  have stable : PolarizedMixedDatum.IsNormalizedBy V (e μ) := by
    refine ⟨mem, PolarizedMixedDatum.isSubalgebra_complexSpan, fun b hb => ?_⟩
    rw [e.mem_complexSpan_map] at hb ⊢
    rw [e.mapBack_lie_μ hμ hb.1]
    exact ⟨PolarizedMixedDatum.isSubalgebra_complexSpan _ leaf _ hb.1, normalizes _ hb.2⟩
  have image_eq : e '' (D.domain ∩ coset U μ) = PolarizedMixedDatum.slice V (e μ) := by
    have sub_mem_iff (a) : a - (e μ).μ ∈ V.complexSpan ↔
        a ∈ e.imageAlgebra.complexSpan ∧ e.mapBack ℂ a ∈ coset U μ := by
      rw [e.mem_complexSpan_map, Submodule.sub_mem_iff_left _ leaf, map_sub, e.mapBack_μ hμ]
      rfl
    simp [e.image_domain_inter, PolarizedMixedDatum.specialSubdomain,
      Cocharacter.sliceOf, sub_mem_iff,
      and_assoc]
  -- A tangent vector in `U_ℂ` is mapped back from its image, which lies in `V_ℂ`.
  have same : V.complexSpan.map (e.mapBack ℂ) ⊓ tangent μ = U.complexSpan ⊓ tangent μ := by
    refine Submodule.ext fun Z => and_congr_left fun tangent => ⟨?_, fun hZ => ?_⟩
    · rintro ⟨b, hb, rfl⟩
      exact ((e.mem_complexSpan_map hU).1 hb).2
    · have back := e.mapBack_hom_of_tangent hμ tangent
      exact ⟨_, (e.mem_complexSpan_map hU).2 ⟨e.hom_mem_imageAlgebraSpan Z, by rwa [back]⟩, back⟩
  refine ⟨V, e μ, stable, image_eq, ?_⟩
  rw [e.sliceDim_eq hμ (fun _ => And.left) stable, same]

open PolarizedMixedDatum in
/-- **The least special subvariety through a point.** Let `Γ` be a group of integral
automorphisms. For `μ` in the domain there is a weakly special set `Y` such that `Γ Y` is the least
special subvariety that contains `μ`. The dimension of `Y` is that of the special subdomain of the
Mumford–Tate algebra of `e μ`. -/
theorem Embedding.exists_isSpecialHull (e : D.Embedding) (Γ : Subgroup D.aut) (hμ : μ ∈ D.domain) :
    ∃ Y, D.IsWeaklySpecial Y (specialDim (e μ)) ∧
      IsLeast {S | D.IsSpecialSubvariety Γ S ∧ μ ∈ S} (Zariski.orbit Γ Y) := by
  -- Map the Mumford–Tate algebra `E` of `e μ` back to a subalgebra `U` of `P`. It is the least
  -- subalgebra whose subdomain `Y` contains `μ`.
  set E := mumfordTateAlgebra (e μ)
  have hE : e μ ∈ specialSubdomain E := mem_specialSubdomain_mumfordTateAlgebra (e.mapsTo hμ)
  have le : E ≤ e.imageAlgebra :=
    mumfordTateAlgebra_le (e.toFun_mem_specialSubdomain_imageAlgebra hμ)
  let U := E.toSubmodule.map (e.mapBack ℚ)
  have span : U.complexSpan = E.complexSpan.map (e.mapBack ℂ) := Submodule.piBaseChange_map ..
  have hU : U.IsSubalgebra := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨_, E.lie_mem ha hb, mapBack_lie (e.imageAlgebra_le (le ha)) (e.imageAlgebra_le (le hb))⟩
  have mem : μ ∈ D.subdomain U := ⟨hμ, span.ge ⟨_, hE.2, e.mapBack_μ hμ⟩⟩
  have dim : specialDim (e μ) = Module.finrank ℂ ↥(U.complexSpan ⊓ tangent μ) :=
    span ▸ e.sliceDim_eq hμ le (isNormalizedBy_of_mem_specialSubdomain hE)
  refine ⟨D.subdomain U, dim ▸ isWeaklySpecial_subdomain hU mem,
    ⟨⟨U, hU, ⟨μ, mem⟩, rfl⟩, Zariski.subset_orbit mem⟩, ?_⟩
  -- Let `μ` lie in the translate by `γ` of the subdomain of `V`, which is the subdomain of `γ V`.
  rintro _ ⟨⟨V, hV, -, rfl⟩, γ, hγ, ν, hν, μ_eq⟩
  have through : e μ ∈ specialSubdomain (e.map (isSubalgebra_smul γ hV)) :=
    (e.image_specialSubdomain _).le ⟨μ, (smul_subdomain γ).le ⟨ν, hν, μ_eq⟩, rfl⟩
  have least : U ≤ γ • V :=
    Submodule.map_le_iff_le_comap.2 fun a ha => (mumfordTateAlgebra_le through ha).2
  rw [← Zariski.orbit_image (W := D.subdomain V) hγ, smul_subdomain]
  exact smul_subset_smul_left fun ξ hξ => ⟨hξ.1, Submodule.piBaseChange_mono least hξ.2⟩

/-! ### The coordinate is bounded on the pure points, and injective -/

theorem basePoint_mem_pureLocus : D.basePoint ∈ D.pureLocus :=
  ⟨basePoint_mem, point_zero_zero_mem_gradedPiece D.base_mem.mem⟩

/-- A point of the pure locus is `-i J - w / 2`, where `J` is its pure part. -/
theorem eq_point_purePart (hμ : μ ∈ D.pureLocus) : μ = D.point (D.purePart μ) 0 0 :=
  (LieLattice.degreeProj_mulVec hμ.2 0).symm.trans (proj_zero_mulVec hμ.1)

/-- An embedding maps a point of the pure locus to the origin of its fibre. -/
theorem Embedding.toFun_of_mem_pureLocus (e : D.Embedding) (hμ : μ ∈ D.pureLocus) :
    e μ = .mk (e μ).y 0 0 := by
  rw [eq_point_purePart hμ, e.toFun_point (isPurePoint_purePart hμ.1) (zero_mem _) (zero_mem _)]
  simp

/-- The coordinates of the points of the pure locus are contained in a compact set. -/
theorem exists_isCompact_harishChandraCoord_mem :
    ∃ C, IsCompact C ∧ MapsTo (harishChandraCoord D.basePoint) D.pureLocus C := by
  -- Under an embedding the coordinate of a pure point is its coordinate in a bounded domain.
  obtain ⟨e⟩ := D.nonempty_embedding
  have ho := e.mapsTo basePoint_mem
  obtain ⟨R, nonneg, le⟩ := e.ambientDatum.pure.exists_norm_harishChandraCoord_le ho
  refine ⟨e.mapBack ℂ '' Metric.closedBall 0 R, (isCompact_closedBall ..).image (by fun_prop),
    fun μ hμ ↦ ?_⟩
  -- Both points are origins of fibres, so the ambient coordinate has no components along them.
  have coord_eq : (e D.basePoint).coord (e μ) =
      .mk 0 (e.ambientDatum.pure.harishChandraCoord (e D.basePoint).y (e μ).y) 0 0 := by
    rw [e.toFun_of_mem_pureLocus basePoint_mem_pureLocus, e.toFun_of_mem_pureLocus hμ]
    refine (PolarizedMixedDatum.Point.coord_mk_zero (p := .mk (e μ).y 0 0) ho
      (e.mapsTo hμ.1)).trans ?_
    simp [PolarizedMixedDatum.Point.abelianFibreCoord, PolarizedMixedDatum.Point.centralCoord]
  -- So its sup norm is that of the pure coordinate, and `e.mapBack` sends it to that of `μ`.
  have bounded : ‖(e D.basePoint).coord (e μ)‖ ≤ R := by
    simpa [coord_eq, pi_norm_le_iff_of_nonneg nonneg, PolarizedMixedDatum.LieAlg.mk, nonneg] using
      le _ (e.mapsTo hμ.1)
  exact ⟨(e D.basePoint).coord (e μ), mem_closedBall_zero_iff.2 bounded,
    e.mapBack_harishChandraCoord basePoint_mem hμ.1⟩

/-- A point of the domain is determined by its Harish-Chandra coordinate. -/
theorem injOn_harishChandraCoord : InjOn (harishChandraCoord D.basePoint) D.domain := by
  intro μ hμ ν hν eq
  obtain ⟨e⟩ := D.nonempty_embedding
  refine e.injOn hμ hν <|
    PolarizedMixedDatum.Point.injOn_coord (e.mapsTo basePoint_mem) (e.mapsTo hμ) (e.mapsTo hν) ?_
  rw [← e.hom_harishChandraCoord basePoint_mem hμ, eq, e.hom_harishChandraCoord basePoint_mem hν]

end GradedShimuraDatum

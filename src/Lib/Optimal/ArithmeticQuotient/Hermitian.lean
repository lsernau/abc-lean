import Lib.LinearAlgebra.Rank.Basic
import Lib.Automorphic.BailyBorel.Embedding
import Lib.Hermitian.PeriodMap.Branch
import Lib.Hermitian.SpecialPoint.Basic
import Lib.Optimal.Projective.Locus
import Lib.Optimal.Special
import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.Datum.Hom
import Lib.Hermitian.Slice.Basic
import Lib.LinearAlgebra.Small.Span
import Lib.Hermitian.Model.Closed

/-!
# Special subvarieties of an arithmetic quotient

This file defines the special subvarieties of a quotient `Γ \ X` of a Hermitian symmetric domain, as
`Γ`-invariant subsets of `X`. The datum `D` is a Lie algebra `𝔤` on `ℤⁿ` with the domain `X`
realised inside `𝔤_ℝ`. A rational subalgebra `U` gives the *subdomain* `X ∩ U_ℝ`; if this is
nonempty, the union of its `Γ`-translates is a special subvariety. The least one through `y`, the
*special hull* of `y`, comes from the Mumford–Tate algebra, the least `U` with `y ∈ U_ℝ`
(`isLeast_specialHull`). These sets are subvarieties of each projective model
(`Model.specialGeometry`).

The file also compares the dimensions of hulls under a morphism, by counting tangent vectors
(`IsMorphism.hullDim_add_le`). If a special subvariety has a point in a Siegel set of the standard
basis, then the denominator of the projection onto `U`, the rank and the Siegel constant bound the
entries of integer vectors spanning some subalgebra that gives the same subvariety
(`exists_spanSizeLE_orbit_eq`). The folder `New.Shimura` uses these notions.

Reference: Daw, Ren, Applications of the hyperbolic Ax-Schanuel conjecture, 2017, §2 (smallest
special subvariety); Moonen, Linearity properties of Shimura varieties I, 1998 (Mumford–Tate
groups).
-/

open Matrix Module Set

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n) (Γ : Subgroup D.aut)

/-! ### Subdomains and special subvarieties -/

/-- `S` is the preimage in `X` of a special subvariety of `Γ \ X`: the union of the `Γ`-translates
of a nonempty subdomain `X ∩ U_ℝ`, for a rational subalgebra `U`. -/
def IsSpecialSubvariety (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U, U.IsSubalgebra ∧ (D.subdomain U).Nonempty ∧ S = Zariski.orbit Γ (D.subdomain U)

/-- The special hull of `y`: the union of the `Γ`-translates of the subdomain of its Mumford–Tate
algebra. For `y ∈ X` it is the least special subvariety through `y` (`isLeast_specialHull`). -/
def specialHull (y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Zariski.orbit Γ (D.subdomain (D.mumfordTateAlgebra y))

/-- The *complexity* of the point `y`: the denominator of the matrix of the Killing-orthogonal
projection onto the normaliser of its Mumford–Tate algebra, the largest subalgebra that cuts out the
same subdomain. Unlike the size of spanning vectors, it is invariant under integral
automorphisms. -/
abbrev complexity (y : Fin n → ℝ) : ℕ := D.den (D.mumfordTateAlgebra y).normalizer

variable {D Γ} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}

/-- If `y` lies in `U_ℝ`, then the slice `X ∩ (y + U_ℝ)` is the subdomain `X ∩ U_ℝ`. -/
theorem slice_eq_subdomain (hy : y ∈ U.realSpan) : D.slice U y = D.subdomain U := by
  simp only [slice, subdomain, U.realSpan.sub_mem_iff_left hy]

/-- Let no nonzero rational element of `𝔤` commute with all points of the domain (`IsFaithful`).
Then there is a point `y` of the domain that distinct rational automorphisms (`rationalGroup`) send
to distinct points. -/
theorem IsFaithful.exists_injOn_ratAct (faithful : D.IsFaithful) :
    ∃ y ∈ D.domain, InjOn (· • y) (D.rationalGroup : Set (GL (Fin n) ℚ)) := by
  -- The Mumford–Tate algebras `U` of points cut out countably many analytic sets. Take a point `y`
  -- off those that are proper. Its algebra holds the domain.
  have analytic (U : D.mumfordTateAlgebra '' D.domain) :
      D.periodDomain.IsAnalytic (D.subdomain U) := by
    obtain ⟨_, x, hx, rfl⟩ := U
    simpa only [slice_eq_subdomain mem_realSpan_mumfordTateAlgebra] using
      (isNormalisedSubalgebra_mumfordTateAlgebra hx).isAnalytic_slice
  have irreducible := (isNormalisedSubalgebra_top D.base_mem_domain).isAnalyticallyIrreducible_slice
  rw [slice_top] at irreducible
  obtain ⟨y, hy, general⟩ := irreducible.exists_generic analytic
  have all : D.domain ⊆ D.subdomain (D.mumfordTateAlgebra y) :=
    general ⟨_, y, hy, rfl⟩ ⟨hy, mem_realSpan_mumfordTateAlgebra⟩
  -- If `α` and `β` agree at `y`, then `β⁻¹ α` fixes `y`, so its algebra, so the domain.
  refine ⟨y, hy, fun α hα β hβ eq ↦ ?_⟩
  have fixes : (β⁻¹ * α) • y = y := by rwa [mul_smul, inv_smul_eq_iff]
  have zero : (β⁻¹ * α).1 - 1 = 0 :=
    faithful.eq_zero_of_forall_mem_domain_mulVec_eq_zero fun x hx ↦ by
      simpa [Matrix.map_sub, sub_mulVec, sub_eq_zero] using
        map_mulVec_eq_self_of_ratAct_eq (mul_mem (inv_mem hβ) hα) hy fixes (all hx).2
  exact (inv_mul_eq_one.1 (Units.ext (sub_eq_zero.1 zero))).symm

/-- The Mumford–Tate algebra of a point of the domain and its normaliser have the same subdomain. -/
theorem subdomain_normalizer_mumfordTateAlgebra (hy : y ∈ D.domain) :
    D.subdomain (D.mumfordTateAlgebra y).normalizer = D.subdomain (D.mumfordTateAlgebra y) := by
  rw [← slice_eq_subdomain (isNormalisedSubalgebra_mumfordTateAlgebra hy).mem_realSpan_normalizer,
    slice_normalizer_mumfordTateAlgebra hy, slice_eq_subdomain mem_realSpan_mumfordTateAlgebra]

/-- **Special sets are subvarieties.** For a rational subalgebra `U` and a point `y` of `X ∩ U_ℝ`,
the union of the `Γ`-translates of `X ∩ U_ℝ` is an irreducible subvariety of each projective model
of `Γ \ X`. Its dimension is the complex dimension of `X ∩ U_ℝ` at `y`. -/
theorem Model.isSubvariety_and_dim_subdomain (P : D.Model) (hU : U.IsSubalgebra)
    (hy : y ∈ D.subdomain U) :
    P.toQuasiProjectiveModel.IsSubvariety (Zariski.orbit P.Γ (D.subdomain U)) ∧
      P.toQuasiProjectiveModel.dim (Zariski.orbit P.Γ (D.subdomain U)) = D.sliceDim U := by
  simpa only [slice_eq_subdomain hy.2] using
    P.isSubvariety_and_dim_orbit_slice (isNormalisedSubalgebra_of_mem_realSpan hy.1 hU hy.2)

/-- An element that brackets `mt y` into its normaliser `N(mt y)` normalises `mt y`. -/
theorem transporter_normalizer_mumfordTateAlgebra_le (hy : y ∈ D.domain) :
    (D.mumfordTateAlgebra y).transporter (D.mumfordTateAlgebra y).normalizer ≤
      (D.mumfordTateAlgebra y).normalizer :=
  -- Such an element lies in `N(mt y) + Z(mt y) = N(mt y)`.
  calc _ ≤ (D.mumfordTateAlgebra y).normalizer ⊔ D.stabilizer y :=
        (isNormalisedSubalgebra_mumfordTateAlgebra hy).normalizer.transporter_le_sup_stabilizer
          mem_realSpan_mumfordTateAlgebra
    _ ≤ _ := sup_le le_rfl Submodule.centralizer_le_normalizer

/-- A subalgebra `U` that commutes with `y` has no tangent vector at `y`, since `y` acts on `𝔭⁻_y`
by a nonzero scalar. -/
theorem IsNormalisedSubalgebra.sliceDim_eq_zero (hU : D.IsNormalisedSubalgebra U y)
    (le : U ≤ D.stabilizer y) : D.sliceDim U = 0 := by
  rw [hU.sliceDim_eq]
  refine Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun Z ⟨mem, tangent⟩ ↦ ?_)
  have commute : ⁅Complex.ofReal ∘ y, Z⁆ = 0 :=
    ofReal_mem_centralizer le Z mem
  simpa [LieLattice.mem_pMinus_iff_lie.1 tangent] using commute

/-- An integral automorphism `γ` of the datum maps the subdomain of `U` onto that of `γ U`. -/
theorem act_image_subdomain (γ : D.aut) :
    γ • D.subdomain U = D.subdomain (γ • U) := by
  rw [← slice_eq_subdomain (zero_mem _), ← slice_smul γ,
    smul_zero, slice_eq_subdomain (zero_mem _)]

/-- The points of one `Γ`-orbit have the same special hull. -/
theorem specialHull_act {γ : D.aut} (hγ : γ ∈ Γ) :
    D.specialHull Γ (γ • y) = D.specialHull Γ y := by
  rw [specialHull, mumfordTateAlgebra_act, ← act_image_subdomain]
  exact Zariski.orbit_image hγ

/-- The special hull of a point `y` of the domain is the least special subvariety through `y`. -/
theorem isLeast_specialHull (hy : y ∈ D.domain) :
    IsLeast {S | D.IsSpecialSubvariety Γ S ∧ y ∈ S} (D.specialHull Γ y) := by
  have mem : y ∈ D.subdomain (D.mumfordTateAlgebra y) := ⟨hy, mem_realSpan_mumfordTateAlgebra⟩
  refine ⟨⟨⟨_, isSubalgebra_mumfordTateAlgebra, ⟨y, mem⟩, rfl⟩, Zariski.subset_orbit mem⟩, ?_⟩
  rintro _ ⟨⟨U, hU, -, rfl⟩, γ, hγ, x, hx, rfl⟩
  calc D.specialHull Γ (γ • x)
      = D.specialHull Γ x := specialHull_act hγ
    _ ⊆ Zariski.orbit Γ (D.subdomain U) :=
        smul_subset_smul_left fun _ hz =>
          ⟨hz.1, Submodule.piBaseChange_mono (mumfordTateAlgebra_le hU hx.2) hz.2⟩

/-- **The special subvarieties of a model.** The nonempty sets `Γ (X ∩ U_ℝ)`, for the countably many
rational subalgebras `U`, are subvarieties of each projective model of `Γ \ X`, with a least one
through each point. In this form the general theory of optimal subvarieties applies to them. -/
def Model.specialGeometry (P : D.Model) : P.toQuasiProjectiveModel.SpecialStructure where
  Special := D.IsSpecialSubvariety P.Γ
  hull := D.specialHull P.Γ
  isSubvariety _ := fun ⟨_, hU, ⟨_, hy⟩, eq⟩ => eq ▸ (P.isSubvariety_and_dim_subdomain hU hy).1
  isLeast_hull _ := isLeast_specialHull
  countable_special := by
    refine (countable_range (Zariski.orbit P.Γ ∘ D.subdomain)).mono ?_
    exact fun _ ⟨U, _, _, eq⟩ => ⟨U, eq.symm⟩

/-- The dimension of the hull of `y` as a subvariety of `P` is that of `X ∩ U_ℝ`, where `U` is the
Mumford–Tate algebra of `y`. -/
theorem Model.hullDim_eq_sliceDim (P : D.Model) (hy : y ∈ D.domain) :
    P.specialGeometry.hullDim y = D.sliceDim (D.mumfordTateAlgebra y) :=
  (P.isSubvariety_and_dim_subdomain isSubalgebra_mumfordTateAlgebra
    ⟨hy, mem_realSpan_mumfordTateAlgebra⟩).2

/-! ### Morphisms and complexity -/

namespace IsMorphism

variable {n' : ℕ} {D' : HermitianDatum n'} {α : Matrix (Fin n') (Fin n) ℚ}
  (hα : D.IsMorphism D' (α.map (↑)))
include hα

/-- If the kernel of the morphism `α` commutes with `y`, the normaliser of the Mumford–Tate algebra
of `y` is the preimage of that for `α y`. -/
theorem comap_normalizer_mumfordTateAlgebra (hy : y ∈ D.domain)
    (fixes : α.mulVecLin.ker ≤ D.stabilizer y) :
    (D'.mumfordTateAlgebra (α.map (↑) *ᵥ y)).normalizer.comap α.mulVecLin =
      (D.mumfordTateAlgebra y).normalizer := by
  rw [mumfordTateAlgebra_mulVec hα.isHom_rat]
  set M := D.mumfordTateAlgebra y
  -- The element `α a` normalises `α M` if and only if `[a, M] ⊆ α⁻¹ α M = M + ker α`.
  have preimage : (M.map α.mulVecLin).normalizer.comap α.mulVecLin =
      M.transporter (M ⊔ α.mulVecLin.ker) := by
    rw [← M.comap_map_eq]
    exact Submodule.ext fun a ↦ forall_mem_image.trans <| forall₂_congr fun b _ ↦ by
      simp [hα.isHom_rat.mulVec_lie]
  have le : M ⊔ α.mulVecLin.ker ≤ M.normalizer :=
    sup_le isSubalgebra_mumfordTateAlgebra (fixes.trans Submodule.centralizer_le_normalizer)
  rw [preimage]
  refine le_antisymm ?_ (Submodule.transporter_mono le_rfl le_sup_left)
  exact (Submodule.transporter_mono le_rfl le).trans
    (transporter_normalizer_mumfordTateAlgebra_le hy)

/-- The point `y` normalises the ideal of its Mumford–Tate algebra that `α` kills. -/
theorem isNormalisedSubalgebra_mumfordTateAlgebra_inf_ker (hy : y ∈ D.domain) :
    D.IsNormalisedSubalgebra (D.mumfordTateAlgebra y ⊓ α.mulVecLin.ker) y :=
  (isNormalisedSubalgebra_mumfordTateAlgebra hy).of_isIdeal <|
    isSubalgebra_mumfordTateAlgebra.isIdeal_inf
    fun _ _ _ zero ↦ (hα.isHom_rat.mulVec_lie ..).trans ((congrArg _ zero).trans (lie_zero _))

variable (P : D.Model) (P' : D'.Model)

/-- A rank-nullity formula. Write `h` for the dimension of the least special subvariety through a
point, in any models `P` and `P'`, and let `U` be the part of the Mumford–Tate algebra of `y` that
the morphism `α` kills. Then `h (α y) + sliceDim U = h y`. The middle term is the complex dimension
of the slice `X ∩ (y + U_ℝ)`, that of its tangent space `U_ℂ ∩ 𝔭⁻_y`. -/
theorem hullDim_add_sliceDim_inf_ker (hy : y ∈ D.domain) :
    P'.specialGeometry.hullDim (α.map (↑) *ᵥ y) +
      D.sliceDim (D.mumfordTateAlgebra y ⊓ α.mulVecLin.ker) = P.specialGeometry.hullDim y := by
  -- The dimensions are those of the tangent spaces `U_ℂ ∩ 𝔭⁻`, for `U = mt y` and for `α U`.
  rw [P.hullDim_eq_sliceDim hy, P'.hullDim_eq_sliceDim (hα.mapsTo hy),
    (isNormalisedSubalgebra_mumfordTateAlgebra (hα.mapsTo hy)).sliceDim_eq,
    (hα.isNormalisedSubalgebra_mumfordTateAlgebra_inf_ker hy).sliceDim_eq,
    mumfordTateAlgebra_mulVec hα.isHom_rat]
  set U := D.mumfordTateAlgebra y
  have hU : D.IsNormalisedSubalgebra U y := isNormalisedSubalgebra_mumfordTateAlgebra hy
  -- The complexification `φ` of `α` takes the grading of `y` to that of `α y`, and complex spans
  -- commute with its image and kernel. Apply rank and nullity for tangent vectors.
  let φ := (α.map (algebraMap ℚ ℂ)).mulVecLin
  have intertwines (a) : φ ⁅hodgeCocharacter y, a⁆ = ⁅hodgeCocharacter (α.map (↑) *ᵥ y), φ a⁆ := by
    rw [LieLattice.hodgeCocharacter_mulVec]
    exact (hα.isHom_rat.map _).mulVec_lie _ a
  have image : (U.map α.mulVecLin).complexSpan = U.complexSpan.map φ := U.piBaseChange_map ℂ α
  have kernel : (U ⊓ α.mulVecLin.ker).complexSpan = U.complexSpan ⊓ φ.ker := by
    rw [Submodule.complexSpan, Submodule.piBaseChange_inf, Submodule.piBaseChange_ker]
  rw [hU.sliceDim_eq, image, kernel]
  exact (isShort_hodgeCocharacter hy).finrank_map_inf_tangent_add (fun a _ => intertwines a)
    (hodgeCocharacter_lie_mem_iff.2 hU.ad_mem)

/-- A morphism whose kernel commutes with `y` keeps the dimension of the least special subvariety
through `y`. -/
theorem hullDim_mulVec (hy : y ∈ D.domain) (fixes : α.mulVecLin.ker ≤ D.stabilizer y) :
    P'.specialGeometry.hullDim (α.map (↑) *ᵥ y) = P.specialGeometry.hullDim y := by
  have no_drop : D.sliceDim (D.mumfordTateAlgebra y ⊓ α.mulVecLin.ker) = 0 :=
    (hα.isNormalisedSubalgebra_mumfordTateAlgebra_inf_ker hy).sliceDim_eq_zero
      (inf_le_right.trans fixes)
  rw [← hα.hullDim_add_sliceDim_inf_ker P P' hy, no_drop, add_zero]

/-- Write `h(y)` for the dimension of the least special subvariety through a point `y`. Let `w` lie
in the subdomain of the Mumford–Tate algebra of `r`, so on the least special subvariety through `r`.
Then `h(w) - h(α w) ≤ h(r) - h(α r)` for each morphism `α`: the fibres do not grow under
specialisation. -/
theorem hullDim_add_le {r w} (hr : r ∈ D.domain) (hw : w ∈ D.subdomain (D.mumfordTateAlgebra r)) :
    P.specialGeometry.hullDim w + P'.specialGeometry.hullDim (α.map (↑) *ᵥ r) ≤
      P.specialGeometry.hullDim r + P'.specialGeometry.hullDim (α.map (↑) *ᵥ w) := by
  -- The drop counts tangent vectors in the kernel `K`, and `mt w` lies in `mt r`.
  let K := α.mulVecLin.ker
  have drop_le : D.sliceDim (D.mumfordTateAlgebra w ⊓ K) ≤
      D.sliceDim (D.mumfordTateAlgebra r ⊓ K) :=
    PeriodDomain.sliceDim_mono
      (inf_le_inf_right K (mumfordTateAlgebra_le isSubalgebra_mumfordTateAlgebra hw.2))
  linarith [hα.hullDim_add_sliceDim_inf_ker P P' hr, hα.hullDim_add_sliceDim_inf_ker P P' hw.1]

end IsMorphism

/-- Integral automorphisms keep the dimension of hulls, also those outside the group of the
model. -/
theorem Model.hullDim_smul (P : D.Model) (γ : D.aut) (hy : y ∈ D.domain) :
    P.specialGeometry.hullDim (γ • y) = P.specialGeometry.hullDim y := by
  -- It is a morphism with kernel zero.
  rw [← (isMorphism_of_mem_aut γ.2).hullDim_mulVec P P hy
    ((LinearMap.ker_eq_bot.2 (MulAction.injective γ.1)).trans_le bot_le), map_intCast_map_ratCast]
  rfl

/-- An integral automorphism `γ` maps the normaliser of `U` onto that of `γ U`. -/
theorem normalizer_smul (γ : D.aut) : (γ • U).normalizer = γ • U.normalizer :=
  (Submodule.smul_transporter (isEndomorphism_of_mem_aut γ.2 ℚ).mulVec_lie).symm

/-- Integral automorphisms keep the complexity. -/
theorem complexity_act (γ : D.aut) : D.complexity (γ • y) = D.complexity y := by
  rw [complexity, mumfordTateAlgebra_act, normalizer_smul, Subgroup.smul_def,
    (isMorphism_of_mem_aut γ.2).den_smul]

/-- **From a denominator to spanning vectors.** Let the rank be at most `σ.dim s`, let the
subalgebra `U` have denominator at most `σ s`, and let `y` be a point of `Γ (X ∩ U_ℝ)` in the Siegel
set of the standard basis with constant `σ s`. Then this set is the `Γ`-orbit of a subdomain
`X ∩ V_ℝ` through `y`, for a subalgebra `V` spanned by integral vectors with entries at most
`σ (s + 30)`. -/
theorem exists_spanSizeLE_orbit_eq {σ : GrowthScale} {s : ℕ} (dim_le : n ≤ σ.dim s)
    (hU : U.IsSubalgebra) (den : D.den U ≤ σ s) (mem : y ∈ Zariski.orbit Γ (D.subdomain U))
    (reduced : y ∈ D.siegelSet 1 (σ s)) :
    ∃ V, V.IsSubalgebra ∧ y ∈ D.subdomain V ∧ V.SpanSizeLE (σ (s + 30)) ∧
      Zariski.orbit Γ (D.subdomain U) = Zariski.orbit Γ (D.subdomain V) := by
  -- Write `y = γ z` with `z ∈ X ∩ U_ℝ`, and take `V = γ U`.
  obtain ⟨γ, hγ, z, hz, rfl⟩ := mem
  have stable := isNormalisedSubalgebra_of_mem_realSpan hz.1 hU hz.2
  refine ⟨_, (stable.smul γ).isSubalgebra, ⟨reduced.1, smul_mem_realSpan_smul_iff.2 hz.2⟩,
    stable.spanSizeLE_smul γ dim_le reduced den, ?_⟩
  rw [← act_image_subdomain γ, Zariski.orbit_image hγ]

end HermitianDatum

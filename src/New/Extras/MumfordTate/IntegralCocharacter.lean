import Lib.Lie.ShortGrading.AbelianType
import New.Extras.MumfordTate.CoweightEmbedding
import New.Period.GaloisImage.ShortGrading.CartanCentralizer

/-!
# Outside abelian type a proper subalgebra has a non-integral coweight

This file is the Lie algebra step of `New.Extras.MumfordTate`, which applies it to the image of a
Galois Lie algebra in a simple factor. Let `L` be a Lie algebra `𝔤` over `ℤ` with `𝔤_ℂ` semisimple,
and let `𝔥 < I ≤ 𝔤_ℂ` be simple subalgebras such that `𝔥` has no centraliser in `I`. Let `I` fail
Deligne's condition for abelian type, for the tripotent gradings that normalise `𝔥` and `I`.
Then some coweight `ν` of `𝔥` is not *integral*: `I` does not
lie in the sum of the integer eigenspaces of `ad ν` (`Frame.eq_of_le_degrees_coweight`). For
`𝔰𝔩₈ ⊂ E₇` the first fundamental coweight has the eigenvalues `± 1 / 2` on the complement `Λ⁴ ℂ⁸`.
In abelian type the claim fails: all coweights of `𝔰𝔬(2 m)` are integral on `𝔰𝔩(2 m)`.

Suppose all coweights are integral. The centraliser in `I` of a Cartan subalgebra of `𝔥` is
a Cartan subalgebra of `I` (`IsShortGenerator.isCartanIn_inf_centralizer`). An
integer matrix `M` then embeds the coweights of `𝔥` in those of `I`, and no root of `I` vanishes on
them. By `CoweightEmbedding` only one root of `I` lies over each root of `𝔥`. So the Cartan
subalgebra of `I` normalises `𝔥`, hence lies in it. But the complement of `𝔥` in `I` has integral
weights, so it has the weight zero.

## Notation

* A *frame* `F` of `I` (`Frame`; `F'` for `𝔥`) is a Cartan subalgebra with a Chevalley basis. It has
  the rank `F.H.rank`, the root system `F.H` and the basis vectors `F.φ.col j`.
* A *coweight* is an element of the Cartan subalgebra on which all roots are integers;
  `F.coweight ρ` is the one on which the simple roots take the values `ρ`.
* A *grading* (`IsGradingElement`) is an element `h` with `ad h` diagonalisable on `𝔤_ℂ` with
  integer eigenvalues, the *degrees*. It is *tripotent* if `(ad h)³ = ad h`, so that the degrees are
  `0`, `± 1`.
* A representation is *two-step* for a set of gradings if any two elements of the same nonzero
  degree for one of them act with product zero. Deligne's condition asks for a nonzero two-step
  representation (`HasTwoStepRep`); here the gradings are the tripotent elements that normalise `𝔥`
  and `I`.
-/

open Matrix

noncomputable section

namespace LieLattice

variable {n m m' : ℕ} {L : LieLattice n} {I 𝔥 : Submodule ℂ (Fin n → ℂ)}

/-! ### Subalgebras whose coweights are coweights of `I` -/

namespace Frame

variable (F : L.Frame ℂ I m) (F' : L.Frame ℂ 𝔥 m')

/-- Let the Cartan subalgebra of `𝔥` lie in that of `I`. If `ad ρ` is diagonalisable on `I` with
integer eigenvalues for each coweight `ρ` of `𝔥`, then these are coweights of `I`, and the inclusion
is given by an integer matrix `M`. -/
theorem exists_coweight_eq_mulVec (le : F'.cartan ≤ F.cartan)
    (integral : ∀ ρ, I ≤ L.degrees (F'.coweight ρ) .univ) :
    ∃ M : Matrix (Fin F.H.rank) (Fin F'.H.rank) ℤ, ∀ ρ, F'.coweight ρ = F.coweight (M *ᵥ ρ) := by
  choose ν eq using fun ρ ↦
    F.exists_eq_coweight_of_le_degrees (le (F'.coweight_mem_cartan ρ)) (integral ρ)
  let f := AddMonoidHom.mk' ν fun ρ ρ' ↦ F.coweight_injective (by simp only [← eq, map_add])
  exact ⟨LinearMap.toMatrix' f.toIntLinearMap, by simpa [f] using eq⟩

-- From here on `𝔥 ≤ I`, and the integer matrix `M` gives each coweight of `𝔥` as a coweight of `I`.
variable (le : 𝔥 ≤ I) {M : Matrix (Fin F.H.rank) (Fin F'.H.rank) ℤ}
  (coweight : ∀ ρ, F'.coweight ρ = F.coweight (M *ᵥ ρ))
  (hI : L.IsSimpleSubalgebra I) (h𝔥 : L.IsSimpleSubalgebra 𝔥)
include le coweight

include h𝔥 in
/-- If the Cartan subalgebra of `I` is the centraliser of that of `𝔥`, then `M` is a coweight
embedding: it is injective, the Weyl group of `𝔥` preserves the Killing form of `I`, and no root of
`I` vanishes on the coweights of `𝔥`. -/
theorem isCoweightEmbedding (regular : F.cartan = I ⊓ F'.cartan.centralizer) :
    F'.H.IsCoweightEmbedding F.H M where
  isSimple := F'.isSimple h𝔥
  injective _ _ eq := F'.coweight_injective (by rw [coweight, coweight, eq])
  form_map_map w ν ρ := by
    -- The element `w` is induced by an automorphism `g'` of `I`.
    obtain ⟨g, hg, lifts : ∀ ν, g.1 *ᵥ F'.coweight ν = F'.coweight (w ν)⟩ :=
      F'.exists_mem_elementaryGroup w
    obtain ⟨g', hg', eq : g.1 * F.φ = F.φ * g'.1⟩ := F.exists_restrict_mem_elementaryGroup
      (elementaryGroup_mono (le.trans F.isSemisimpleSubalgebra.ad_mem) hg)
    have moves (ν) : g'.1 *ᵥ F.H.coweight ℂ (M *ᵥ ν) = F.H.coweight ℂ (M *ᵥ w ν) := by
      apply F.injective
      rw [mulVec_mulVec, ← eq, ← mulVec_mulVec, ← coweight_apply, ← coweight, lifts, coweight,
        coweight_apply]
    have killing (ν ρ) :
        F.H.form ν ρ = F.H.coweight ℂ ν ⬝ᵥ F.H.killing ℂ *ᵥ F.H.coweight ℂ ρ := by
      simp [dotProduct_killing_mulVec_eq_trace, F.H.ad_coweight, F.H.form_apply]
    rw [← Int.cast_inj (α := ℂ), killing, killing, ← moves, ← moves,
      (elementaryGroup_le_autGroup hg').mulVec_dotProduct_killing _ _ (Units.isUnit _)]
  vecMul_ne_zero {j} root zero := by
    have central : F'.cartan ≤ L.kerAd (F.φ.col j) := F'.cartan_le_of_coroot fun _ ↦
      lie_eq_zero_comm.1 <| by
        simp [coweight, coweight_lie_col, ChevalleyLattice.degree, dotProduct_mulVec, zero]
    exact root (col_mem_cartan_iff.1 (regular.ge ⟨col_mem_range j, central⟩))

include hI h𝔥 in
/-- Let `𝔥 ≤ I` be simple. Let whatever normalises `I` and commutes with `𝔥` commute with `I`, and
let `I` have no nonzero two-step representation (`HasTwoStepRep`) for the tripotent elements that
normalise both. Fix a root `i` of `𝔥`. Take the minuscule coweights `M ρ` of `I`, where `ρ` is a
coweight of `𝔥` with `ρ = 0` or `⟨i, ρ⟩ = 1`. They form a set of nonabelian type
(`IsNonabelianType`): `I` is simple, not all are zero, and `I` has no nonzero two-step
representation for them. `IsCoweightEmbedding.eq_of_restrict_eq_root` needs this hypothesis. -/
theorem isNonabelianType_image (central : I.normalizer ⊓ 𝔥.centralizer ≤ I.centralizer)
    (nonabelian : ¬ L.HasTwoStepRep I (L.tripotents (𝔥.normalizer ⊓ I.normalizer))) {i}
    (root : F'.H.wt i ≠ 0) :
    F.H.IsNonabelianType (F.H.minuscule ∩ M.mulVec '' {ρ | ρ ≠ 0 → F'.H.degree ρ i = 1}) := by
  -- For a tripotent `μ` that normalises `𝔥`, the conjugates `g μ` act on `𝔥` as the `w ρ`, for a
  -- minuscule coweight `ρ` and `w` in the Weyl group. Choose `w`.
  refine F.isNonabelianType hI Set.inter_subset_left (fun μ hμ ↦ ?_) nonabelian
  obtain ⟨⟨normal, keeps⟩, short⟩ := hμ
  obtain ⟨ρ, orbit⟩ := F'.exists_weylOrbit_conjugates short normal
  obtain ⟨w, one⟩ : ∃ w : F'.H.weylGroup, w ρ ≠ 0 → F'.H.degree (w ρ) i = 1 := by
    obtain rfl | ne := eq_or_ne ρ 0
    · exact ⟨1, by simp⟩
    obtain ⟨g, hg, acts⟩ := orbit 1
    have hρ : ρ ∈ F'.H.minuscule :=
      F'.abs_degree_le (short.map (elementaryGroup_le_autGroup hg)) acts
    simpa [ne] using F'.H.exists_degree_apply_eq_one (F'.isSimple h𝔥) hρ ne root
  obtain ⟨g, hg, acts⟩ := orbit w
  -- On `I` this conjugate acts as the coweight `M (w ρ)`, which is therefore minuscule.
  replace acts : g.1 *ᵥ μ - F.coweight (M *ᵥ w ρ) ∈ I.centralizer := by
    replace keeps : g.1 *ᵥ μ ∈ I.normalizer := mulVec_mem_of_mem_elementaryGroup
      (fun a ha ↦ Submodule.isSubalgebra_normalizer a (hI.ad_mem a (le ha))) hg μ keeps
    exact central ⟨sub_mem keeps (hI.ad_mem _ (F.mulVec_mem _)), by rwa [← coweight]⟩
  have minuscule : M *ᵥ w ρ ∈ F.H.minuscule :=
    F.abs_degree_le (short.map (elementaryGroup_le_autGroup hg)) acts
  exact ⟨M *ᵥ w ρ, ⟨minuscule, w ρ, one, rfl⟩, g, elementaryGroup_mono le hg, acts⟩

/-- If at most one root of `I` restricts to each root of `𝔥`, the Cartan subalgebra of `I`
normalises `𝔥`. -/
theorem cartan_le_normalizer (unique : ∀ {i}, F'.H.wt i ≠ 0 → ∀ {α β},
    F.H.wt α ᵥ* M = F'.H.wt i → F.H.wt β ᵥ* M = F'.H.wt i → α = β) :
    F.cartan ≤ 𝔥.normalizer := by
  -- Show that each basis vector of `𝔥` is an eigenvector of each coweight of `I`.
  suffices eigen : ∀ i ν, ∃ k, F'.φ.col i ∈ L.degreePart (F.coweight ν) k by
    have keeps (ν) : 𝔥 ≤ 𝔥.comap (LieAlgebra.ad ℂ _ (F.coweight ν)) := F'.le_iff.2 fun i ↦ by
      obtain ⟨k, degree⟩ := eigen i ν
      simpa [mem_degreePart.1 degree] using 𝔥.smul_mem _ (F'.col_mem_range i)
    exact F.cartan_le_of_coroot fun _ ↦ keeps _
  intro i ν
  obtain zero | root := eq_or_ne (F'.H.wt i) 0
  · have toral : F'.cartan ≤ F.cartan :=
      F'.cartan_le_of_coroot fun _ ↦ coweight _ ▸ F.coweight_mem_cartan _
    exact ⟨0, mem_degreePart_zero.2 <|
      F.isCartanIn.lie_eq_zero (F.coweight_mem_cartan ν) (toral (col_mem_cartan_iff.2 zero))⟩
  -- Expand a root vector in the basis of `I`. The weights that occur restrict to the root `i`, so
  -- only one occurs.
  obtain ⟨b, hb : F.φ *ᵥ b = F'.φ.col i⟩ := F.range_eq.ge (le (F'.col_mem_range i))
  have weight {α} (ne : b α ≠ 0) : F.H.wt α ᵥ* M = F'.H.wt i := dotProduct_eq _ _ fun ρ ↦ by
    have degree := F'.col_mem_degreePart (ν := ρ) (i := i)
    rw [coweight, ← hb, F.mulVec_mem_degrees_iff] at degree
    exact (dotProduct_mulVec ..).symm.trans (by_contra fun other ↦ ne (degree α other))
  obtain ⟨α, ne⟩ : ∃ α, b α ≠ 0 :=
    Function.ne_iff.1 fun zero : b = 0 ↦ F'.col_ne_zero i (by simp [← hb, zero])
  rw [← hb]
  refine ⟨F.H.degree ν α, mulVec_mem_of_col_mem fun β ne' ↦ ?_⟩
  obtain rfl : β = α := unique root (weight ne') (weight ne)
  exact col_mem_degreePart

omit coweight in
include hI h𝔥 in
/-- **Outside abelian type, a proper simple subalgebra with no centraliser has a non-integral
coweight.** Let `𝔥 ≤ I` be simple subalgebras of the semisimple `𝔤_ℂ` such that `𝔥` has no
centraliser in `I`. Let `I` have no nonzero two-step representation (`HasTwoStepRep`) for the
elements `μ` with `(ad μ)³ = ad μ` that normalise both. If for all coweights `ν` of `𝔥` the
eigenvalues of `ad ν` on `I` are integers, then `𝔥 = I`. -/
theorem eq_of_le_degrees_coweight (hL : L.IsKilling) (free : Disjoint I 𝔥.centralizer)
    (nonabelian : ¬ L.HasTwoStepRep I (L.tripotents (𝔥.normalizer ⊓ I.normalizer)))
    (integral : ∀ ν, I ≤ L.degrees (F'.coweight ν) .univ) : 𝔥 = I := by
  -- What normalises `I` and commutes with `𝔥` has the projection zero to `I`.
  have central : I.normalizer ⊓ 𝔥.centralizer ≤ I.centralizer := fun x hx ↦
    hI.mem_centralizer_of_proj_eq_zero hx.1 <|
      free.le_bot ⟨orthogonalProj_mem x, proj_mem_centralizer (le.trans hI.ad_mem) hx.2⟩
  -- Some tripotent `μ` acts as an element `a ≠ 0` of `𝔥`, which generates `𝔥`. So the centraliser
  -- in `I` of the Cartan subalgebra of `𝔥` is the Cartan subalgebra of a frame `F`.
  obtain ⟨μ, ⟨normal, short⟩, moves⟩ := hI.exists_notMem_centralizer nonabelian
  obtain ⟨a, ha, acts⟩ := h𝔥.exists_sub_mem_centralizer normal.1
  have ne : a ≠ 0 := fun zero ↦ moves (central ⟨normal.2, by simpa [zero] using acts⟩)
  have generator : L.IsShortGenerator 𝔥 a := ⟨h𝔥.adLieSpan_eq ha ne, μ, short, acts⟩
  have cartan :=
    generator.isCartanIn_inf_centralizer hL h𝔥.1 F'.isCartanIn hI.1 (le.trans hI.ad_mem) free
  obtain ⟨F, regular⟩ := cartan.exists_cartan_eq hI.1
  -- All coweights of `𝔥` are coweights of `I`, and one root of `I` lies over each root of `𝔥`.
  obtain ⟨M, coweight : ∀ ρ, F'.coweight ρ = F.coweight (M *ᵥ ρ)⟩ := F.exists_coweight_eq_mulVec F'
    (regular ▸ le_inf (F'.isCartanIn.le.trans le) F'.isCartanIn.le_centralizer) integral
  have hM : F'.H.IsCoweightEmbedding F.H M := F.isCoweightEmbedding F' le coweight h𝔥 regular
  have normalises : F.cartan ≤ 𝔥.normalizer :=
    F.cartan_le_normalizer F' le coweight fun root _ _ ↦ hM.eq_of_restrict_eq_root root
      (F.isNonabelianType_image F' le coweight hI h𝔥 central nonabelian root)
  -- If `𝔥 ≠ I`, the orthogonal complement `S` of `𝔥` in `I` has a vector `z ≠ 0` of weight zero.
  by_contra proper
  let S := I ⊓ L.killingPerp 𝔥
  have stable : 𝔥 ≤ S.normalizer := fun a ha x hx ↦
    ⟨hI.ad_mem a (le ha) x hx.1, lie_mem_killingPerp (h𝔥.ad_mem a ha) hx.2⟩
  have S_ne : S ≠ ⊥ := fun zero ↦ proper <| eq_of_le_of_inf_le_of_le_sup le
    (zero.trans_le bot_le) (le_top.trans h𝔥.nondegenerate.isCompl.sup_eq_top.ge)
  obtain ⟨z, ⟨⟨mem, perp⟩, toral⟩, z_ne⟩ :=
    F'.exists_mem_centralizer stable S_ne fun ν ↦ inf_le_left.trans (integral ν)
  -- It lies in the Cartan subalgebra of `I`, so normalises `𝔥`. Being orthogonal to `𝔥`, it
  -- commutes with `𝔥`.
  have keeps : z ∈ 𝔥.normalizer := normalises (regular.ge ⟨mem, toral⟩)
  have commutes : z ∈ 𝔥.centralizer := h𝔥.mem_centralizer_of_proj_eq_zero keeps
    (h𝔥.nondegenerate.orthogonalProj_eq_zero_iff.2 perp)
  exact z_ne (free.le_bot ⟨mem, commutes⟩)

end Frame

end LieLattice


import Lib.Hermitian.Datum.Subdatum
import Lib.Hermitian.Cusp.Reduction
import Lib.Hermitian.Slice.SpecialPoint
import Lib.Definable.SmallSet
import Lib.Lie.Subalgebra.Simple
import Lib.Optimal.ArithmeticQuotient.Hermitian

/-!
# Dropping the compact rational factors

This file replaces a hermitian datum `D` (a Lie algebra `𝔤` over `ℤ` with a hermitian symmetric
domain in `𝔤_ℝ`) by the sum `D'` of its noncompact `ℚ`-simple factors, which is the rational span of
the domain (`domainDirection`). This *faithful part* (`IsFaithfulPart`) is faithful: no nonzero
rational element acts trivially on its domain. The orthogonal projection is a morphism of data,
and its kernel commutes with the domain.

The construction is effective (`exists_isFaithfulPart`). Call a quantity small if it is bounded by a
term of a fixed increasing sequence `σ` (a `GrowthScale`) that absorbs exponentials
(`σ.Absorbs id`). If `𝔤` is small, then so are `D'` and the projection, because the projection is an
idempotent that commutes with `ad 𝔤`, and these are finitely many solutions of small equations
(`SizeLE.ratSizeLE_proj_of_isIdeal`). So the sum has small generators and is a small subdatum
(`exists_subdatum`). This reduces statements on special points and canonical models to faithful
data, and gives the pure factor of a mixed datum.

Reference: Milne, Introduction to Shimura varieties, 2017, §4 (remark before Lemma 4.7).
-/

open Matrix Set LieLattice

noncomputable section

/-! ### Direct factors and subdata -/

namespace LieLattice

variable {n s : ℕ} {L : LieLattice n} {σ : GrowthScale} {U : Submodule ℚ (Fin n → ℚ)}

/-- If the Lie algebra `Kⁿ` of a Lie lattice has no centre, it has finitely many decompositions into
two ideals: its centroid, the algebra of the matrices that commute with all `ad x`, has finitely
many idempotents. -/
theorem finite_setOf_mem_centroid_isIdempotentElem {K : Type} [Field K]
    (centreless : Function.Injective (L.ad K)) :
    {e ∈ L.centroid K | IsIdempotentElem e}.Finite := by
  -- The centroid `Z` is commutative, as `e f x` and `f e x` both act by `z ↦ [e x, f z]`.
  let Z := L.centroid K
  have commute (e f : Z) : e * f = f * e := Subtype.ext <| ext_iff_mulVec.2 fun x ↦ centreless <|
    calc L.ad K ((e * f).1 *ᵥ x) = L.ad K (e.1 *ᵥ x) * f.1 := by
          simp [ad_mulVec_of_mem_centroid, mul_mem, mul_assoc,
            (commute_ad_of_mem_centroid f.2 x).eq]
      _ = L.ad K (f.1 *ᵥ e.1 *ᵥ x) := by
          rw [ad_mulVec_of_mem_centroid f.2, commute_ad_of_mem_centroid f.2]
      _ = _ := by simp
  -- It is Artinian, so its spectrum is finite. Idempotents correspond to subsets of the spectrum.
  let : CommRing Z := { (inferInstance : Ring Z) with mul_comm := commute }
  have : IsArtinianRing Z := .of_finite K Z
  have finite : {e : Z | IsIdempotentElem e}.Finite :=
    .of_equiv _ PrimeSpectrum.isIdempotentElemEquivClopens.toEquiv.symm
  exact (finite.image (↑)).subset fun e he ↦ ⟨⟨e, he.1⟩, Subtype.ext he.2, rfl⟩

variable (size : L.SizeLE (σ s)) (hσ : σ.Absorbs id) (centreless : Function.Injective (L.ad ℚ))
  (ideal : U.IsIdeal)
include size hσ centreless ideal

open Size in
/-- **The projections onto direct factors have bounded height.** Let the rank and the structure
constants of the Lie lattice be at most `σ s`, a term of a fast growing sequence (`GrowthScale`)
with `σ t ≤ σ.dim (t + 1)` (`hσ`), and let the lattice have no centre. Then `σ (s + 16)` bounds the
logarithmic heights of the entries of the orthogonal projection onto an ideal `U` (`RatSizeLE`):
`8` steps for its equations and `8` for their solutions. -/
theorem SizeLE.ratSizeLE_proj_of_isIdeal : (L.proj U).RatSizeLE (σ (s + 16)) := by
  -- The set `A` of the idempotents of the centroid over `ℂ` has the small equations `e² = e` and
  -- `c i * e = e * c i`.
  have ⟨dim_le, constants_le⟩ := size
  let P (e : Fin n × Fin n → ℂ) := of fun i j ↦ e (i, j)
  let A := {e | P e ∈ L.centroid ℂ ∧ IsIdempotentElem (P e)}
  have definable : IsConstructibleOfSize (σ (s + 8)) ∅ A := by
    refine .of_agree hσ finite_empty ?_
    simp only [A, P, mem_ofPred_eq, mem_centroid_iff, IsIdempotentElem]
    corresponds
  -- It is finite, as the centre stays zero over `ℂ`.
  have complex : Function.Injective (L.ad ℂ) := (injective_iff_map_eq_zero _).2 fun z zero ↦ by
    simpa [zero, LinearMap.ker_eq_bot.2 centreless] using
      L.mem_piBaseChange_comap_ad_iff (U := ⊥) (a := z)
  have finite : A.Finite :=
    (finite_setOf_mem_centroid_isIdempotentElem complex).preimage Function.curry_injective.injOn
  -- So its points are small. The projection is one of them.
  let ι := Rat.castHom ℂ
  have mem : ((L.proj U).map ι).uncurry ∈ A := ⟨map_mem_centroid (proj_mem_centroid ideal) ι,
    ((L.killing ℚ).isIdempotentElem_orthogonalProj U).map ι.mapMatrix⟩
  intro i j
  have root : ι (L.proj U i j) ∈ smallPolyRoots (σ (s + 16)) ∅ :=
    definable.mem_smallPolyRoots_of_countable finite_empty (by small) finite.countable mem (i, j)
  rwa [← image_empty ι, map_mem_smallPolyRoots_iff ι.injective] at root

/-- **Direct factors have small generators.** Under the same bounds, let the Killing form be
nondegenerate on the ideal `U` of a Lie lattice without centre. Then `U` is spanned by integer
vectors with entries at most `σ (s + 26)`. -/
theorem SizeLE.spanSizeLE_of_isIdeal (nondegenerate : (L.killing ℚ).NondegenerateOn U) :
    U.SpanSizeLE (σ (s + 26)) := by
  -- The columns of the projection span the ideal.
  rw [← nondegenerate.range_orthogonalProj]
  exact spanSizeLE_range hσ (size.ratSizeLE_proj_of_isIdeal hσ centreless ideal)

end LieLattice

namespace HermitianDatum

variable {n m s : ℕ} {D : HermitianDatum n} {D' : HermitianDatum m} {σ : GrowthScale}
  {π : Matrix (Fin m) (Fin n) ℚ} {φ : Matrix (Fin n) (Fin m) ℚ} {y : Fin n → ℝ}

/-- **Small subdata.** Let the point `y` of the domain normalise the semisimple rational subalgebra
`U`. Then `U`, in some basis, is the Lie algebra of a datum `D'`, with the inclusion `φ` and the
orthogonal projection `π` (`IsRetract`), and `π y` lies in the domain of `D'`. Let `σ s` bound the
rank and the structure constants of `D` and generators of `U`, on a scale with
`σ t ≤ σ.dim (t + 1)` (`hσ`). Then `σ (s + 385)` bounds `D'`, generators of a rational torus through
its base point, and the heights of the entries of `π` and `φ`: the basis costs `185` steps of the
scale and the base point `200`. -/
theorem IsNormalisedSubalgebra.exists_subdatum {U} (hU : D.IsNormalisedSubalgebra U y)
    (semisimple : D.IsSemisimpleSubalgebra U) (hσ : σ.Absorbs id)
    (size : D.toLieLattice.SizeLE (σ s)) (small : U.SpanSizeLE (σ s)) :
    ∃ (m : ℕ) (D' : HermitianDatum m) (π : Matrix (Fin m) (Fin n) ℚ) (φ : Matrix (Fin n) (Fin m) ℚ),
      D.IsRetract U D'.toLieLattice π φ ∧ π.map (↑) *ᵥ y ∈ D'.domain ∧
        D'.IsSmallWithSpecialBasePoint (σ (s + 385)) ∧ π.RatSizeLE (σ (s + 385)) ∧
          φ.RatSizeLE (σ (s + 385)) := by
  -- In a small basis, `U` is a datum `D₀` with the base point `π y`. Take the same with a small
  -- special base point `x`.
  obtain ⟨m, L, π, φ, retract, lattice : L.SizeLE (σ (s + 185)), π_small, φ_small⟩ :=
    size.exists_isRetract hσ semisimple small
  have ⟨cube, posDef⟩ := mem_periodPoints hU.mem
  have period : π.map (↑) *ᵥ y ∈ L.periodPoints :=
    (retract.map ℝ).mulVec_mem_periodPoints hU.ad_mem
      (fun _ _ ↦ by rw [cube, neg_mulVec, D.ad_mulVec]) fun _ _ ↦ posDef.dotProduct_mulVec_pos
  let D₀ : HermitianDatum m := ⟨L, _, period⟩
  obtain ⟨x, hx, pointed⟩ := D₀.exists_isSmallWithSpecialBasePoint_recenter hσ lattice
  exact ⟨m, D₀.recenter x hx, π, φ, retract, (domain_recenter hx).ge D₀.base_mem_domain, pointed,
    π_small.mono (by small), φ_small.mono (by small)⟩

/-! ### The noncompact part -/

variable (D D' π φ) in
/-- The datum `D'` is the *faithful part* of `D`: its Lie algebra is the sum of the noncompact
`ℚ`-simple factors, with the inclusion `φ` and the projection `π`, and it has the same domain. -/
structure IsFaithfulPart : Prop extends D.IsRetract D.domainDirection D'.toLieLattice π φ where
  /-- The projection is a morphism of hermitian data. -/
  isMorphism : D.IsMorphism D' (π.map (↑))

namespace IsFaithfulPart

variable (h : D.IsFaithfulPart D' π φ)
include h

/-- The faithful part is faithful. -/
theorem isFaithful : D'.IsFaithful := fun a commute => by
  -- Every vector `a = π φ a` of `D'` lies in the direction of its domain. This is a semisimple
  -- algebra, which `a` centralises if it commutes with the domain. Then `a = 0`.
  have mem : π *ᵥ φ *ᵥ a ∈ D'.domainDirection :=
    rationalDirection_le_comap h.isMorphism.mapsTo (h.mulVec_mem a)
  rw [h.mulVec_mulVec_eq] at mem
  exact isSliceDirection_domainDirection.isSemisimpleSubalgebra.eq_zero_of_mem_centralizer mem
    (mem_centralizer_domainDirection_iff.2 commute)

/-- The kernel of the projection commutes with the points of the domain. -/
theorem lie_eq_zero (hy : y ∈ D.domain) {x} (zero : π *ᵥ x = 0) : ⁅y, (↑) ∘ x⁆ = 0 := by
  -- Its projection to the ideal is zero, so it centralises the ideal.
  have central : x ∈ D.domainDirection.centralizer := h.mem_centralizer_of_proj_eq_zero
    (isIdeal_domainDirection.mem_normalizer x) (by rw [h.proj_mulVec, zero, mulVec_zero])
  exact mem_centralizer_domainDirection_iff.1 central y hy

end IsFaithfulPart

/-- **Dropping the compact rational factors.** Every datum has a faithful part `D'`. If `σ s` bounds
the rank of `D` and its structure constants, then `σ (s + 500)` bounds these for `D'`, the norm of
its base point, integral generators of a rational torus through that point, and the logarithmic
heights of the entries of the projection `π` and the inclusion `φ`. Here `σ` is a sequence that
grows so fast that `σ t ≤ σ.dim (t + 1)` (`hσ`), whence `σ (t + 1) ^ σ t ≤ σ (t + 2)`, and `500`
generously counts the products and powers in the proof. -/
theorem exists_isFaithfulPart (size : D.toLieLattice.SizeLE (σ s)) (hσ : σ.Absorbs id) :
    ∃ (m : ℕ) (D' : HermitianDatum m) (π : Matrix (Fin m) (Fin n) ℚ) (φ : Matrix (Fin n) (Fin m) ℚ),
      D.IsFaithfulPart D' π φ ∧ D'.IsSmallWithSpecialBasePoint (σ (s + 500)) ∧
        π.RatSizeLE (σ (s + 500)) ∧ φ.RatSizeLE (σ (s + 500)) := by
  -- The sum of the noncompact factors is a direct factor, so it has small generators.
  have direction := D.isSliceDirection_domainDirection
  have semisimple := direction.isSemisimpleSubalgebra
  have small : D.domainDirection.SpanSizeLE (σ (s + 26)) :=
    size.spanSizeLE_of_isIdeal hσ (D.isKilling.ad_injective ℚ) isIdeal_domainDirection
      semisimple.nondegenerate
  obtain ⟨m, D', π, φ, retract, base_mem, pointed, π_small, φ_small⟩ :=
    direction.exists_subdatum semisimple hσ (size.mono (by small)) small
  have projection : D.IsMorphism D' (π.map (↑)) :=
    ((retract.isDirectFactor isIdeal_domainDirection).isHom.map (Rat.castHom ℝ)).isMorphism
      base_mem_domain base_mem
  exact ⟨m, D', π, φ, ⟨retract, projection⟩, pointed.of_le (by omega), π_small.mono (by small),
    φ_small.mono (by small)⟩

end HermitianDatum

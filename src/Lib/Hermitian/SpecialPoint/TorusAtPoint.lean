import Lib.NumberField.Prime.PrescribedCompletions
import Lib.LinearAlgebra.Spectrum.MinimalDegree
import Lib.Hermitian.Datum.FaithfulPart
import Lib.Hermitian.Slice.Commutant
import Lib.Hermitian.Slice.DerivedMumfordTate
import Lib.Hermitian.SpecialPoint.Cocharacter
import Lib.Field.Adjoin
import Lib.NumberField.Discriminant.SmallField
import Lib.LinearAlgebra.Small.Span
import Lib.Hermitian.SpecialPoint.FrameAtPoint
import Lib.Padic.Place.Decomposition

/-!
# The torus of a semisimple matrix

This file studies the torus of a matrix `A` on a semisimple Lie algebra: the vectors `z` such that
`ad z` is a polynomial in `A` (`polynomialsIn`). Over an algebraically closed field of
characteristic zero, a Cartan subalgebra of a subalgebra that is its own normaliser is the torus of
a grading with bounded degrees (`IsCartanIn.exists_polynomialsIn_eq`). The torus of a rational
matrix that commutes with a point of a hermitian symmetric domain, and has norm at most that of the
identity, fixes the point
(`IsHodgeMatrix.isTorusAt_polynomialsIn`). The results are used in `New.Period`.
-/

open Matrix Polynomial

noncomputable section

/-- If one invertible matrix conjugates `A` to `A'` and `B` to `B'`, then `A'` is a polynomial in
`B'` if and only if `A` is a polynomial in `B`. -/
theorem SemiconjBy.mem_adjoin_iff {n : ℕ} {K : Type} [Field K] {g : GL (Fin n) K}
    {A A' B B' : Matrix (Fin n) (Fin n) K} (hA : SemiconjBy g.1 A A') (hB : SemiconjBy g.1 B B') :
    A' ∈ Algebra.adjoin K {B'} ↔ A ∈ Algebra.adjoin K {B} := by
  simp only [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
  exact exists_congr fun f ↦ by
    rw [← g.mul_left_inj, aeval_intertwine hB.symm, ← hA, g.mul_right_inj]

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {A B : Matrix (Fin n) (Fin n) K}

/-- An automorphism that conjugates `A` to `B` maps the vectors that act by polynomials in `A` onto
those that act by polynomials in `B`. -/
theorem map_polynomialsIn {g : GL (Fin n) K} (hg : g ∈ L.autGroup K) (conj : SemiconjBy g.1 A B) :
    (L.polynomialsIn A).map g.1.mulVecLin = L.polynomialsIn B := by
  have comap : L.polynomialsIn A = (L.polynomialsIn B).comap g.1.mulVecLin :=
    Submodule.ext fun z ↦ (SemiconjBy.mem_adjoin_iff (hg z) conj).symm
  rw [comap, Submodule.map_comap_eq_of_surjective (mulVec_surjective_iff_isUnit.2 g.isUnit)]

/-- If `A` commutes with `B`, so does each `ad z` that is a polynomial in `A`. -/
theorem polynomialsIn_le_commutant (commute : Commute B A) : L.polynomialsIn A ≤ L.commutant B :=
  fun _ mem ↦ mem_commutant.2 (Algebra.commute_of_mem_adjoin_singleton_of_commute mem commute).symm

/-- Each cocharacter in the image of `V` under an automorphism is the image of a cocharacter in
`V`. -/
theorem exists_mem_cocharacters {g : GL (Fin n) K} (hg : g ∈ L.autGroup K) {V ν}
    (hν : ν ∈ L.cocharacters (.map g.1.mulVecLin V)) : ∃ ν₀ ∈ L.cocharacters V, g.1 *ᵥ ν₀ = ν := by
  obtain ⟨⟨ν₀, mem, rfl : g.1 *ᵥ ν₀ = ν⟩, grading⟩ := hν
  exact ⟨ν₀, ⟨mem, by simpa using grading.map (inv_mem hg)⟩, rfl⟩

variable [CharZero K]

/-- For a rational matrix `A`, the vectors that act by polynomials in `A` over `K` are spanned by
the rational ones. -/
theorem piBaseChange_polynomialsIn (A : Matrix (Fin n) (Fin n) ℚ) :
    (L.polynomialsIn A).piBaseChange K = L.polynomialsIn (A.map (↑)) :=
  Submodule.ext fun _ ↦
    L.mem_piBaseChange_comap_ad_iff.trans (by simp [spanOver_adjoin, Matrix.map])

/-- Let the field have characteristic zero and the Killing form be nondegenerate. If `ad a` commutes
with `A`, then `a` commutes with each `z` such that `ad z` is a polynomial in `A`. -/
theorem IsKilling.commutant_le_centralizer_polynomialsIn (hL : L.IsKilling) :
    L.commutant A ≤ (L.polynomialsIn A).centralizer := fun _ ha _ mem ↦ hL.commute_ad_iff.1
  (Algebra.commute_of_mem_adjoin_singleton_of_commute mem (mem_commutant.1 ha))

/-- Let the field be algebraically closed of characteristic zero and the Killing form nondegenerate.
Let `V` be its own normaliser and `𝔱` a Cartan subalgebra of `V`. Then there is a grading `ν`, with
eigenvalues at most `8 ^ n` in absolute value, such that `𝔱` consists exactly of the `z` for which
`ad z` is a polynomial in `ad ν`. -/
theorem IsCartanIn.exists_polynomialsIn_eq [IsAlgClosed K] {V 𝔱 : Submodule K (Fin n → K)}
    (cartan : L.IsCartanIn V 𝔱) (hL : L.IsKilling) (normal : V.normalizer = V) :
    ∃ ν, L.IsBoundedGrading (8 ^ n) ν ∧ L.polynomialsIn (L.ad K ν) = 𝔱 := by
  obtain ⟨ν, graded, ⟨a, ha, polynomial⟩, generates⟩ :=
    hL.exists_forall_ad_mem_adjoin cartan.le_centralizer cartan.isSemisimple
  refine ⟨ν, graded, generates.antisymm' ?_⟩
  -- What acts by a polynomial in `ad a` normalises `V` and commutes with `𝔱`.
  calc _ ≤ L.polynomialsIn (L.ad K a) := polynomialsIn_mono polynomial
    _ ≤ V.normalizer ⊓ 𝔱.centralizer := le_inf
        (polynomialsIn_le_normalizer (normal.ge (cartan.le ha)))
        (polynomialsIn_le_centralizer (cartan.le_centralizer ha))
    _ = 𝔱 := by rw [normal, cartan.inf_centralizer]

end LieLattice

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {x : Fin n → ℝ}

/-- If the rational matrix `M` is a Hodge class at the point `x` of the domain, of norm at most that
of the identity, the `z` such that `ad z` is a polynomial in `M` form a torus that fixes `x`. -/
theorem IsHodgeMatrix.isTorusAt_polynomialsIn {M} (hM : D.IsHodgeMatrix M x) :
    D.IsTorusAt (D.polynomialsIn M) x :=
  -- The commutant of `M` commutes with these `z`. It holds them, and its real span holds `x`.
  have le : D.commutant M ≤ (D.polynomialsIn M).centralizer :=
    D.isKilling.commutant_le_centralizer_polynomialsIn
  { mem := hM.mem
    le_stabilizer := le_stabilizer_iff.2 (Submodule.piBaseChange_mono le hM.mem_realSpan)
    le_centralizer := (D.polynomialsIn_le_commutant (.refl M)).trans le }

/-- The coordinates of a cocharacter of a torus that fixes a point are totally imaginary: their
images under all automorphisms of `ℂ` have real part zero. -/
theorem IsTorusAt.isTotallyImaginary_of_mem_cocharacters {𝔷 ν} (torus : D.IsTorusAt 𝔷 x)
    (hν : ν ∈ D.cocharacters 𝔷.complexSpan) (i : Fin n) : (ν i).IsTotallyImaginary := fun φ ↦
  congrFun (torus.star_eq_neg ((comp_mem_cocharacters_iff φ.toRingHom).2 hν)) i

end HermitianDatum

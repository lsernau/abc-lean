import Lib.Optimal.ArithmeticQuotient.Hermitian
import Lib.Hermitian.SliceConjugation.Stable

/-!
# Galois conjugation and the dimension of the least special subvariety

This file compares the least special subvarieties of `Γ\X` through a point `y` and through its
conjugate `y'` under an automorphism of `ℂ`. The second has at most the dimension of the first
(`hullDim_le_of_marking`); applied to the inverse automorphism, this gives equality.

The marking, the automorphism of `𝔤 ⊗ ℤ̂` by which the level structures move, identifies the
Mumford–Tate algebra `U` of `y` with a rational subalgebra `U'` normalised by `y'`, and so their
normalisers. The normaliser of `U'` contains the Mumford–Tate algebra of `y'`, and that of `U`
defines the same weakly special subdomain (slice) through `y` as `U`. The result gives the Galois
invariance of special subvarieties that is needed in `ZilberPink.Geometry` and
`Lib.MixedDomain.Model.SpecialStructure`.

Reference: Orr, Galois conjugates of special points and special subvarieties in Shimura varieties,
2021, Cor 5.3.
-/

open Matrix Set

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {y y' : Fin n → ℝ}
  {U : Submodule ℚ (Fin n → ℚ)} {τ : ℂ ≃+* ℂ} {u : T.K} (marking : T.Marking τ y y' u)
include marking

/-- Let `U` be a rational subalgebra normalised by the point `y` of the domain `X`, with `y ∈ U_ℝ`.
Let the automorphism `τ` of `ℂ` take `y` to `y'` and act on level structures by `u ∈ Aut (𝔤 ⊗ 𝔸_f)`.
Then `u` maps `U ⊗ 𝔸_f` onto `U' ⊗ 𝔸_f` for a rational subalgebra `U'` with `[y', U'_ℝ] ⊆ U'_ℝ`. If
`N'` is the normaliser of `U'`, the dimension of `X ∩ (y' + N'_ℝ)` is at most that of
`X ∩ (y + U_ℝ)`. -/
theorem exists_sliceDim_normalizer_le (stable : D.IsNormalisedSubalgebra U y)
    (mem : y ∈ U.realSpan) :
    ∃ U', D.IsNormalisedSubalgebra U' y' ∧ U.IsAdelicImage u.1 U' ∧
      D.sliceDim U'.normalizer ≤ D.sliceDim U := by
  -- The marking also carries the normaliser of `U` onto that of `U'`.
  obtain ⟨U', hU', image⟩ := exists_isNormalisedSubalgebra_isAdelicImage marking stable
  refine ⟨U', hU', image, ?_⟩
  calc D.sliceDim U'.normalizer
    _ ≤ D.sliceDim U.normalizer := (T.marking_symm marking).sliceDim_le hU'.normalizer
      (image.transporter image).symm stable.normalizer
    _ = D.sliceDim U := by
      -- The two slices through `y` are equal.
      rw [← T.baseModel.dim_orbit_slice stable.normalizer, ← T.baseModel.dim_orbit_slice stable,
        stable.slice_normalizer mem]

/-- **Conjugation of special subvarieties.** If an automorphism of `ℂ` takes `y` to `y'`, with some
marking, then the dimension of the least special subvariety through `y'` is at most that of the
least one through `y`. -/
theorem hullDim_le_of_marking :
    T.baseModel.specialGeometry.hullDim y' ≤ T.baseModel.specialGeometry.hullDim y := by
  obtain ⟨hy, hy'⟩ := T.mem_of_marking marking
  obtain ⟨U', hU', -, le⟩ := exists_sliceDim_normalizer_le marking
    (isNormalisedSubalgebra_mumfordTateAlgebra hy) mem_realSpan_mumfordTateAlgebra
  rw [T.baseModel.hullDim_eq_sliceDim hy, T.baseModel.hullDim_eq_sliceDim hy']
  exact (PeriodDomain.sliceDim_mono hU'.mumfordTateAlgebra_le_normalizer).trans le

end HermitianDatum.CongruenceTower


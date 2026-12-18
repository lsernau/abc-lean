import Definitions.NumberField.ArtinLFunction
import Lib.LFunction.Artin.Basic

/-!
# The Euler product of an Artin L-function

Let `L / K` be a Galois extension of number fields and `ρ` a complex representation of its group.
Each prime `v` of `K` has an Euler factor `P v z = det (1 - z Frob_v)`, taken on the invariants of
inertia (`exists_isArtinEulerFactor`). The library defines `artinLSeries L χ` from the character
`χ` alone, by its logarithmic derivative. For `re s > 1` it is the product of the inverse Euler
factors (`hasProd_artinLSeries_of_isArtinEulerFactor`). `Theorems.Artin` uses both facts.
-/

open IsDedekindDomain NumberField
open scoped Pointwise

namespace Representation

variable {K L V : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(L/K) V)

/-- Every prime `v` of `K` has an Euler factor. A Frobenius element at a prime `Q` above `v`
normalises the inertia group of `Q`, so it acts on the invariants of that group. -/
theorem exists_isArtinEulerFactor (v : HeightOneSpectrum (𝓞 K)) :
    ∃ P, ρ.IsArtinEulerFactor v P := by
  obtain ⟨Q, rfl⟩ := under_surjective L v
  obtain ⟨σ, frobenius⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q.asIdeal
  have normalises : MulAut.conj σ • Q.asIdeal.inertia Gal(L/K) = Q.asIdeal.inertia Gal(L/K) :=
    (Ideal.inertia_smul ..).symm.trans (by rw [frobenius.mem_stabilizer])
  exact ⟨_, Q.asIdeal, σ, (ρ σ).restrict (ρ.apply_mem_fixedSpace normalises), Q.isPrime, ⟨rfl⟩,
    frobenius, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- For `re s > 1` and any choice of Euler factors `P v` of `ρ`, the product
`∏ (P v (N v ^ (-s)))⁻¹` converges to `artinLSeries` of the character of `ρ`. -/
theorem hasProd_artinLSeries_of_isArtinEulerFactor [FiniteDimensional ℂ V]
    {P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ} (hP : ∀ v, ρ.IsArtinEulerFactor v (P v))
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v ↦ (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (artinLSeries L ρ.character s) := by
  choose Q σ F prime liesOver frobenius restricts eq_det using hP
  simp only [eq_det]
  have ne_bot (v) : Q v ≠ ⊥ := fun h ↦ v.ne_bot (by simpa [h] using (liesOver v).over)
  refine hasProd_artinLSeries ρ (fun v ↦ ⟨Q v, prime v, ne_bot v⟩)
    (fun v ↦ HeightOneSpectrum.ext (liesOver v).over.symm) (fun v ↦ ?_) restricts hs
  rw [v.asIdeal.absNorm_eq_natCard, (liesOver v).over]
  exact frobenius v

end Representation

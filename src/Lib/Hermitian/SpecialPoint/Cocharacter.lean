import Lib.Field.Automorphism.Complex
import Lib.Hermitian.Datum.Hom
import Lib.Hermitian.SpecialPoint.Basic
import Lib.Hermitian.BoundedDomain.Translate
import Lib.Lie.TorusNorm.Basic
import Mathlib
import Lib.LinearAlgebra.Spectrum.Semisimple

/-!
# The Hodge cocharacter and its conjugates

This file has the basic facts on the Hodge cocharacter of a point `y` of a hermitian symmetric
domain and on its images under the automorphisms of `ℂ`, which act on the coordinates of `𝔤_ℂ`. A
cocharacter is represented by its derivative; for the Hodge cocharacter this is `-i y`.

The adjoint action of `-i y` and of each conjugate is diagonalisable with eigenvalues in
`{0, 1, -1}` (`isBoundedGrading_comp_hodgeCocharacter`). These facts are used for frames at
special points and for the structure of Mumford–Tate algebras.
-/

open Matrix Complex

open scoped ComplexOrder

noncomputable section

/-! ### The Hodge cocharacter -/

namespace HermitianDatum

open LieLattice

variable {n : ℕ} {D : HermitianDatum n}

/-- The images of the Hodge cocharacter `-i y` under all automorphisms of `ℂ`. -/
abbrev hodgeConjugates (y : Fin n → ℝ) : Set (Fin n → ℂ) :=
  Set.range fun φ : ℂ ≃+* ℂ => φ ∘ hodgeCocharacter y

/-- The adjoint action of the Hodge cocharacter of a point of the domain is diagonalisable with
eigenvalues in `{0, 1, -1}`. -/
theorem isBoundedGrading_hodgeCocharacter {y : Fin n → ℝ} (hy : y ∈ D.domain) :
    D.IsBoundedGrading 1 (hodgeCocharacter y) :=
  isBoundedGrading_one_iff.2 (ad_hodgeCocharacter_pow_three (D.mem_periodPoints hy))

/-- The adjoint action of a conjugate of the Hodge cocharacter of a point of the domain is
diagonalisable with eigenvalues in `{0, 1, -1}`. -/
theorem isBoundedGrading_comp_hodgeCocharacter {y : Fin n → ℝ} (hy : y ∈ D.domain) (φ : ℂ ≃+* ℂ) :
    D.IsBoundedGrading 1 (φ ∘ hodgeCocharacter y) :=
  (isBoundedGrading_hodgeCocharacter hy).comp φ.toRingHom

/-- The map `y ↦ φ(-i y)` commutes with rational linear maps. -/
theorem comp_hodgeCocharacter_mulVec {m : ℕ} (φ : ℂ ≃+* ℂ) (A : Matrix (Fin m) (Fin n) ℚ)
    (y : Fin n → ℝ) :
    φ ∘ hodgeCocharacter (A.map (↑) *ᵥ y) = A.map (↑) *ᵥ φ ∘ hodgeCocharacter y := by
  ext
  simp [hodgeCocharacter_apply, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

end HermitianDatum

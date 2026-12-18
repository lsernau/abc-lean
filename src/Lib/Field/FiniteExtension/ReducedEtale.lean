import Lib.CommAlg.Etale.Finite

/-!
# Finite reduced algebras are étale

A finite reduced algebra over a perfect field `F` is a product of finite separable extensions of
`F`, and so is étale (`Algebra.etale_of_isReduced`). This is used for curves, in
`Lib.Curve.Reduction.AlmostAll`.
-/

namespace Algebra

/-- A finite reduced algebra over a perfect field is étale. -/
theorem etale_of_isReduced (F R : Type*) [Field F] [PerfectField F] [CommRing R] [Algebra F R]
    [Module.Finite F R] [IsReduced R] : Etale F R := by
  -- A reduced artinian ring is the product of its residue fields.
  have : IsArtinianRing R := .of_finite F R
  let (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field _
  exact (Etale.iff_exists_algEquiv_prod F R).2 ⟨MaximalSpectrum R, inferInstance, (R ⧸ ·.asIdeal),
    inferInstance, inferInstance, (IsArtinianRing.equivPi R).restrictScalars F,
    fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

end Algebra

import Lib.CommAlg.Localization.AdjoinInv
import Lib.CommAlg.Etale.Coordinates
import Lib.CommAlg.Etale.Trdeg
import Lib.CommAlg.Smooth.Normal
import Lib.Curve.Differential.Basic
import Lib.Curve.Extension.Constant
import Lib.Valuation.Derivation.LogDual

/-!
# The local rings of a smooth curve

This file relates smooth affine curves over a field to the valuation rings of their function fields.
Let `K/F` be a function field of one variable, and let `B` be a smooth `F`-subalgebra with fraction
field `K`. For a valuation ring `W` of `K` that contains `B`, write `localAt B W` for the
localisation of `B` at the centre of `W`.

This local ring is `W` itself, as it is normal
(`FunctionField.Dominates.coe_eq_of_formallySmooth`). In the other direction, let the constant field
be perfect. In a valuation ring a uniformiser is an étale coordinate. So a finitely generated ring
whose local rings are valuation rings is smooth (`smooth_of_coe_localAt_eq`). These facts are used
to pass between curves as schemes and their function fields, in `Lib.Curve.Scheme.Dictionary` and
`Lib.Curve.Scheme.OfFunctionField`.

Reference: Grothendieck, SGA 1, exposé I, 7.6 and 9.5.
-/

open FunctionField IsLocalRing Polynomial

namespace Curve

/-- **The local rings of a smooth curve over a field are valuation rings.** Let `B` be formally
smooth and essentially of finite type, with a function field `K` of one variable as its fraction
field. If the valuation ring `W` dominates `B`, then `B = W`, as `B` is normal. -/
theorem _root_.FunctionField.Dominates.coe_eq_of_formallySmooth {F K : Type*} [Field F] [Field K]
    [Algebra F K] [IsFunctionField F K] {W : ValuationSubring K} {B : Subalgebra F K}
    [IsFractionRing B K] [Algebra.EssFiniteType F B] [Algebra.FormallySmooth F B]
    (h : Dominates W B) : (B : Set K) = W :=
  have : IsIntegrallyClosed B := .of_formallySmooth F B
  h.coe_eq_of_trdeg_le_one (IsFunctionField.trdeg_eq F K).le

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] [PerfectField k]

/-- **A normal curve is smooth.** Let `B` be a finitely generated subalgebra over a perfect field.
If each valuation ring `W ⊇ B` is the localisation of `B` at its centre, then `B` is smooth. -/
theorem smooth_of_coe_localAt_eq {B : Subalgebra k K} [Algebra.FiniteType k B]
    (normal : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → (localAt B W : Set K) = W) :
    Algebra.Smooth k B := by
  have presentation : Algebra.FinitePresentation k B :=
    Algebra.FinitePresentation.of_finiteType.1 ‹_›
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun ⟨p, _⟩ ↦ ?_), presentation⟩
  -- The local ring at `p` is a valuation ring `W`, which is `K` or the ring of a place.
  obtain ⟨W, hW, rfl⟩ := exists_eq_centre p
  have constants : W.IsOver k := fun a ↦ hW (B.algebraMap_mem a)
  have : Algebra.FormallySmooth k (localAt B W) := by
    rw [show localAt B W = constants.toSubalgebra from SetLike.coe_injective (normal W hW)]
    obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq W constants
    · exact .of_equiv Subalgebra.topEquiv.symm
    · exact (P.isLocalCoordinates P.ord_uniformizer).formallySmooth
  -- This ring is the localisation of `B` at the centre of `W`.
  let e := Localization.algEquiv (centre B W hW).primeCompl (localAt B W)
  exact .of_equiv (e.symm.restrictScalars k)

end Curve

import Lib.Pluricanonical.Basic
import Lib.Valuation.Gauss.ValuationRing
import Lib.Valuation.IntegralClosure.Domination
import Lib.Valuation.LocalAt
import Lib.Field.LinearDisjointness.FibrePower

/-!
# Divisorial valuations in towers of fields

This file follows a divisorial valuation under a change of the constants and under restriction to a
subfield. A valuation ring of a field `L / k` is divisorial (`IsDivisorial k O`) if it is a place
of a curve `L / E` with `k ⊆ E`.

If `L / k` has finite transcendence degree, the restriction of `O` to a subfield `K ⊇ k` is trivial
or divisorial (`IsDivisorial.comap_algHom`). The reason is the residue part of Abhyankar's
inequality: the transcendence degree of the extension of residue fields is at most that of `L / K`.
A divisorial valuation also stays divisorial over an algebraic extension of the constants
(`IsDivisorial.extendScalars`). These results are used for canonical and pluricanonical forms in
`Lib.Birational` and `Lib.Pluricanonical`.

Reference: Kuhlmann, Elimination of ramification I, 2010, (1.2) and Lemma 2.5; Bourbaki, Commutative
Algebra, 1972, VI §10.
-/

namespace FunctionField

open IntermediateField Set

variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] {O : ValuationSubring L}

/-! ### Change of constants -/

section Constants

variable [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- A valuation ring that is divisorial over `k` is divisorial over every algebraic extension `F` of
`k` in `L`. -/
theorem IsDivisorial.extendScalars [Algebra.IsAlgebraic k F] (h : IsDivisorial k O) :
    IsDivisorial F O := by
  -- Replace the constants `E` of the curve by their algebraic closure `C`, which contains `F`.
  obtain ⟨E, constants, curve⟩ := h.exists_curve
  let C := algebraicClosure E L
  have mem (c : F) : algebraMap F L c ∈ C :=
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap.tower_top E)
  have inside : O.IsOver C := constants.of_isIntegral C
  exact ⟨h.ne_top, C.toSubfield.toIntermediateField mem, inside, C.trdeg_le.trans curve⟩

end Constants

/-! ### Restriction to a subfield -/

/-- If a discrete valuation ring contains a subfield, every element of the subfield has order
zero. -/
theorem _root_.ValuationSubring.IsOver.ord_algebraMap [Algebra K L] [IsDiscreteValuationRing O]
    (hO : O.IsOver K) (c : K) : ord O (algebraMap K L c) = 0 := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact ord_eq_zero (hO.valuation_algebraMap ne)

variable [Algebra k K] [Algebra k L]

/-- **Restriction of a divisorial valuation.** Let `L / k` have finite transcendence degree. A
divisorial valuation ring of `L` that does not contain the subfield `K` restricts to a divisorial
valuation ring of `K`. -/
theorem IsDivisorial.comap_algHom [FinTrdeg k L] (j : K →ₐ[k] L) (hO : IsDivisorial k O)
    (ne : O.comap j.toRingHom ≠ ⊤) : IsDivisorial k (O.comap j.toRingHom) := by
  -- Let `K` and `L` have dimensions `p` and `n`. Of the `n - 1` independent residues at most
  -- `n - p` are lost (Abhyankar).
  obtain ⟨n, hL⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k L)
  obtain ⟨p, hK⟩ :=
    Cardinal.lt_aleph0.1 ((trdeg_le_of_injective j j.injective).trans_lt (trdeg_lt_aleph0 k L))
  obtain ⟨-, -, u, hu⟩ := (isDivisorial_iff hL).1 hO
  obtain ⟨v, gauss⟩ : ∃ v : Fin (p - 1) → K, (O.valuation.comap j.toRingHom).IsGaussFamily k v :=
    hu.exists_comap j hK.ge hL.le (by grind [Fintype.card_fin])
  exact (isDivisorial_iff hK).2 ⟨(O.isOver_comap_iff j).2 hO.isOver, ne, v,
    gauss.of_isEquiv (O.isEquiv_valuation_comap _).symm⟩

end FunctionField


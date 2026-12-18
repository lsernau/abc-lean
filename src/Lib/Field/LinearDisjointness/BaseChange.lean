import Lib.Field.LinearDisjointness.FibrePower

/-!
# Base change of function fields

This file extends the field of constants of a function field `K / k` from `k` to a field `F`. An
extension `L / F` with an embedding `j` of `K` over `k` is a base change (`IsFieldBaseChange`) if it
is a fibre power with one factor: `L = F(j K)`, and algebraically independent elements of `K / k`
stay independent over `F`. For finitely generated `K`, the second condition says that `L / F` has
the same transcendence degree as `K / k` (`IsFieldBaseChange.of_trdeg_le`).

Base changes of a finitely generated `K` exist (`exists_isFieldBaseChange`). Let `k` have
characteristic zero and be algebraically closed in `K`, so that `K / k` is regular. Then `K` and `F`
are linearly disjoint in `L`, and `L` is the field of fractions of `F ⊗ K`
(`IsFieldBaseChange.isDisjointCompositum`). This is used for constant field extensions of curves
(`Lib.Curve.Extension.Constant`) and in `Lib.BDivisor.LogCanonical`.

Reference: Weil, *Foundations of Algebraic Geometry*, 1946; Lang, *Algebra*, 3rd ed., ch. VIII,
§§3-4.
-/

open IntermediateField Set

namespace FunctionField

variable {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L] [Algebra k K] [Algebra k L]
  [Algebra F L] {j : K →ₐ[k] L} {z : σ → K}

variable (F j) in
/-- The extension `L / F` is a base change of `K / k` along the embedding `j`: it is a fibre power
with the one copy `j K`. If `K` is the function field of a variety over `k`, then `L` is that of a
component of its base change to `F`. An example is `k(t) → F(t)`. -/
abbrev IsFieldBaseChange : Prop := IsFibrePower F fun _ : Unit ↦ j

/-- The copy of `K` generates a base change over `F`. -/
theorem IsFieldBaseChange.adjoin_range (h : IsFieldBaseChange F j) : adjoin F (range j) = ⊤ := by
  simpa [iUnion_const] using h.adjoin_eq_top

variable [Algebra k F] [IsScalarTower k F L]

namespace IsFieldBaseChange

/-! ### Criteria -/

/-- If the transcendence degree of `K / k` is finite and at most that of `L = F(j K)` over `F`, then
`L` is a base change of `K` to `F`. -/
theorem of_trdeg_le [FinTrdeg k K] (gen : adjoin F (range j) = ⊤)
    (le : Algebra.trdeg k K ≤ Algebra.trdeg F L) : IsFieldBaseChange F j := by
  obtain ⟨z, hz⟩ := exists_finset_isTranscendenceBasis k K
  have top : adjoin F (⋃ _ : Unit, range j) = ⊤ := by rwa [iUnion_const]
  have algebraic : Algebra.IsAlgebraic (Algebra.adjoin F (range fun p : Unit × z ↦ j p.2)) L :=
    ⟨fun _ ↦ isAlgebraic_of_mem_adjoin_iUnion (ι := fun _ ↦ j) hz (top.ge mem_top)⟩
  have basis : IsTranscendenceBasis F fun p : Unit × z ↦ j p.2 :=
    algebraic.isTranscendenceBasis_of_le_trdeg_of_finite F _
      (by simpa using hz.cardinalMk_eq_trdeg.trans_le le)
  exact ⟨top, .of_isTranscendenceBasis hz basis.1⟩

/-- If `F` is algebraic over `k`, then every compositum `L = F(j K)` is a base change of `K` to
`F`. -/
theorem of_isAlgebraic [Algebra.IsAlgebraic k F] (gen : adjoin F (range j) = ⊤) :
    IsFieldBaseChange F j where
  adjoin_eq_top := by simpa [iUnion_const]
  isFreeFamily _ _ hz := ((hz.1.map' j.injective).extendScalars F).comp _ Prod.snd_injective

/-! ### Properties -/

variable (h : IsFieldBaseChange F j)
include h

/-- A transcendence basis of `K / k` is also a transcendence basis over `F` of a base change of `K`
to `F`. -/
theorem isTranscendenceBasis (hz : IsTranscendenceBasis k z) : IsTranscendenceBasis F (j ∘ z) :=
  (IsFibrePower.isTranscendenceBasis h hz).comp_equiv (Equiv.punitProd σ).symm

/-- A base change has the same transcendence degree. -/
theorem trdeg_eq : Algebra.trdeg F L = Algebra.trdeg k K :=
  have ⟨_, hz⟩ := exists_isTranscendenceBasis k K
  (h.isTranscendenceBasis hz).cardinalMk_eq_trdeg.symm.trans hz.cardinalMk_eq_trdeg

/-- **Base change of a regular extension.** Let `k` have characteristic zero and be algebraically
closed in `K`. Then a base change `L` of `K` to `F` is a linearly disjoint compositum of `F` and `K`
over `k`, that is, the field of fractions of `F ⊗ K`. -/
theorem isDisjointCompositum [CharZero k] [IsIntegrallyClosedIn k K] :
    Field.IsDisjointCompositum (algebraMap k F) (j : K →+* L) :=
  .of_linearDisjoint (h.isFreeFamily.linearDisjoint_fieldRange ()) h.adjoin_range

end IsFieldBaseChange

variable (k K F) in
/-- A finitely generated extension `K / k` has a base change to every extension `F` of `k`. -/
theorem exists_isFieldBaseChange [fg : Algebra.EssFiniteType k K] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L)
      (j : K →ₐ[k] L), IsFieldBaseChange F j :=
  have ⟨_, free⟩ := exists_isFreeFamily F Unit fg
  have ⟨ι, h, _⟩ := free.exists_isFibrePower
  ⟨_, _, _, _, inferInstance, ι (), h⟩

end FunctionField

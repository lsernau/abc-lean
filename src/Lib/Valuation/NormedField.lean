import Lib.Analysis.Ultrametric
import Lib.Valuation.Extension.Basic

/-!
# The valuation ring of an ultrametric normed field

This file sets up the ring of integers of a field `Ω` with an ultrametric norm. It is the closed
unit ball `{x | ‖x‖ ≤ 1}`, as a valuation subring (`NormedField.unitBall Ω`); for `ℚ_p` it is `ℤ_p`.

If `Ω` is complete and `‖π‖ < 1`, this ring is `π`-adically complete
(`NormedField.isAdicComplete_span`), because the powers of the ideal `(π)` are closed balls. If
`K ⊆ Ω` is algebraically closed, `a ∈ K` has norm at most one and `n > 0`, then every `n`-th root
of the residue of `a` lifts to an `n`-th root of `a` in `K`
(`NormedField.exists_pow_eq_and_residue_eq`), because `Xⁿ - a` splits over the integers of `K`.

Completeness is used for the integers of `ℂ_p` (`Lib.Padic.Place.Integers`) and for Fontaine's ring
(`Lib.WittVector.Fontaine`). Roots are lifted in `New.Corollaries.FourTerm.FermatSeptic.Main`.
-/

open IsLocalRing IsUltrametricDist Polynomial

namespace NormedField

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {n : ℕ}

variable (Ω) in
/-- The valuation ring of an ultrametric normed field: the elements of norm at most one. -/
noncomputable abbrev unitBall : ValuationSubring Ω :=
  (valuation (K := Ω)).valuationSubring

/-- The valuation ring of a complete ultrametric field is `π`-adically complete if `‖π‖ < 1`. -/
theorem isAdicComplete_span [CompleteSpace Ω] {π : unitBall Ω} (lt : ‖π‖ < 1) :
    IsAdicComplete (Ideal.span {π}) (unitBall Ω) := by
  obtain rfl | ne := eq_or_ne π 0
  · simpa using IsAdicComplete.bot _
  -- The powers of `(π)` are balls, so the adic topology is that of the norm.
  have pos : 0 < ‖π‖ := by simpa
  have ball (n : ℕ) : ↑(Ideal.span {π} ^ n) = Metric.closedBall (0 : unitBall Ω) (‖π‖ ^ n) := by
    simp [Ideal.span_singleton_pow, Set.ext_iff, ← NNReal.coe_le_coe,
      (Valuation.valuationSubring.integers _).coe_span_singleton_eq_setOfPred_le_v_algebraMap]
  have adic : IsAdic (Ideal.span {π}) := by
    refine isAdic_iff.2 ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
    · simpa only [ball] using isOpen_closedBall _ (pow_pos pos n).ne'
    · simpa [ball] using (Metric.nhds_basis_closedBall_pow pos lt).mem_iff.1 hs
  exact adic.isAdicComplete_iff.2
    ⟨(isClosed_le continuous_nnNorm continuous_const).completeSpace_coe, inferInstance⟩

/-- An element of the unit ball has residue zero if and only if its norm is less than one. -/
theorem residue_eq_zero_iff (a : unitBall Ω) : residue (unitBall Ω) a = 0 ↔ ‖(a : Ω)‖ < 1 :=
  valuation.residue_eq_zero_iff_lt_one a

/-- Two elements of the unit ball have the same residue if and only if their distance is less than
one. -/
theorem residue_eq_residue_iff (a b : unitBall Ω) :
    residue (unitBall Ω) a = residue (unitBall Ω) b ↔ ‖(a : Ω) - b‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  rfl

/-- An element of the unit ball has nonzero residue if and only if its norm is one. -/
theorem residue_ne_zero_iff (a : unitBall Ω) : residue (unitBall Ω) a ≠ 0 ↔ ‖(a : Ω)‖ = 1 :=
  (residue_eq_zero_iff a).not.trans (not_lt.trans (LE.le.ge_iff_eq (a := ‖(a : Ω)‖) a.2))

/-- Let `K ⊆ Ω` be algebraically closed, let `a ∈ K` have norm at most one, and let `n > 0`.
Every `n`-th root of the residue of `a` is the residue of an `n`-th root of `a` in `K`. -/
theorem exists_pow_eq_and_residue_eq {K : Type*} [Field K] [Algebra K Ω] [IsAlgClosed K]
    {a : K} (ha : ‖algebraMap K Ω a‖ ≤ 1) (hn : 0 < n)
    {r : ResidueField (unitBall Ω)} (hr : r ^ n = residue _ ⟨_, ha⟩) :
    ∃ ρ, ρ ^ n = a ∧ ∃ h : ‖algebraMap K Ω ρ‖ ≤ 1, residue _ ⟨_, h⟩ = r := by
  -- Reduce the roots of `Xⁿ - a` in the ring of integers `W` of `K`.
  let W := (unitBall Ω).comap (algebraMap K Ω)
  let φ := (residue _).comp ((algebraMap K Ω).restrict W (unitBall Ω) fun _ mem ↦ mem)
  obtain ⟨ρ, root, reduces : φ ρ = r⟩ := W.exists_isRoot_map_eq (monic_X_pow_sub_C ⟨a, ha⟩ hn.ne') φ
    (by simpa [sub_eq_zero] using! hr)
  exact ⟨ρ, by simpa [sub_eq_zero, Subtype.ext_iff] using root, ρ.2, reduces⟩

end NormedField

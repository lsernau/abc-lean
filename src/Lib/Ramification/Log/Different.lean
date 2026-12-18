import Lib.CommAlg.Affine.JacobianCriterion
import Lib.Ramification.Log.Basic
import Lib.Valuation.Congruence
import Lib.Valuation.Inertia.Field
import Lib.Valuation.LocalAt

/-!
# The logarithmic different divides the degree

This file bounds the logarithmic different of an extension of valued fields by its degree, in any
number of variables and for a valuation that need not be discrete. A group `G` acts on a field `L`
of characteristic zero, preserves a valuation ring `O`, and commutes with `n`
derivations `d` that satisfy `|d a| ≤ |a|` on the fixed field (the exact conditions are
`IsLogBase`). The field `L` is algebraic over the fixed field. A subgroup `S` fixes elements
`t₁, …, tₙ`, whose Jacobian is `J = det (dⱼ tᵢ)`.

Then `|[G : S] J| ≤ |t₁ ⋯ tₙ|` (`IsLogBase.valuation_index_mul_det_le`): this is the trace
inequality of `Lib.Ramification.Log.Basic` for the element `1`. If the `tᵢ` are integers and
`|[G : S] J| = 1`, it gives `|∂a / ∂tᵢ| ≤ |a|` for all `a` fixed by `S`
(`IsLogBase.valuation_partial_le`). In residue characteristic `p`, integers of the fixed field that
are dual to the `dᵢ` have `p`-independent residues, over a subring that contains the `p`-th powers
of the residues of the fixed field (`IsLogBase.exists_linearIndependent`). The bound is used in
`Lib.Ramification.Log.Derivation` and for the integral models of `New.Period.IntegralModel`.

Reference: Cohen, Temkin, Trushin, Morphisms of Berkovich curves and the different function, 2016,
Thm 4.2.6(i), for curves; Serre, Local Fields, 1979, ch. III; Temkin, Metrization of differential
pluriforms, 2016, for the logarithmic different.
-/

open Derivation Matrix MulAction

variable {G : Type*} {L : Type} [Group G] [Field L] [MulSemiringAction G L] {O : ValuationSubring L}
  {K : Type*} [CommRing K] [Algebra K L] {n p : ℕ} {d : Fin n → Derivation K L L}
  {S : Subgroup G} {t : Fin n → L}

namespace ValuationSubring

section

variable [CharZero L] [Algebra.IsIntegral (FixedPoints.subfield G L) L]

/-- **The logarithmic different divides the degree.** Let the derivations `d` be logarithmic on the
fixed field of `G` (`IsLogBase`), and let a subgroup `S` fix `t₁, …, tₙ`. Then the index of `S`
times the Jacobian of `t` is at most `|t₁ ⋯ tₙ|` in absolute value: the index is a denominator of
`dlog t₁ ∧ … ∧ dlog tₙ`. Here `L` has characteristic zero and is algebraic over the fixed field; no
different is defined, and an infinite index counts as `0`. -/
theorem IsLogBase.valuation_index_mul_det_le (h : O.IsLogBase d G)
    (fixed : ∀ i, t i ∈ FixedPoints.subfield S L) :
    O.valuation (S.index * (jacobian d t).det) ≤ ∏ i, O.valuation (t i) := by
  simpa [mean_eq_self] using h.valuation_index_mul_det_mul_mean_le (Subfield.one_mem _) fixed

/-- **A bound for partial derivatives.** Let `|d x| ≤ |x|` on the fixed field of `G` (the exact
conditions are `IsLogBase`). Let a subgroup `S` fix `t₁, …, tₙ ∈ O` and an element `a` with
`d a = ∑ cⱼ d tⱼ`, so that `cᵢ = ∂a / ∂tᵢ`. The Jacobian `J` of `t` has `|[G : S] J| ≤ 1`. If
equality holds, then `|cᵢ| ≤ |a|`. -/
theorem IsLogBase.valuation_partial_le (h : O.IsLogBase d G)
    (fixed : ∀ i, t i ∈ FixedPoints.subfield S L) (mem : ∀ i, t i ∈ O)
    (extremal : O.valuation (S.index * (jacobian d t).det) = 1) {a}
    (ha : a ∈ FixedPoints.subfield S L) {c : Fin n → L}
    (chain : ∀ l, d l a = ∑ j, c j • d l (t j)) (i) :
    O.valuation (c i) ≤ O.valuation a := by
  -- Put `a` in place of `tᵢ`. This multiplies the Jacobian by `cᵢ`.
  let u := Function.update t i a
  have rows : jacobian d u = (jacobian d t).updateRow i (∑ j, c j • jacobian d t j) := by
    ext j l
    simp [u, updateRow_apply, Function.update_apply, apply_ite (d l), chain]
  calc _ = O.valuation (S.index * (jacobian d u).det) := by
        rw [rows, det_updateRow_sum, smul_eq_mul, mul_left_comm, map_mul, extremal, mul_one]
    _ ≤ ∏ j, O.valuation (u j) := h.valuation_index_mul_det_le <|
        (Function.forall_update_iff t fun _ x ↦ x ∈ FixedPoints.subfield S L).2
          ⟨ha, fun j _ ↦ fixed j⟩
    _ ≤ O.valuation a := by
        rw [← map_prod, Finset.prod_update_of_mem (Finset.mem_univ i), map_mul]
        exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ ↦ mem j))

end

open IsLocalRing in
/-- Let `O` have the residue characteristic `p`, let `|d a| ≤ |a|` on the fixed field of `G`
(`IsLogBase`), and let the integers `t₁, …, tₙ` of this field be dual to the derivations `dᵢ`. Then
the residues of `t` are `p`-independent: their monomials with exponents below `p` are independent
over a subring `C` of the residue field. For each integer `a` of the fixed field, `C` contains the
residue of `a ^ p`, and that of `a` if all `dᵢ a` lie in the maximal ideal. -/
theorem IsLogBase.exists_linearIndependent [CharP (ResidueField O) p]
    (h : O.IsLogBase d G) {t : Fin n → O} (fixed : ∀ i, (t i).1 ∈ FixedPoints.subfield G L)
    (dual : ∀ i j, d i (t j) = if i = j then 1 else 0) : ∃ C : Subring (ResidueField O),
      LinearIndependent C (fun α : Fin n → Fin p ↦ ∏ i, residue O (t i) ^ (α i : ℕ)) ∧
      ∀ a : O, a.1 ∈ FixedPoints.subfield G L → residue O a ^ p ∈ C ∧
        ((∀ i, O.valuation (d i a) < 1) → residue O a ∈ C) := by
  -- The derivations act on the ring `R` of the integers of the fixed field.
  let R := O.toSubring ⊓ (FixedPoints.subfield G L).toSubring
  have stable (i a) (ha : a ∈ R) : d i a ∈ R := by
    refine ⟨O.mem_of_valuation_le (h.apply_le ha.2 i) ha.1, fun g ↦ ?_⟩
    rw [← h.apply_smul, ha.2 g]
  let δ (i) : Derivation ℤ R R := ((d i).restrictScalars ℤ).restrictSubalgebra R (stable i)
  -- They keep the kernel of the reduction `π`, so they descend to its image `A`.
  let ρ : R →+* ResidueField O := (residue O).comp (Subring.inclusion inf_le_left)
  let A := ρ.range
  let π : R →+* A := ρ.rangeRestrict
  have zero_iff {a} : π a = 0 ↔ O.valuation a.1 < 1 :=
    Subtype.ext_iff.trans (O.residue_eq_zero_iff_valuation_lt_one _)
  have kernel (i a) (zero : π a = 0) : π (δ i a) = 0 := by
    rw [zero_iff] at zero ⊢
    exact lt_of_le_of_lt (h.apply_le a.2.2 i) zero
  let D (i) : Derivation ℤ A A :=
    .liftOfSurjective (f := π.toIntAlgHom) ρ.rangeRestrict_surjective (kernel i)
  have descends (i a) : D i (π a) = π (δ i a) :=
    Derivation.liftOfSurjective_apply (f := π.toIntAlgHom) ..
  -- There they are dual to the residues of `t`. Take for `C` the ring of their constants.
  let s (j) : R := ⟨t j, (t j).2, fixed j⟩
  have dual (i j) : δ i (s j) = if i = j then 1 else 0 :=
    Subtype.ext (by simpa [apply_ite Subtype.val] using! dual i j)
  let C : Subring A :=
    { carrier := {a | ∀ i, D i a = 0}
      mul_mem' := by simp +contextual
      one_mem' := by simp
      add_mem' := by simp +contextual
      zero_mem' := by simp
      neg_mem' := by simp }
  have independent : LinearIndependent C fun α : Fin n → Fin p ↦ ∏ i, π (s i) ^ (α i : ℕ) :=
    Derivation.linearIndependent_monomial (D := D) p C (fun i c ↦ c.2 i)
      (by simp [descends, dual, apply_ite π])
  -- The inclusion of `A` in the residue field maps `C` isomorphically onto its image.
  have embedded : LinearIndependent (C.map A.subtype)
      fun α : Fin n → Fin p ↦ A.subtype (∏ i, π (s i) ^ (α i : ℕ)) :=
    independent.map_of_surjective_injectiveₛ _ (A.subtype : A →+ ResidueField O)
      (C.equivMapOfInjective _ A.subtype_injective).surjective A.subtype_injective fun _ _ ↦ rfl
  refine ⟨C.map A.subtype, by simpa only [map_prod] using! embedded, fun a ha ↦ ?_⟩
  -- A `p`-th power is a constant, and so is an element whose derivatives reduce to zero.
  let b : R := ⟨a, a.2, ha⟩
  have power : π b ^ p ∈ C := by simp [C]
  have constant (lt : ∀ i, O.valuation (d i a) < 1) : π b ∈ C := fun i ↦
    (descends i b).trans (zero_iff.2 (lt i))
  exact ⟨⟨_, power, rfl⟩, fun lt ↦ ⟨_, constant lt, rfl⟩⟩

end ValuationSubring



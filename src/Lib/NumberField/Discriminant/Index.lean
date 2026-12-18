import Lib.Group.PermutationIndex
import Lib.LinearAlgebra.Rank.Factorization
import Lib.Valuation.Inertia.Lift

/-!
# Inertia and the discriminant

This file bounds from below the power of a prime `p` in the discriminant of a number field `K`. Let
`O` be a valuation ring above `p` in an algebraically closed field `E`. Modulo `O` the trace form of
`K` has rank at most the number of different reductions of the embeddings `K → E`.

The index of a permutation is the number of points minus the number of cycles; it is the sum of
`ℓ - 1` over the cycle lengths `ℓ`. An inertia element permutes the embeddings and keeps their
reductions, so `p` to its index divides the discriminant (`pow_sum_cycleType_sub_one_dvd_discr`).
The count of number fields uses this (`Lib.NumberField.Discriminant.FieldCounts`). In particular
inertia fixes `K` unless `p` divides the discriminant (`Lib.Valuation.Inertia.FrobeniusLift`).

Reference: J. Wang, Malle's conjecture for S_n × A for n = 3, 4, 5, 2017, §2 (the tame case, with
equality); Malle 2002.
-/

open IsLocalRing

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
  {O : ValuationSubring E} {p : ℕ} [Fact p.Prime]

/-- **The index bound.** Let `σ` lie in the inertia group of a valuation ring above the prime `p`.
Then `p` to the index of `σ`, as a permutation `τ ↦ σ ∘ τ` of the embeddings of `K` (their number
minus the number of cycles), divides the discriminant of `K`. -/
theorem pow_sum_cycleType_sub_one_dvd_discr [DecidableEq (K →ₐ[ℚ] E)] (above : O.valuation p < 1)
    {σ : Gal(E/ℚ)} (inertial : σ ∈ O.inertia Gal(E/ℚ)) :
    p ^ ((Equiv.Perm.cycleType (α := K →ₐ[ℚ] E) (AlgEquiv.arrowCongr .refl σ)).map (· - 1)).sum ∣
      (discr K).natAbs := by
  -- The embeddings `τ` map the integers of `K` into `O`. The reduction of the trace matrix of an
  -- integral basis `b` is `A Aᵀ`, where `A i τ` is the residue of `τ (b i)`.
  set π : Equiv.Perm (K →ₐ[ℚ] E) := AlgEquiv.arrowCongr .refl σ
  have := O.charP_residueField Fact.out above
  let ι (τ : K →ₐ[ℚ] E) : 𝓞 K →+* O := (τ.toRingHom.comp (algebraMap _ K)).codRestrict O fun x ↦
    O.map_mem_of_isIntegral τ.toRingHom (by simp) x.2
  have trace_eq (x : 𝓞 K) : (Algebra.trace ℤ (𝓞 K) x : O) = ∑ τ, ι τ x := by
    ext
    simpa [ι, ← Algebra.coe_trace_int] using trace_eq_sum_embeddings E (K := ℚ) (x := (x : K))
  let b := RingOfIntegers.basis K
  let A := Matrix.of fun i τ ↦ residue O (ι τ (b i))
  have traceMatrix_eq : (Algebra.traceMatrix ℤ b).map (↑) = (A * A.transpose :) := by
    ext i j
    simpa [A, Matrix.mul_apply] using congrArg (residue O) (trace_eq (b i * b j))
  -- As `σ` keeps residues, the columns of `A` are constant on the cycles of `π`.
  have col_eq (τ) : A.col (π τ) = A.col τ :=
    funext fun i ↦ O.residue_eq_iff_valuation_sub_lt_one.2 (inertial _ (ι τ (b i)).2)
  have rank_le : (A * A.transpose).rank + (π.cycleType.map (· - 1)).sum ≤
      Fintype.card (K →ₐ[ℚ] E) := by
    grw [Matrix.rank_mul_le_left, A.rank_eq_finrank_span_cols,
      finrank_span_le_ncard _ (Set.finite_range _),
      Equiv.Perm.ncard_range_add_sum_cycleType_le col_eq]
  rw [AlgHom.card, ← RingOfIntegers.rank, Module.finrank_eq_card_chooseBasisIndex] at rank_le
  rw [← Int.natCast_dvd, Nat.cast_pow]
  exact Matrix.pow_dvd_det_of_add_rank_le (K := ResidueField O) (by rwa [traceMatrix_eq])

end NumberField

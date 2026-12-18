import Lib.Derivation.Basic
import Lib.Field.Transcendence.Dimension
import Lib.Polynomial.Divisibility.Relations
import Lib.Valuation.Gauss.Family
import Lib.Valuation.IntegralClosure.HeightOne
import Lib.Valuation.LocalAt

/-!
# Algebraically independent residues

This file treats the transcendence degree of the residue field of a valuation ring `O` of a field
`K` that contains a field of constants `k`. Valuations are multiplicative. A *Gauss family* over `k`
(`Valuation.IsGaussFamily`) is a family `u` in `O` at which every polynomial over `k` has the value
of its largest coefficient. As the nonzero constants have value one, this says that the residues of
`u` are algebraically independent over `k` (`IsOver.isGaussFamily_iff`).

The ring `O` then contains the whole field `k(u)` (`IsGaussFamily.isOver_adjoin`). If `K / k` has
transcendence degree `n`, a normal `k`-algebra that `O` dominates, has the fraction field `K` and
contains `n - 1` such functions is `O` (`Dominates.coe_eq_of_trdeg_le`), by Prüfer's theorem. This
is used for divisorial valuations (`Lib.Valuation.Divisorial.Basic`) and for models.

Reference: Kuhlmann, *Elimination of ramification I: the generalized stability theorem*, 2010 (arXiv
1003.5678), Lemma 2.5; Bourbaki, *Commutative Algebra*, 1972, VI §10.
-/

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}
  {O : ValuationSubring K} {A B : Subalgebra k K}

open MvPolynomial

/-! ### Independent residues -/

variable {u : ι → K}

/-- If `O` contains `k`, then `u` is a Gauss family over `k` if and only if every nonzero polynomial
over `k` has value one at `u`. -/
theorem _root_.ValuationSubring.IsOver.isGaussFamily_iff (hO : O.IsOver k) :
    O.valuation.IsGaussFamily k u ↔
      ∀ P : MvPolynomial ι k, P ≠ 0 → O.valuation (aeval u P) = 1 := by
  refine ⟨fun hu P hP ↦ ?_, fun units ↦ ⟨fun i ↦ ?_, fun P d ↦ ?_⟩⟩
  · -- The value of `P` is at most one, and at least that of a nonzero coefficient.
    obtain ⟨d, ne⟩ := ne_zero_iff.1 hP
    exact le_antisymm (O.valuation.map_aeval_le (fun _ ↦ hO.valuation_le_one _) hu.le_one)
      ((hO.valuation_algebraMap ne).ge.trans (hu.coeff_le P d))
  · simpa using (units (X i) (X_ne_zero i)).le
  · -- A coefficient has value at most one, which is the value of `P ≠ 0`.
    obtain rfl | hP := eq_or_ne P 0
    · simp
    · exact units P hP ▸ hO.valuation_le_one _

/-- A valuation ring that contains `k` and has the Gauss family `u` contains the whole field
`k(u)`. -/
theorem _root_.Valuation.IsGaussFamily.isOver_adjoin (hu : O.valuation.IsGaussFamily k u)
    (hO : O.IsOver k) : O.IsOver (IntermediateField.adjoin k (.range u)) :=
  fun c ↦ (hu.exists_valuation_eq_valuation_algebraMap c.2).elim fun a eq ↦
    O.mem_of_valuation_le eq.le (hO a)

/-! ### Normal local rings that are valuation rings -/

open IntermediateField Set

/-- If `n` functions `u` are algebraically independent in a field `K` of transcendence degree at
most `n + 1`, then `K` has transcendence degree at most one over `k(u)`. -/
theorem _root_.AlgebraicIndependent.trdeg_adjoin_le_one [Fintype ι] (hu : AlgebraicIndependent k u)
    (dim : Algebra.trdeg k K ≤ Fintype.card ι + 1) : Algebra.trdeg (adjoin k (range u)) K ≤ 1 := by
  rwa [← hu.trdeg_adjoin_add_card, add_comm _ 1, Cardinal.add_nat_le_add_nat_iff] at dim

/-- Let `O` dominate a ring `B` that is integrally closed in `K` and contains `O ∩ k` and a Gauss
family `u`. If `K` is algebraic over `k(u)`, then `B = O`. -/
theorem Dominates.coe_eq_of_isGaussFamily {R : Type*} [CommRing R] [Algebra R K]
    {B : Subalgebra R K} [IsIntegrallyClosedIn B K] (hO : Dominates O B)
    (constants : ∀ c : k, algebraMap k K c ∈ O → algebraMap k K c ∈ B) (mem : ∀ i, u i ∈ B)
    (gauss : O.valuation.IsGaussFamily k u)
    (algebraic : ∀ a : K, IsAlgebraic (adjoin k (range u)) a) : (B : Set K) = O := by
  -- The ring `B` contains the valuation ring `G` of `F = k(u)`.
  let F := adjoin k (range u)
  let G := O.comap (algebraMap F K)
  have : FaithfulSMul G K :=
    (faithfulSMul_iff_algebraMap_injective ..).2 (F.val.injective.comp G.subtype_injective)
  have integers (c : G) : algebraMap G K c ∈ B := gauss.mem_of_mem_adjoin (B := B.toSubring) mem
    (by simpa) hO.inv_mem c.1.2 (O.valuation_le_one ⟨_, c.2⟩)
  exact hO.subset.antisymm fun a ha ↦ hO.mem_of_isAlgebraic integers ha
    ((IsFractionRing.isAlgebraic_iff G F K).2 (algebraic a))

/-- **The local ring of a prime divisor on a normal variety is a valuation ring.** Let `O` dominate
a normal `k`-algebra `B` with fraction field `K` of transcendence degree at most `n + 1` over `k`.
If `B` contains `n` functions with independent residues, then `B = O`. -/
theorem Dominates.coe_eq_of_trdeg_le [Fintype ι] [IsFractionRing B K]
    [IsIntegrallyClosedIn B K] (hO : Dominates O B) (mem : ∀ i, u i ∈ B)
    (free : O.valuation.IsGaussFamily k u) (dim : Algebra.trdeg k K ≤ Fintype.card ι + 1) :
    (B : Set K) = O := by
  -- The ring `B` contains the field `F = k(u)`, and it belongs to a curve over `F`.
  let F := adjoin k (range u)
  have isOver : O.IsOver F := free.isOver_adjoin (.of_subalgebra_subset hO.subset)
  have constants (x : F) : x.1 ∈ B := free.mem_of_mem_adjoin (B := B.toSubring) mem
    (fun c _ ↦ B.algebraMap_mem c) hO.inv_mem x.2 (isOver.valuation_le_one x)
  let B' : Subalgebra F K := { B with algebraMap_mem' := constants }
  have : IsFractionRing B' K := ‹_›
  have : IsIntegrallyClosedIn B' K := ‹_›
  exact Dominates.coe_eq_of_trdeg_le_one (B := B') ⟨hO.subset, hO.inv_mem⟩
    (free.algebraicIndependent.trdeg_adjoin_le_one dim)

end FunctionField

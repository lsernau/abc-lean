import Lib.Pluricanonical.Logarithmic
import Lib.Field.LinearDisjointness.BaseChange
import Lib.Valuation.Extension.Basic
import Lib.Valuation.Divisorial.Basic

/-!
# Sections under extension of the constants

This file descends functions with bounded poles from a base change of a function field. Let `K / k`
be a function field in characteristic zero and `L / F` a base change: `L` is generated over `F` by a
copy `j(K)` and has the same transcendence degree. A prime divisor is a divisorial valuation ring,
on any model.

Take a function `a ≠ 0` for each prime divisor `O` of `K`. If a function on `L` is, for each `O`
separately, an `F`-linear combination of members of `a⁻¹ O`, then it is one of functions that lie in
all these modules (`mem_span_of_forall_isDivisorial`), by linear disjointness. Local coordinates
on `K` stay coordinates on `L` (`IsLocalCoordinates.baseChange`). Both results are used in
`Lib.Pluricanonical.Values` and `Lib.BDivisor.LogCanonical`.
-/

namespace FunctionField

open IntermediateField Set Submodule

variable {k K F L : Type} [Field k] [Field K] [Field F] [Field L] [Algebra k K] [Algebra F L]
  [Algebra k F] [Algebra k L] [IsScalarTower k F L] [CharZero k] {j : K →ₐ[k] L}

omit [CharZero k] in
/-- Let `L / F` be a base change of `K / k` along `j`. Coordinates on a ring `B ⊆ K` are
coordinates on `F[j B]`. -/
theorem IsLocalCoordinates.baseChange {σ : Type} [Fintype σ] {B : Subalgebra k K} {u : σ → K}
    (hu : IsLocalCoordinates B u) (hj : IsFieldBaseChange F j) :
    IsLocalCoordinates (Algebra.adjoin F (j '' B)) (j ∘ u) :=
  hu.adjoin hj.adjoin_range (hj.isTranscendenceBasis hu.basis).trdeg_eq_fintypeCard.ge

/-- **Descent of sections of a divisor.** Let `L / F` be a base change of `K / k` along `j`, in
characteristic zero, and let
`f ∈ L`. Suppose that at each prime divisor `O` of `K` there is a function `a ≠ 0` such that
`j a * f` lies in the ring `F[j O]`, and all `c` with `a * c ∈ O` lie in a given set `S O`. Then `f`
is an `F`-linear combination of functions on `K` that lie in all `S O`. Think of `S O` as the stalk
of a divisor, with local equation `a`. -/
theorem mem_span_of_forall_isDivisorial {S : ValuationSubring K → Set K} {f : L}
    (hj : IsFieldBaseChange F j)
    (at_divisor : ∀ O, IsDivisorial k O →
      ∃ a ≠ 0, (∀ c, a * c ∈ O → c ∈ S O) ∧ j a * f ∈ Algebra.adjoin F (j '' O)) :
    f ∈ span F (j '' {c | ∀ O, IsDivisorial k O → c ∈ S O}) := by
  algebraize [j.toRingHom]
  -- Fix a transcendence basis `z` of `K / k`.
  obtain ⟨s, hz⟩ := exists_isTranscendenceBasis k K
  set z : s → K := (↑)
  -- The ring `F[j A]` is the span of `j A` over `F`.
  have mem_span {A : Subalgebra k K} {a : K} (mem : j a * f ∈ Algebra.adjoin F (j '' A)) :
      a • f ∈ span F (j '' A) := by
    rw [Algebra.smul_def]
    exact (Algebra.adjoin_coe_eq_span F (A.map j)).le mem
  -- The function has a denominator in `K`: any divisor gives one, and an algebraic `K` spans `L`.
  obtain ⟨g, ne, A, denominator⟩ :
      ∃ g ≠ 0, ∃ A : Subalgebra k K, j g * f ∈ Algebra.adjoin F (j '' A) := by
    obtain empty | ⟨⟨i⟩⟩ := isEmpty_or_nonempty s
    · have algebraic := hz.isEmpty_iff_isAlgebraic.1 empty
      refine ⟨1, one_ne_zero, ⊤, ?_⟩
      rw [← adjoin_toSubalgebra_of_isAlgebraic
        (forall_mem_image.2 fun a _ ↦ ((algebraic.1 a).algHom j).tower_top F)]
      simp [hj.adjoin_range]
    · obtain ⟨O, hO⟩ := hz.exists_isDivisorial i
      obtain ⟨a, ne, -, product⟩ := at_divisor O hO
      exact ⟨a, ne, hO.isOver.toSubalgebra, product⟩
  -- The field `K` is regular over the algebraic closure `E` of `k` in it.
  let E := algebraicClosure k K
  have : CharZero E := Algebra.charZero_of_charZero k E
  have basis : IsTranscendenceBasis E z := (Algebra.IsAlgebraic.isTranscendenceBasis_iff k E).1 hz
  -- It is free from the algebraic closure `C` of `F` in `L`, which contains `E`.
  let C : IntermediateField E L := (algebraicClosure F L).toSubfield.toIntermediateField fun c ↦
    mem_algebraicClosure_iff.2 (((mem_algebraicClosure_iff.1 c.2).algHom j).tower_top F)
  have free : AlgebraicIndependent C (j ∘ z) := (hj.isTranscendenceBasis hz).1.algebraicClosure
  -- Hence `K` is linearly disjoint over `E` from `C`, and so from `E(F) ⊆ C`.
  have over_closure : (IsScalarTower.toAlgHom E K L).fieldRange.LinearDisjoint C :=
    linearDisjoint_of_algebraicIndependent basis free
  have disjoint : (adjoin E (range (algebraMap F L))).LinearDisjoint K :=
    over_closure.symm'.of_le_left <| adjoin_le_iff.2 <| range_subset_iff.2 fun a ↦
      ⟨⟨_, (algebraicClosure F L).algebraMap_mem a⟩, rfl⟩
  -- So the conditions at the single divisors `O`, which are rings over `E`, hold together.
  refine mem_span_image_of_forall_mul_mem disjoint ne (mem_span denominator)
    fun c inherits O hO ↦ show c ∈ S O from ?_
  -- A coefficient `c` of `f` inherits from `f` that its product with `a` is regular at `O`.
  obtain ⟨a, -, test, product⟩ := at_divisor O hO
  have regular : a * c ∈ O := inherits _ hO.extendScalars.isOver.toSubalgebra.toSubmodule
    (mem_span (A := hO.isOver.toSubalgebra) product)
  exact test c regular

end FunctionField

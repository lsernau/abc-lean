import Lib.CommAlg.Affine.JacobianCriterion
import Lib.CommAlg.Affine.GenericPoint
import Lib.Curve.FunctionField
import Lib.Valuation.Derivation.Coordinates
import Lib.Valuation.Derivation.LogDual
import Lib.Valuation.Divisorial.Basic

/-!
# Krull's theorem on poles

This file shows that a rational function on a smooth affine variety that is not regular has a pole
along a prime divisor. Let `R` be a `k`-algebra, essentially of finite type, with fraction field `K`
and étale coordinates `z`: a transcendence basis in `R` whose differentials generate those of `R`
(`IsLocalCoordinates`).

An element of `K` outside `R` lies outside a discrete valuation ring `O` that is a localisation of
`R` (`IsLocalCoordinates.mem_of_forall_isDiscreteValuationRing`), since `R` is normal and
Noetherian. In characteristic zero all coordinates but one have algebraically independent residues
at such a ring, so `O` is divisorial (`IsLocalCoordinates.isDivisorial`). For on the functions of
these coordinates the partial derivatives preserve the maximal ideal, so a relation between the
residues could be differentiated. Regularity is tested in this way in `Lib.Pluricanonical.Values`
and `Lib.BDivisor.LogCanonical`.

Reference: Matsumura, Commutative Ring Theory, 1986, Theorem 11.5.
-/

namespace FunctionField

open Set

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {a : K}

/-! ### Derivations that preserve a valuation ring -/

/-- Let the derivation `D` map `O` into itself. If `1 ≤ |D a|`, then `a` divides every member of the
maximal ideal. -/
theorem valuation_le_of_one_le_valuation_apply {D : Derivation k K K} (stable : ∀ b ∈ O, D b ∈ O)
    (unit : 1 ≤ O.valuation (D a)) {b : K} (hb : O.valuation b < 1) :
    O.valuation b ≤ O.valuation a := by
  -- By the Leibniz rule, `a` is not a product of two elements of the maximal ideal.
  have small {b c} (hb : O.valuation b < 1) (hc : O.valuation c < 1) :
      O.valuation (D c * b) < 1 :=
    O.valuation_mul_lt_one (stable c (O.mem_of_valuation_le_one c hc.le)) hb
  by_contra! larger
  obtain ⟨c, rfl : c * b = a⟩ := (O.valuation_le_iff ..).1 larger.le
  have hc : O.valuation c < 1 :=
    lt_of_mul_lt_mul_right' (a := O.valuation b) (by simpa using larger)
  exact unit.not_gt (by simpa [mul_comm] using O.valuation.map_add_lt (small hb hc) (small hc hb))

/-- Let the derivations `D j` of `K` map `O` into itself. For some index `i`, each member of the
maximal ideal that `D i` kills is mapped into the maximal ideal by all `D j`. For partial
derivatives, `D i` is one that is transversal to the divisor of `O`. -/
theorem exists_forall_valuation_lt_one [Nonempty ι] {D : ι → Derivation k K K}
    (stable : ∀ j, ∀ b ∈ O, D j b ∈ O) :
    ∃ i, ∀ a, O.valuation a < 1 → D i a = 0 → ∀ j, O.valuation (D j a) < 1 := by
  -- Otherwise some `D i π` is a unit, with `π` in the maximal ideal. For this `i` take an `a` with
  -- `D i a = 0` and a unit `D j a`. Then `a` divides `π = b a`, and so `D i π = a D i b`.
  by_contra! exception
  obtain ⟨π, lt, -, i, unit : 1 ≤ O.valuation (D i π)⟩ := exception (Classical.arbitrary ι)
  obtain ⟨a, ha, zero : D i a = 0, j, large : 1 ≤ O.valuation (D j a)⟩ := exception i
  obtain ⟨b, rfl : b * a = π⟩ :=
    (O.valuation_le_iff ..).1 (valuation_le_of_one_le_valuation_apply (stable j) large lt)
  exact unit.not_gt (by simpa [zero, mul_comm] using O.valuation_mul_lt_one (stable i b b.2) ha)

/-! ### Poles along prime divisors -/

variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ι]
  {R : Subalgebra k K} {O : ValuationSubring K} {a : K} {z : ι → K}

open MvPolynomial in
/-- In characteristic zero, let a valuation ring `O` contain `k` and a transcendence basis `z`, and
be stable under the partial derivatives with respect to `z`. Then for some `i` the residues of the
`z j` with `j ≠ i` are algebraically independent over `k`. -/
theorem _root_.IsTranscendenceBasis.exists_isGaussFamily_of_partials_mem [Nonempty ι]
    (hz : IsTranscendenceBasis k z) (hO : O.IsOver k) (regular : ∀ j, z j ∈ O)
    (stable : ∀ j, ∀ a ∈ O, partials k z j a ∈ O) :
    ∃ i : ι, O.valuation.IsGaussFamily k fun j : {j // j ≠ i} ↦ z j := by
  -- On the functions that one of them, `∂/∂zᵢ`, kills, the partial derivatives preserve the maximal
  -- ideal.
  classical
  obtain ⟨i, keeps⟩ := exists_forall_valuation_lt_one stable
  -- So the polynomials `P` in the other coordinates `x` with `P(x)` in the maximal ideal are stable
  -- under partial derivatives.
  let x (j : {j // j ≠ i}) := z j
  have derivative (j) (P : MvPolynomial _ k) (lt : O.valuation (aeval x P) < 1) :
      O.valuation (aeval x (pderiv j P)) < 1 := by
    -- By the chain rule `∂/∂zⱼ` acts on `P(x)` as the partial derivative, and `D i` kills it.
    have others (l : {j // j ≠ i}) : i ≠ l := l.2.symm
    have killed : partials k z i (aeval x P) = 0 := by
      simp [Derivation.map_aeval_eq_sum_pderiv, x, hz.1.partials_apply, others]
    simpa [Derivation.map_aeval_eq_sum_pderiv, x, hz.1.partials_apply, Subtype.coe_inj] using
      keeps _ lt killed j
  -- They include no nonzero constant, hence no nonzero polynomial.
  have constant (c) (lt : O.valuation (aeval x (C c : MvPolynomial _ k)) < 1) : c = 0 :=
    by_contra fun ne ↦ by simp [hO.valuation_algebraMap ne] at lt
  refine ⟨i, hO.isGaussFamily_iff.2 fun P ne ↦ le_antisymm ?_ (not_lt.1 fun lt ↦ ne ?_)⟩
  · exact (O.valuation_le_one_iff _).2 (eval₂_mem (fun _ _ ↦ hO _) (by simp [regular]))
  · exact eq_zero_of_pderiv_stable derivative constant lt

/-- In characteristic zero, a valuation ring `O ≠ K` over `k` is divisorial if it contains a
transcendence basis and is stable under its partial derivatives. -/
theorem _root_.IsTranscendenceBasis.isDivisorial (hz : IsTranscendenceBasis k z)
    (hO : O.IsOver k) (ne_top : O ≠ ⊤) (regular : ∀ j, z j ∈ O)
    (stable : ∀ j, ∀ a ∈ O, partials k z j a ∈ O) : IsDivisorial k O := by
  -- The ring contains the field of all coordinates but one.
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact .of_curve k hO ne_top (by simp [hz.trdeg_eq_fintypeCard])
  obtain ⟨i, free⟩ := hz.exists_isGaussFamily_of_partials_mem hO regular stable
  exact ⟨ne_top, _, free.isOver_adjoin hO, by simp [(hz.adjoin_ne i).trdeg_eq_fintypeCard]⟩

namespace IsLocalCoordinates

omit [Fintype ι] in
/-- If a valuation ring `O` is the localisation of `R` at its centre, then coordinates on `R` are
coordinates on `O`. -/
theorem valuationSubring {A : Type} [CommRing A] [Algebra A K] {R : Subalgebra A K}
    (hz : IsLocalCoordinates R z) (eq : (localAt R O : Set K) = O) :
    IsLocalCoordinates (ValuationSubring.IsOver.of_subalgebra_subset eq.le).toSubalgebra z := by
  convert hz.localAt O
  exact SetLike.ext' eq.symm

/-- Let `R` have étale coordinates over a field of characteristic zero. A discrete valuation ring
that is the localisation of `R` at its centre is divisorial. -/
theorem isDivisorial [IsDiscreteValuationRing O] (hz : IsLocalCoordinates R z)
    (eq : (localAt R O : Set K) = O) : IsDivisorial k O := by
  -- The ring is not the whole field, and the partial derivatives map it into itself.
  have ne_top : O ≠ ⊤ := by
    rintro rfl
    exact IsDiscreteValuationRing.not_isField (⊤ : ValuationSubring K) (Field.toIsField _)
  have chart := hz.valuationSubring eq
  exact hz.basis.isDivisorial (.of_subalgebra_subset eq.le) ne_top chart.mem
    fun j _ ↦ chart.partials_mem j

/-- **Poles lie on prime divisors.** Let `A` be a normal noetherian domain, and let the
`A`-subalgebra `R` of `K` have finitely many étale coordinates `z` (`IsLocalCoordinates`): it is
essentially of finite type with fraction field `K`, and the `z i ∈ R` are algebraically independent
with differentials that generate those of `R`. So `R` is normal and noetherian. An element of `K`
lies in `R` if it lies in each discrete valuation ring `O` that is the localisation of `R` at the
centre of `O`. -/
theorem mem_of_forall_isDiscreteValuationRing {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra A K] {R : Subalgebra A K}
    (hz : IsLocalCoordinates R z)
    (regular : ∀ O : ValuationSubring K,
      (localAt R O : Set K) = O → IsDiscreteValuationRing O → a ∈ O) : a ∈ R := by
  obtain ⟨_, _⟩ := id hz
  have := hz.isIntegrallyClosed
  have := Algebra.EssFiniteType.isNoetherianRing A R
  by_contra notMem
  obtain ⟨O, eq, pole⟩ := exists_coe_localAt_eq_and_notMem notMem
  -- The ring `O` is essentially of finite type, so noetherian, and not a field. So it is discrete.
  have : IsNoetherianRing O := (hz.valuationSubring eq).essFiniteType.isNoetherianRing
  have notField : ¬IsField O := fun field ↦ by
    obtain ⟨b, rfl⟩ := IsFractionRing.surjective_iff_isField.2 field a
    exact pole b.2
  exact pole (regular O eq ⟨mt IsLocalRing.isField_iff_maximalIdeal_eq.2 notField⟩)

end IsLocalCoordinates

end FunctionField

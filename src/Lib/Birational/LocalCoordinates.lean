import Lib.Valuation.Gauss.ValuationRing
import Lib.Pluricanonical.Basic
import Lib.Birational.Growth
import Lib.WittJet.Weight
import Lib.Valuation.AbsoluteValue.Real
import Lib.Valuation.IntegralClosure.Domination
import Lib.Valuation.LinearAlgebra.MaxValue
import Lib.Derivation.Wronskian
import Lib.Curve.Divisor.Basic
import Lib.Valuation.Derivation.Modulo

/-!
# Local coordinates at a prime divisor

This file provides étale coordinates at a prime divisor of a function field `K / k` of
characteristic zero; a prime divisor is given by its (divisorial) valuation ring `O`. *Local
coordinates* are a transcendence basis `z` in `O` such that the `dzⱼ` generate the differentials
of `O` (`IsLocalCoordinates`).

They exist (`IsDivisorial.exists_isLocalCoordinates`): take functions `u` with algebraically
independent residues and a uniformizer, which is a coordinate on the curve `K / k(u)`. In such
coordinates, a bound on the logarithmic derivatives of the `zⱼ` holds for every function
(`IsLocalCoordinates.div_mem_of_isDerivationMod`). Over any intermediate field, `K` has coordinates
in `O` whose partial derivatives preserve `O` (`IsDivisorial.exists_forall_partials_mem`). These
facts serve to compute orders of differential forms (`Lib.Birational.Canonical`) and to extend
logarithmic vector fields.
-/

namespace FunctionField

open IntermediateField Set

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {z : σ → K} {i : σ}
  {O : ValuationSubring K}

/-! ### Rings with coordinates -/

namespace IsLocalCoordinates

variable [CharZero k] [IsDiscreteValuationRing O] {hO : O.IsOver k}
  (hz : IsLocalCoordinates hO.toSubalgebra z) {a : K}
include hz

/-- If `z` are coordinates on a discrete valuation ring, each `z i` that is not a unit is a
uniformizer. -/
theorem ord_eq_one (ne_one : O.valuation (z i) ≠ 1) : ord O (z i) = 1 := by
  -- As `∂zᵢ/∂zᵢ = 1` is a unit, `z i` divides a uniformizer `π`.
  classical
  obtain ⟨π, π_ne, hπ⟩ := exists_ord_eq O 1
  have ne := hz.basis.1.ne_zero i
  have lt : O.valuation (z i) < 1 := (O.valuation_le_one ⟨_, hz.mem i⟩).lt_of_ne ne_one
  have divides : O.valuation π ≤ O.valuation (z i) := valuation_le_of_one_le_valuation_apply
    (fun _ ↦ hz.partials_mem (k := k) i) (by simp [hz.basis.1.partials_apply])
    (valuation_lt_one_of_ord_eq_one hπ)
  have le : ord O (z i) ≤ ord O π :=
    (div_mem_iff_ord_le ne).1 (O.div_mem_of_valuation_le divides) π_ne
  exact (le.trans_eq hπ).antisymm ((ord_pos_iff ne).2 lt)

/-- **A bound on the logarithmic derivatives of coordinates holds for all functions.** Let `z` be
coordinates on the discrete valuation ring `O`. Let `φ : K → B` be a homomorphism of fields and
`N ⊆ B` an `O`-module through `φ`. Let `δ : K → B`
satisfy `δ (a b) = φ a δ b + φ b δ a`, be additive on `O` modulo `N`, and map `k` into `N`. If all
`δ (z j) / φ (z j)` lie in `N`, then so does `δ a / φ a` for every unit `a` of `O`, and for every
function `a` if some `z j` vanishes at `O`. The examples are a derivation, with `φ` the identity,
and the map `δ` of lifts `a ↦ a ^ p + p δ a` of Frobenius for almost all `p`; there `B` is an
ultraproduct of reductions modulo `p`, and `φ a` is the class of the `a ^ p`. -/
theorem div_mem_of_isDerivationMod {B : Type} [Field B] {φ : K →+* B} {N δ}
    (h : IsDerivationMod O φ N δ)
    (constants : ∀ c, δ (algebraMap k K c) ∈ N) (log : ∀ j, δ (z j) / φ (z j) ∈ N)
    (unit : (∀ j, O.valuation (z j) = 1) → O.valuation a = 1) : δ a / φ a ∈ N := by
  -- It takes the ring into `N`, so it is logarithmic on the units.
  have on_z (j) : δ (z j) ∈ N := by
    simpa [mul_div_cancel₀, hz.basis.1.ne_zero j] using h.mul_mem _ (hz.mem j) _ (log j)
  have regular : ∀ b : hO.toSubalgebra, δ b ∈ N :=
    h.apply_mem_of_span_eq_top hz.span_eq_top hO.toSubalgebra.val.toRingHom (·.2) constants on_z
  have units {b} (hb : O.valuation b = 1) : δ b / φ b ∈ N :=
    h.div_mem_of_inv_mem (O.mem_of_valuation_le_one _ (by simp [hb]))
      (regular ⟨b, O.mem_of_valuation_le_one b hb.le⟩)
  obtain all | ⟨i, ne_one⟩ := forall_or_exists_not fun j ↦ O.valuation (z j) = 1
  · exact units (unit all)
  -- The vanishing coordinate is a uniformizer, so `b = a / z i ^ ord a` is a unit.
  obtain rfl | ne := eq_or_ne a 0
  · simp
  have value : O.valuation a = O.valuation (z i) ^ ord O a :=
    O.isEquiv_discreteValuation.eq_zpow_ord (hz.ord_eq_one ne_one) ne
  let b := Units.mk0 a ne / .mk0 _ (hz.basis.1.ne_zero i) ^ ord O a
  have log_b : (h.log b).toAdd ∈ N := units (by simp [b, ← value, ne])
  have difference : δ a / φ a - ord O a • (δ (z i) / φ (z i)) ∈ N := by
    rwa [map_div, map_zpow] at log_b
  simpa using add_mem difference (zsmul_mem (log i) (ord O a))

end IsLocalCoordinates

/-! ### Coordinates at a place of a curve -/

/-- The order of a function at the valuation ring of a place is its order at the place. -/
theorem _root_.Curve.Place.ord_ring (P : Curve.Place k K) (f : K) : ord P.ring f = P.ord f :=
  P.1.ord_valuationSubring P.ord_uniformizer f

/-! ### Coordinates at a prime divisor -/

/-- A finitely generated extension has a transcendence basis indexed by some `Fin n`. -/
theorem exists_isTranscendenceBasis_fin (fg : Algebra.EssFiniteType k K) :
    ∃ (n : ℕ) (z : Fin n → K), IsTranscendenceBasis k z := by
  obtain ⟨s, basis⟩ := exists_finset_isTranscendenceBasis k K
  exact ⟨s.card, _, basis.comp_equiv s.equivFin.symm⟩

variable [CharZero k]

variable [Fintype σ] [Algebra.EssFiniteType k K] (hn : Algebra.trdeg k K = Fintype.card σ)
include hn

/-- Let functions `u`, one fewer than the dimension, have algebraically independent residues at a
prime divisor `O`. Then `O` has local coordinates `z` that consist of a uniformizer `z i` and the
`u`. -/
theorem IsDivisorial.exists_isLocalCoordinates_of_isGaussFamily {u : Fin (Fintype.card σ - 1) → K}
    (hO : IsDivisorial k O) (hu : O.valuation.IsGaussFamily k u) :
    ∃ (z : σ → K) (i : σ), IsLocalCoordinates hO.isOver.toSubalgebra z ∧ ord O (z i) = 1 ∧
      ∀ j ≠ i, z j ∈ range u := by
  -- The ring belongs to a place `P` of the curve over the field `F = k(u)`. Add a uniformizer `π`
  -- to the coordinates `t = u` of `F`.
  let F := adjoin k (range u)
  let t (j) : F := ⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have base : IsTranscendenceBasis k t :=
    isTranscendenceBasis_of_isAlgebraic hu.algebraicIndependent fun _ ↦ .of_mem
  have curve : Algebra.trdeg F K ≤ 1 :=
    hu.algebraicIndependent.trdeg_adjoin_le_one (trdeg_le_card_add_one hn)
  obtain ⟨_, P, rfl⟩ := exists_place_ring_eq (hu.isOver_adjoin hO.isOver) hO.ne_top curve
  let π := P.uniformizer
  have fibre : IsLocalCoordinates _ fun _ : Unit ↦ π := P.isLocalCoordinates P.ord_uniformizer
  obtain ⟨e, total : IsLocalCoordinates hO.isOver.toSubalgebra (Sum.elim u (fun _ ↦ π) ∘ e)⟩ :=
    (fibre.sumElim base).exists_equiv hn
  set z := Sum.elim u (fun _ ↦ π) ∘ e
  let i := e.symm (.inr ())
  have uniformizer : ord P.ring (z i) = 1 := by simp [z, i, π, P.ord_ring]
  have others : ∀ j ≠ i, z j ∈ range u := e.symm.surjective.forall.2 (by simp [z, i])
  exact ⟨z, i, total, uniformizer, others⟩

/-- **Local coordinates.** A prime divisor `O` of a function field of characteristic zero has
local coordinates `z`, of which one, `z i`, is a uniformizer and the others are units. -/
theorem IsDivisorial.exists_isLocalCoordinates (hO : IsDivisorial k O) :
    ∃ (z : σ → K) (i : σ), IsLocalCoordinates hO.isOver.toSubalgebra z ∧ ord O (z i) = 1 ∧
      ∀ j ≠ i, O.valuation (z j) = 1 := by
  obtain ⟨-, -, u, hu⟩ := (isDivisorial_iff hn).1 hO
  obtain ⟨z, i, hz, hπ, others⟩ := hO.exists_isLocalCoordinates_of_isGaussFamily hn hu
  exact ⟨z, i, hz, hπ, fun j ne ↦ (others j ne).elim fun l eq ↦ eq ▸ hu.valuation_eq_one l⟩

omit hn in
/-- **Relative local coordinates.** Let `O` be a prime divisor of `K / k`, and let `E` be an
intermediate field. Then `K / E` has coordinates `ζ` in `O` whose partial derivatives preserve
`O`. -/
theorem IsDivisorial.exists_forall_partials_mem (E : Type) [Field E] [Algebra k E] [Algebra E K]
    [IsScalarTower k E K] (hO : IsDivisorial k O) :
    ∃ (n : ℕ) (ζ : Fin n → K), IsTranscendenceBasis E ζ ∧ (∀ j, ζ j ∈ O) ∧
      ∀ j, ∀ a ∈ O, partials E ζ j a ∈ O := by
  -- Only the zero derivation kills the local coordinates `w`. So some of them are coordinates of
  -- `K / E` whose partial derivatives are regular on `w`.
  have : CharZero E := Algebra.charZero_of_charZero k E
  obtain ⟨_, _, total⟩ := exists_isTranscendenceBasis_fin ‹Algebra.EssFiniteType k K›
  obtain ⟨_, _, fibre⟩ := exists_isTranscendenceBasis_fin (.of_comp k E K)
  obtain ⟨w, -, hw, -⟩ := hO.exists_isLocalCoordinates total.trdeg_eq_fintypeCard
  have detect (δ : Derivation E K K) (kills : ∀ i, δ (w i) = 0) : δ = 0 :=
    have over_k : δ.restrictScalars k = 0 := derivation_ext hw.basis kills
    Derivation.ext fun a ↦ congr($over_k a)
  obtain ⟨e, basis, regular⟩ : ∃ e, IsTranscendenceBasis E (w ∘ e) ∧
      ∀ j i, partials E (w ∘ e) j (w i) ∈ O := by
    simpa using fibre.exists_comp_forall_apply_div_mem O w 1 (by simpa)
  exact ⟨_, w ∘ e, basis, fun j ↦ hw.mem (e j), fun j ↦
    hw.derivation_apply_mem_of_forall_apply_mem ((partials E _ j).restrictScalars k) (regular j)⟩

end FunctionField

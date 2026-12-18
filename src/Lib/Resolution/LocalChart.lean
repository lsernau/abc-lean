import Lib.Valuation.Derivation.Coordinates
import Lib.Valuation.Divisorial.Krull

/-!
# Log resolution charts

This file defines what local uniformisation provides. Let `K / k` be a function field, `O` a
valuation ring of `K`, and `T` a set of functions. A *log resolution chart* for `T` at `O`
(`IsLogResolutionChart`) is a local ring `R`, dominated by `O`, essentially of finite type over `k`
and with fraction field `K`, with coordinates `z`: they are algebraically independent, and their
differentials generate those of `R`. Classically, such an `R` is the local ring of a smooth model of
`K` at the centre of `O`. Each member of `T` or its inverse lies in `R`, and the members of `T` have
poles only along the coordinate hyperplanes.

It follows that the members of `T` that lie in `O` lie in `R`
(`IsLogResolutionChart.inter_subset`). Charts are constructed in `Lib.Resolution.Toric`, and
`Lib.Resolution.LocalUniformization` shows that in characteristic zero every finite set has one.
-/

namespace FunctionField

open Set

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] {T T' : Set K} {N : ℕ}
  {O V : ValuationSubring K} {R : Subalgebra k K} {z : σ → K}

variable (T N O R z) in
/-- The ring `R` with the functions `z` is a *log resolution chart* for `T` at `O`. It is a local
ring dominated by `O`, with the coordinates `z`; it contains each member of `T` or its inverse, and
the members of `T` have poles only along the coordinate hyperplanes, of order at most `N`. This is
the local form of a resolution on which the members of `T` have no indeterminacy and their polar
divisors have normal crossings. -/
structure IsLogResolutionChart : Prop where
  dominates : Dominates O R
  isLocalCoordinates : IsLocalCoordinates R z
  /-- The members of `T` have no indeterminacy on `R`. -/
  mem_or_inv_mem {t} : t ∈ T → t ∈ R ∨ t⁻¹ ∈ R
  /-- The `N`-th power of the product of the coordinates clears their poles. -/
  mul_pow_mem {t} : t ∈ T → t * (∏ i, z i) ^ N ∈ R

namespace IsLogResolutionChart

variable (chart : IsLogResolutionChart T N O R z)
include chart

/-- A log resolution chart for a set is one for each subset. -/
theorem mono (subset : T' ⊆ T) : IsLogResolutionChart T' N O R z :=
  { chart with
    mem_or_inv_mem ht := chart.mem_or_inv_mem (subset ht)
    mul_pow_mem ht := chart.mul_pow_mem (subset ht) }

/-- The members of `T` that lie in `O` lie in the chart. -/
theorem inter_subset : T ∩ O ⊆ R := fun _ ht ↦
  (chart.mem_or_inv_mem ht.1).elim id (chart.dominates.mem_of_inv_mem ht.2)

/-- A valuation ring `V` contains `T` if it contains the chart and all coordinates are units
of `V`. -/
theorem subset_of_valuation_eq_one (hV : (R : Set K) ⊆ V) (units : ∀ i, V.valuation (z i) = 1) :
    T ⊆ V :=
  fun t ht ↦ V.mem_of_valuation_le_one t
    (by simpa [units] using V.valuation_le_one ⟨_, hV (chart.mul_pow_mem ht)⟩)

end IsLogResolutionChart

end FunctionField

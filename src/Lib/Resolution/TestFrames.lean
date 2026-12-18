import Lib.Birational.Canonical
import Lib.Resolution.LocalUniformization
import Lib.Valuation.IntegralClosure.Domination

/-!
# Testing for poles on coordinates

This file reduces questions on poles at an arbitrary valuation ring `O` of a function field `K / k`
of characteristic zero to prime divisors. A *boundary* `Δ` is a set of valuation rings, and a
derivation `δ` is *tangent* to it at `V` if `δ a / a ∈ V` for all units `a` of `V`, and for all `a`
if `V ∈ Δ`. Take a log resolution chart `R` at `O` for functions with poles along `Δ`
(`HasPolesAlong`). It has coordinates `u` of which one vanishes at each ring of `Δ` that contains
`R`. The ring `R` is normal, so each function outside it has a pole at a prime divisor of `R`, and
there the fields `u ∂/∂u` are tangent to `Δ` (`IsLogResolutionChart.exists_translate`).

It follows that, if some function of a finite set has a pole at each ring of `Δ`, finitely many
forms `dlog u` suffice to bound the pluricanonical forms with logarithmic poles on `Δ` at every `O`
(`IsTranscendenceBasis.exists_finite_forall_div_logJacobian_pow_mem`), in particular the regular
ones (`IsTranscendenceBasis.exists_isValuativelyDominated`). `Lib.Resolution.SmallFrames` finds
coordinates `v` of bounded size.
-/

namespace FunctionField

open Set

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] {G : Set K} {N : ℕ}
  {Δ : Set (ValuationSubring K)} {R : Subalgebra k K} {O : ValuationSubring K} {z : σ → K}

/-- **Poles show at prime divisors.** Let some function of the set `G` have a pole at each ring of
`Δ`, and let `R`, `z` be a log resolution chart for `G` at `O`. Translating each `z i` by `0` or `1`
gives a transcendence basis `u` that tests for poles: a function lies in `O` if it lies in each
prime divisor `V` of `R` at which the fields `u ∂/∂u` are tangent to `Δ`. If no ring of `Δ` contains
`G ∩ O` (we say that `O` is far from `Δ`), the `u i` are units of `O`. -/
theorem IsLogResolutionChart.exists_translate [CharZero k] (chart : IsLogResolutionChart G N O R z)
    (poles : HasPolesAlong G Δ) :
    ∃ u : σ → K, (∀ i, u i = z i ∨ u i = 1 + z i) ∧ IsTranscendenceBasis k u ∧
      (HasPolesAlong (G ∩ O) Δ → ∀ i, O.valuation (u i) = 1) ∧
        ∀ g, (∀ V, IsDivisorial k V → (localAt R V : Set K) = V →
          (∀ i, IsTangentAt Δ V (logPartials k u i)) → g ∈ V) → g ∈ O := by
  -- Translate so that some coordinate vanishes at each ring of `Δ` that contains `R`.
  obtain ⟨u, shift, units, off⟩ : ∃ u : σ → K, (∀ i, u i = z i ∨ u i = 1 + z i) ∧
      (HasPolesAlong (G ∩ O) Δ → ∀ i, O.valuation (u i) = 1) ∧
      ∀ V : ValuationSubring K, (R : Set K) ⊆ V → (∀ i, V.valuation (u i) = 1) → V ∉ Δ := by
    by_cases far : HasPolesAlong (G ∩ O) Δ
    · -- The ring `R` contains `G ∩ O`, so no ring of `Δ` contains `R` and any translation serves.
      choose u shift units using fun i ↦
        O.exists_valuation_add_eq_one (chart.dominates.subset (chart.isLocalCoordinates.mem i))
      exact ⟨u, shift, fun _ ↦ units, fun V le _ ↦ far V (chart.inter_subset.trans le)⟩
    · -- Near the boundary, keep the coordinates: `G` has poles only where one of them vanishes.
      exact ⟨z, fun _ ↦ .inl rfl, (absurd · far),
        fun V le units ↦ poles V (chart.subset_of_valuation_eq_one le units)⟩
  have hu : IsLocalCoordinates R u := chart.isLocalCoordinates.of_eq_or_eq_one_add shift
  refine ⟨u, shift, hu.basis, units, fun g regular ↦ chart.dominates.subset ?_⟩
  -- By Krull's theorem it is enough to test at the prime divisors `V` of `R`.
  refine hu.mem_of_forall_isDiscreteValuationRing fun V eq _ ↦ regular V (hu.isDivisorial eq) eq ?_
  -- If no coordinate vanishes at `V`, then `V` is off the boundary. So the fields are tangent.
  have above : (R : Set K) ⊆ V := subset_trans (le_localAt R V) eq.le
  exact (hu.valuationSubring eq).isTangentAt_logPartials (off V above)

variable (k G Δ O) in
/-- The family `u` of members of the finite set `T` tests the forms `a (dτ) ^ n` at the valuation
ring `O`. Here `τ` is a transcendence basis, and the set `G` of functions tells whether `O` is far
from the boundary `Δ`. The family imitates local coordinates in which the boundary is a union of
coordinate hyperplanes, so that `dlog u` generates the forms with logarithmic poles. -/
structure IsLogFormTest [CharZero k] [DecidableEq σ] (τ : σ → K) (T : Finset K) (u : σ → K) :
    Prop where
  mem (i) : u i ∈ T
  /-- The form `dlog u` is not zero. -/
  logJacobian_ne_zero : logJacobian (partials k τ) u ≠ 0
  /-- The `u i` are units of `O` if no ring of `Δ` contains `G ∩ O`. -/
  valuation_eq_one (far : HasPolesAlong (G ∩ O) Δ) (i) : O.valuation (u i) = 1
  /-- A form `a (dτ) ^ n` is an `O`-multiple of `(dlog u) ^ n` if its value on the fields `u ∂/∂u`
  lies in each prime divisor `V` that is a local ring of `k[T ∩ V]` and has these fields tangent to
  `Δ`. This holds for all forms with at most logarithmic poles along `Δ` (`pluriforms`). -/
  div_pow_mem (n : ℕ) (a : K)
    (regular : ∀ V, IsDivisorial k V → ↑V ⊆ (localAt (Algebra.adjoin k (T ∩ V)) V : Set K) →
      (∀ i, IsTangentAt Δ V (logPartials k u i)) → a * jacobian (logPartials k u) τ ^ n ∈ V) :
    a / logJacobian (partials k τ) u ^ n ∈ O

/-- **A finite atlas for logarithmic forms.** Let `τ` be a transcendence basis, and let some
function of the finite set `G` have a pole at each ring of the boundary `Δ`. There is a finite set
`T` such that each valuation ring `O` of `K` over `k` has a family `u` in `T` that tests the forms
`a (dτ) ^ n` at `O` (`IsLogFormTest`). -/
theorem _root_.IsTranscendenceBasis.exists_finite_forall_div_logJacobian_pow_mem [CharZero k]
    [Algebra.EssFiniteType k K] [DecidableEq σ] {τ : σ → K} (hτ : IsTranscendenceBasis k τ)
    (finite : G.Finite) (poles : HasPolesAlong G Δ) :
    ∃ T : Finset K, ∀ O : ValuationSubring K, O.IsOver k → ∃ u, IsLogFormTest k G Δ O τ T u := by
  -- A finite set `W` generates log resolution charts for `G`. Translate their coordinates.
  classical
  obtain ⟨W, charts⟩ := exists_finite_forall_isLogResolutionChart hτ finite
  refine ⟨W ∪ W.image (1 + ·), fun O hO ↦ ?_⟩
  obtain ⟨S, subset : S ⊆ W, _, z, mem : ∀ i, z i ∈ W, chart⟩ := charts O hO
  obtain ⟨u, shift, basis, units, tests⟩ := chart.exists_translate poles
  have listed (i) : u i ∈ W ∪ W.image (1 + ·) := by
    obtain eq | eq := shift i <;> simp [eq, mem]
  refine ⟨u, listed, hτ.logJacobian_ne_zero_of_isTranscendenceBasis basis, units,
    fun n a regular ↦ ?_⟩
  -- The quotient is the value of the form on the fields `u ∂/∂u`. A pole at `O` would show at a
  -- prime divisor `V` of the chart, which is a local ring of `k[S]`, so of `k[T ∩ V]`.
  rw [hτ.div_logJacobian_pow basis]
  refine tests _ fun V hV eq ↦ regular V hV ?_
  rw [localAt_localAt (subset_trans (le_localAt _ V) eq.le)] at eq
  have inside : S ⊆ ↑(W ∪ W.image (1 + ·)) ∩ V :=
    subset_inter (subset.trans (by simp)) (subset_localAt_adjoin.trans eq.le)
  exact eq.ge.trans (localAt_mono (Algebra.adjoin_mono inside) V)

/-- Let the form `a (dτ) ^ n` be regular at all prime divisors of `K / k`. Then there are finitely
many forms `dlog v = J dτ`, in the members of a finite set, such that `a` is dominated over `k` by
the `J ^ n`: at each valuation ring of `K` over `k` the form is a regular multiple of some
`(dlog v) ^ n`. -/
theorem _root_.IsTranscendenceBasis.exists_isValuativelyDominated [CharZero k]
    [Algebra.EssFiniteType k K] [DecidableEq σ] {τ : σ → K}
    (hτ : IsTranscendenceBasis k τ) {n : ℕ} {a : K} (ha : a ∈ pluriforms k τ n) :
    ∃ T : Finset K,
      IsValuativelyDominated k a fun v : σ → T ↦ logJacobian (partials k τ) (v ·) ^ n := by
  -- Take the atlas for the empty boundary, where the condition on poles is void.
  obtain ⟨T, atlas⟩ := hτ.exists_finite_forall_div_logJacobian_pow_mem (Δ := ∅) finite_empty
    fun V _ ↦ notMem_empty V
  refine ⟨T, fun O hO ↦ ?_⟩
  obtain ⟨v, mem : ∀ i, v i ∈ T, ne, -, multiple⟩ := atlas O hO
  -- The form is regular at each prime divisor `V`, so it passes the test of the atlas.
  have quotient : a / logJacobian (partials k τ) v ^ n ∈ O :=
    multiple n a fun V hV _ ↦ ha V hV _
  exact ⟨fun i ↦ ⟨v i, mem i⟩, (O.valuation_le_iff_div_mem (pow_ne_zero n ne)).2 quotient⟩

end FunctionField

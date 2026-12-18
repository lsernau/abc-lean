import Lib.Pluricanonical.GeneralType
import Lib.Birational.Effective.Cone

/-!
# Effective bigness of pluricanonical systems

This file bounds, in terms of the dimension alone, a multiple of a big divisor `K + Δ` whose
sections define a generically finite map. Here `K / k` is a function field in characteristic zero,
the boundary `Δ` is a set of its valuation rings, and in `K + Δ` the letter `K` stands for the
canonical divisor.

If the pair is of logarithmic general type, then `|m (K + Δ)|` is generically finite for some `m`
that is at most an Ackermann function `ack` of the dimension
(`IsOfLogGeneralType.exists_hasBigPluricanonicalSystem`). The proof applies the relative bound
`exists_isAlgebraic_ratios_pluriforms`, for forms that come from a subfield, to `K` itself. The
result is used for the height bounds and uniform bounds on varieties of general type
(`New.GeneralType`).

Reference: Hacon, McKernan, Xu, *ACC for log canonical thresholds*, 2014, Thm 1.3 (existence of
`m`); for smooth varieties and `Δ = 0`, Hacon, McKernan, 2006, Thm 1.1; Takayama; cf. Tsuji, 2006,
Thm 1.1.
-/

namespace FunctionField

open Set Submodule

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ}

/-- **Effective bigness.** For a pair of logarithmic general type and of dimension at most `n`, the
system `|m (K + Δ)|` defines a generically finite map for some `m ≤ ack 6 (n + 3)`. -/
theorem IsOfLogGeneralType.exists_hasBigPluricanonicalSystem {Δ : Set (ValuationSubring K)}
    (big : IsOfLogGeneralType k K Δ) (dim_le : Algebra.trdeg k K ≤ n) :
    ∃ m ≤ ack 6 (n + 3), HasBigPluricanonicalSystem k K m Δ := by
  -- The field is algebraic over the ratios of the sections of `m (K + Δ)`, for a bounded `m`.
  obtain ⟨l, big⟩ := big
  obtain ⟨d, z, g, hz, ne, hg⟩ := big.exists_mul_mem_self
  obtain ⟨m, le, moduli⟩ := exists_isAlgebraic_ratios_pluriforms (.id k K) big.fg hz ne
    (fun a ha ↦ pluriforms_mono (subset_univ Δ) (hg a ha)) hg
  exact ⟨m, le.trans (ack_mono_right 6 (by simpa [hz.trdeg_eq_fintypeCard] using dim_le)),
    .of_isAlgebraic big.fg hz (hz.isAlgebraic_iff.2 moduli)⟩

end FunctionField

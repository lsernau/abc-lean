import Definitions.Size.Tower
import New.Corollaries.SumProduct.Explicit

/-!
# The Erdős–Szemerédi sum-product conjecture

For every `ε > 0` there is `c > 0` such that, for each nonempty finite set `A` of integers, the set
of sums `A + A` or the set of products `A * A` has at least `c * #A ^ (2 - ε)` elements
(`erdos_szemeredi`). The same holds for sums and products of `h` elements, with the exponent
`h - ε` (`erdos_szemeredi_iterated`), in any number field and with an explicit constant
(`erdos_szemeredi_explicit`). There is also a form for `A + B` and `A * C`
(`erdos_szemeredi_three_sets`). Sums and products of sets are Mathlib's pointwise operations:
`h • A` is `A + ⋯ + A` with `h` terms, not a dilate of `A`, and `A ^ h` is `A * ⋯ * A`. The number
`tower 9 x` is `2 ^ 2 ^ ⋯ ^ x` with nine twos.
-/

open Finset Module Growth
open scoped Pointwise

namespace Theorems

/-- **The Erdős–Szemerédi conjecture** (1983). For every `ε > 0` there is `c > 0` such that
`max #(A + A) #(A * A) ≥ c * #A ^ (2 - ε)` for all nonempty finite sets `A` of integers. -/
theorem erdos_szemeredi {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      c * (#A : ℝ) ^ (2 - ε) ≤ max #(A + A) #(A * A) := by
  simpa only [two_nsmul, sq, Nat.cast_ofNat] using
    SumProduct.exists_mul_rpow_le_max_card_int one_le_two hε

/-- **The Erdős–Szemerédi conjecture for `h` terms.** Let `h ≥ 1` and `ε > 0`. There is `c > 0`
such that, for every nonempty finite set `A` of integers, the set `h • A` of sums of `h` elements of
`A` or the set `A ^ h` of products of `h` elements has at least `c * #A ^ (h - ε)` elements. -/
theorem erdos_szemeredi_iterated {h : ℕ} (one_le : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      c * (#A : ℝ) ^ (h - ε) ≤ max #(h • A) #(A ^ h) :=
  SumProduct.exists_mul_rpow_le_max_card_int one_le hε

/-- **The Erdős–Szemerédi conjecture in number fields, with an explicit constant.** Let `h ≥ 1`,
`ε = 1 / (n + 1)`, and let `A` be a nonempty finite set in a number field of degree `d`. Then
`#A ^ (h - ε) ≤ C * max #(h • A) #(A ^ h)`, where `C` is a tower of nine twos with
`700 h ^ 2 (n + 1) + d + 1` on top. As `C` grows with the degree, nothing is claimed for
arbitrary sets of real or complex numbers. -/
theorem erdos_szemeredi_explicit {h : ℕ} (one_le : 1 ≤ h) (n : ℕ) {K : Type} [Field K]
    [NumberField K] [DecidableEq K] {A : Finset K} (hA : A.Nonempty) :
    (#A : ℝ) ^ (h - 1 / (n + 1) : ℝ) ≤
      tower 9 (700 * h ^ 2 * (n + 1) + finrank ℚ K + 1) * max #(h • A) #(A ^ h) := by
  rw [Nat.cast_max]
  exact SumProduct.rpow_le_tower_mul_max_card one_le n hA

/-- **The sum-product theorem for three sets.** Let `ε = 1 / (n + 1)`, and let `A`, `B`, `C` be
nonempty sets of at most `N` elements in a number field of degree `d`, with `0` in neither `A` nor
`C`. If `N` is at least a tower of nine twos with `700 (n + 1) + d` on top, then
`#(A + B) > #A * #B * N ^ (-ε)` or `#(A * C) > #A * #C * N ^ (-ε)`. The case `A = B = C`, `N = #A`
gives the conjecture of Erdős and Szemerédi, with constant `1`, for large sets of nonzero
numbers. -/
theorem erdos_szemeredi_three_sets (n : ℕ) {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {A B C : Finset K} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (zero_notMem_A : 0 ∉ A) (zero_notMem_C : 0 ∉ C) {N : ℕ}
    (card_A_le : #A ≤ N) (card_B_le : #B ≤ N) (card_C_le : #C ≤ N)
    (large : tower 9 (700 * (n + 1) + finrank ℚ K) ≤ N) :
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1)) : ℝ) < #(A + B) ∨
      (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1)) : ℝ) < #(A * C) :=
  SumProduct.lt_card_add_or_lt_card_mul n hA hB hC zero_notMem_A zero_notMem_C
    card_A_le card_B_le card_C_le large

end Theorems

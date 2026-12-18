import Lib.Curve.PlaneModel.Monic
import Lib.Curve.CanonicalNorm.Defs
import Lib.Curve.Differential.Basis
import Lib.Curve.Extension.Centre
import Lib.Curve.Extension.Integral

/-!
# Branch sets and the poles of pluricanonical forms

This file locates the poles of the coefficient `φ` of a regular `n`-canonical form `φ (dx)ⁿ`; these
`φ` make up the space `pluricanonical k x n`. Here `F/k` is a function field over an algebraically
closed field. A branch set of a nonconstant `x ∈ F` is a family of distinct
`b i ∈ k` that contains the finite branch values of `x` (`IsBranchSet`); one exists, with at most
two more members than `dx` has zeros (`exists_isBranchSet`).

Let `x` be tame (`IsTame`): `[F : k(x)]! ≠ 0` in `k`.
If `|n - m| [F : k(x)] ≤ n` and the branch set is not empty, then at each place one of the
functions `φ (x - b i) ^ m` is regular (`IsBranchSet.exists_mul_pow_mem_ring`). The reason is that
`dx` has order `e - 1` where `x - c` has order `e ≠ 0`, and `|e| ≤ [F : k(x)]`. This is used in
`Lib.Curve.CanonicalNorm.Disc` and `Lib.Mass.Value`.
-/

open IntermediateField Module Polynomial WithZero

noncomputable section

namespace Curve

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [IsFunctionField k F]
  {x φ : F} {σ : Type*} {b : σ → k} {m n : ℕ}

/-- A nonconstant function `x` has a finite branch set with two or more members that contains a
given finite set `A`: take `A`, the values of `x` at the zeros of `dx` and further constants. It has
at most `#A + 2` more members than `dx` has zeros. The notion is meant for `dx ≠ 0`: if `dx = 0`,
then `IsBranchSet` holds for any distinct constants. -/
theorem exists_isBranchSet (hx : Transcendental k x) (A : Finset k := ∅) :
    ∃ (N : ℕ) (b : Fin (N + 2) → k), IsBranchSet x b ∧
      N ≤ (divForm (diff k x))⁺.deg + A.card ∧ ↑A ⊆ Set.range b := by
  classical
  let Z := (divForm (diff k x))⁺.support
  obtain ⟨β, subset, card⟩ := Infinite.exists_superset_card_eq (Z.image (·.value x) ∪ A)
    (Z.card + A.card + 2) (by grw [Finset.card_union_le, Finset.card_image_le, ← le_self_add])
  obtain ⟨b, image⟩ :=
    Function.Embedding.exists_of_card_eq_finset ((Fintype.card_fin _).trans card.symm)
  have range : Set.range b = β := by simp [← image]
  refine ⟨_, b, ⟨hx, b.injective, ?_⟩, ?_, by grind⟩
  · -- If `dx` has a nonzero order where `x` is regular, it has a zero there.
    intro Q finite off
    contrapose! off
    have zero : 0 < Q.ordForm (diff k x) := (Q.ordForm_diff_nonneg finite).lt_of_ne' off
    have mem : Q ∈ Z := by simpa [Z, posPart_def] using zero
    obtain ⟨i, eq⟩ : Q.value x ∈ Set.range b := by grind
    exact ⟨i, Q.mem_fibre_iff.2 ⟨finite, eq.symm⟩⟩
  · grw [← Divisor.card_support_le_deg (posPart_nonneg _), Nat.cast_add]

namespace IsBranchSet

variable (hb : IsBranchSet x b) (hφ : φ ∈ pluricanonical k x n)
include hb hφ

/-- The coefficient `φ` of a regular form `φ (dx)ⁿ` is regular at each place above a constant
outside the branch set. -/
theorem valuation_le_one_of_mem_fibre {z : k} {Q : Place k F} (off : z ∉ Set.range b)
    (above : Q ∈ fibre k x z) : Q.1 φ ≤ 1 := by
  have unbranched (i) : Q ∉ fibre k x (b i) := fun branch ↦
    off ⟨i, fibre.unique branch above⟩
  simpa [hb.ordForm_diff_eq_zero (fibre.valuation_le_one above) unbranched]
    using mem_pluricanonical_iff.1 hφ Q

section

variable [IsTame k x] (hm : |(n - m : ℤ)| * finrank k⟮x⟯ F ≤ n)
include hm

omit hφ in
/-- Let `x` be tame and `|n - m| [F : k(x)] ≤ n`. Then `(x - c) ^ m (d/dx)ⁿ` is regular at every
place `Q` at which `x` takes none of the values `b j` other than `c`. -/
theorem valuation_sub_pow_le {c : k} {Q : Place k F} (off : ∀ j, Q ∈ fibre k x (b j) → b j = c) :
    Q.1 (x - algebraMap k F c) ^ m ≤ exp (-Q.ordForm (diff k x)) ^ n := by
  set e := Q.ord (x - algebraMap k F c) with he
  suffices n * Q.ordForm (diff k x) ≤ m * e by
    rw [Q.valuation_eq_exp_neg_ord (sub_algebraMap_ne_zero_of_transcendental hb.transcendental c)]
    simpa [← exp_nsmul] using this
  obtain zero | e_ne := eq_or_ne e 0
  · -- Here `x` has a value other than `c`, so `dx` has order zero.
    obtain ⟨finite, other⟩ := (Q.ord_sub_algebraMap_eq_zero_iff hb.transcendental c).1 zero
    have unbranched (j) : Q ∉ fibre k x (b j) := fun branch ↦ other (off j branch ▸ branch)
    simp [zero, hb.ordForm_diff_eq_zero finite unbranched]
  · -- Above `c` and `∞` the form `dx` has the order `e - 1`, and `|e|` is at most the degree.
    have product : (n - m) * e ≤ n := by
      grw [le_abs_self (_ * e), abs_mul, he, Q.abs_ord_sub_algebraMap_le, hm]
    rw [Q.ordForm_diff_of_tame e_ne]
    linarith

/-- Let `x` be tame and `φ (dx)ⁿ` regular. Multiplying `φ` by `(x - c) ^ m`, with `m` close
to `n`, removes its poles above `x = c` and creates none above `x = ∞`. Precisely, let the constants
`b j` include all finite branch values of `x`, and let `|n - m| [F : k(x)] ≤ n` (for example
`m = n`). Then `φ (x - c) ^ m` is regular at every place `Q` at which `x` takes none of the values
`b j` other than `c`. -/
theorem mul_sub_pow_mem_ring_of_notMem_fibre {c : k} {Q : Place k F}
    (off : ∀ j, Q ∈ fibre k x (b j) → b j = c) :
    φ * (x - algebraMap k F c) ^ m ∈ Q.ring := by
  grw [Place.mem_ring_iff, map_mul, map_pow, mem_pluricanonical_iff.1 hφ,
    hb.valuation_sub_pow_le hm off]
  simp [← exp_nsmul, ← exp_add]

/-- Let `x` be tame, `φ (dx)ⁿ` regular and `|n - m| [F : k(x)] ≤ n`. For a nonempty branch set `b`,
the functions `φ (x - b i) ^ m` have no common pole. -/
theorem exists_mul_pow_mem_ring [Nonempty σ] (Q : Place k F) :
    ∃ i, φ * (x - algebraMap k F (b i)) ^ m ∈ Q.ring :=
  ⟨b.invFun (Q.value x), hb.mul_sub_pow_mem_ring_of_notMem_fibre hφ hm fun j above ↦ by
    rw [fibre.value_eq above, Function.leftInverse_invFun hb.injective]⟩

end

end IsBranchSet

end Curve

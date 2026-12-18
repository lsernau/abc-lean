import Lib.Elimination.Specialization.Moved
import Lib.Definable.Correspond.Basic
import Lib.Elimination.Tactic
import Lib.Complex.Variety.Generic
import Lib.Elimination.Integral.Denominator
import Lib.Elimination.Root.GeneratedField
import Lib.Optimal.Projective.Locus

/-!
# Constructible sets of bounded degree and height

This file treats constructible subsets of `ℂ^ι` of bounded degree and height. An
integer polynomial has *size* `g` if its degree is at most `g` and its `ℓ¹`-norm at most `2 ^ g`;
its roots, if it is nonzero and in one variable, are the algebraic numbers of size `g`. A set is
*small* (`IsSmallConstructible g`) if membership depends only on which polynomials of size `g` in
the coordinates and in algebraic numbers of size `g` vanish. Bounds are terms `σ s` of a fast
growing sequence, the *scale* `σ`.

A set is small if membership is the same at corresponding points of any two families with the same
small equations (`IsConstructibleOfSize.of_agree`). For a set given by a first order formula in
small sets the tactic `corresponds` checks this criterion, one formula at a time and at a size that
depends on the formula; classically this is quantifier elimination. Both are in
`Lib.Definable.Correspond.Basic`. Here we prove that the points of a countable set in boundedly many
coordinates, constructible of bounded size over a finite set `S`, have coordinates that are roots of
small polynomials over `S` (`IsConstructibleOfSize.mem_smallPolyRoots_of_countable`). The files of
`Lib.Optimal` on the Zilber–Pink conjecture use these results.

Reference: Heintz, Definability and fast quantifier elimination in algebraically closed fields, TCS
1983.
-/

open MvPolynomial Set Filter Topology

namespace Size

variable {ι : Type} {σ : GrowthScale} {s g g' : ℕ} {A B : Set (ι → ℂ)}

/-- The set `A` is constructible of size `g` over the algebraic numbers of size `g`: if `x ∈ A`, and
the same integer polynomials of size `g` in the coordinates and these numbers vanish at `y` as at
`x`, then `y ∈ A`. An example is the zero set of such a polynomial, or its complement. -/
abbrev IsSmallConstructible (g : ℕ) (A : Set (ι → ℂ)) : Prop :=
  IsConstructibleOfSize g (smallPolyRoots g ∅) A

/-! ### Small sets -/

namespace IsSmallConstructible

theorem mono (hA : IsSmallConstructible g A) (hg : g ≤ g') : IsSmallConstructible g' A :=
  IsConstructibleOfSize.mono hA hg (smallPolyRoots_mono hg Subset.rfl)

theorem of_le (hA : IsSmallConstructible (σ s) A) {t : ℕ} (hst : s ≤ t) :
    IsSmallConstructible (σ t) A :=
  hA.mono (σ.mono hst)

end IsSmallConstructible

/-- **The points of a countable constructible set are small.** Let a countable set, in at most
`σ.dim s` complex coordinates, be constructible of size `σ s` over a finite set `S`. Then each
coordinate of each of its points is a root of a nonzero polynomial of size `σ (s + 8)` over `S`. -/
theorem IsConstructibleOfSize.mem_smallPolyRoots_of_countable [Fintype ι] {S : Set ℂ} {y}
    (hA : IsConstructibleOfSize (σ s) S A) (hS : S.Finite) (card : Fintype.card ι ≤ σ.dim s)
    (countable : A.Countable) (hy : y ∈ A) (i : ι) : y i ∈ smallPolyRoots (σ (s + 8)) S :=
  -- An arc through `y` stays in `A`, so its coordinates take countably many values.
  mem_smallPolyRoots_of_forall_isArc hS card fun γ arc ↦ arc.eventually_eq_of_countable
    (countable.image (· i)) (arc.keeps.mono fun t alike ↦ ⟨γ t, hA y _ alike hy, rfl⟩)

end Size

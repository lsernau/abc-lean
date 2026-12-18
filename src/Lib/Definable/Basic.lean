import Lib.Combinatorics.CardBound
import Lib.Complex.Variety.ZeroLocus
import Lib.Elimination.Specialization.Partner
import Lib.Elimination.Specialization.GenericUpTo
import Lib.Elimination.Variety.Component
import Lib.Field.Automorphism.GenericPoint

/-!
# Constructible sets of bounded size

This file defines constructible sets of bounded complexity and finds points in them of bounded
degree and height over the constants.
Let `Ω` be a field and `S ⊆ Ω` a set of constants. A polynomial has size `g` over
`S` if it comes from an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` by
substituting variables and members of `S`; `smallPolyRoots g S` is the set of roots of the nonzero
ones in one variable. A set `A ⊆ Ω^ι` is constructible of size `g` over `S` if membership depends
only on which of these polynomials vanish. Sizes are values `σ s` of a sequence that grows at least
like a tower of exponentials (`GrowthScale`, with `σ.Absorbs id`), and `σ.dim s ≤ σ s` bounds
numbers of variables. The data have size `σ s`; *small* means of size `σ (s + c)` for an explicit
`c`.

Let the constants and the coordinates together number at most `σ s`. Then over an algebraically
closed field a nonempty `A` has a point whose coordinates are roots of small polynomials over `S`
(`IsConstructibleOfSize.exists_mem_smallPolyRoots`). This supplies the effective bounds for objects
defined by polynomial conditions.

Reference: Heintz, Definability and fast quantifier elimination in algebraically closed fields, TCS
1983; for heights cf. Krick–Pardo–Sombra, Sharp estimates for the arithmetic Nullstellensatz, 2001.
-/

open MvPolynomial Set

namespace Size

variable {Ω ι : Type*} [Field Ω] {σ : GrowthScale} {s g g' : ℕ} {S T : Set Ω} {A : Set (ι → Ω)}
  {x y : ι → Ω}

/-- The set `A` is *constructible of size* `g` over the constants `S`: whether a point lies in `A`
depends only on which polynomials of size `g` over `S` vanish at it. For finite `S` and `ι` this
says that `A` is a Boolean combination of the zero sets of such polynomials. -/
def IsConstructibleOfSize (g : ℕ) (S : Set Ω) (A : Set (ι → Ω)) : Prop :=
  ∀ x y, SameSmallRelations g (graphOn id S ∪ pairs x y) → x ∈ A → y ∈ A

namespace IsConstructibleOfSize

variable (hA : IsConstructibleOfSize g S A)
include hA

theorem mono (hg : g ≤ g') (hST : S ⊆ T := by rfl) : IsConstructibleOfSize g' T A :=
  fun x y alike => hA x y (alike.mono hg (union_subset_union_left _ (image_mono hST)))

/-- If the same polynomials of size `g` over `S` vanish at `x` and at `y`, then `A` contains both
points or neither. -/
theorem mem_iff_of_sameSmallRelations (alike : SameSmallRelations g (graphOn id S ∪ pairs x y)) :
    x ∈ A ↔ y ∈ A :=
  ⟨hA x y alike, hA y x <| sameSmallRelations_graph_id_union_pairs_iff.2 fun P hP =>
    (sameSmallRelations_graph_id_union_pairs_iff.1 alike P hP).symm⟩

/-- A set that is constructible over `S` is stable under the field endomorphisms that fix `S`
pointwise. -/
theorem ringHom_comp_mem (τ : Ω →+* Ω) (hτ : ∀ c ∈ S, τ c = c) (hy : y ∈ A) : τ ∘ y ∈ A := by
  refine hA y (τ ∘ y) ((sameSmallRelations_graph_of_injective τ.injective univ).mono le_rfl ?_) hy
  rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨c, trivial, by simp [hτ c hc]⟩
  · exact ⟨y i, trivial, rfl⟩

end IsConstructibleOfSize

/-! ### Small points -/

variable {Ω κ : Type} [Field Ω] [IsAlgClosed Ω] [Fintype κ] {S : Set Ω}
    {A : Set (κ → Ω)} {y : κ → Ω}

/-- **Constructible sets have points of bounded height over the constants.** Over an
algebraically closed field, let a
nonempty set be a Boolean combination of equations of size (degree and logarithmic height) `σ s`
over `S`, and let the constants and the coordinates together number at most `σ s`. Let
`σ r ≤ σ.dim (r + 1)` at all levels (`hσ`). Then the coordinates of some point are roots of nonzero
polynomials of size `σ (s + 42)` over `S`. -/
theorem IsConstructibleOfSize.exists_mem_smallPolyRoots (hA : IsConstructibleOfSize (σ s) S A)
    (hS : S.Finite) (hσ : σ.Absorbs id) (card : S.ncard + Fintype.card κ ≤ σ s)
    (nonempty : A.Nonempty) : ∃ y ∈ A, ∀ i, y i ∈ smallPolyRoots (σ (s + 42)) S :=
  -- Take a small copy of any point.
  have ⟨x, hx⟩ := nonempty
  have ⟨y, small, keeps⟩ := exists_preservesIntegrality_smallPolyRoots ⊤ hσ hS card x
  ⟨y, hA x y keeps.sameSmallRelations hx, range_subset_iff.1 small⟩

end Size

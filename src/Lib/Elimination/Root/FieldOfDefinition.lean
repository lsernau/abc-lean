import Lib.Field.Transcendence.Derivation
import Lib.Elimination.Specialization.Evaluation

/-!
# Fields of definition with bounds

This file proves one half of an effective analogue of Weil's smallest field of definition of a
variety. Let `L / K` be a field extension. A polynomial has *size* `g` over a set if it arises, by
substituting members of the set, from an integer polynomial of degree at most `g` and `ℓ¹`-norm at
most `2 ^ g`; the bounds `σ s` for sizes grow fast with `s` (`GrowthScale`). Let `W ⊆ L` be a *small
family* (`IsSmallFamily`): boundedly many roots of nonzero polynomials of bounded size over
constants `S ⊆ K` and independent parameters, like the coordinates of a generic point.

Write the integer polynomials of bounded size in `W` as `K`-linear combinations of linearly
independent ones. The coefficients are the *constants of definition* (`definingConstants`); they do
not depend on `S`. Then `W` is also a small family over these constants
(`IsSmallFamily.over_definingConstants`), because an equation for `W` is a linear relation between
monomials. The other half, that in characteristic zero and for `σ.Absorbs id` the constants are
algebraic over `S` with equations of bounded size, is in `Lib.Elimination.Ideal.RootRelations`
(`IsSmallFamily.definingConstants_subset`). This is used in `Lib.Projective.Hypersurface.Moduli` and
`Lib.Pluricanonical.Moduli.Small`.

Reference: Weil, Foundations of Algebraic Geometry, 1946; Seidenberg, Constructions in algebra,
1974.
-/

open MvPolynomial Set

namespace Size

variable {K L : Type} [Field K] [Field L] [Algebra K L] {σ : GrowthScale} {s : ℕ} {S C : Set K}
    {W : Set L}

namespace IsSmallFamily

variable (family : IsSmallFamily σ s S W)
include family

/-- **A small family is small over its constants of definition**, since an equation is a linear
relation between monomials. *Size* `g` means degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Let
`W` be a small family of level `s` over some constants. Write integer polynomials of size
`σ (s + 25)` in `W` as linear combinations of at most `σ (s + 25)` linearly independent ones, and
let `C` be the set of coefficients that occur (`definingConstants`). Then `W` is a small family of
level `s + 63` over `C`. -/
theorem over_definingConstants : IsSmallFamily σ (s + 63)
    (definingConstants K (σ (s + 25)) (smallPolyValues (σ (s + 25)) W)) W := by
  -- Dependent members `x` have a relation `P` of small degree. So they have a small one
  -- over the constants of definition `C`.
  set V := smallPolyValues (σ (s + 25)) W
  set C := definingConstants K (σ (s + 25)) V
  have rel : HasSmallLinearRelations (σ (s + 25)) (smallPolyValues (σ (s + 61)) C) V :=
    .of_definingConstants_subset (by small) (by small)
  refine .of_hasSmallRelation family.finite (by small [family.ncard_le])
    fun d few x mem dependent ↦ ?_
  have card : d ≤ σ.dim s := few.trans family.ncard_le
  have related : HasSmallRelation (σ (s + 23)) (algebraMap K L '' S) x :=
    (family.hasSmallRelation mem dependent).mono (by small) subset_rfl
  obtain ⟨P, ne, degree, root⟩ := related.exists_totalDegree_le
  have values : smallPolyValues (σ (s + 23)) (range x) ⊆ V := smallPolyValues_mono (by small) mem
  exact hasSmallRelation_iff_exists_aeval_eq_zero.2
    (rel.exists_aeval_eq_zero values (by small) degree root .id ne)

/-- Let `σ` grow fast (`σ.Absorbs id`). If `S` consists of roots of size `σ s` over `C`, a small
family of level `s` over `S` is a small family of level `s + 20` over `C`. -/
theorem of_subset_smallPolyRoots (hσ : σ.Absorbs id) (small : S ⊆ smallPolyRoots (σ s) C) :
    IsSmallFamily σ (s + 20) C W :=
  have ⟨finite, card, n, u, free, few, root⟩ := family
  ⟨finite, by small, n, u, free, by small, fun _ hw ↦
    mem_smallPolyRoots_of_subset_smallPolyRoots hσ (root hw)
      (image_union_subset_smallPolyRoots small)⟩

end IsSmallFamily

end Size

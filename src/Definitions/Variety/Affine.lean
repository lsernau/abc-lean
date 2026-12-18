import Definitions.Variety.GeneralType

/-!
# Affine varieties as sets of points

Over a field `k`, in all uses algebraically closed of characteristic zero, a closed subvariety of
affine space is given by its set of points `X ⊆ kᴺ`. It is irreducible if
`MvPolynomial.vanishingIdeal k X` is prime. A *generic point* is then a tuple `ξ` in an extension
field that satisfies exactly the equations of `X`, and `k(ξ)` is the function field. Dominant
rational maps from `X`, up to birational equivalence of the target, correspond to the subfields of
`k(ξ)` over `k`.

Used by `Theorems.UniformBombieriLang`. Its bounds do not depend on a field of definition of `X`,
so the variety is taken over the algebraically closed field and not as a `ProjVariety` over a number
field.
-/

open MvPolynomial

namespace AffineVariety

variable {k : Type} [Field k] {N : ℕ}

/-- The set `X ⊆ kᴺ` is the set of common zeros of some polynomials of total degree at most `δ`.
Their number is not bounded, and `δ` is not the degree of the variety. The whole space (no
polynomial) and the empty set (the polynomial `1`) are cut out in every degree. -/
def IsCutOutInDegree (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}

/-- The Zariski closure of `X ⊆ kᴺ` is irreducible and has a dominant rational map to a variety of
general type and positive dimension: there is a generic point `ξ`, and the function field `k(ξ)`
has a subfield `W` that is transcendental and of general type over `k`. A variety of general type
and positive dimension is the case `W = k(ξ)`. The property is false for a point and for reducible
or empty `X`. -/
def DominatesGeneralType (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (W : IntermediateField k L),
    vanishingIdeal k {ξ} = vanishingIdeal k X ∧ W ≤ IntermediateField.adjoin k (Set.range ξ) ∧
      Algebra.Transcendental k W ∧ FunctionField.IsGeneralType k W

end AffineVariety

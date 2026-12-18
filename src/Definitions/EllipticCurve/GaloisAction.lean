import Mathlib

/-!
# Galois action on the points of an elliptic curve, and complex multiplication

Let `W` be a Weierstrass equation over a field `F`. This file defines the group of its points over
the algebraic closure of `F`, the action of the absolute Galois group on it, and complex
multiplication, read on the period lattice. They are the notions in Serre's uniformity question.

For abelian varieties over subfields of `ℚ̄` the action is `AbelianVariety.galoisAct`; the two are
not compared here.
-/

open scoped Classical

namespace WeierstrassCurve

variable {F : Type} [Field F]

/-- The group `W(F̄)` of the points of `W` over the algebraic closure of `F`, with the point at
infinity as zero. If `W` is singular, the singular point is left out. -/
abbrev GeometricPoint (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

/-- The action of an element `σ` of the absolute Galois group of `F` on `W(F̄)`: it takes the
point `(x, y)` to `(σ x, σ y)`. -/
noncomputable def galoisAction (W : WeierstrassCurve F) (σ : Gal(AlgebraicClosure F/F)) :
    W.GeometricPoint →+ W.GeometricPoint :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

/-- An elliptic curve `W` over a field `F` that embeds into `ℂ` has *complex multiplication* over
the algebraic closure: for some embedding `σ`, a complex number that is not an integer maps the
period lattice of `σ(W)` into itself. Over `ℂ`, after a change of variables, the equation of
`σ(W)` reads `y² = 4 x³ - g₂ x - g₃` with `g₂ = σ(c₄) / 12` and `g₃ = σ(c₆) / 216`, and its
period lattice is the lattice with these invariants. Classically the embedding does not matter.
The condition is false if `W` is singular or `F` has no embedding into `ℂ`. -/
def HasComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∃ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = σ W.c₄ / 12 ∧ L.g₃ = σ W.c₆ / 216 ∧
    ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ ∀ ω ∈ L.lattice, α * ω ∈ L.lattice

end WeierstrassCurve

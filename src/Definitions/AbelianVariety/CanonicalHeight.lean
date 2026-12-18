import Definitions.AbelianVariety.Basic

/-!
# The canonical height on an abelian variety

Let `A` be an abelian variety over a number field `K` with a projective embedding. This file defines
the Weil height and the canonical (Néron–Tate) height of a rational point, the regulator of a family
of points, and what it means for a set of rational points to generate `A`. Heights are absolute:
the height relative to `K` is divided by `[K : ℚ]`.
-/

open CategoryTheory Filter Module

noncomputable section

namespace AbelianVariety

variable {K : Type} [Field K] {A : AbelianVariety K} {m r : ℕ}

/-- The module spanned by a set `S` of rational points over the ring of `K`-endomorphisms of `A`. -/
def endSpan (S : Set A.RationalPoint) : AddSubgroup A.RationalPoint :=
  .closure {Q | ∃ P ∈ S, ∃ f : A.toOver ⟶ A.toOver, IsMonHom f ∧ Q = .ofMul (P.toMul ≫ f)}

/-- A set `S` of rational points *generates* `A`: for some `n ≠ 0`, the rational points `Q` with
`n Q` in the module spanned by `S` over the endomorphism ring are Zariski dense. Since
multiplication by `n` is surjective, this holds exactly when the module itself is Zariski dense,
as for a point of infinite order on a simple abelian variety. It does not say that `S` generates
the group `A(K)`. -/
def Generates (S : Set A.RationalPoint) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ U : A.toOver.left.Opens, Nonempty U → ∃ Q, n • Q ∈ endSpan S ∧ PointMem Q U

namespace Embedding

variable [NumberField K] (c : A.Embedding m)

/-- The absolute logarithmic Weil height of the image of `P` in projective space. All charts that
contain `P` give coordinates of this height; the other charts give the zero vector, of height
zero. -/
def height (P : A.RationalPoint) : ℝ :=
  (⨆ j, Height.logHeight fun i ↦ pointValue P _ (c.s j i)) / finrank ℚ K

/-- The *canonical height* `ĥ(P) = lim h(n P) / n²`. If the line bundle of the embedding is
symmetric, this is its Néron–Tate height; in general it is the quadratic part of that height. The
limit exists (`Theorems.tendsto_canonicalHeight`, for subfields of `ℚ̄`). For the Weierstrass
embedding of an elliptic curve, `ĥ` is three times the Néron–Tate height of the divisor `(O)`. -/
def canonicalHeight (P : A.RationalPoint) : ℝ :=
  limUnder atTop fun n : ℕ ↦ c.height (n • P) / n ^ 2

/-- The *regulator* of `r` rational points: the determinant of their Néron–Tate pairing
`⟨P, Q⟩ = (ĥ(P + Q) - ĥ(P) - ĥ(Q)) / 2`, normalized so that `⟨P, P⟩ = ĥ(P)`. Texts that
omit the factor `1 / 2` get `2 ^ r` times this. It vanishes when the points satisfy a
nontrivial relation with integer coefficients. -/
def regulator (P : Fin r → A.RationalPoint) : ℝ :=
  (Matrix.of fun i j ↦
    (c.canonicalHeight (P i + P j) - c.canonicalHeight (P i) - c.canonicalHeight (P j)) / 2).det

end Embedding

end AbelianVariety

end

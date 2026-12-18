import Lib.NodalModel.Basic

/-!
# Nodes of a curve over a ring: definitions

This file defines the nodes of an affine curve `Spec B` over a commutative ring `A`. For `b` in `A`
the standard node is the plane curve `x y = b` (`NodeRing`). A prime `q` of `B` is a node with
parameter `b` (`IsNodeAt`) if the curve at `q` and the standard node at a point with `x = y = 0`
have a common étale neighbourhood (`NodeNeighbourhood`). If `A` is a Dedekind domain and `b` is a
power of a uniformiser, the exponent is the thickness of the node.

The image of a node under an étale map is a node with the same parameter (`IsNodeAt.comap`).
`Lib.NodalModel.Node.Morse` shows that nondegenerate singular points of curves over a Dedekind
domain are nodes.

Reference: The Stacks project, Algebraic Curves §53.20, Lemma 53.20.12.
-/

noncomputable section

namespace Curve

export NodalModel (NodeRing)

/-- The coordinate functions `x` (for `j = 0`) and `y` (for `j = 1`) on the curve `x y = b`. -/
abbrev NodeRing.coord {A : Type} [CommRing A] (b : A) (j : Fin 2) : NodeRing b :=
  Ideal.Quotient.mk _ (.X j)

/-- A common étale neighbourhood of the point `q` of the curve `Spec B` and of the origin of the
curve `x y = b`: an `A`-algebra that is étale over both, with a prime that lies above `q` and
contains `x` and `y`. -/
structure NodeNeighbourhood {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B)
    (b : A) where
  /-- The coordinate ring of the neighbourhood. -/
  Ring : CommAlgCat.{0} A
  /-- The pullback of functions from the curve `Spec B` to the neighbourhood. -/
  fromCurve : B →ₐ[A] Ring
  /-- The pullback of functions from the standard node `x y = b` to the neighbourhood. -/
  fromNode : NodeRing b →ₐ[A] Ring
  /-- The marked point of the neighbourhood. -/
  prime : PrimeSpectrum Ring
  /-- The neighbourhood is étale over the curve. -/
  etale_fromCurve : fromCurve.toRingHom.Etale
  /-- The neighbourhood is étale over the standard node. -/
  etale_fromNode : fromNode.toRingHom.Etale
  /-- The marked point lies above `q`. -/
  comap_prime : prime.asIdeal.comap fromCurve = q
  /-- The coordinates `x` and `y` vanish at the marked point. -/
  coord_mem : ∀ j, fromNode (NodeRing.coord b j) ∈ prime.asIdeal

/-- The prime `q` of the `A`-algebra `B` is a node with parameter `b`: at `q` the curve `Spec B` is
étale locally isomorphic over `A` to the curve `x y = b` at a point with `x = y = 0`. -/
def IsNodeAt {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B) (b : A) : Prop :=
  Nonempty (NodeNeighbourhood q b)

/-- The image of a node under an étale map is a node with the same parameter. -/
theorem IsNodeAt.comap {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B]
    [Algebra A B'] {φ : B →ₐ[A] B'} (hφ : φ.toRingHom.Etale) {q' : Ideal B'} {b : A}
    (h : IsNodeAt q' b) : IsNodeAt (q'.comap φ) b := by
  obtain ⟨N⟩ := h
  exact ⟨{ N with
    fromCurve := N.fromCurve.comp φ
    etale_fromCurve := hφ.comp N.etale_fromCurve
    comap_prime := congrArg (Ideal.comap φ) N.comap_prime }⟩

end Curve

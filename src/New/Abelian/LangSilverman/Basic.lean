import Lib.Abelian.Height.TinyHeightTorsion
import Lib.NumberField.Place.FewPlaces
import New.Abelian.ThetaBound.Szpiro

/-!
# The setting of the Lang–Silverman inequality

This folder proves the Lang–Silverman conjecture. Let `A ≠ 0` be an abelian variety over a number
field of degree `d`, with a projective embedding. If rational points of canonical height at most `t`
generate `A`, its Faltings height is at most `B t`, for a power `B` of `2 d` with exponent depending
on `dim A` (`faltingsHeight_le_of_generates`, in `Main`, where `B` is given by a scale, see below).
For an elliptic curve and a rational point `P` of infinite
order this reads `ĥ(P) ≥ h(A) / B`. An inequality of Szpiro type (`New.Abelian.ThetaBound.Szpiro`,
below *Szpiro's inequality*) bounds heights by discriminants, so the task is to show that many small
points leave little ramification. They leave few bad places (`BadPlaces`; *good* and *bad* refer to
theta nulls, see the glossary; *few* means of small mass, about `∑ log p`), and at all but few of
the good places inertia fixes the variety (`GoodPlaces`, `Inertia`). `ComplexTorus` concludes for
principally polarised tori, `ZarhinModel` passes to any `A`,
`Main` has the main theorem, and `SmallPoints` its companions. This is also the
reading order.

A point `τ` of Siegel space gives a principally polarised complex torus, whose points are written as
real vectors modulo integer vectors. A group `E` of automorphisms of `ℂ` stands for its fixed field
`k`, and the index of `E` for the degree `d = [k : ℚ]`. The standing hypothesis is that `τ` is
defined over `k` with its level-`32` structure (`HasDefinitionFieldOfSmallDegree`). This file
defines the measure of ramification (`ConductorLE`, `towerStabilizer`) and lists the words of the
folder.

Several levels occur. The ratios of the theta nulls of level `M` lie in the field of the
level-`2 M²` structure.
Level `4` gives the height of `τ` and the coordinates of its points, which are theta functions of
*order* `16 = 4²` (sections of the `16`th power of the polarisation); so the base field has level
`32 = 2 · 4²`. Level `2` gives the local height difference `ψ` of `BadPlaces`. Szpiro's inequality
uses theta nulls of a large level `N`, a power of `6`, over the field of level `2 N²`. Ramification
is measured at the levels `6 ^ j`, among which are multiples of `32` and of `2 N²`.

## Glossary

* *scale* (`GrowthScale`): increasing bounds `σ.dim s` for exponents and `σ s` for sizes, with
  `σ s ^ σ.dim s ≤ σ (s + 1)`. The model is `σ s = (2 d + σ.dim 0) ^ (σ.dim s ^ s)`, where the
  sequence `σ.dim` and the index `s` depend on the dimension only (`GrowthScale.polySameDim`). So
  read `σ (s + i)` as a polynomial in `d`; the numerals `i` only count operations. A bound is
  *small* if it is such a term.
* *height of `τ`*: the absolute logarithmic height of its *theta nulls* of level four, the theta
  constants with characteristics in `¼ ℤ`.
* *marking* (`IsMarking`, in `Lib.Theta.Marking.Basic`): a matrix over `Ẑ` by which an automorphism
  of `ℂ` maps the Tate module of `τ` to that of a conjugate torus `τ'`.
* *stabiliser of level `N`* (`levelStabilizer`): the automorphisms of `ℂ` that fix `τ` with its
  level-`N` structure, that is, have a marking from `τ` to `τ` that is `1` modulo `N`.
* *points of height at most `t`* (`pointsOfHeightLE`, in `Lib.Abelian.Height.TinyHeightTorsion`,
  like the standing hypothesis): the points that `E` fixes, of canonical height at most `t`.
* *projection with denominator `n`* (`IsProjection`, in `Lib.Theta.Torus.Endomorphism`, where `n` is
  called its level): an endomorphism `q`, self-adjoint for the Rosati involution `†`, with
  `q² = n q`. So `q / n` is the orthogonal projection onto an abelian subvariety.
* *dense up to level `B`* (`IsDenseUpToLevel`, in `Lib.Theta.Torus.Factor`): killed by no nonzero
  projection with denominator at most `B`; no level structure is meant. This is a quantitative form
  of generating a Zariski dense subgroup. In dimension `g` the `m`-torsion is dense up to level `B`
  if `2 g B < m` (`isDenseUpToLevel_torsion_of_lt`).
* *generate* (`IsGeneratedBy`): a set `S` generates `τ` if no nonzero endomorphism kills `End(τ) S`.
  This allows endomorphisms: on the square of an elliptic curve, `(P, 0)` with `P` of infinite order
  generates, but is not dense up to level `1`. For `A` over a number field the word is defined in
  `Main`.
* *place* (`PadicPlace`): an isomorphism `ℂ ≃ ℂ_p`. It is *good* (`HasGoodThetaReduction`, in
  `Lib.Theta.Height.GoodReduction`) if `p` is odd and each class of characteristics modulo `2`
  contains a theta null of level four that is largest among all of them. This says that `τ` does not
  reduce to the boundary of the moduli space; for an elliptic curve, to a cusp. An odd place that is
  not good is *bad*. A place is *ramified* if its inertia group is not in `towerStabilizer`.
* *degree* (`arithmeticPlaces.DegreeLE`, in `Lib.NumberField.Place.Degree`) of a function `F` of the
  complex and `p`-adic absolute values of `ℂ`: it is at most `B` if for each `b > B` some `c ≠ 0`
  has `F ≤ log |c|` at the `p`-adic ones and `F ≤ log |c| + b` at the complex ones. No sum over
  these uncountably many places is taken. If `F` comes from a finitely supported function of the
  places of a number field, its degree is the average with the weights of the product formula; so
  `log max (1, |x|)` has degree `h(x)`. The canonical height is the degree of the local one.
* *mass* (`OutsideFewPlaces`, in `Lib.NumberField.Place.FewPlaces`): the size of a set of places,
  like `∑ log p` for a set of primes. It is at most `B` if some `F ≥ 0` of degree at most `B` is at
  least `log p` on the set. All places above `p` together have mass `log p` (take `c = 1 / p`), and
  those above an unramified prime `𝔭` of `k` have mass `log N𝔭 / d`. `OutsideFewPlaces B P` says
  that `P` holds outside a set of mass at most `B`.
* *conductor* (`ConductorLE`): one plus the mass of the ramified places, like `1 + log N` for the
  product `N` of the ramified primes.
* *peak of gain `ε` over a coset* (`HasPeakOverCoset`, in `Lib.Theta.SmallHeight.Determinant`): a
  theta function whose canonical norm at a place is at least `exp ε` times larger at a point `c + ξ`
  than on `c + Γ`. It shows that `ξ` is far from the group `Γ` at this place. The determinant
  inequality (`determinant_inequality`) gives a projection that kills the small points of `Γ` and
  whose real kernel has points `ξ` with peaks at few places only. Example: let `Γ` be the rational
  points of an elliptic curve, one of them small and of infinite order. A nonzero projection is
  multiplication by an integer and does not kill it, so the projection is zero and peaks are rare.
  On a Tate curve `ℂ_p^× / q^ℤ` the points `u ∈ Γ` have finitely many positions `log |u| / log |q|`
  on the circle `ℝ / ℤ`. Shift them off the positions where a theta function is largest: this is a
  peak. So few primes have multiplicative reduction. Compare Hindry and Silverman's deduction of
  Lang's conjecture from Szpiro's.
* *conjugate pairs* (`conjugatePairs`): for an automorphism `g` of `ℂ`, the points `(a, g a)` of
  the product of `τ` and its conjugate. For `g` in an inertia group their two components have the
  same reduction.
-/

open Matrix NumberField Module ProfiniteInt

namespace Subgroup

variable {G : Subgroup (ℂ ≃+* ℂ)} {x y : ℝ}

variable (G x) in
/-- The *conductor* of `G ≤ Aut ℂ` is at most `x`: this is one plus the mass, about `∑ log p`, of
the `p`-adic places of `ℂ` whose inertia group is not contained in `G`. These are the places at
which the fixed field of `G` is ramified. For the group of a number field `k` the number
`x = 1 + log |disc k|` serves. -/
def ConductorLE : Prop := OutsideFewPlaces (x - 1) (·.v.inertia ≤ G)

theorem ConductorLE.one_le (few : G.ConductorLE x) : 1 ≤ x := sub_nonneg.1 few.nonneg

theorem ConductorLE.trans_le (few : G.ConductorLE x) (le : x ≤ y) : G.ConductorLE y :=
  OutsideFewPlaces.trans_le few (sub_le_sub_right le 1)

end Subgroup

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι)

/-- The automorphisms of `ℂ` that fix the torus with its level-`6 ^ j` structure for all `j`. For an
elliptic curve the fixed field is, roughly, generated by the `j`-invariant and the points of order
dividing a power of `6`. A place is called ramified if its inertia group is not contained in this
group; the height of `τ` is at most a small multiple of its conductor (`szpiro_inequality`, in
`ComplexTorus`). The primes `2` and `3` are those of the level in
Szpiro's inequality, and all powers are taken so that
the torsion points that the group fixes are Zariski dense. -/
def towerStabilizer : Subgroup (ℂ ≃+* ℂ) := ⨅ j : ℕ, τ.levelStabilizer (6 ^ j)

end SiegelSpace

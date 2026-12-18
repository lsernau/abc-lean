import Definitions.Variety.GenericPoint
import Definitions.NumberField.Radical
import Definitions.Size.Polynomial

/-!
# Commutative group varieties with invariant logarithmic forms

The theorems of `Theorems.GroupsWithLogForms` are about subvarieties of abelian varieties, of tori
and of similar commutative groups. This file describes such a group by explicit data
(`Faltings.GroupWithLogForms`): it is open in a closed subset of `ℙ^r`, whose remaining points form
the *boundary*; polynomial formulas give the difference of two points; and invariant one-forms with
logarithmic poles along the boundary span the cotangent spaces. A one-form is recorded by its
values, at a point over a field `L`, on the derivations of `L`, which serve as tangent vectors. The
file also sums `log N v` over the primes `v` at which a point reduces into the boundary
(`boundaryCount`) and says when a subgroup has small equations (`IsSubgroupOfSize`).
-/

open MvPolynomial NumberField IsDedekindDomain
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {L ι κ : Type*} [Field L]

/-- `x` is a vector of homogeneous coordinates of the point `p` of projective space. -/
def HasCoordinates (p : ℙ L (ι → L)) (x : ι → L) : Prop := ∃ h : x ≠ 0, mk L x h = p

/-- The vectors `v j` are not all zero, and each nonzero one is a vector of coordinates of `p`. In
use the `v j` are the values of several polynomial formulas for `p`, as in a complete system of
addition laws. -/
structure IsCompleteSystem (p : ℙ L (ι → L)) (v : κ → ι → L) : Prop where
  /-- Some vector of the family is not zero. -/
  exists_ne_zero : ∃ j l, v j l ≠ 0
  /-- Every nonzero vector of the family gives coordinates of `p`. -/
  has : ∀ j l, v j l ≠ 0 → p.HasCoordinates (v j)

end Projectivization

namespace Faltings

/-- A commutative group variety in `ℙ^r` over `k`, given by equations and subtraction laws, with
invariant one-forms that span the cotangent space and have logarithmic poles along the boundary. The
models are an abelian variety, with empty boundary, and the multiplicative group, as the points
`(1 : x : 1 / x)` of a conic, with boundary `{0, ∞}` and the form `dx / x`. The boundary is always
the trace of a coordinate subspace. The structure asks only what the theorems need: the group may be
disconnected or finite, the laws need not be bihomogeneous, and there may be infinitely many
equations, laws and forms. The additive group is excluded, as `dx` has a double pole at infinity. -/
structure GroupWithLogForms (k : Type) [Field k] (r : ℕ) : Type 1 where
  /-- The group of points over each field. -/
  Point : ∀ (L : Type) [Field L] [Algebra k L], Type
  /-- The group law on the points over each field. -/
  [group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (Point L)]
  /-- The embedding of the group in `ℙ^r`, on points over each field. -/
  proj : ∀ {L : Type} [Field L] [Algebra k L], Point L ↪ ℙ L (Fin (r + 1) → L)
  /-- The index type of the equations. -/
  ι : Type
  /-- Equations of a closed subset of `ℙ^r` in which the group is open, such as its closure. They
  are not asked to be homogeneous. -/
  equation : ι → MvPolynomial (Fin (r + 1)) k
  /-- For each standard affine chart `x b ≠ 0`, the coordinates along whose zeros the forms may have
  logarithmic poles there. A chart *without boundary* is one with the empty set, and the boundary is
  the part of the closed subset outside all such charts. In the models the listed coordinates cut
  out the boundary in the chart; this is not asked. -/
  boundaryCoords : Fin (r + 1) → Finset (Fin (r + 1))
  /-- The points are the zeros of the equations that lie in a chart without boundary. -/
  exists_has_iff : ∀ {L : Type} [Field L] [Algebra k L] {x},
    (∃ P : Point L, (proj P).HasCoordinates x) ↔
      (∀ i, aeval x (equation i) = 0) ∧ ∃ o, boundaryCoords o = ∅ ∧ x o ≠ 0
  /-- The index type of the subtraction laws. -/
  κ : Type
  /-- The subtraction laws: vectors of polynomials in the coordinates of `P` and `Q` that give
  coordinates of `P - Q`. -/
  law : κ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  /-- At every pair of points some law does not vanish, and each such law gives `P - Q`. -/
  complete : ∀ {L : Type} [Field L] [Algebra k L] {P Q : Point L} {x y},
    (proj P).HasCoordinates x → (proj Q).HasCoordinates y →
    (proj (P - Q)).IsCompleteSystem fun j l => aeval (Sum.elim x y) (law j l)
  /-- The index type of the forms. -/
  α : Type
  /-- `formCoeff a b l` is the coefficient of `dx l` (of `dx l / x l` for a boundary coordinate) in
  the `a`-th form, in the chart `b`. -/
  formCoeff : α → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  /-- Kolchin's logarithmic derivative of a point `P` along a derivation `D`: the values of the
  forms on the tangent vector `D P`. It is additive in `P`, which says that the forms are invariant.
  On the multiplicative group it is `D x / x`. -/
  logDeriv : ∀ {L : Type} [Field L] [Algebra k L], Point L →+ Derivation k L L → α → L
  /-- In the chart `b` the `a`-th form is `∑ l, formCoeff a b l · dx l`, with `dx l / x l` in place
  of `dx l` for `l ∈ boundaryCoords b`. If such an `x l` is zero at a point of the group, which does
  not happen in the models, the term is `0 / 0 = 0`. -/
  value_eq : ∀ {L : Type} [Field L] [Algebra k L] {P : Point L} {x b},
    (proj P).HasCoordinates x → x b = 1 →
    ∀ D a, logDeriv P D a = ∑ l,
      aeval x (formCoeff a b l) * if l ∈ boundaryCoords b then D (x l) / x l else D (x l)
  /-- The forms span the cotangent space: if they vanish on a derivation `D` at `P`, then `D`
  annihilates some vector of coordinates of `P`. -/
  spanning : ∀ {L : Type} [Field L] [Algebra k L] (P : Point L) D, logDeriv P D = 0 →
    ∃ x, (proj P).HasCoordinates x ∧ ∀ l, D (x l) = 0

attribute [instance] GroupWithLogForms.group

namespace GroupWithLogForms

variable {k : Type} [Field k] {r : ℕ} (G : GroupWithLogForms k r)

/-- The invariant forms are closed: `dω = 0`, read on two derivations at each point by the formula
`dω(δ, δ') = δ ω(δ') - δ' ω(δ) - ω([δ, δ'])`. In the models this always holds: over a field of
characteristic zero the invariant one-forms of a commutative group variety are closed. That is
not proved here for the structure in general, so it is assumed where needed. -/
def HasClosedForms : Prop :=
  ∀ ⦃L : Type⦄ [Field L] [Algebra k L] (P : G.Point L) (δ δ' : Derivation k L L) (a : G.α),
    G.logDeriv P ⁅δ, δ'⁆ a = δ (G.logDeriv P δ' a) - δ' (G.logDeriv P δ a)

/-- The points of the group over `E` at which the polynomials `e i` all vanish. It is meant for
homogeneous polynomials, where the choice of coordinates does not matter. -/
def zeroSet {ι : Type} (e : ι → MvPolynomial (Fin (r + 1)) k) (E : Type) [Field E] [Algebra k E] :
    Set (G.Point E) :=
  {P | ∀ i, aeval (G.proj P).rep (e i) = 0}

/-- The sum of `log N v` over the primes `v` of the number field `F` at which the point with
homogeneous coordinates `z` reduces into the boundary, that is, into no chart without boundary. For
the point `(1 : t : 1 / t)` of the multiplicative group these are the primes at which `t` is not a
unit; if no chart has boundary, as in the model of an abelian variety, there are none. The sum is
not divided by `[F : ℚ]`. For a point of the group it is finite; an infinite sum has the value `0`.
-/
noncomputable def boundaryCount {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ o, G.boundaryCoords o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)), v.logNorm

/-- The subgroup `H` is the set of points over `E` of an irreducible subvariety with equations of
size `g`. That is, `H` is the locus over `E` of a generic point `δ` over some field `L ⊇ E`, and
each affine coordinate `b l` of `δ` satisfies a nonzero integer equation, of degree at most `g` and
with coefficients of absolute sum at most `2 ^ g`, over a subfamily `T` of the coordinates that is
algebraically independent over `E`. For `x y = 1` in the torus of the `(1 : x : 1 / x : y : 1 / y)`
take `δ = (1 : u : 1 / u : 1 / u : u)` and `g = 2`. These equations need not cut out `H`, but in
characteristic zero they leave finitely many choices for it, so that there are finitely many such
subgroups for each `g`. For `E` algebraically closed, `H` is a connected algebraic subgroup. -/
def IsSubgroupOfSize (g : ℕ) {E : Type} [Field E] [Algebra k E] (H : AddSubgroup (G.Point E)) :
    Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L)
    (δ : G.Point L) (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))),
    (G.proj δ).HasCoordinates b ∧ b o = 1 ∧ AlgebraicIndependent E (fun t : T ↦ b t) ∧
      (∀ l, Size.IsAlgebraicOfSize g (fun t : T ↦ b t) (b l)) ∧
      ∀ p : G.Point E, p ∈ H ↔ FunctionField.IsProjectiveSpecialization E b (G.proj p).rep

end GroupWithLogForms

end Faltings

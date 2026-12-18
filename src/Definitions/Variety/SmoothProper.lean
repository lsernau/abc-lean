import Definitions.Variety.GeneralType
import Definitions.Variety.RationalFunction

/-!
# Smooth proper varieties and their divisors

A smooth proper variety `V` over a field `k` is a scheme. Its points with values in a field, its
Cartier divisors and its top differential forms are described inside the function field `V.K`, of
which every local ring of `V` is a subring. The file defines canonical divisors, big divisors and
normal crossings divisors, the three kinds that occur in Vojta's conjecture.

Used by `Theorems.Vojta`. The variety is a scheme, not an ideal as in `ProjVariety`, because the
theorems hold for proper varieties that need not be projective and name no embedding.
-/

open AlgebraicGeometry CategoryTheory Module IsLocalRing Filter
open Scheme (localRing IsUnitAt)

noncomputable section

/-- The elements `z i` of a local ring lie in the maximal ideal `𝔪` and are linearly independent
in `𝔪 / 𝔪²`. In a regular local ring this says that they are part of a regular system of
parameters. -/
def IsPartOfParameters {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧
    ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

/-- The element `h` of a local ring `A` has normal crossings: after a flat, formally smooth
extension to a noetherian local ring `R` with `𝔪_A R = 𝔪_R` (such as the local ring of an étale
neighbourhood, or `A` itself), it is in the completion of `R` a unit times a product `z₁ ⋯ z_r` of
part of a regular system of parameters.
The case `r = 0` is that of a unit. The branches need not be defined over `A`, so a node is
allowed. The notion is meant for regular `A`. -/
def HasNormalCrossings {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧
      (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), IsPartOfParameters z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

/-- A smooth complete variety over `k`: an integral scheme that is smooth and proper over `k`. It
need not be projective or geometrically irreducible. -/
structure SmoothProperVariety (k : Type) [Field k] : Type 1 where
  /-- The underlying scheme. -/
  X : Scheme.{0}
  /-- The structure morphism. -/
  toBase : X ⟶ Spec (CommRingCat.of k)
  /-- The scheme is reduced and irreducible. -/
  [isIntegral : IsIntegral X]
  /-- It is proper over `k`. -/
  [isProper : IsProper toBase]
  /-- The dimension. -/
  dim : ℕ
  /-- It is smooth over `k` of dimension `dim`. -/
  [smooth : SmoothOfRelativeDimension dim toBase]
  /-- The function field as an algebra over `k`. -/
  [algebra : Algebra k X.functionField]
  /-- The algebra structure is the one given by the structure morphism. -/
  algebraMap_eq : algebraMap k X.functionField = Scheme.constants toBase

namespace SmoothProperVariety

attribute [instance] isIntegral isProper smooth algebra

variable {k : Type} [Field k] (V : SmoothProperVariety k)

/-- The function field. -/
abbrev K : Type := V.X.functionField

/-- A point of `V` with values in the extension field `F` of `k`, that is, a `k`-morphism
`Spec F ⟶ V`: a point of the scheme with a local `k`-homomorphism from its local ring to `F`
(the description of `AlgebraicGeometry.SpecToEquivOfLocalRing`). -/
structure Point (F : Type) [Field F] [Algebra k F] where
  /-- The image of `Spec F`. -/
  pt : V.X
  /-- Evaluation of the functions that are regular at the point. -/
  eval : V.X.presheaf.stalk pt →+* F
  /-- The functions that vanish at the point have the value `0`. -/
  isLocalHom : IsLocalHom eval
  /-- A constant function has the constant as its value. -/
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

/-- The value `f(P)` of a rational function; it is `0` if `f` is not regular at `P`. -/
def Point.value {F : Type} [Field F] [Algebra k F] (P : V.Point F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

/-- The functions `t` are affine coordinates on the affine open set `U`: they generate the
`k`-algebra of the rational functions that are regular on `U`. For nonempty `U` they embed it in
affine space as a closed subvariety; for empty `U` they have to generate the function field as an
algebra, which is possible only in dimension zero. -/
def IsCoordinates (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, f ∈ localRing x) ↔ f ∈ Algebra.adjoin k (Set.range t)

/-- The rational top form `ω` is regular at `x`: it is a sum of forms `c dz₁ ∧ ⋯ ∧ dzₙ` with `c`
and the `zᵢ` regular at `x`. -/
def IsRegularFormAt (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  FunctionField.RegularOn k (localRing x) ω

variable (V) in
/-- A Cartier divisor, given by a local equation at each point. Families that differ by units are
not identified; all notions below are insensitive to this. -/
structure Divisor where
  /-- An equation of the divisor near the point; it is nonzero by `locally`. -/
  eqn : V.X → V.K
  /-- The equation at `x` is also an equation at the points near `x`. -/
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnitAt y (eqn x / eqn y)

namespace Divisor

variable (D : V.Divisor)

/-- On `U` the divisor `D` is the divisor of the function `f`. For empty `U` there is no
condition; otherwise `f` is nonzero. -/
def IsEquationOn (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, IsUnitAt x (f / D.eqn x)

/-- The support: the points at which the local equation is not a unit. -/
def support : Set V.X := {x | ¬ IsUnitAt x (D.eqn x)}

/-- The function `f` is a global section of `𝒪(m D)`: it is zero, or `div f + m D ≥ 0`. -/
def IsSection (m : ℕ) (f : V.K) : Prop := ∀ x, f * D.eqn x ^ m ∈ localRing x

/-- A big divisor: for some `c > 0`, `h⁰(m D) ≥ c m ^ dim V` for infinitely many `m`. The sections
form a finite-dimensional space as `V` is proper, so `finrank` is its dimension. -/
def IsBig : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop,
    c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.IsSection m f})

/-- `D` is the divisor of zeros and poles of the nonzero rational top form `ω`: at each point, `ω`
is the equation of `D` times a generator of the regular top forms. -/
def IsDivisorOf (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, IsRegularFormAt x (f • ω) ↔ f * D.eqn x ∈ localRing x

/-- A canonical divisor: the divisor of a nonzero rational top form. -/
def IsCanonical : Prop := ∃ ω, D.IsDivisorOf ω

/-- A normal crossings divisor: at each closed point the equation is regular and has normal
crossings. So `D` is effective and reduced, and it may be zero. The crossings need not be simple:
a component may cross itself. -/
def IsNormalCrossings : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ HasNormalCrossings h

end Divisor

end SmoothProperVariety

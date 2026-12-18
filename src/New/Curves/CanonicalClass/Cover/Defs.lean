import Lib.Curve.Residue.Branch
import Lib.Curve.CanonicalNorm.Defs
import Lib.Curve.Differential.Basis
import Lib.Curve.PlaneModel.SmallRelation

/-!
# Curves as branched covers of the line

The folder `CanonicalClass` bounds the heights of the moduli of a curve over a number field, and a
difference of arithmetic degrees that stands for `ω²` (it is not Arakelov's intersection number),
by its bad primes and the discriminant, for the arithmetic Bogomolov–Miyaoka–Yau inequality and
`Theorems.shafarevich_effective`. The bounds are proved over `ℂ(t)` by reduction modulo a prime
(`FunctionField`) and carried place by place (`ChangeOfField`) to number fields (`NumberField`, then
`Main` with the main theorem), where `Frame` replaces `d/dt`. So one curve is compared over three
fields, and for this the folder `Cover` writes it by formulas in finitely many constants. Read
`Defs`, `Basic` and `Copy`, then `Exists` and `Volume`.

Let `K / k` be the function field of a curve of genus at least two. A *cover* (`BranchedCover`)
consists of coordinates `x`, `y` on the curve and distinct constants `b i` that include the finite
branch values of `x`. A function `φ` stands for the form `φ (dx)ⁿ`, of *weight* `n`. The volumes of
bases of `H⁰(ω)` and `H⁰(ω²)` measure that difference of degrees.

## Glossary

* *size `m`*: an integer polynomial has size `m` if its degree is at most `m` and its `ℓ¹`-norm at
  most `2 ^ m`; a fraction has size `m` if its numerator and its denominator have.
* *scale `𝒮`, level `s`*: the bounds `𝒮 s = ack 5 s` for sizes and cardinalities. One level pays
  for a sum or a product of two bounds, and two levels pay for an exponential (`absorbs_id`). A
  shift such as `s + 100` only counts such steps and is not sharp.
* *small*: of size `𝒮 s`, at a level known from the context. It says nothing of absolute values.
* *small root over `T`* (`smallPolyRoots`): a root of a nonzero polynomial in one variable that is
  given by a small integer polynomial in this variable and the members of `T`.
* *modulus of size `d`*, or *modulus* (`moduliOfSize`): a root of a polynomial of size `d` over the
  coefficients of the plane projections of the tricanonical curve in every basis, as `j` is over the
  coefficients of every Weierstrass equation.
* *Freiman copy* or *copy*, *partner* (`IsFreimanCopy`): a cover over another field, given by the
  same small formulas in other constants, the partners, which satisfy the same small equations. The
  example is the reduction modulo a large prime.
-/

open IntermediateField Module Set Curve Size

noncomputable section

namespace CanonicalClass

/-- A function field `K = k(x, y)` of genus `g ≥ 2`, seen as a cover of the line by `x`, with
`N + 2` distinct constants `b i` that include the finite branch values of `x`. A cover and its
copies over other fields share `N` and `g`. The cover is tame in the strong sense that `(deg x)!` is
nonzero in `k`. For example `y² = f(x)` with `f` squarefree of degree five, where the `b i` are the
roots of `f` and the characteristic is not two. -/
structure BranchedCover (k K : Type) [Field k] [Field K] [Algebra k K] (N g : ℕ) where
  /-- The function that maps the curve to the line. -/
  x : K
  /-- The second coordinate of the plane model (`IsSmall`, `IsFreimanCopy`). -/
  y : K
  /-- Distinct constants that include the finite branch values of `x`. -/
  b : Fin (N + 2) → k
  /-- The two coordinates generate the function field. -/
  adjoin_eq_top : k⟮x, y⟯ = ⊤
  genus_eq : genus k K = g
  two_le : 2 ≤ g
  /-- The `b i` are distinct and include the finite branch values. -/
  isBranchSet : IsBranchSet x b
  /-- The cover is tame: the factorial of the degree of `x` is not zero in `k`. -/
  [tame : IsTame k x]

namespace BranchedCover

attribute [instance] tame

variable {k K : Type} [Field k] [Field K] [Algebra k K] {N g : ℕ}
  (C : BranchedCover k K N g)

/-- The two coordinates of the plane model, as one point. -/
abbrev xy : K × K := (C.x, C.y)

/-- The cover is small at the level `s`: the number of the `b i` is at most `𝒮 s`, and the plane
equation and the members of some bases of `H⁰(ω)` and `H⁰(ω²)` are expressions of size `𝒮 s` in the
coordinates and the `b i`. The `b i` count as variables in the degree, and nothing is asked of their
values. The same expressions define a copy of the cover at other constants that satisfy the same
integer equations of bounded size. For example, with five numbers `b i` the equation
`y² - ∏ (x - b i)` has size `6`, and the basis forms of weight one are `1 / y` and `x / y`. -/
structure IsSmall (s : ℕ) : Prop where
  /-- There are at most `𝒮 s` numbers `b i`. -/
  card_branch : N + 2 ≤ 𝒮 s
  /-- The functions `x` and `y` generate `K`, and their irreducible equation `E` (`IsPlaneModel`) is
  an integer polynomial of size `𝒮 s` in two variables and the `b i` (`smallPolysOver`). -/
  model : ∃ E ∈ smallPolysOver (𝒮 s) (range C.b) (Fin 2), IsPlaneModel E C.x C.y
  /-- The regular forms of weight one and two have bases of quotients of two integer
  polynomials of size `𝒮 s` (`smallFractions`) in `x`, `y` and the `b i` (`planeGenerators`). -/
  exists_basis : ∀ n ∈ Icc 1 2, ∃ (r : ℕ) (φ : Fin r → K), IsPluricanonicalBasis k C.x n φ ∧
    ∀ a, φ a ∈ smallFractions (𝒮 s) (planeGenerators (range C.b) C.x C.y)

/-- The curve and the map `x` come from a function field `K₀` over the subfield `F` of `k`, and the
automorphisms of `k` over `F` permute the numbers `b i`. The function `y` need not be
rational over `F`. -/
structure IsDefinedOver (F K₀ : Type) [Field F] [Field K₀] [Algebra F K₀] [Algebra F k]
    [Algebra K₀ K] : Prop where
  /-- `K` arises from `K₀` by extending the constants from `F` to `k`. -/
  isConstantExtension : IsConstantExtension F K₀ k K
  /-- The function `x` lies in `K₀`. -/
  x_mem : C.x ∈ range (algebraMap K₀ K)
  /-- Each automorphism of `k` over `F` maps the set of the `b i` into itself. -/
  galois_stable : ∀ (γ : k ≃ₐ[F] k) i, γ (C.b i) ∈ range C.b

end BranchedCover

end CanonicalClass

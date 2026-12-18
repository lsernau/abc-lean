import Lib.Growth.Scale
import Lib.Polynomial.Multivariate.FunctionFamily

/-!
# Noetherian chains and Khovanskii chains

This file defines the families of functions whose systems of equations satisfy a bound of Bézout's
type for their regular solutions, those at which the derivative is invertible. Let `𝒢` be a set of
real functions on a real normed space `E`, possibly infinite, each with a weight that counts as its
degree. A polynomial in `𝒢` is a polynomial in its members and the linear forms (`IsPoly`). The
family is a Noetherian chain if differentiation takes its members to polynomials of slightly larger
degree, as for `exp`, or for `sin` and `cos` (`IsNoetherianChain`). It is a Khovanskii
chain if moreover square systems, also in additional variables, have few regular solutions, as for
Pfaffian chains (`IsKhovanskiiChain`). The bound is expressed by scales `σ` (`GrowthScale`):
increasing sequences `σ.dim t ≤ σ t` of bounds for dimensions and for degrees, in which one step
allows doubling the dimension and raising the degree to the power of the dimension. A system of
degree at most `σ t` in at most `σ.dim t` variables has at most `σ (t + c)` regular solutions, with
`c` fixed, once `σ t` bounds the rise in degree; for the slowest scale this is a power of the
degree. The other files of this folder construct Khovanskii chains and use them to count points.

Reference: Gabrielov, Vorobjov, Complexity of computations with Pfaffian and Noetherian functions,
2004, Definition 2.1; for Noetherian chains, Tougeron, 1991.
-/

open Set Function Module

noncomputable section

namespace Khovanskii

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The family `𝒢` enlarged by all real linear coordinates `l ∘ φ` of a vector-valued map `φ`, with
weight one. -/
def adjoin [AddCommGroup V] [Module ℝ V] (𝒢 : FunctionFamily E) (φ : E → V) : FunctionFamily E :=
  𝒢 ∪ range fun l : Dual ℝ V => (1, fun x => l (φ x))

/-- The map `f` is a polynomial of degree at most `d`, with constant coefficients in `V`, in the
members of `𝒢` and the linear forms on `E`. For empty `𝒢` it is an ordinary polynomial map. -/
abbrev IsPoly [AddCommGroup V] [Module ℝ V] (𝒢 : FunctionFamily E) (d : ℕ) (f : E → V) : Prop :=
  IsPolyIn (adjoin 𝒢 id) d f

/-- The pull-back of `𝒢` along a linear map `π`: the functions `g ∘ π` with `g` in `𝒢`. For a
projection `π` this regards the family as functions of additional variables. -/
def comap (π : F →L[ℝ] E) (𝒢 : FunctionFamily E) : FunctionFamily F := Prod.map id (· ∘ π) '' 𝒢

/-- The map `f` is differentiable, and its derivative is a polynomial of degree at most `d` in `𝒢`.
An example is `log (1 + x²)`, if `1 / (1 + x²)` is a member of `𝒢`. -/
abbrev HasPolyDeriv [NormedAddCommGroup V] [NormedSpace ℝ V] (𝒢 : FunctionFamily E) (d : ℕ)
    (f : E → V) : Prop :=
  Differentiable ℝ f ∧ IsPoly 𝒢 d (fderiv ℝ f)

/-- A Noetherian chain of degree `α`: a family of differentiable functions whose derivatives are
polynomials in the family and the linear forms, of degree at most the weight plus `α`. Examples are
`{exp}` and `{sin, cos}`. -/
def IsNoetherianChain (𝒢 : FunctionFamily E) (α : ℕ) : Prop :=
  ∀ g ∈ 𝒢, HasPolyDeriv 𝒢 (g.1 + α) g.2

/-- The regular preimages of `y`: the solutions of `Φ x = y` at which the derivative of `Φ` is
invertible. -/
def regularFiber [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : E → V) (y : V) : Set E :=
  {x | Φ x = y ∧ Bijective (fderiv ℝ Φ x)}

/-- A family of functions that satisfies a Bézout-type bound, as Khovanskii's Pfaffian chains do:
`{exp}` is an example, and `{sin, cos}` on the real line is not. Differentiation raises the degree
of polynomials in the family by at most `α`. A system of equations of degree `d` in the family,
extra variables allowed, has a number of nondegenerate solutions at most polynomial in `d`. The
number `c`, called the *format*, says how large that polynomial is: the bound is reached from a
large `d` by raising to a power `c` times, with exponents that start at the number of variables, or
at two if that is larger, and double. -/
structure IsKhovanskiiChain (𝒢 : FunctionFamily E) (α c : ℕ) : Prop where
  /-- The derivatives of the members are polynomials in `𝒢`. -/
  isNoetherianChain : IsNoetherianChain 𝒢 α
  /-- The Bézout-type bound. It is stated in a growth scale `σ`, so that bounds are composed by
  counting steps: `σ t` bounds degrees, `σ.dim t` bounds numbers of variables,
  `σ t ^ σ.dim t ≤ σ (t + 1)` and `2 σ.dim t ≤ σ.dim (t + 1)`. Add variables by pulling `𝒢` back
  along a projection `π` from a space `F`. If `α ≤ σ t` and `dim F ≤ σ.dim t`, then a square
  system `H x = y` of degree at most `σ t` has at most `σ (t + c)` solutions with invertible
  Jacobian. -/
  encard_regularFiber_comap_le (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (π : F →L[ℝ] E) (onto : Surjective π) (σ : GrowthScale) (t : ℕ) :
    α ≤ σ t → finrank ℝ F ≤ σ.dim t →
    ∀ ⦃H : F → F⦄, IsPoly (comap π 𝒢) (σ t) H → ∀ y, (regularFiber H y).encard ≤ σ (t + c)

end Khovanskii


import Definitions.Curve.Pair

/-!
# The disc height of a pointed curve

Let `(C, x, Δ)` be a curve of genus `g` over a number field with a rational point and a reduced
divisor off it (`SmoothCurve.Pair`). Weil heights are defined up to a bounded function only, so an
explicit inequality needs one definite height. The *disc height* (`SmoothCurve.Pair.discHeight`)
is an arithmetic degree of the cotangent line at `x`. On `ℙ¹` with `x = ∞` it is the height of the
differences of the points of `Δ`. For `g > 0`, expand the functions at `x` in a uniformiser `t`. A
*disc* at a place is a parameter `u = t / μ + ⋯` such that for each `k` from `2 g` to `4 g` some
function `u⁻ᵏ + ⋯` with no other pole has coefficients, and values on `Δ`, of size at most one; at
a prime where the pair has good reduction, a coordinate of the residue disc of `x` is an example.
The disc height is the infimum of `-∑ log |μ| / [E : ℚ]`, summed over the places of a number field
`E` over which the discs are taken; by the product formula the choice of `t` does not matter. The
notion is not a classical one. For `2 g + deg Δ > 2`, in a family of stable pointed curves with
divisor `Z`, it is within `O(1)` of the Weil height of `x` for `ω(Z)`
(`Theorems.discHeight_sub_weilHeight_bounded`).
-/

open Module NumberField Height IntermediateField Polynomial
open scoped LaurentSeries

noncomputable section

namespace DiscHeight

/-- The logarithmic height, relative to `F`, of the projective point whose coordinates are the
differences `y i - y j`. It does not change under `y ↦ a y + b` with `a ≠ 0`, and it is `0` if all
`y i` are equal. -/
def diffHeight {F : Type} [Field F] [NumberField F] {d : ℕ} (y : Fin d → F) : ℝ :=
  logHeight fun p : Fin d × Fin d ↦ y p.1 - y p.2

/-- Let `j` be the expansion of the functions of a function field `K` over `k` at a rational point
`x`. This is the ring of the expansions of the functions regular off `x`, those that lie in each
valuation ring of `K` over `k` that contains a function with a pole at `x`. -/
def regularOff {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) :
    Subalgebra k k⸨X⸩ :=
  Algebra.adjoin k (j '' {f | ∀ P : ValuationSubring K,
    (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P})

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

/-- A *disc* about `x` that misses the points `χ i`, for the absolute value `v` of `E`. Here `A` is
the ring of the functions regular off `x` on a curve of genus `g`, expanded in a uniformiser `t`,
and the `χ i` are `E`-valued points. The map `ι` expands the same functions in another parameter
`u` over `E`, with `t = μ u + ⋯`. For each `k` from `2 g` to `4 g` some `E`-linear combination of
functions of `A` is `u⁻ᵏ + ⋯` with all coefficients, and all values at the `χ i`, of size at most
one. These functions converge for `0 < |u| < 1`. They have size above one there at a prime, and for
`|u| ≤ 1 / 3` at an infinite place, so that part of the disc misses the `χ i`. The notion is meant
for `g > 0`: for `g = 0` the function `1` meets the last condition. -/
def IsDivisorDisc (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩)
    (μ : E) : Prop :=
  μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧
    (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩),
    f = (c.sum fun a e ↦ e • ι a) ∧ f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
      (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e ↦ e * χ i a) ≤ 1

/-- There are discs of height at most `h`, relative to `F`, that miss the zeros of the ideal `I`.
That is, over some number field `E ⊇ F` the ideal has `dim A ⧸ I` distinct zeros `χ i`, and there
are discs (`IsDivisorDisc`) with factors `μ v` at the infinite places and `ν v` at the finite
places, almost all of size one, such that the sum of `-log |μ v|` and `-log |ν v|` over all places,
normalised as in the product formula of `E`, is at most `[E : F] h`. It fails if `A ⧸ I` is finite
over `F` and `I` is not radical; if `A ⧸ I` is not finite over `F`, as for `I = 0`, no zeros are
asked for. -/
def DivisorHeightLe (g : ℕ) (I : Ideal A) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (χ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDivisorDisc g χ v.1 ι (μ v)) ∧
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDivisorDisc g χ v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) +
      ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

end DiscHeight

namespace SmoothCurve

open DiscHeight
open AlgebraicGeometry.Scheme (localRing VanishesAt)

variable {F : Type} [Field F]

/-- The map `j` expands the functions on `C` as Laurent series in a formal parameter at the rational
point `x`: some function has order one, and the functions with a power series expansion are those
regular at `x`. -/
def IsExpansion {C : SmoothCurve F} (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ localRing x.centre

namespace Pair

section

variable (P : Pair F)

/-- The ideal `I` of the ring of the functions regular off `x` is the ideal of the divisor `Δ`: it
consists of the functions that vanish at all points of `Δ`. -/
def IsIdeal (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regularOff j)) : Prop :=
  ∀ f (a : regularOff j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, VanishesAt y f)

/-- The curve is the projective line with the coordinate `u`, the point `x` is `u = ∞`, and `f` is
the monic polynomial that cuts out the divisor `Δ`. -/
def IsPolynomial (u : P.C.field) (f : F[X]) : Prop :=
  F⟮u⟯ = ⊤ ∧ u ∉ localRing P.x.centre ∧ f.Monic ∧
    ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)

end

variable [NumberField F] (P : Pair F)

/-- The pair has discs of absolute height at most `h`. In genus zero only the first condition has
content: the differences of the points `α i` of `Δ` on the affine line `C ∖ x` have absolute height
at most `h`. In positive genus only the second has: there are discs about `x` that miss `Δ`, of
height at most `[F : ℚ] h` relative to `F` (`DivisorHeightLe`). The conditions are asked for all
choices of `E`, `u` and of the expansion `j`, but do not depend on them. -/
def DiscLe (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E),
    P.IsPolynomial u f → f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      diffHeight α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.genus → IsExpansion P.x j → P.IsIdeal j I →
    DivisorHeightLe P.C.genus I (finrank ℚ F * h)

/-- The disc height of a pair: the infimum of the `h` such that it has discs of absolute height at
most `h`. The value would be `0` if these `h` had no infimum; for `2 g + deg Δ > 2` they have one
(`Theorems.isGLB_discHeight`). -/
def discHeight : ℝ := sInf {h | P.DiscLe h}

end Pair

end SmoothCurve

import Definitions.NumberField.Place
import Definitions.Variety.SmoothProper

/-!
# Weil functions, heights, proximity and counting functions

Let `V` be a smooth proper variety over a number field `k` and `D` a divisor. A Weil function
(local height) `λ_D(P, w)` measures how near the algebraic point `P` is to `D` at the place `w`:
it is `-log ‖f(P)‖_w` up to a locally `M_k`-bounded error, for a local equation `f` and the
absolute value `‖·‖_w` of the product formula without weights (`NumberField.Place.norm`). Its sum
over all places is the height `h_D`; over the places above a finite set `S` it is the proximity
function `m_S`; and over the others, cut off at multiplicity one, it is the truncated counting
function `N¹_S`. All sums are divided by `[F : ℚ]`, for the field `F` of values of the point, so
the heights are absolute; Vojta divides by `[F : k]`, which multiplies every term by `[k : ℚ]`.

Used by `Theorems.Vojta`. On projective space, theorems use Mathlib's `Height.logHeight` and the
count `NumberField.truncatedCount` of a set of primes instead.

Reference: Lang, Fundamentals of Diophantine Geometry, 1983, ch. 10; Vojta, A more general abc
conjecture, 1998.
-/

open Module NumberField

noncomputable section

namespace SmoothProperVariety

variable {k : Type} [Field k] {V : SmoothProperVariety k}

variable (V) in
/-- The type of local heights: all real functions `l F P w` of a number field `F` over `k`, an
`F`-valued point `P` of `V` and a place `w` of `F`, with no condition. Those that belong to a
divisor are its Weil functions (`Divisor.IsWeilFunction`). -/
def LocalHeight : Type 1 :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.Point F → Place F → ℝ

/-- `l` is a Weil function of `D`: each point has an affine neighbourhood `U`, with an equation `f`
of `D` and coordinates `t`, on which `l + log ‖f‖` is locally `M_k`-bounded off `D`. That is, where
the coordinates are bounded by an `M_k`-constant, so is `l + log ‖f‖`; the constants are written
with positive integers `N`, `N'` (`NumberField.Place.bound`), the same for all fields `F`.
Neither continuity nor exact compatibility with extension of `F` is asked for, and the values on
the support of `D` are arbitrary. The notion is meant for a number field `k`. -/
def Divisor.IsWeilFunction (D : V.Divisor) (l : V.LocalHeight) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K),
    x ∈ U.1 ∧ D.IsEquationOn U f ∧ IsCoordinates U t ∧ ∀ N : ℕ+, ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F),
        P.pt ∈ U.1 → P.pt ∉ D.support → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
          |l F P w + Real.log (w.norm (P.value f))| ≤ Real.log (w.bound N')

namespace LocalHeight

variable (l : V.LocalHeight) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F)

/-- The absolute height `h_D(P)` given by a Weil function of `D`: the sum over all places of `F`,
divided by `[F : ℚ]`. For `P` off `D` almost all terms vanish; a sum with infinitely many nonzero
terms has the value `0`. -/
def height : ℝ := (∑ᶠ w, l F P w) / finrank ℚ F

variable [NumberField k] (S : Finset (Place k))

/-- The proximity function `m_S(D, P)`: the sum of the Weil function over the finitely many places
of `F` above `S`, divided by `[F : ℚ]`. -/
def proximity : ℝ := (∑ᶠ (w : Place F) (_ : w.under k ∈ S), l F P w) / finrank ℚ F

/-- The truncated counting function `N¹_S(D, P)`: the sum over the places `w` of `F` not above `S`
of the Weil function capped at `log N(w)`, divided by `[F : ℚ]`. Up to a bounded error it counts
once, with weight `log N(w)`, each prime at which `P` meets an effective divisor `D`. Usually
`S` holds the infinite places; at an infinite place not above `S` the cap is `0`, so only the
negative part of the Weil function counts there. Unlike `h_D` and `m_S` it can shrink when `F` is
enlarged, at primes that ramify. For `P` off `D` almost all terms vanish; a sum with infinitely
many nonzero terms has the value `0`. -/
def truncatedCount : ℝ :=
  (∑ᶠ (w : Place F) (_ : w.under k ∉ S), min (l F P w) w.logNorm) / finrank ℚ F

end LocalHeight

end SmoothProperVariety

import Definitions.Curve.Pluriform

/-!
# Values and integrality of pluricanonical forms

An `m`-fold differential `s (dt) ^ m` on a curve, with `t` a uniformiser at the rational point `x`,
has the value `s(x) (dt) ^ m` in the `m`-th power of the cotangent line at `x`
(`SmoothCurve.IsSection`). Over a number field, the size of the differential at an infinite place
is measured by `SmoothCurve.mass`; at a finite place `SmoothCurve.IsLogarithmic` says that it is
integral, that is, of size at most one. These notions serve to state
`Theorems.sharp_mordell_pluricanonical`.
-/

open KaehlerDifferential
open AlgebraicGeometry.Scheme (localRing VanishesAt)
open Curve (power)
open scoped TensorProduct

noncomputable section

namespace SmoothCurve

/-- The `m`-fold differential `ω` of the function field `K` over `k` is integral at the
nonarchimedean absolute value `v`: for each valuation ring `W` of `K` that meets `k` in the
valuation ring of `v`, it is a multiple of some `(du / u) ^ m` by an element of `W`. The condition
imitates that of being a section of the `m`-th power of the log dualising sheaf of a semistable
model, which `dX / X` generates at a node `X Y = π` and along a marked point `X = 0`; it needs no
model. It allows poles at any point of the curve, of order at most `m`. For an archimedean `v` no
such `W` exists, so every `ω` satisfies it; it is meant for the finite places. -/
def IsLogarithmic {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ} (ω : ⨂[K]^m Ω[K⁄k])
    (v : AbsoluteValue k ℝ) : Prop :=
  ∀ W : ValuationSubring K, (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) →
    ∃ c ∈ W, ∃ u : K, ω = c • power k m (u⁻¹ • D k K u)

variable {F : Type} [Field F] {C : SmoothCurve F}

/-- The function `t` is a uniformiser at `x`: it generates the maximal ideal of the local ring at
`x`, which consists of the functions that vanish there. -/
def IsParameter (x : C.Point) (t : C.field) : Prop :=
  ∀ f, VanishesAt x.centre f ↔ ∃ a ∈ localRing x.centre, f = t * a

/-- The `m`-fold differential `s (dt) ^ m` is regular outside `T`, with poles of any order in `T`,
and the function `s` is regular at `x` with the nonzero value `a`. The notion is meant for a
uniformiser `t` at `x` (`IsParameter`); then `a (dt) ^ m` is the value of the form at `x`. -/
def IsSection (x : C.Point) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • power F m (D F _ t) ∈ C.pluriforms T m ∧ VanishesAt x.centre (s - algebraMap F _ a) ∧ a ≠ 0

end SmoothCurve

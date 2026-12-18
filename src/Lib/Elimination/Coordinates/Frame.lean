import Lib.Elimination.Coordinates.GenericAtLevel

/-!
# Logarithmic vector fields adapted to a valuation ring

This file defines a substitute for local coordinates and their vector fields on a smooth model, at
a valuation ring `O` of a function field `L / k`. Fix generators `X` of `L`, a fast growing sequence
of bounds `σ`, and finitely many elements of `k` against which heights are measured. A function
is *small*, of *level* `s`, if it has an equation of degree and height bounded by `σ s` over these
and a transcendence basis in `X` (`smallFunctions`). A set `Δ` of valuation rings plays the part of
a boundary divisor, to which the fields are to be tangent.

A *small log frame* (`IsSmallLogFrame`) is a transcendence basis `u` of small functions, used with
its fields `u ∂/∂u`. Whether `u` is a small log frame at `O` depends only on the small members of
`O` (`IsSmallLogFrame.of_inter_eq`). These frames measure the poles of forms in
`Lib.Resolution.SmallFrames`, and of tensors in `New.GeneralType.BigPairs`.
-/

open Set Size

variable {k L κ ν : Type} [Field k] [Field L] [Algebra k L] {σ : GrowthScale} {s : ℕ}

namespace FunctionField

namespace AffineModel

variable {𝔠 : Finset k} [Finite ν] {X : AffineModel k L ν 𝔠}

variable (Δ : Set (ValuationSubring L)) (O : ValuationSubring L)

variable (X σ s) in
/-- A *small log frame* at `O`: a transcendence basis `u` of functions of level `s + 1100`, which
are units of `O` if `O` is far from the boundary `Δ`. It imitates local coordinates at a point of a
smooth model; the fields `u ∂/∂u` (`logPartials`) imitate a basis of the logarithmic tangent sheaf.
At `t = 0` on the line take `u = t` if the point is on the boundary, and `u = 1 + t`, with the field
`(1 + t) d/dt`, if not. The `u` need not be coordinates at `O`. A field `δ` that preserves `O` (far
from `Δ`) or is logarithmic (near `Δ`) has `δ u / u ∈ O`, so in characteristic zero it is a
combination of the `u ∂/∂u` over `O`, and a form with values in `O` on these has them on `δ`. A bad
choice such as `u = 1 + t²`, with the field `(1 + t²) / (2 t) d/dt`, only makes the test
stricter. -/
structure IsSmallLogFrame (u : Fin X.n → L) : Prop where
  /-- The coordinates are a transcendence basis. -/
  basis : IsTranscendenceBasis k u
  /-- The coordinates are small, at a level that leaves room for the constructions of frames. -/
  mem_smallFunctions (l) : u l ∈ X.smallFunctions σ (s + 1100)
  /-- The coordinates are units of `O` if `O` is *far* from `Δ`, that is, if no ring of `Δ` contains
  all the functions of level `s` that lie in `O`. -/
  valuation_eq_one : HasPolesAlong (X.smallFunctions σ s ∩ O) Δ → ∀ l, O.valuation (u l) = 1

variable {Δ O} in
/-- Being a small log frame (`IsSmallLogFrame`) at a valuation ring depends only on the members of
bounded degree and height: if `V` and `O` contain the same functions of level `t`, a little above
the level `s + 1100` of the frame, then a small log frame at `V` is one at `O`. -/
theorem IsSmallLogFrame.of_inter_eq {u t} {V : ValuationSubring L}
    (frame : X.IsSmallLogFrame σ s Δ V u)
    (twin : X.smallFunctions σ t ∩ V = X.smallFunctions σ t ∩ O) (le : s + 1110 ≤ t := by omega) :
    X.IsSmallLogFrame σ s Δ O u := by
  refine { frame with valuation_eq_one far l := ?_ }
  rw [← inter_eq_inter_mono_left twin (smallFunctions_mono (by omega))] at far
  -- A small unit of `V` and its inverse are small members of `V`, so they lie in `O`.
  obtain ⟨ne, mem, inv_mem⟩ := V.valuation_eq_one_iff_isUnitIn.1 (frame.valuation_eq_one far l)
  have small := frame.mem_smallFunctions l
  exact O.valuation_eq_one_iff_isUnitIn.2
    ⟨ne, (twin.le ⟨by small, mem⟩).2,
      (twin.le ⟨by small [inv_mem_smallPolyRoots small], inv_mem⟩).2⟩

end AffineModel

end FunctionField

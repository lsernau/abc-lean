import Lib.Complex.Levi.Basic

/-!
# Plurisubharmonic functions

This file defines plurisubharmonic functions `w` on a complex normed space `E`, with values in
`[-∞, ∞)`: they are upper semicontinuous, and subharmonic on each holomorphic disc
(`PlurisubharmonicAt`, `PlurisubharmonicOn`). Lower bounds for the Laplacian on a disc are meant in
the viscosity sense (`LaplacianGE`): they are tested on the `C²` functions that touch from above,
that is, lie above the function near the centre and meet it there (`TouchesFromAbove`).

This definition needs no integrals and makes sense at a single point. The rules that follow from it
are in `Lib.Complex.Plurisubharmonic.Basic`, and the classical sub-mean value inequality on discs is
derived in `Lib.Complex.Plurisubharmonic.SubMean`.

Reference: Hörmander, *Notions of Convexity*, 1994, Prop 3.2.10', as cited by Eyssidieux, Guedj,
Zeriahi, *Viscosity solutions to degenerate complex Monge-Ampère equations*, arXiv 1007.0076, §1.
-/

open Filter Topology

namespace SeveralVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `C²` function `φ` touches `w` from above at `z`: `w ≤ φ` near `z`, with equality at `z`.
Such a `φ` is a test function, whose derivatives stand in for those that `w` may lack. -/
structure TouchesFromAbove (φ : E → ℝ) (w : E → EReal) (z : E) : Prop where
  /-- The test function is of class `C²` at `z`. -/
  contDiffAt : ContDiffAt ℝ 2 φ z
  /-- It lies above `w` near `z`. -/
  eventually_le : ∀ᶠ y in 𝓝 z, w y ≤ φ y
  /-- It agrees with `w` at `z`. -/
  eq : w z = φ z

/-- The function `u` on a disc has `∂∂̄u ≥ c` at the centre, in the viscosity sense: each `C²`
function that touches it from above at `0` obeys this bound. Here `∂∂̄` is a quarter of the
Laplacian, so that `∂∂̄ |t|² = 1`. It holds for every `c` if no such function exists, as for
`u 0 = ±∞` or `u = |t|`. -/
def LaplacianGE (u : ℂ → EReal) (c : ℝ) : Prop :=
  ∀ φ, TouchesFromAbove φ u 0 → c ≤ leviFormDiag φ 0 1

/-- The function `w` is plurisubharmonic at the point `z`: it is upper semicontinuous and not `+∞`
at `z`, and on each holomorphic disc with centre `z` its Laplacian at the centre is nonnegative. For
a `C²` function this says that its Levi form at `z` is nonnegative. It is a condition at `z` alone:
`-|t|⁴` on `ℂ` has it at `0` and at no other point. -/
structure PlurisubharmonicAt (w : E → EReal) (z : E) : Prop where
  upperSemicontinuousAt : UpperSemicontinuousAt w z
  ne_top : w z ≠ ⊤
  laplacianGE : ∀ γ : ℂ → E, AnalyticAt ℂ γ 0 → γ 0 = z → LaplacianGE (w ∘ γ) 0

/-- The function `w` is plurisubharmonic on `U`: it is so at each point of `U`. It may
take the value `-∞`, even identically. The basic example is `log |f|` for holomorphic `f`. For
`E = ℂ` and open `U` this is subharmonicity. -/
def PlurisubharmonicOn (w : E → EReal) (U : Set E) : Prop :=
  ∀ z ∈ U, PlurisubharmonicAt w z

end SeveralVariables

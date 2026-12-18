import Lib.Complex.RiemannDomain.Holomorphic
import Lib.Complex.Plurisubharmonic.Average

/-!
# Plurisubharmonic functions on Riemann domains

This file proves the basic properties of plurisubharmonic functions on a Riemann domain over a
complex normed space `E`, that is, on a space `X` with a local homeomorphism `p : X → E`. A
function `w : X → [-∞, ∞]` is plurisubharmonic if for each `x` its composite with the
sheet through `x` (the local inverse of `p`) satisfies `PlurisubharmonicAt` at `p x`: it is upper
semicontinuous and not `+∞` there, and on each holomorphic disc with that centre its Laplacian at
the centre is nonnegative in the viscosity sense.

The condition is preserved under pullback by holomorphic maps
(`Plurisubharmonic.plurisubharmonicAt_comp`). These facts are used for Kiselman's minimum
principle in `Lib.Complex.RiemannDomain.Kiselman`.
-/

open Filter Topology Set SeveralVariables

namespace RiemannDomain

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {p : RiemannDomain X E} {w : X → EReal}

namespace Plurisubharmonic

variable (hw : p.Plurisubharmonic w)
include hw

/-- A plurisubharmonic function does not take the value `+∞`. -/
theorem ne_top (x : X) : w x ≠ ⊤ := by
  simpa using (hw x).ne_top

/-- A plurisubharmonic function is upper semicontinuous. -/
theorem upperSemicontinuous : UpperSemicontinuous w :=
  fun x b lt ↦ p.eventually_nhds_iff_eventually_sheet.2 ((hw x).1 b (by simpa))

/-- Let `w` be plurisubharmonic, and let `β : F → X` be holomorphic at `z`. Then `w ∘ β` is
plurisubharmonic at `z`. -/
theorem plurisubharmonicAt_comp {β : F → X} {z : F} (hβ : p.IsHolomorphicAt β z) :
    PlurisubharmonicAt (w ∘ β) z :=
  ((hw _).comp (g := p ∘ β) hβ.analyticAt).congr
    ((p.eventuallyEq_sheet_comp hβ.continuousAt .rfl).fun_comp w).symm

/-- If `w` is plurisubharmonic and `β` is a holomorphic map between Riemann domains, then `w ∘ β` is
plurisubharmonic. -/
theorem comp {Y : Type*} [TopologicalSpace Y] {q : RiemannDomain Y F} {β : Y → X}
    (hβ : Continuous β) (hβ' : q.Holomorphic (p ∘ β)) : q.Plurisubharmonic (w ∘ β) :=
  fun y ↦ hw.plurisubharmonicAt_comp ⟨hβ.continuousAt.comp (q.continuousAt_sheet y), hβ' y⟩

/-- A nonnegative multiple of a plurisubharmonic function is plurisubharmonic. -/
theorem const_mul {c : ℝ} (hc : 0 ≤ c) : p.Plurisubharmonic fun x ↦ c * w x :=
  fun x ↦ (hw x).const_mul hc

end Plurisubharmonic

end RiemannDomain

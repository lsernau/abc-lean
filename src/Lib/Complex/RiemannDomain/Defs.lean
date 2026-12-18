import Lib.Complex.Plurisubharmonic.Defs

/-!
# Riemann domains

This file defines Riemann domains, and holomorphic and plurisubharmonic functions on them. A Riemann
domain over a complex normed space `E` is a topological space `X` with a local homeomorphism
`p : X → E`, the projection, which gives local coordinates near each point. Examples are the open
subsets of `E` and their covering spaces.

The sheet through `x` (`RiemannDomain.sheet`) is a local inverse of `p` that sends `p x` to `x`. A
function `f` on `X` is analytic (`Analytic`, over `ℂ` `Holomorphic`) or plurisubharmonic
(`Plurisubharmonic`) at `x` if `f ∘ p.sheet x` is so at `p x`, and its derivatives are defined in
the same way. That any other continuous local inverse gives the same notions is shown in
`Lib.Complex.RiemannDomain.Sheet`.

Reference: Hörmander, *An Introduction to Complex Analysis in Several Variables*, 1966, ch. V;
Gunning, Rossi, *Analytic Functions of Several Complex Variables*, 1965.
-/

open Set

/-- A Riemann domain over `E`: a local homeomorphism `X → E`, called the projection, which serves as
a system of local coordinates on `X`. The space `X` need not be Hausdorff or connected. -/
structure RiemannDomain (X E : Type*) [TopologicalSpace X] [TopologicalSpace E] where
  /-- The projection. -/
  toFun : X → E
  isLocalHomeomorph : IsLocalHomeomorph toFun

namespace RiemannDomain

section Topology

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

instance : CoeFun (RiemannDomain X E) fun _ ↦ X → E := ⟨toFun⟩

/-- The sheet through `x`: a local inverse of the projection sending `p x` to `x`. -/
noncomputable def sheet (p : RiemannDomain X E) (x : X) : OpenPartialHomeomorph E X :=
  p.isLocalHomeomorph.localInverseAt x

end Topology

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] (p : RiemannDomain X E)

/-- The function `f` is analytic over the field `𝕜`, which is `ℝ` or `ℂ`: at every point `x` its
composite with the sheet through `x` is analytic at `p x`. -/
def Analytic (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (f : X → F) : Prop :=
  ∀ x, AnalyticAt 𝕜 (f ∘ p.sheet x) (p x)

/-- The function `f` is holomorphic, that is, complex analytic. -/
abbrev Holomorphic [NormedSpace ℂ F] (f : X → F) : Prop := p.Analytic ℂ f

/-- The derivative over `𝕜` (real or complex) of `f` at `x` in the coordinates given by the
projection, that is, the derivative at `p x` of the composite of `f` with the sheet through `x`. -/
noncomputable def fderiv (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (f : X → F) (x : X) : E →L[𝕜] F :=
  _root_.fderiv 𝕜 (f ∘ p.sheet x) (p x)

/-- The function `w` is plurisubharmonic: for each `x`, its composite with the sheet through `x` is
plurisubharmonic at `p x`. The value `-∞` is allowed. -/
def Plurisubharmonic (w : X → EReal) : Prop :=
  ∀ x, SeveralVariables.PlurisubharmonicAt (w ∘ p.sheet x) (p x)

end RiemannDomain

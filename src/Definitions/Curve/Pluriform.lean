import Definitions.Curve.Basic

/-!
# Pluricanonical forms on a curve and their mass

An `m`-fold differential on a curve with function field `K` over `k` is an element of the tensor
power `Ω^{⊗m}` over `K`; in a coordinate `t` it is written `s (dt) ^ m`. This file defines the
`m`-fold differentials that are regular outside a set of points, and the integral
`∫ |s| ^ (2 / m) dx dy`, with `t = x + i y`, over the complex points of the curve.

On a curve the tensor powers of `Ω` serve in place of those of `⋀ⁿ Ω` (`FunctionField.PluriForm`).
-/

open CategoryTheory AlgebraicGeometry MeasureTheory PiTensorProduct KaehlerDifferential
open Scheme (localRing HasValue)
open scoped TensorProduct ENNReal

noncomputable section

namespace Curve

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

/-- The tensor power `ω ⊗ ⋯ ⊗ ω`, with `m` factors, of a differential `ω`. -/
def power (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ ↦ ω

/-- The span over `k` of the `m`-fold differentials `c du₁ ⊗ ⋯ ⊗ du_m` with `c` and all `uᵢ` in `A`.
For the local ring `A` of a point of a smooth curve, these are the `m`-fold differentials that are
regular at the point. -/
def pluriformsOn (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k
    {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i ↦ D k K (u i)}

end Curve

namespace SmoothCurve

variable {F : Type} [Field F] (C : SmoothCurve F)

/-- The `m`-fold differentials on `C` that are regular at every point outside `T`; at the points
of `T` poles of any order are allowed. For `T = ∅` this is `H⁰(C, Ω^{⊗m})`; for `m = 0` these are
the functions regular outside `T`. -/
def pluriforms (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, Curve.pluriformsOn F m (localRing y)

/-- The mass `∫ |s| ^ (2 / m) dx dy`, where `t = x + i y`, of the `m`-fold differential `s (dt) ^ m`
over the Riemann surface of the complex points of `C` along the embedding `σ`. It is computed by
the covering `t` of the complex plane: at `T ∈ ℂ` one sums `|s(p)| ^ (2 / m)` over the complex
points `p` with `t(p) = T` at which `s` is regular. The measure `dx dy` is half of `|dt ∧ dt̄|`.
For `m > 0` and nonconstant `t` the mass depends only on the differential, not on `t`, and it is
finite exactly if all poles of the differential have order less than `m`; so logarithmic poles
`(du / u) ^ m` give infinite mass. For constant `t` it is zero, and for `m = 0` and nonconstant `t`
it is infinite. -/
def mass (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
    q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue q.1 t T ∧ HasValue q.1 s q.2},
      ‖q.1.2‖ₑ ^ (2 / m : ℝ)

end SmoothCurve

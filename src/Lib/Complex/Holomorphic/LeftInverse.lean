import Lib.Analysis.Calculus.Matrix
import Lib.LinearAlgebra.Subspace.EchelonBasis

/-!
# Local left inverses of analytic immersions

Let `Φ` be a map between finite-dimensional complex normed spaces that is analytic at `e` with an
injective derivative. Then an analytic map `Ψ` satisfies `Ψ (Φ x) = x` near `e`
(`AnalyticAt.exists_leftInverse`): one composes `Φ` with a linear left inverse of its derivative and
inverts the result. If the target has no larger dimension, `Φ` is open at `e`
(`AnalyticAt.map_nhds_eq_of_injective`). This is a tool for local coordinates on complex manifolds
and analytic sets.
-/

open Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {Φ : E → F} {e : E}
  (hΦ : AnalyticAt ℂ Φ e) (immersion : Function.Injective (fderiv ℂ Φ e))
include hΦ immersion

/-- **Left inverse of an immersion.** Near a point where its derivative is injective, an analytic
map has an analytic left inverse. -/
theorem AnalyticAt.exists_leftInverse :
    ∃ Ψ : F → E, AnalyticAt ℂ Ψ (Φ e) ∧ ∀ᶠ x in 𝓝 e, Ψ (Φ x) = x := by
  -- Let `L` be a left inverse of the derivative. Apply the inverse function theorem to `L ∘ Φ`.
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional immersion
  have strict : HasStrictFDerivAt (L ∘ Φ) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) e :=
    (L.hasStrictFDerivAt.comp e hΦ.hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext hL)
  have inverse := (strict.toOpenPartialHomeomorph _).analyticAt_symm'
    strict.mem_toOpenPartialHomeomorph_source ((L.analyticAt _).comp hΦ) strict.hasFDerivAt.fderiv
  exact ⟨_, inverse.comp (f := L) (L.analyticAt (Φ e)), strict.eventually_left_inverse⟩

/-- **An immersion is open if dimensions agree.** An analytic map with injective derivative at `e`
to a space of no larger dimension maps the neighbourhoods of `e` onto those of `Φ e`. -/
theorem AnalyticAt.map_nhds_eq_of_injective (le : Module.finrank ℂ F ≤ Module.finrank ℂ E) :
    Filter.map Φ (𝓝 e) = 𝓝 (Φ e) :=
  have surjective : (fderiv ℂ Φ e).range = ⊤ := Submodule.eq_of_le_of_finrank_le le_top <|
    by simpa [LinearMap.finrank_range_of_inj immersion]
  hΦ.hasStrictFDerivAt.map_nhds_eq_of_surj surjective

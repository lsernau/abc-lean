import Lib.Complex.Variety.Etale
import Lib.Polynomial.Derivative.Directional
import Lib.Polynomial.Norm.RootBound
import Lib.Topology.ProperCovering

/-!
# Roots of analytic equations in families

This file proves the implicit function theorem for a system of analytic equations `G (z, t) = 0`,
with a parameter `z` in a complex Banach space and as many unknowns `t` as equations: near a simple
solution, the solutions form the graph of an analytic function `t = g z`
(`AnalyticAt.exists_eq_zero_iff`).

It applies to polynomials whose coefficients are analytic in `z`, at a solution where their Jacobian
is not zero (`MvPolynomial.exists_analyticAt_eval₂_eq_zero_iff`). This is used to show that étale
maps have analytic local inverses; the first theorem is also used for plane curves.
-/

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : E}

/-- **Implicit function theorem.** Let `F` have finite dimension, and let `G : E × F → F` be
analytic at a zero `(c, r)`, with an injective derivative in the second variable. Near this point
the zeros of `G` form the graph of an analytic function. -/
theorem AnalyticAt.exists_eq_zero_iff [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {G : E × F → F} {r : F} {d : F →L[ℂ] F}
    (hG : AnalyticAt ℂ G (c, r)) (zero : G (c, r) = 0) (slope : HasFDerivAt (G ⟨c, ·⟩) d r)
    (injective : Function.Injective d) :
    ∃ g, AnalyticAt ℂ g c ∧ g c = r ∧ ∀ᶠ q in 𝓝 (c, r), G q = 0 ↔ g q.1 = q.2 := by
  have fibre := hG.differentiableAt.hasFDerivAt.comp r (hasFDerivAt_prodMk_right (𝕜 := ℂ) c r)
  have invertible : (fderiv ℂ G (c, r) ∘L .inr ℂ E F).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo d.1 injective).toContinuousLinearEquiv, slope.unique fibre⟩
  -- Apply the theorem for the class `C^ω`, with `ω = ⊤`, of analytic functions.
  have smooth : ContDiffAt ℂ ⊤ G (c, r) := hG.contDiffAt
  have graph := smooth.eventually_apply_eq_iff_implicitFunction (by simp) invertible
  exact ⟨_, (smooth.contDiffAt_implicitFunction (by simp) invertible).analyticAt,
    graph.self_of_nhds.1 rfl, zero ▸ graph⟩

namespace MvPolynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] {x : E → R →+* ℂ}
  (hx : ∀ r, AnalyticAt ℂ (x · r) c)
include hx

/-- Let the coefficients of a polynomial over `R` be specialised by homomorphisms `x z : R →+* ℂ`
that are analytic in `z`. Then its value at an analytic point `w z` is analytic. -/
theorem analyticAt_eval₂ {w : E → ι → ℂ} (hw : AnalyticAt ℂ w c) (P : MvPolynomial ι R) :
    AnalyticAt ℂ (fun z ↦ eval₂ (x z) (w z) P) c := by
  simp only [eval₂_eq]
  have := analyticAt_pi_iff.1 hw
  fun_prop

/-- **Simple solutions move analytically.** Let `f` be a system of `n` polynomials in `n` unknowns
whose coefficients are analytic in `z`. Near a solution `w` for `z = c` at which the Jacobian is not
zero, the solutions form the graph of an analytic function `ρ`. -/
theorem exists_analyticAt_eval₂_eq_zero_iff [CompleteSpace E] [DecidableEq ι]
    {f : ι → MvPolynomial ι R} {w : ι → ℂ} (root : ∀ j, eval₂ (x c) w (f j) = 0)
    (simple : (Matrix.of fun i j ↦ eval₂ (x c) w (pderiv i (f j))).det ≠ 0) :
    ∃ ρ : E → ι → ℂ, AnalyticAt ℂ ρ c ∧ ρ c = w ∧
      ∀ᶠ q in 𝓝 (c, w), (∀ j, eval₂ (x q.1) q.2 (f j) = 0) ↔ ρ q.1 = q.2 := by
  -- The derivative of the system `G` in the unknowns is the Jacobian matrix `J`.
  set J := Matrix.of fun i j ↦ eval₂ (x c) w (pderiv i (f j))
  let G (q : E × (ι → ℂ)) (j) := eval₂ (x q.1) q.2 (f j)
  have hG : AnalyticAt ℂ G (c, w) :=
    .pi fun j ↦ analyticAt_eval₂ (fun r ↦ (hx r).comp_of_eq analyticAt_fst rfl) analyticAt_snd (f j)
  have slope : HasFDerivAt (G ⟨c, ·⟩) J.vecMulLinear.toContinuousLinearMap w := by
    algebraize [x c]
    refine hasFDerivAt_pi'' fun j ↦ ((f j).hasFDerivAt_aeval w).congr_fderiv ?_
    ext v
    simp [J, Matrix.vecMul, dotProduct, derivAlong_apply, aeval_def, RingHom.algebraMap_toAlgebra]
  simpa only [_root_.funext_iff (f := G _)] using! hG.exists_eq_zero_iff (_root_.funext root) slope
    (J.vecMul_injective_of_isUnit (J.isUnit_iff_isUnit_det.2 simple.isUnit))

end MvPolynomial

import Lib.Hermitian.BoundedDomain.ChartAction
import Lib.Hermitian.Thick.Schwarz
import Lib.Polynomial.Homogeneous.Homogenize

/-!
# Bernstein's inequality on a hermitian symmetric domain

This file bounds a polynomial on a hermitian symmetric domain by its value at a point at bounded
distance from the base point. A Harish-Chandra chart `c` identifies the domain with the unit ball of
a norm on a complex vector space, and the base point with `0`. For a polynomial of degree `d` in the
coordinates, the supremum on the domain is at most a factor exponential in `d` times the value at
some point of the ball of invariant radius `log (3 R)` about the base point, for a given integer
`R ≥ 1` (`Chart.exists_norm_eval_le`). This comes from Bernstein's bound for the growth of a
polynomial (not the bound for its derivative): the supremum on the unit ball is at most `r ^ d`
times that on the ball of radius `1 / r`, by the maximum principle on a disc
(`MvPolynomial.norm_eval_le_pow_mul`). `Lib.Automorphic.Degree.Peak` uses the result to count the
interpolation nodes of cusp forms near a point.
-/

open Matrix MvPolynomial Metric Complex

/-- **Bernstein's inequality.** Let the complex polynomial `P` have total degree at most `d`, and
let `r ≥ 1`. If `|P(w v)| ≤ M` for all complex numbers `w` with `|w| = 1 / r`, then
`|P(v)| ≤ r ^ d M`. -/
theorem MvPolynomial.norm_eval_le_pow_mul {σ : Type} {P : MvPolynomial σ ℂ} {d : ℕ}
    (hP : P.totalDegree ≤ d) {r M : ℝ} (hr : 1 ≤ r) {v : σ → ℂ}
    (le : ∀ w : ℂ, ‖w‖ = r⁻¹ → ‖eval (w • v) P‖ ≤ M) :
    ‖eval v P‖ ≤ r ^ d * M := by
  -- Apply the maximum principle on the disc of radius `r` to the polynomial
  -- `g w = w ^ d P (v / w)`.
  have pos : 0 < r := by positivity
  let g (w : ℂ) := aeval (fun o : Option σ ↦ o.elim w v) (homogenize none some d P)
  have differentiable : Differentiable ℂ g := fun _ ↦ AnalyticAt.differentiableAt <|
    .aeval_mvPolynomial (Option.forall.2 ⟨analyticAt_id, fun _ ↦ analyticAt_const⟩) _
  have g_eq {w} (ne : w ≠ 0) : g w = w ^ d * eval (w⁻¹ • v) P := by
    simpa [g, Pi.smul_def, div_eq_inv_mul] using (aeval_homogenize_of_ne_zero hP ne : g w = _)
  have circle (w) (hw : ‖w‖ = r) : ‖g w‖ ≤ r ^ d * M := by
    have ne : w ≠ 0 := norm_pos_iff.1 (by rwa [hw])
    grw [g_eq ne, norm_mul, norm_pow, le _ (by simp [hw]), hw]
  have inside : ‖g 1‖ ≤ r ^ d * M :=
    norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := 0) (r := r))
      differentiable.diffContOnCl (by simpa [frontier_ball, pos.ne'])
      (by simpa [closure_ball, pos.ne'])
  simpa [g_eq] using inside

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} (c : D.Chart)

namespace Chart

/-- **Bernstein's inequality on the domain.** Let `R ≥ 1` and `b ≥ 0` be integers, and let `P` be a
polynomial of degree at most `R b` in the Harish-Chandra coordinates. There is a point `z` at
invariant distance at most `log (3 R)` from the base point (`HodgeNormsComparable`) such that
`|P|` is nowhere on the domain more than `3 ^ b` times its value at `z`. -/
theorem exists_norm_eval_le {P : MvPolynomial (Fin D.dim) ℂ} {b R : ℕ}
    (hP : P.totalDegree ≤ R * b) (pos : 0 < R) :
    ∃ z, D.HodgeNormsComparable (3 * R) D.base z ∧
      ∀ x ∈ D.domain, ‖eval (c.coord x) P‖ ≤ 3 ^ b * ‖eval (c.coord z) P‖ := by
  -- For `r = 1 + 1 / R` the ball `K` of radius `1 / r` is within `1 + 2 R` of the base point. It is
  -- compact, as a seminorm is convex and so continuous. On it let `|P|` be largest at `v`.
  let r : ℝ := 1 + (R : ℝ)⁻¹
  let K := {v | c.spectralNorm v ≤ r⁻¹}
  have inside {v} (hv : v ∈ K) :
      v ∈ c.target ∧ D.HodgeNormsComparable (1 + 2 * R) D.base (c.point v) :=
    c.hodgeNormsComparable_point (by simp) (hv.trans_eq (by simp [r, field]; ring))
  have compact : IsCompact K := isCompact_of_isClosed_isBounded
    (isClosed_le c.spectralNorm.convexOn.locallyLipschitz.continuous continuous_const)
    (c.isBounded_target.subset fun _ hv ↦ (inside hv).1)
  obtain ⟨v, hv, largest⟩ :=
    compact.exists_isMaxOn ⟨0, by simpa [K] using by positivity⟩ P.continuous_eval.norm.continuousOn
  refine ⟨_, (inside hv).2.mono (mod_cast by omega), fun x hx ↦ ?_⟩
  -- A factor `w` of absolute value `1 / r` shrinks the coordinates of `x` into `K`. This costs the
  -- factor `r ^ (R b) ≤ e ^ b`.
  have euler : r ^ (R * b) ≤ 3 ^ b := by
    grw [pow_mul, Real.one_add_inv_pow_le_exp, Real.exp_one_lt_three]
  have mem (w : ℂ) (hw : ‖w‖ = r⁻¹) : c.spectralNorm (w • c.coord x) ≤ r⁻¹ := by
    grw [map_smul_eq_mul, hw, c.mem_target_iff.1 (c.coord_mem hx), mul_one]
  grw [← euler, c.coord_point (inside hv).1]
  exact norm_eval_le_pow_mul hP (by simp [r]) fun w hw ↦ largest (mem w hw)

end Chart

end HermitianDatum

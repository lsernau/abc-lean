import Lib.Analysis.Integral.AreaFormula
import Lib.Complex.Plurisubharmonic.MongeAmpere
import Lib.Complex.RiemannDomain.Pole
import Lib.Convex.Alexandrov

/-!
# Logarithmic poles on semiconvex subsolutions of the Monge–Ampère equation

This file shows that logarithmic poles can be added, within sets of small volume, to large multiples
of a plurisubharmonic function `w` whose complex Hessian has a determinant of at least `c > 0`. Here
`w` is defined on a Riemann domain `p` over `ℂⁿ`. On an open set `O` it is `V ∘ p` for a viscosity
subsolution `V` of `det (∂∂̄ V) = c` that is *semiconvex*: `V + L |·|²` is convex for some `L`
(`IsSemiconvexSubsolutionOn`). A function *has room for a pole*
in a set if it stays plurisubharmonic when a suitable logarithmic pole supported in that
set is added, at any point near some point of the set, and is not `-∞` there (`HasRoomForPole`).

For almost every `z` in `p O` there is a compact neighbourhood `K` of `0`, of volume at most
`C / c` with `C` depending only on `n`, such that `j² w` has room for a pole in `z + K / j` for all
large `j` (`Plurisubharmonic.ae_exists_hasRoomForPole`). Indeed, by Alexandrov's theorem `V` has an
expansion of the second order at almost every `z`. Its Levi form has a determinant of at least `c`,
and `K` is a linear image of a polydisc that contains an ellipsoid of this form. `Lib.BDivisor.Mass`
packs the sets `z + K / j` to bound the volume of a divisor from below.

Reference: a step towards Boucksom, On the volume of a line bundle, 2002, Thm 1.2(i); for the
method, Eyssidieux, Guedj, Zeriahi, Viscosity solutions to degenerate complex Monge-Ampère
equations, 2010 (arXiv 1007.0076).
-/

open Filter MeasureTheory Metric Set Topology Asymptotics SeveralVariables
open scoped Pointwise

variable {n : ℕ}

/-- **Alexandrov's theorem** for semiconvex functions on `ℂⁿ`. At almost every point the function
`V` agrees to the second order with a `C²` function whose Levi form is constant (in the proof, a
quadratic polynomial). -/
theorem SeveralVariables.ae_exists_isLittleO_of_convexOn {V : (Fin n → ℂ) → ℝ} {L : ℝ}
    (convex : ConvexOn ℝ univ fun ξ ↦ V ξ + L * normSq ξ) : ∀ᵐ z, ∃ Q, ContDiff ℝ 2 Q ∧
    (∀ ξ v, leviFormDiag Q ξ v = leviFormDiag Q z v) ∧ (V - Q) =o[𝓝 z] (‖· - z‖ ^ 2) := by
  -- Subtract `L |ξ|²` from the expansion `P` of the convex function.
  filter_upwards [convex.ae_exists_isLittleO volume] with z ⟨g, A, _, small⟩
  let P (ξ) := V z + L * normSq z + g (ξ - z) + A (ξ - z) (ξ - z) / 2
  let Q (ξ) := P ξ - L * normSq (ξ - 0)
  have constant (ξ v) : leviFormDiag Q ξ v = leviFormDiag Q z v := by
    simp (disch := fun_prop) only [Q, P, leviFormDiag_sub, leviFormDiag_const_mul,
      leviFormDiag_normSq_sub, leviFormDiag_quadratic]
  have remainder (ξ) : V (z + (ξ - z)) + L * normSq (z + (ξ - z)) - P ξ = V ξ - Q ξ := by
    simp [Q, sub_sub_eq_add_sub]
  have shift : Tendsto (· - z) (𝓝 z) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
  exact ⟨Q, by fun_prop, constant, (small.comp_tendsto shift).congr_left remainder⟩

variable {X : Type*} [TopologicalSpace X] {p : RiemannDomain X (Fin n → ℂ)} {w : X → EReal} {c : ℝ}
  {O : Set X}

variable (p w c O) in
/-- On the subset `O` of a Riemann domain `p` over `ℂⁿ` the function `w` is a semiconvex subsolution
of `det (∂∂̄ w) = c`: there `w = V ∘ p` for a real viscosity subsolution `V` (`MongeAmpereGE`), and
`V + L |·|²` is convex on all of `ℂⁿ` for some `L`. Such a function has second derivatives almost
everywhere. -/
def RiemannDomain.IsSemiconvexSubsolutionOn : Prop :=
  ∃ (V : _ → ℝ) (L : ℝ), ConvexOn ℝ univ (fun ξ ↦ V ξ + L * normSq ξ) ∧
    ∀ x ∈ O, w x = V (p x) ∧ MongeAmpereGE (V ·) c (p x)

/-- **A semiconvex subsolution has room for poles at almost every point.** Let `w` be
plurisubharmonic, and on an open set `O` equal to `V ∘ p` for a semiconvex viscosity subsolution
`V` of `det (∂∂̄ V) = c`, with `c > 0`. For almost every `z ∈ p O` there is a compact neighbourhood
`K` of `0`, of at most `1 / c` times the volume of the polydisc of radius `4`, with the following
property. For all large `j` there is a nonempty open set of points at each of which a logarithmic
pole of order `1`, supported over `z + K / j`, can be added to `j² w` with a plurisubharmonic sum
(`HasRoomForPole`). The radius comes from the model case: such a pole can be added to `|ξ|²` within
the ball of radius `4`. -/
theorem RiemannDomain.Plurisubharmonic.ae_exists_hasRoomForPole [T2Space X]
    (hw : p.Plurisubharmonic w) (hO : IsOpen O) (hc : 0 < c)
    (subsolution : p.IsSemiconvexSubsolutionOn w c O) :
    ∀ᵐ z, z ∈ p '' O → ∃ K ∈ 𝓝 (0 : Fin n → ℂ), IsCompact K ∧
      volume K ≤ volume (closedBall (0 : Fin n → ℂ) 4) * .ofReal c⁻¹ ∧
      ∀ᶠ j : ℕ in atTop,
        p.HasRoomForPole ((j ^ 2 : ℕ) * w ·) 1 (p ⁻¹' (z +ᵥ (j : ℝ)⁻¹ • K)) := by
  -- The expansion `Q` at `p x` touches `V` up to the second order, so its Levi form is `|T v|²`
  -- with `|det T|² ≥ c`.
  obtain ⟨V, _, convex, eq⟩ := subsolution
  filter_upwards [ae_exists_isLittleO_of_convexOn convex]
  rintro _ ⟨Q, hQ, constant, small⟩ ⟨x, hx, rfl⟩
  obtain ⟨T, le_det, form : ∀ v, leviFormDiag Q (p x) v = normSq (T v)⟩ :=
    (eq x hx).2.exists_leviFormDiag_eq hc hQ.contDiffAt small (by simp) (by simp)
  let L := (EuclideanSpace.equiv ..).symm.toContinuousLinearMap ∘L T
  have levi (ξ v) : ‖L v‖ ^ 2 ≤ leviFormDiag Q ξ v := by
    simp [L, constant ξ, form, normSq_eq_norm_toLp]
  -- Let `K` be the preimage of the polydisc `D` of radius `4` under the invertible map `T`. It
  -- contains the ellipsoid `|T v| < 4`.
  set D := closedBall (0 : Fin n → ℂ) 4
  let K := T ⁻¹' D
  have ellipsoid (v) (lt : ‖L v‖ < 4) : v ∈ K := mem_closedBall_zero_iff.2 <|
    (pi_norm_le_iff_of_nonneg zero_le_four).2 fun i ↦ ((L v).norm_apply_le i).trans lt.le
  have det_eq : (T.restrictScalars ℝ).det = ‖T.det‖ ^ 2 := T.det_restrictScalars_real
  have ne := (hc.trans_le (le_det.trans_eq det_eq.symm)).ne'
  let e := (T.restrictScalars ℝ).toContinuousLinearEquivOfDetNeZero ne
  have compact : IsCompact K := e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall ..)
  have near : K ∈ 𝓝 0 := T.continuous.continuousAt (closedBall_mem_nhds_of_mem (by simp))
  have volume_le : volume (T.restrictScalars ℝ ⁻¹' D) ≤ volume D * .ofReal c⁻¹ := by
    grw [Measure.addHaar_preimage_continuousLinearMap _ ne, ← ContinuousLinearMap.det, det_eq,
      abs_inv, abs_sq, ← le_det, mul_comm]
  exact ⟨K, near, compact, volume_le, hw.eventually_hasRoomForPole hQ levi compact ellipsoid small
    (eventually_of_mem (hO.mem_nhds hx) (eq · · |>.1))⟩

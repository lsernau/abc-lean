import Lib.Complex.Holomorphic.Cauchy
import Lib.Complex.Holomorphic.Osgood

/-!
# Bounded holomorphic maps on a ball

This file gives forms of Cauchy's estimate and of the inverse function theorem in which all radii
and bounds are explicit, so that they are uniform in families. For a map `g` between complex normed
spaces, `BoundedHolomorphicOnBall g r C` says that `g` is holomorphic and has norm at most `C` on
the open ball of radius `r` about `0`.

In finite dimension the derivative is then at most `C / (r - δ)` on the ball of radius `δ < r`
(`BoundedHolomorphicOnBall.fderiv`). Hence, if `g` is small enough on the unit ball, `id + g` has a
holomorphic inverse on a ball whose radius does not depend on `g`
(`BoundedHolomorphicOnBall.exists_inverse`). The notion is used for periodic functions
(`Lib.Complex.Holomorphic.Periodic`) and for the charts at a cusp in
`New.Shimura.ZilberPink.Counting`.
-/

open Metric Set

namespace SeveralVariables

variable {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {r δ C D : ℝ}

/-- The map `g` is holomorphic and has norm at most `C` on the open ball of radius `r` about `0`. -/
structure BoundedHolomorphicOnBall (g : P → W) (r C : ℝ) : Prop where
  differentiableOn : DifferentiableOn ℂ g (ball 0 r)
  norm_le : ∀ y ∈ ball 0 r, ‖g y‖ ≤ C

namespace BoundedHolomorphicOnBall

theorem mono {g : P → W} (hg : BoundedHolomorphicOnBall g r C) (le : δ ≤ r) :
    BoundedHolomorphicOnBall g δ C :=
  ⟨hg.1.mono (ball_subset_ball le), fun y hy ↦ hg.2 y (ball_subset_ball le hy)⟩

/-- A holomorphic map that is pointwise at most as large as `g` has the bound of `g`. -/
theorem of_norm_le {g : P → W} {h : P → V} (hg : BoundedHolomorphicOnBall g r C)
    (hh : DifferentiableOn ℂ h (ball 0 r)) (le : ∀ y, ‖h y‖ ≤ ‖g y‖) :
    BoundedHolomorphicOnBall h r C :=
  ⟨hh, fun y hy ↦ (le y).trans (hg.2 y hy)⟩

theorem comp {g : P → W} {φ : V → P} (hg : BoundedHolomorphicOnBall g r C)
    (hφ : DifferentiableOn ℂ φ (ball 0 δ))
    (maps : MapsTo φ (ball 0 δ) (ball 0 r)) : BoundedHolomorphicOnBall (fun x ↦ g (φ x)) δ C :=
  ⟨hg.1.comp hφ maps, fun _ hx ↦ hg.2 _ (maps hx)⟩

/-- **Schwarz's lemma** with a parameter. If `g` is holomorphic and bounded by `C` on the unit ball
of `P × V`, then on this ball `g (z, v)` differs from `g (0, v)` by at most `2 C ‖z‖`. -/
theorem norm_sub_apply_zero_le {g : P × V → W} (hg : BoundedHolomorphicOnBall g 1 C) {z : P} {v : V}
    (hz : ‖z‖ < 1) (hv : ‖v‖ < 1) : ‖g (z, v) - g (0, v)‖ ≤ 2 * C * ‖z‖ := by
  have slice : BoundedHolomorphicOnBall (fun z ↦ g (z, v)) 1 C :=
    hg.comp (by fun_prop) fun z hz ↦ mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hz) hv)
  simpa using norm_sub_le_of_forall_mem_ball_norm_le slice.1 slice.2 (mem_ball_zero_iff.2 hz)

variable [FiniteDimensional ℂ P]

/-- **Cauchy's estimate.** Let `g` be holomorphic and bounded by `C` on the ball of radius `r`, and
let `δ < r`. If `C ≤ D (r - δ)`, then its derivative is holomorphic and bounded by `D` on the ball
of radius `δ`. -/
protected theorem fderiv [CompleteSpace W] {g : P → W} (hg : BoundedHolomorphicOnBall g r C)
    (lt : δ < r) (le : C ≤ D * (r - δ)) : BoundedHolomorphicOnBall (fderiv ℂ g) δ D :=
  have analytic := hg.1.analyticOnNhd_of_finiteDimensional isOpen_ball
  ⟨analytic.fderiv.differentiableOn.mono (ball_subset_ball lt.le),
    norm_fderiv_le_of_mem_ball hg.1 hg.2 lt le⟩

/-- **Inverse function theorem** with explicit radii. If `g` is holomorphic and bounded by `1 / 64`
on the unit ball, then some `φ` is a right inverse of `id + g` on the ball of radius `5 / 8`, where
it is holomorphic with values in the unit ball, and a left inverse on the ball of radius `3 / 4`.
The bound `1 / 64` makes the derivative of `g` at most `1 / 16` on the latter ball. -/
theorem exists_inverse {g : P → P} (hg : BoundedHolomorphicOnBall g 1 64⁻¹) :
    ∃ φ, DifferentiableOn ℂ φ (ball 0 (5 / 8)) ∧ MapsTo φ (ball 0 (5 / 8)) (ball 0 1) ∧
      (∀ y ∈ ball 0 (5 / 8), φ y + g (φ y) = y) ∧ ∀ x ∈ ball 0 (3 / 4), φ (x + g x) = x := by
  -- The ball `U` is smaller by `1 / 4`, so on it the derivative of `g` is at most `1 / 16`. Hence
  -- `f = id + g` approximates the identity, and is a homeomorphism `e` from `U` onto an open set.
  let U : Set P := ball 0 (3 / 4)
  let f (x) := x + g x
  have hf : DifferentiableOn ℂ f (ball 0 1) := differentiableOn_id.add hg.1
  have close : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℂ P : P →L[ℂ] P) U 16⁻¹ :=
    approximatesLinearOn_ball hf (by simpa [f] using hg.2) (by norm_num) (by norm_num)
  let e := close.toOpenPartialHomeomorph f U
    ((subsingleton_or_nontrivial P).imp_right fun (_ : Nontrivial P) ↦ by simp [inv_lt_one₀])
    isOpen_ball
  -- A point `y` is so close to `f y` that it lies in the image of the ball of radius `1 / 8` about
  -- `y`.
  have onto (y) (hy : y ∈ ball 0 (5 / 8)) : y ∈ e.target := by
    have inside : closedBall y 8⁻¹ ⊆ U := closedBall_subset_ball' (by linarith [mem_ball.1 hy])
    have small : ‖g y‖ ≤ 64⁻¹ := hg.2 y (ball_subset_ball (by norm_num) hy)
    refine image_mono inside <| close.surjOn_closedBall_of_nonlinearRightInverse
      ⟨id, 1, by simp, by simp⟩ (by norm_num) inside ?_
    simpa [f] using small.trans (by norm_num)
  have holomorphic (y) (hy : y ∈ e.target) : DifferentiableAt ℂ e.symm y := by
    have mem : e.symm y ∈ U := e.map_target hy
    have regular : DifferentiableAt ℂ f (e.symm y) :=
      hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) mem))
    obtain ⟨u, hu⟩ : IsUnit (fderiv ℂ f (e.symm y)) :=
      close.isUnit_fderiv (isOpen_ball.mem_nhds mem) regular (by norm_num)
    exact (e.hasFDerivAt_symm (f' := .ofUnit u) hy (hu ▸ regular.hasFDerivAt :)).differentiableAt
  exact ⟨e.symm, fun y hy ↦ (holomorphic y (onto y hy)).differentiableWithinAt,
    fun y hy ↦ ball_subset_ball (by norm_num) (e.map_target (onto y hy)),
    fun y hy ↦ e.right_inv (onto y hy), fun x hx ↦ e.left_inv hx⟩

end BoundedHolomorphicOnBall

end SeveralVariables

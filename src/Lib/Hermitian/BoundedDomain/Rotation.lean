import Lib.Hermitian.BoundedDomain.ChartAction

/-!
# Rotations about the base point

This file describes the circle action on a hermitian symmetric domain about its base point
`y₀ = D.base`. The domain of `D` (`HermitianDatum`) is a set of elements of a real Lie algebra, and
a Harish-Chandra chart identifies it with a bounded convex open subset of `ℂ^N`, with `y₀` at `0`.

The automorphisms `exp (-t ad y₀)` (`rotation`) fix `y₀`, and in a chart they are `z ↦ e^(it) z`
(`Chart.coord_rotation`). So holomorphic functions have the mean value property on their orbits
(`IsHolomorphic.integral_rotation`). `GeneratesRotations` describes an automorphism whose powers
approach all rotations. Used in `Lib.Hermitian.ArithmeticGroup`, `Lib.Automorphic` and
`New.Shimura.SmallForms.SmallBase`.
-/

open Matrix Complex Set

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {f : (Fin n → ℝ) → ℂ}

variable (D) in
/-- `δ` is an automorphism of the domain that fixes the base point `y₀`, and the rotations about
`y₀` are limits of its powers. On the disc, an example is a rotation by an irrational multiple of
`π`. One such `δ` in a countable group stands in for the whole circle. -/
structure GeneratesRotations (δ : Matrix (Fin n) (Fin n) ℝ) : Prop extends D.IsRealAut δ where
  mulVec_base : δ *ᵥ D.base = D.base
  mem_closure (t : ℝ) : D.rotation t D.base ∈ closure (range fun i : ℕ ↦ δ ^ i)

/-- In a chart, the rotation by `t` about the base point is `z ↦ e^(it) z`. -/
theorem Chart.coord_rotation (c : D.Chart) (t : ℝ) (hy : y ∈ D.domain) :
    c.coord (D.rotation t D.base *ᵥ y) = exp (t * I) • c.coord y := c.injective <| by
  -- The map fixes the base point, so it is linear in the Harish-Chandra coordinate.
  have aut := D.isRealAut_rotation t D.base
  have fixes : D.rotation t D.base *ᵥ D.base = D.base := D.innerAut_mulVec_of_commute (by simp)
  have linear := aut.harishChandraCoord_mulVec hy base_mem_domain
  rw [fixes] at linear
  rw [mulVec_smul, c.basis_mulVec_harishChandraCoord (aut.mapsTo hy), linear,
    ← c.basis_mulVec_harishChandraCoord hy, rotation_mulVec (c.basis_mulVec_mem _)]

/-- The rotation by `t` about the base point acts on the image of a chart by `z ↦ e^(it) z`. -/
theorem Chart.act_rotation (c : D.Chart) (t : ℝ) {z} (hz : z ∈ c.target) :
    c.act (D.rotation t D.base) z = exp (t * I) • z := by
  rw [Chart.act, c.coord_rotation t (c.point_mem hz), c.coord_point hz]

/-- **The mean value property.** Let `f` be holomorphic on the domain. On the circle of the
rotations of `y` by `t` about the base point `y₀`, the mean of `e^(ikt) f` is `f y₀` if `k = 0`, and
zero if `k > 0`. -/
theorem IsHolomorphic.integral_rotation (hf : D.IsHolomorphic f) (k : ℕ) (hy : y ∈ D.domain) :
    ∫ t in 0..2 * Real.pi, exp (t * I) ^ k * f (D.rotation t D.base *ᵥ y) =
      (2 * Real.pi) • (0 ^ k * f D.base) := by
  -- Let `y` have the coordinates `z`. The chart contains the disc of the `a z`, `|a| ≤ 1`, and the
  -- circle is its boundary. Take the mean of the holomorphic function `a ↦ a ^ k f (a z)`.
  let c := D.fixedChart
  have disc : MapsTo (· • c.coord y) (Metric.closedBall (0 : ℂ) 1) c.target := fun a ha ↦ by
    grw [c.mem_target_iff, map_smul_eq_mul, mem_closedBall_zero_iff.1 ha, one_mul,
      ← c.mem_target_iff]
    exact c.coord_mem hy
  have circle (t : ℝ) : c.point (exp (t * I) • c.coord y) = D.rotation t D.base *ᵥ y := by
    rw [← c.coord_rotation t hy, c.point_coord ((isRealAut_rotation ..).mapsTo hy)]
  let F (a : ℂ) := a ^ k * f (c.point (a • c.coord y))
  have holomorphic : DifferentiableOn ℂ F (Metric.closedBall 0 1) :=
    (differentiableOn_pow k).mul
      ((c.isHolomorphic_iff.1 hf).differentiableOn.comp (by fun_prop) disc)
  have mean : Real.circleAverage F 0 1 = F 0 :=
    (holomorphic.diffContOnCl_ball (by simp)).circleAverage
  rw [Real.circleAverage, inv_smul_eq_iff₀ Real.two_pi_pos.ne'] at mean
  simpa [circleMap, F, circle] using mean

end HermitianDatum

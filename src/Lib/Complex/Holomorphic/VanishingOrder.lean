import Lib.Complex.Holomorphic.Osgood

/-!
# The order of vanishing in several complex variables

A function `g` on a normed space vanishes to order at least `t` at `p` if it is `O(‖z - p‖ ^ t)`
near `p`, or as `z` tends to `p` within a given set (`VanishesToOrder`).

The main result is the Schwarz lemma: if `g` is `O(‖z - p‖ ^ t)` near `p`, and holomorphic and
bounded by `M` on the ball of radius `R` about `p`, then `‖g z‖ ≤ M * (‖z - p‖ / R) ^ t` there
(`VanishesToOrder.norm_le`). An analytic function agrees with its Taylor polynomial of degree `t` to
order `t + 1` (`AnalyticAt.exists_vanishesToOrder_sub_eval`).

These facts are used for Liouville's theorem, to count conditions of vanishing, and to bound
holomorphic functions on a hermitian domain near a zero of high order.
-/

open Topology Filter Asymptotics Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The function `g` vanishes to order at least `t` at `p`: it is `O(‖z - p‖ ^ t)` as `z → p`. For
analytic `g` this says that its Taylor series at `p` has no terms of degree less than `t`. The
optional filter `l` says how `z` tends to `p`; for a function on a subset `S` it is `𝓝[S] p`. -/
def VanishesToOrder (g : E → F) (p : E) (t : ℕ) (l : Filter E := 𝓝 p) : Prop :=
  g =O[l] fun z => ‖z - p‖ ^ t

/-- A function that is analytic at `p` is bounded near `p`, so it has order at least `0` there. -/
theorem AnalyticAt.vanishesToOrder_zero {g : E → ℂ} {p : E} (hg : AnalyticAt ℂ g p) :
    VanishesToOrder g p 0 := by
  simpa [VanishesToOrder] using hg.continuousAt.isBigO_one ℝ

/-- Composition with a map `φ` that stretches distances from `p` by a bounded factor, such as a real
differentiable map, does not lower the order of vanishing. -/
theorem VanishesToOrder.comp {P Q : Type*} [NormedAddCommGroup P] [NormedAddCommGroup Q] {g : Q → ℂ}
    {φ : P → Q} {p : P} {t : ℕ} {l l'} (order : VanishesToOrder g (φ p) t l')
    (maps : Tendsto φ l l') (stretch : (φ · - φ p) =O[l] (· - p)) :
    VanishesToOrder (g ∘ φ) p t l :=
  (order.comp_tendsto maps).trans (stretch.norm_norm.pow t)

/-! ### The Schwarz lemma -/

/-- **Schwarz lemma** for a zero of order at least `t`. If `g` is holomorphic and bounded by `M` on
the ball of radius `R` about `p` and vanishes to order `t` at `p`, then
`‖g z‖ ≤ M * (‖z - p‖ / R) ^ t` on that ball. -/
theorem VanishesToOrder.norm_le {g : E → F} {p z : E} {t : ℕ} {R M : ℝ} (hg : VanishesToOrder g p t)
    (differentiable : DifferentiableOn ℂ g (ball p R)) (bound : ∀ w ∈ ball p R, ‖g w‖ ≤ M)
    (hz : z ∈ ball p R) : ‖g z‖ ≤ M * (‖z - p‖ / R) ^ t := by
  cases t with
  | zero => simpa using bound z hz
  | succ n =>
    have value : g p = 0 := IsBigO.eq_zero_of_norm_pow hg n.succ_ne_zero
    have mapsTo : Set.MapsTo g (ball p R) (closedBall (g p) M) := fun w hw => by
      simpa [value] using bound w hw
    have littleO : (g · - g p) =o[𝓝 p] fun w => ‖w - p‖ ^ n := by
      simpa [value] using IsBigO.trans_isLittleO hg (isLittleO_pow_sub_pow_sub p n.lt_succ_self)
    simpa [value, dist_eq_norm] using
      Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO differentiable mapsTo littleO hz

/-! ### Taylor polynomials -/

open MvPolynomial in
/-- **Taylor's theorem.** If `f` is analytic at a point `p` of `ℂ^σ`, there is a polynomial `P` of
total degree at most `t` such that `f - P` vanishes to order at least `t + 1` at `p`. -/
theorem AnalyticAt.exists_vanishesToOrder_sub_eval {σ : Type*} [Fintype σ] {f : (σ → ℂ) → ℂ}
    {p : σ → ℂ} (hf : AnalyticAt ℂ f p) (t : ℕ) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ t ∧ VanishesToOrder (fun z ↦ f z - P.eval z) p
    (t + 1) := by
  -- Expand the terms of a power series `a` in the coordinates.
  classical
  obtain ⟨a, ha⟩ := hf
  let P := ∑ k ∈ .range (t + 1), ∑ j : Fin k →
      σ, a k (fun i ↦ Pi.single (j i) 1) • ∏ i, (X (j i) - C (p (j i)))
  have eval_eq (z) : P.eval z = a.partialSum (t + 1) (z - p) := by
    conv_rhs => rw [FormalMultilinearSeries.partialSum, pi_eq_sum_univ' (z - p)]
    simp [P, ContinuousMultilinearMap.map_sum, ContinuousMultilinearMap.map_smul_univ, mul_comm]
  refine ⟨P, totalDegree_finsetSum_le fun k hk ↦ totalDegree_finsetSum_le fun j _ ↦ ?_, ?_⟩
  · grw [totalDegree_smul_le, totalDegree_finsetProd, totalDegree_sub_C_le]
    simpa using hk
  · have remainder : (fun y ↦ f (p + y) - a.partialSum (t + 1) y) =O[𝓝 0] (‖·‖ ^ (t + 1)) :=
      ha.isBigO_sub_partialSum_pow (t + 1)
    have shift : Tendsto (· - p) (𝓝 p) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    simpa [eval_eq, Function.comp_def] using! remainder.comp_tendsto shift

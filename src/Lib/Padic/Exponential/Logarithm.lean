import Lib.Analysis.Ultrametric

/-!
# The `p`-adic exponential and logarithm

This file constructs the logarithm in a complete normed algebra `A` over `ℚ_p` with an ultrametric
norm, such as `ℂ_p` or a matrix algebra. The logarithm of `g` is defined as the limit of
`(g ^ k ! - 1) / k !` (`HasPadicLog`). Since `k !` tends to `0` in `ℚ_p`, this is the derivative of
`N ↦ g ^ N` at zero along the factorials; it extends the logarithmic series beyond its disc of
convergence.

Every element of the open ball of radius `1 / p` about `1` is the exponential of an element of that
about `0` (`exists_exp_eq`), which is its logarithm (`hasPadicLog_exp`). The reason is that, as
`v_p (k !) < k`, the terms of degree at least two of the exponential form a contraction on each
smaller ball. For odd `p` the radius `1 / p` is less than the radius of convergence
`p ^ (-1 / (p - 1))`; it suffices for elements that are `1` modulo `p ^ 2`. The logarithm of `g`
exists as soon as a positive power of `g` lies in the ball about `1` (`exists_hasPadicLog_of_pow`),
and then some `g ^ m` is `exp (m log g)` (`HasPadicLog.exists_exp_nsmul_eq`). It is used for Lie
algebras of `p`-adic matrix groups and in Tate's theorem.

Reference: Bourbaki, *Lie Groups and Lie Algebras*, Chapters 1–3, 1975, III §7.6; Serre, *Lie
Algebras and Lie Groups*, 1965.
-/

open Filter Topology NormedSpace IsUltrametricDist
open scoped Nat NNReal

theorem Padic.tendsto_factorial_nhds_zero {l : ℕ} [Fact l.Prime] :
    Tendsto (fun k : ℕ ↦ (k ! : ℚ_[l])) atTop (𝓝 0) := by
  -- Let `l ^ (-j) < ε`. From `k = l ^ j` on, `l ^ j` divides `k !`.
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε pos ↦ ?_
  obtain ⟨j, lt⟩ : ∃ j : ℕ, (l : ℝ) ^ (-j : ℤ) < ε := PadicInt.exists_pow_neg_lt l pos
  filter_upwards [eventually_ge_atTop (l ^ j)] with k le
  have dvd : (l ^ j : ℤ) ∣ k ! := mod_cast Nat.dvd_factorial (NeZero.pos _) le
  exact ((norm_int_le_pow_iff_dvd _ j).2 dvd).trans_lt lt

/-- In an ultrametric ring the power map `x ↦ x ^ (k + 1)` is Lipschitz with constant `r ^ k` on the
closed ball of radius `r`. -/
theorem IsUltrametricDist.norm_pow_succ_sub_pow_succ_le {A : Type*} [SeminormedRing A]
    [IsUltrametricDist A] {x y : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (k : ℕ) :
    ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ r ^ k * ‖x - y‖ := by
  have nonneg : 0 ≤ r := (norm_nonneg x).trans hx
  induction k with
  | zero => simp
  | succ k ih =>
    have split : x ^ (k + 1 + 1) - y ^ (k + 1 + 1) =
        x * (x ^ (k + 1) - y ^ (k + 1)) + (x - y) * y ^ (k + 1) := by
      simp [mul_sub, sub_mul, ← pow_succ']
    grw [split, norm_add_le_max, norm_mul_le, norm_mul_le, ih, hx, norm_pow_le' y k.add_one_pos,
      hy]
    exact max_le (le_of_eq (by ring)) (le_of_eq (by ring))

/-! ### The derivative of the powers -/

section Tangent

variable (l : ℕ) [Fact l.Prime] {𝔸 : Type*} [Ring 𝔸] [Algebra ℚ_[l] 𝔸] [TopologicalSpace 𝔸]

/-- `A` is the `l`-adic logarithm of `g`: the quotients `(g ^ k ! - 1) / k !` tend to `A`. As `k !`
tends to `0` in `ℚ_l`, this imitates the formula `log g = lim (g ^ t - 1) / t` for `t → 0`. -/
def HasPadicLog (g A : 𝔸) : Prop :=
  Tendsto (fun k : ℕ => (k ! : ℚ_[l])⁻¹ • (g ^ (k)! - 1)) atTop (𝓝 A)

namespace HasPadicLog

variable {l} {g h A B : 𝔸}

theorem one : HasPadicLog l (1 : 𝔸) 0 := by simp [HasPadicLog, tendsto_const_nhds]

variable (hg : HasPadicLog l g A)
include hg

theorem unique [T2Space 𝔸] (hB : HasPadicLog l g B) : A = B := tendsto_nhds_unique hg hB

/-- A continuous ring homomorphism preserves logarithms. -/
theorem map {𝔹 : Type*} [Ring 𝔹] [Algebra ℚ_[l] 𝔹] [TopologicalSpace 𝔹] {f : 𝔸 →+* 𝔹}
    (continuous : Continuous f) : HasPadicLog l (f g) (f A) :=
  ((continuous.tendsto A).comp hg).congr fun k ↦ by simp [map_inv_natCast_smul f ℚ_[l] ℚ_[l]]

/-- A closed subalgebra that contains `g` contains the logarithm of `g`. -/
theorem mem_subalgebra {S : Subalgebra ℚ_[l] 𝔸} (closed : IsClosed (S : Set 𝔸)) (mem : g ∈ S) :
    A ∈ S :=
  closed.mem_of_tendsto hg <| .of_forall fun _ ↦ S.smul_mem (sub_mem (pow_mem mem _) S.one_mem) _

variable [IsTopologicalRing 𝔸] [ContinuousSMul ℚ_[l] 𝔸]

/-- If `g` has a logarithm, then `g ^ k !` tends to `1`. -/
theorem tendsto_pow_factorial_nhds_one : Tendsto (g ^ ·!) atTop (𝓝 1) := by
  simpa [Nat.factorial_ne_zero] using
    ((Padic.tendsto_factorial_nhds_zero (l := l)).smul hg).add_const 1

/-- The logarithm of a product of two commuting elements is the sum of their logarithms. -/
theorem mul_of_commute (hh : HasPadicLog l h B) (commute : Commute g h) :
    HasPadicLog l (g * h) (A + B) := by
  simpa [HasPadicLog, ← smul_add, sub_mul,
    commute.mul_pow] using (Tendsto.mul hg hh.tendsto_pow_factorial_nhds_one).add hh

/-- The logarithm of `g ^ m` is `m` times that of `g`. -/
theorem pow (m : ℕ) : HasPadicLog l (g ^ m) (m • A) := by
  induction m with
  | zero => simpa using one
  | succ m ih => simpa only [succ_nsmul, pow_succ] using ih.mul_of_commute hg (.pow_self g m)

omit [ContinuousSMul ℚ_[l] 𝔸] in
/-- The logarithm of `P g P⁻¹` is `P A P⁻¹`, where `A` is the logarithm of `g`. -/
theorem conj (P : 𝔸ˣ) : HasPadicLog l (P * g * P⁻¹.1) (P * A * P⁻¹.1) := by
  simpa [HasPadicLog, mul_sub, sub_mul, Units.conj_pow] using (hg.const_mul P.1).mul_const P⁻¹.1

end HasPadicLog

end Tangent

namespace Padic

/-! ### Convergence for `‖x‖ < 1 / p` -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem one_div_prime_pos : (0 : ℝ) < 1 / p := one_div_pos.2 (mod_cast hp.out.pos)

theorem one_div_prime_lt_one : (1 : ℝ) / p < 1 :=
  (div_lt_one (mod_cast hp.out.pos)).2 (mod_cast hp.out.one_lt)

theorem inv_sq_lt_one_div : (p : ℝ)⁻¹ ^ 2 < 1 / p :=
  one_div (p : ℝ) ▸ pow_lt_self_of_lt_one₀ one_div_prime_pos one_div_prime_lt_one one_lt_two

/-- The `p`-adic norm of `1 / (k + 1)!` is at most `p ^ k`. This is the bound `v_p ((k + 1)!) ≤ k`
from Legendre's formula. -/
theorem norm_inv_factorial_succ_le_pow (k : ℕ) : ‖((k + 1)! : ℚ_[p])⁻¹‖ ≤ p ^ k := by
  have legendre : multiplicity p (k + 1)! < k + 1 :=
    multiplicity_factorial_lt_of_ne_zero p k.succ_ne_zero
  calc ‖((k + 1)! : ℚ_[p])⁻¹‖ = p ^ multiplicity p (k + 1)! := by
        simp [norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 (k + 1).factorial_ne_zero)]
    _ ≤ p ^ k := pow_le_pow_right₀ (mod_cast hp.out.pos) (Nat.le_of_lt_succ legendre)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] {x y g : A}

variable (p A) in
/-- In a normed algebra over `ℚ_p`, the exponential series has radius of convergence at least
`1 / p`. -/
theorem one_div_le_radius : .ofReal (1 / p) ≤ (expSeries ℚ_[p] A).radius := by
  refine FormalMultilinearSeries.le_radius_of_eventually_le _ (1 / p) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  grw [expSeries, norm_smul, norm_inv_factorial_succ_le_pow,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin_succ_le, Real.coe_toNNReal _ (by positivity)]
  simp [pow_succ, hp.out.ne_zero]

theorem mem_eball_expSeries (hx : ‖x‖ < 1 / p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] A).radius :=
  Metric.eball_subset_eball (one_div_le_radius p A) (by simpa using hx)

theorem hasSum_exp [CompleteSpace A] (hx : ‖x‖ < 1 / p) :
    HasSum (fun k : ℕ ↦ (k ! : ℚ_[p])⁻¹ • x ^ k) (exp x) :=
  expSeries_hasSum_exp_of_mem_ball' x (mem_eball_expSeries hx)

variable (p A) in
/-- The exponential is strictly differentiable at `0`, with the identity as derivative. -/
theorem hasStrictFDerivAt_exp_zero [CompleteSpace A] :
    HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℚ_[p] A : A →L[ℚ_[p]] A) 0 :=
  hasStrictFDerivAt_exp_zero_of_radius_pos
    ((ENNReal.ofReal_pos.2 one_div_prime_pos).trans_le (one_div_le_radius p A))

/-- Let `f` be strictly differentiable at `a`, with `f a = 1`. Near `a` it is the exponential of a
function `y` that vanishes at `a` and has the same derivative. -/
theorem exists_hasStrictFDerivAt_exp_eq [CompleteSpace A] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℚ_[p] E] {f : E → A} {f' : E →L[ℚ_[p]] A} {a : E} (hf : HasStrictFDerivAt f f' a)
    (one : f a = 1) : ∃ y, y a = 0 ∧ HasStrictFDerivAt y f' a ∧ ∀ᶠ t in 𝓝 a, exp (y t) = f t := by
  -- Compose `f` with the local inverse of the exponential at zero.
  have smooth := hasStrictFDerivAt_exp_zero p A
  rw [← exp_zero] at one
  refine ⟨fun t ↦ smooth.localInverse exp _ 0 (f t), ?_, ?_, ?_⟩
  · simp only [one, smooth.localInverse_apply_image]
  · exact HasStrictFDerivAt.comp (g' := .id ℚ_[p] A) a
      (by simpa [one] using! smooth.to_localInverse) hf
  · exact hf.continuousAt.eventually (by simpa [one] using smooth.eventually_right_inverse)

/-- If `g ^ k ! = exp (k ! • x)` for all large `k`, then `x` is the logarithm of `g`. -/
theorem hasPadicLog_of_exp_eq [CompleteSpace A] (eq : ∀ᶠ k in atTop, exp (k ! • x) = g ^ k !) :
    HasPadicLog p g x := by
  -- The quotients are slopes of `t ↦ exp (t x)` between `0` and `k !`.
  have derivative : HasDerivAt (fun t : ℚ_[p] ↦ exp (t • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const_of_mem_ball x (0 : ℚ_[p])
      (mem_eball_expSeries (by simpa using hp.out.pos))
  have small : Tendsto (fun k : ℕ ↦ (k ! : ℚ_[p])) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_factorial_nhds_zero, by simp [Nat.factorial_ne_zero]⟩
  refine (derivative.tendsto_slope_zero.comp small).congr' (eq.mono fun k hk ↦ ?_)
  simp [Nat.cast_smul_eq_nsmul, ← hk]

variable [IsUltrametricDist A] [CompleteSpace A]

/-! ### The exponential -/

/-- On the closed ball of radius `r < 1 / p`, the map `x ↦ exp x - x` is Lipschitz with the
constant `p * r < 1`. -/
theorem lipschitzOnWith_exp_sub {r : ℝ≥0} (hr : (r : ℝ) < 1 / p) :
    LipschitzOnWith (p * r) (fun x : A ↦ exp x - x) (Metric.closedBall 0 r) := by
  refine .of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_closedBall_zero_iff] at hx hy
  have le_one : (p * r : ℝ) ≤ 1 := (le_div_iff₀' (mod_cast hp.out.pos)).1 hr.le
  have tail : HasSum (fun k : ℕ ↦ ((k + 2)! : ℚ_[p])⁻¹ • (x ^ (k + 2) - y ^ (k + 2)))
      (exp x - x - (exp y - y)) := by
    simpa [Finset.sum_range_succ, smul_sub, sub_sub_sub_comm] using
      (hasSum_nat_add_iff' 2).2 ((hasSum_exp (hx.trans_lt hr)).sub (hasSum_exp (hy.trans_lt hr)))
  rw [dist_eq_norm, dist_eq_norm, ← tail.tsum_eq]
  refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k ↦ ?_
  grw [norm_smul, norm_inv_factorial_succ_le_pow, norm_pow_succ_sub_pow_succ_le hx hy, ← mul_assoc,
    ← mul_pow, pow_le_of_le_one (by positivity) le_one k.succ_ne_zero]
  simp

/-- Every `g` with `‖g - 1‖ < 1 / p` is the exponential of an element of norm less than
`1 / p`. -/
theorem exists_exp_eq (hg : ‖g - 1‖ < 1 / p) : ∃ x, ‖x‖ < 1 / p ∧ exp x = g := by
  -- A solution is a fixed point of `T`, which contracts the closed ball `B` of radius `‖g - 1‖`.
  let B : Set A := Metric.closedBall 0 ‖g - 1‖₊
  let T (x : A) : A := g - (exp x - x)
  have lt_one : p * ‖g - 1‖₊ < 1 := (lt_div_iff₀' (mod_cast hp.out.pos)).1 hg
  have contracts : LipschitzOnWith (p * ‖g - 1‖₊) T B := fun x hx y hy ↦
    (edist_sub_left ..).trans_le (lipschitzOnWith_exp_sub (r := ‖g - 1‖₊) hg hx hy)
  have maps : Set.MapsTo T B B := by
    intro x hx
    grw [Metric.mem_closedBall, IsUltrametricDist.dist_triangle_max _ (T 0),
      contracts.dist_le_mul x hx 0 (by simp [B]), lt_one.le]
    simpa [T, B] using hx
  obtain ⟨x, hx, fixed, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps ⟨lt_one, contracts.mapsToRestrict maps⟩
    (Metric.mem_closedBall_self (norm_nonneg _)) (edist_ne_top _ _)
  exact ⟨x, (mem_closedBall_zero_iff.1 hx).trans_lt hg, by grind [fixed.eq]⟩

/-- For `‖x‖ < 1 / p`, the exponential of `m • x` is the `m`-th power of that of `x`. -/
theorem exp_nsmul (hx : ‖x‖ < 1 / p) (m : ℕ) : exp (m • x) = exp x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, exp_add_of_commute_of_mem_ball ((Commute.refl x).smul_left m)
      (mem_eball_expSeries ((norm_nsmul_le x m).trans_lt hx)) (mem_eball_expSeries hx), ih,
      pow_succ]

/-! ### The logarithm -/

/-- For `‖x‖ < 1 / p`, the logarithm of `exp x` is `x`. -/
theorem hasPadicLog_exp (hx : ‖x‖ < 1 / p) : HasPadicLog p (exp x) x :=
  hasPadicLog_of_exp_eq (.of_forall fun _ ↦ exp_nsmul hx _)

/-- For `‖g - 1‖ < 1 / p`, the logarithm of `g` has norm less than `1 / p`, and its exponential
is `g`. -/
theorem exp_eq_of_hasPadicLog (hg : ‖g - 1‖ < 1 / p) (log : HasPadicLog p g x) :
    ‖x‖ < 1 / p ∧ exp x = g := by
  obtain ⟨y, hy, rfl⟩ := exists_exp_eq hg
  rw [log.unique (hasPadicLog_exp hy)]
  exact ⟨hy, rfl⟩

/-- If `x` is the logarithm of `g`, then `g ^ m = exp (m • x)` for some `m > 0` such that `m • x`
lies in the ball of radius `1 / p`. -/
theorem _root_.HasPadicLog.exists_exp_nsmul_eq (log : HasPadicLog p g x) :
    ∃ m > 0, ‖m • x‖ < 1 / p ∧ exp (m • x) = g ^ m := by
  obtain ⟨k, near⟩ : ∃ k : ℕ, ‖g ^ (k)! - 1‖ < 1 / p :=
    (log.tendsto_pow_factorial_nhds_one.eventually
      (eventually_norm_sub_lt 1 one_div_prime_pos)).exists
  exact ⟨_, k.factorial_pos, exp_eq_of_hasPadicLog near (log.pow _)⟩

/-- If `‖g ^ m - 1‖ < 1 / p` for some `m > 0`, then `g` has a logarithm. -/
theorem exists_hasPadicLog_of_pow {m : ℕ} (pos : 0 < m) (hg : ‖g ^ m - 1‖ < 1 / p) :
    ∃ x, HasPadicLog p g x := by
  -- With `g ^ m = exp y` it is `y / m`.
  obtain ⟨y, hy, exp_eq⟩ := exists_exp_eq hg
  refine ⟨(m : ℚ_[p])⁻¹ • y, hasPadicLog_of_exp_eq ((eventually_ge_atTop m).mono fun k le ↦ ?_)⟩
  obtain ⟨c, eq⟩ := Nat.dvd_factorial pos le
  rw [eq, pow_mul, ← exp_eq, ← exp_nsmul hy, mul_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p] m,
    smul_inv_smul₀ (mod_cast pos.ne')]

end Padic

import Lib.Analysis.Sequence.Isoperimetric
import Lib.Combinatorics.TranslationNumber

/-!
# Cumulative masses on an orbit on the line

This file prepares the 1-form of the `L²` Milnor–Wood inequality on a curve
(`MilnorWood.Connection`). The idea is to reparametrise the circle by the distribution function of a
measure; if the measure moves with the group, circle homeomorphisms then act as translations. Let
`G` be a group and `x : G → ℝ` an *orbit on the line* (`CircleLiftOrbit`): the integer part
`⌊x i - x j⌋` is invariant under left translation, as for the orbit of `0` under lifted circle
homeomorphisms. For a probability `μ` on `G` put the mass `μ j` at every point of `x j + ℤ`. The
*cumulative mass* `s i` (`cumulativeMass`) is the signed mass between `0` and `x i`, that is,
`⌊x i⌋` plus the `μ j` with `fract (x j) < fract (x i)`. It is affine in `μ` and within one of `x i`
(the lower bound is `sub_le_cumulativeMass`). For `G = ℤ` and `x n = n / 2` one has `s (2 m) = m`
and `s (2 m + 1) = m + p`, where `p` is the mass of the even numbers.

Main results: translating `μ` and the indices by `g` adds the same number to all `s i`
(`exists_cumulativeMass_mul`), so it keeps their distances to a smooth mean `u` of them
(`meanCumulativeMass_sub_mul`).
-/

open Filter Int Topology
open scoped lp

/-! ### Weights for the large terms of a probability

The `s i` may be unbounded, so the mean `∑ μ i * s i` need not converge. Any weights would do in
place of the `μ i` that are smooth in `μ`, are permuted with the indices, and almost all vanish near
`μ`. The *cut-off weights* (`lp.cutoffWeight`) use only the `i` with `μ i > ∑ (μ j)² / 2`. For a
probability this threshold, which is smooth and symmetric in `μ`, is positive and less than the
largest `μ j`; so finitely many terms exceed it, and at least one. -/

namespace lp

variable {ι : Type*}

/-- Evaluation at an index is a linear form of norm at most one on `ℓ¹`. -/
theorem norm_evalCLM_le (i : ι) : ‖evalCLM ℝ (fun _ : ι ↦ ℝ) 1 i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun μ ↦
    (norm_apply_le_norm one_ne_zero μ i).trans_eq (one_mul _).symm

/-- The sum `∑ (μ i)²` of the squares of a summable family. It is written as the diagonal of a
bounded bilinear form, so that it is smooth in `μ`; here `integrate` forms the sum of the `μ i`
times the evaluations at `i`. Half of it is the threshold for a term to be large. -/
noncomputable def sumSq (μ : ℓ¹(ι, ℝ)) : ℝ := integrate _ norm_evalCLM_le μ μ

theorem hasSum_sumSq (μ : ℓ¹(ι, ℝ)) : HasSum (fun i ↦ μ i * μ i) (sumSq μ) :=
  (hasSum_integrate norm_evalCLM_le μ).mapL (.apply ℝ ℝ μ)

theorem contDiff_sumSq : ContDiff ℝ 2 (sumSq (ι := ι)) :=
  (integrate ..).contDiff.clm_apply contDiff_id

/-- For a probability `μ` (nonnegative terms of sum one) the sum of the squares is positive, and
some term exceeds half of it. -/
theorem IsProbability.sumSq_pos {μ : ℓ¹(ι, ℝ)} (hμ : IsProbability μ) :
    0 < sumSq μ ∧ ∃ j, sumSq μ / 2 < μ j := by
  obtain ⟨i, ne⟩ : ∃ i, μ i ≠ 0 := by
    by_contra! zero
    simpa [zero] using hμ.hasSum_one.tsum_eq
  have pos : 0 < sumSq μ :=
    (mul_self_pos.2 ne).trans_le (le_hasSum (hasSum_sumSq μ) i fun _ _ ↦ mul_self_nonneg _)
  by_contra! small
  have le : sumSq μ ≤ sumSq μ / 2 * 1 :=
    hasSum_le (fun i ↦ mul_le_mul_of_nonneg_right (small pos i) (hμ.nonneg i))
      (hasSum_sumSq μ) (hμ.hasSum_one.mul_left _)
  linarith

variable {μ ν : ℓ¹(ι, ℝ)}

/-- The cut-off weight of the index `i`: a smooth function of `μ` that is positive if `μ i` exceeds
half the sum of the squares of all terms, and zero otherwise. -/
noncomputable def cutoffWeight (μ : ℓ¹(ι, ℝ)) (i : ι) : ℝ := expNegInvGlue (μ i - sumSq μ / 2)

/-- The weights are permuted with the terms of `μ`. -/
theorem cutoffWeight_equiv (e : ι ≃ ι) (hμ : ∀ i, ν (e i) = μ i) (i : ι) :
    cutoffWeight ν (e i) = cutoffWeight μ i := by
  have squares : sumSq ν = sumSq μ :=
    (e.hasSum_iff.2 (hasSum_sumSq ν)).unique (by simpa [Function.comp_def, hμ] using hasSum_sumSq μ)
  rw [cutoffWeight, hμ, squares, cutoffWeight]

@[fun_prop] theorem contDiff_cutoffWeight (i : ι) : ContDiff ℝ 2 (cutoffWeight · i) :=
  expNegInvGlue.contDiff.comp ((evalCLM ℝ _ 1 i).contDiff.sub (contDiff_sumSq.div_const 2))

/-- For a probability `μ` there is a finite set `S` on which the weights of `μ` have positive sum,
and outside which the weights of all `ν` near `μ` vanish. -/
theorem IsProbability.exists_cutoffWeight_eq_zero (hμ : IsProbability μ) :
    ∃ S : Finset ι, 0 < ∑ i ∈ S, cutoffWeight μ i ∧ ∀ᶠ ν in 𝓝 μ, ∀ i ∉ S, cutoffWeight ν i = 0 := by
  obtain ⟨pos, j, large⟩ := hμ.sumSq_pos
  -- Only the finitely many `i` with `sumSq μ / 4 ≤ μ i` count near `μ`.
  have almost_all : ∀ᶠ i in cofinite, μ i < sumSq μ / 4 :=
    (lp.memℓp μ).summable_of_one.tendsto_cofinite_zero.eventually_lt_const (by positivity)
  let S := (eventually_cofinite.1 almost_all).toFinset
  have sum_pos : 0 < ∑ i ∈ S, cutoffWeight μ i := Finset.sum_pos' (fun _ _ ↦ expNegInvGlue.nonneg _)
    ⟨j, by simpa [S] using by linarith, expNegInvGlue.pos_of_pos (sub_pos.2 large)⟩
  have close : ∀ᶠ ν in 𝓝 μ, ‖ν - μ‖ + sumSq μ / 4 < sumSq ν / 2 :=
    ContinuousAt.eventually_lt (by fun_prop) (contDiff_sumSq.continuous.div_const 2).continuousAt
      (by simpa using by linarith)
  refine ⟨S, sum_pos, ?_⟩
  filter_upwards [close] with ν close i hi
  have le : ν i - μ i ≤ ‖ν - μ‖ := le_of_abs_le (norm_apply_le_norm one_ne_zero (ν - μ) i)
  have small : μ i < sumSq μ / 4 := by simpa [S] using hi
  exact expNegInvGlue.zero_of_nonpos (by linarith)

end lp

/-! ### Cumulative masses -/

theorem Int.floor_sub_floor_sub (a b : ℝ) :
    ⌊b⌋ - ⌊b - a⌋ = ⌊a⌋ + if fract b < fract a then 1 else 0 := by
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_comm, floor_eq_iff, fract, fract]
  split_ifs <;> push_cast <;> grind [floor_le a, floor_le b, lt_floor_add_one a, lt_floor_add_one b]

namespace CircleLiftOrbit

variable {G : Type*} [Group G] (x : CircleLiftOrbit G)

/-- For a probability `μ`, with the mass `μ j` at every point of `x j + ℤ`, the signed mass `s i`
between `0` and `x i`: one for each of the `⌊x i⌋` whole turns, plus the masses `μ j` for which
`x j` has a smaller fractional part than `x i` (`lp.massBelow`). It is the distribution function of
a measure on the circle, lifted to the line. -/
noncomputable def cumulativeMass (i : G) (μ : ℓ¹(G, ℝ)) : ℝ := ⌊x i⌋ + lp.massBelow (fract ∘ x) i μ

/-- The mean `u` of the cumulative masses `s k` of `μ`, with the weights `lp.cutoffWeight`; for a
probability finitely many of these are nonzero, and at least one. It replaces `∑ μ k * s k`, which
need not converge, and its distances to the `s k` are invariant under translation
(`meanCumulativeMass_sub_mul`). -/
noncomputable def meanCumulativeMass (μ : ℓ¹(G, ℝ)) : ℝ :=
  (∑' k, lp.cutoffWeight μ k * x.cumulativeMass k μ) / ∑' k, lp.cutoffWeight μ k

variable {g : G} {μ ν : ℓ¹(G, ℝ)}

/-- For `μ` of total mass one the cumulative mass is `∑ μ j (⌊x j⌋ - ⌊x j - x i⌋)`; the integer
counts the points of `x j + ℤ` in `[0, x i)`, or with a minus sign those in `[x i, 0)`. -/
theorem hasSum_cumulativeMass (one : HasSum μ 1) (i : G) :
    HasSum (fun j ↦ μ j * (⌊x j⌋ - ⌊x j - x i⌋)) (x.cumulativeMass i μ) := by
  simpa [← cast_sub, floor_sub_floor_sub, mul_add] using!
    (one.mul_right (⌊x i⌋ : ℝ)).add (lp.hasSum_massBelow (fract ∘ x) i μ)

variable (hμ : lp.IsProbability μ)
include hμ

/-- **The group shifts all cumulative masses alike.** If `ν` is the left translate of a probability
`μ` by `g`, the `ν`-mass up to `x (g k)` exceeds the `μ`-mass up to `x k` by a number `d` that does
not depend on `k`. -/
theorem exists_cumulativeMass_mul (translates : ∀ j, ν (g * j) = μ j) :
    ∃ d, ∀ k, x.cumulativeMass (g * k) ν = x.cumulativeMass k μ + d := by
  -- Subtract the two sums term by term. The integer parts of the `x j - x k` are invariant, so they
  -- cancel.
  have one : HasSum ν 1 := (Equiv.mulLeft g).hasSum_iff.1 (hμ.hasSum_one.congr_fun translates)
  have translated (k) : HasSum (fun j ↦ μ j * (⌊x (g * j)⌋ - ⌊x j - x k⌋))
      (x.cumulativeMass (g * k) ν) := by
    simpa [Function.comp_def, translates, floor_sub] using
      (Equiv.mulLeft g).hasSum_iff.2 (x.hasSum_cumulativeMass one (g * k))
  refine ⟨∑' j, μ j * (⌊x (g * j)⌋ - ⌊x j⌋), fun k ↦ eq_add_of_sub_eq' (HasSum.tsum_eq ?_).symm⟩
  simpa [← mul_sub] using (translated k).sub (x.hasSum_cumulativeMass hμ.hasSum_one k)

/-- The mean is `C²` at a probability, since near it both sums are finite. -/
theorem contDiffAt_meanCumulativeMass : ContDiffAt ℝ 2 x.meanCumulativeMass μ := by
  obtain ⟨S, pos, vanish⟩ := hμ.exists_cutoffWeight_eq_zero
  have near : ∀ᶠ ν in 𝓝 μ, x.meanCumulativeMass ν =
      (∑ k ∈ S, lp.cutoffWeight ν k * x.cumulativeMass k ν) / ∑ k ∈ S, lp.cutoffWeight ν k :=
    vanish.mono fun ν zero ↦ by simp +contextual [meanCumulativeMass, tsum_eq_sum (s := S), zero]
  exact .congr_of_eventuallyEq (by fun_prop (disch := exact pos.ne') [cumulativeMass]) near

/-- **The distance from a cumulative mass to the mean is invariant.** Let `ν` be the left translate
by `g` of a probability `μ`, with masses at the points `x j + ℤ`. The signed `ν`-mass between `0`
and `x (g i)` is as far from the mean for `ν` as the `μ`-mass up to `x i` is from that for `μ`. -/
theorem meanCumulativeMass_sub_mul (translates : ∀ j, ν (g * j) = μ j) (i : G) :
    x.meanCumulativeMass ν - x.cumulativeMass (g * i) ν =
      x.meanCumulativeMass μ - x.cumulativeMass i μ := by
  -- Reindex by `k ↦ g k`: the weights `w` stay, and all cumulative masses gain the same `d`.
  obtain ⟨S, pos, vanish⟩ := hμ.exists_cutoffWeight_eq_zero
  let w := lp.cutoffWeight μ
  obtain ⟨d, masses⟩ := x.exists_cumulativeMass_mul hμ translates
  have weights (k) : lp.cutoffWeight ν (g * k) = w k :=
    lp.cutoffWeight_equiv (.mulLeft g) translates k
  suffices x.meanCumulativeMass ν = x.meanCumulativeMass μ + d by linarith [masses i]
  calc x.meanCumulativeMass ν = (∑' k, w k * (x.cumulativeMass k μ + d)) / ∑' k, w k := by
        rw [meanCumulativeMass, ← (Equiv.mulLeft g).tsum_eq,
          ← (Equiv.mulLeft g).tsum_eq (lp.cutoffWeight ν)]
        simp only [Equiv.coe_mulLeft, weights, masses]
    -- Both sums run over the finite set `S`, so the constant comes out.
    _ = x.meanCumulativeMass μ + d := by
        simp +contextual [meanCumulativeMass, w, tsum_eq_sum (s := S), vanish.self_of_nhds, mul_add,
          Finset.sum_add_distrib, ← Finset.sum_mul, add_div, pos.ne']

/-- For a probability the cumulative mass at `i` is at least `x i - 1`: it is the integer part
of `x i` plus the mass of the smaller fractional parts. -/
theorem sub_le_cumulativeMass (i : G) : x i - 1 ≤ x.cumulativeMass i μ :=
  le_add_of_le_of_nonneg (sub_one_lt_floor (x i)).le <|
    (lp.hasSum_massBelow _ i μ).nonneg fun j ↦ mul_nonneg (hμ.nonneg j) (by positivity)

end CircleLiftOrbit

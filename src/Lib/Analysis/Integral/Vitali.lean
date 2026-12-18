import Mathlib

/-!
# Vitali's covering theorem for shrunken copies of sets

This file bounds the measure of a set from a bound on finite disjoint families of small
neighbourhoods of its points. Let `μ` be a Haar measure on a finite-dimensional real vector space.
Attach to each point `z` of a set `Γ` a compact neighbourhood `K z` of `0`, of any shape, and
consider the copies `z + K z / j` for large integers `j`. If every finite disjoint family of them
has total measure at most `a`, then `μ Γ ≤ a` (`Vitali.measure_le_of_forall_sum_le`). Indeed, `Γ` is
the increasing union of the sets where `K z` fills a given share of a ball around it, and by
Vitali's theorem countably many disjoint copies cover almost all of each of these sets.
`Lib.BDivisor.Mass` applies this to linear images of a polydisc.

Reference: Mattila, Geometry of sets and measures in Euclidean spaces, 1995.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

/-- A measure bound from Vitali's covering theorem. For each `z ∈ Γ` let `K z` be a compact
neighbourhood of `0`, and let `P z j` hold for all large `j`. In dimension `d` the copy
`z + K z / j` has measure `μ (K z) / j ^ d`. If these measures add up to at most `a` for each finite
set of pairs `(z, j)` with `z ∈ Γ`, `P z j` and disjoint copies, then `μ Γ ≤ a`. -/
theorem Vitali.measure_le_of_forall_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Γ : Set E} {K : E → Set E} (compact : ∀ z ∈ Γ, IsCompact (K z)) (near : ∀ z ∈ Γ, K z ∈ 𝓝 0)
    {P : E → ℕ → Prop} (large : ∀ z ∈ Γ, ∀ᶠ j in atTop, P z j) {a : ℝ≥0∞}
    (le : ∀ I : Finset (E × ℕ), (∀ i ∈ I, i.1 ∈ Γ ∧ P i.1 i.2) →
      (I : Set (E × ℕ)).PairwiseDisjoint (fun i ↦ i.1 +ᵥ (i.2 : ℝ)⁻¹ • K i.1) →
      ∑ i ∈ I, .ofReal ((i.2 : ℝ)⁻¹ ^ Module.finrank ℝ E) * μ (K i.1) ≤ a) : μ Γ ≤ a := by
  -- Let `K z` lie in the ball of radius `R z`. The sets `S C` of points where it fills a fixed
  -- share of a ball exhaust `Γ`.
  choose! R hR using fun z hz ↦ (compact z hz).isBounded.subset_closedBall 0
  let S (C : ℕ) := {z ∈ Γ | μ (closedBall 0 (3 * R z)) ≤ C * μ (K z)}
  have mono : Monotone S := fun _ _ le z hz ↦ ⟨hz.1, by grw [hz.2, le]⟩
  have exhaust : Γ ⊆ ⋃ C, S C := fun z hz ↦
    have ⟨C, lt⟩ := ENNReal.exists_nat_mul_gt (μ.measure_pos_of_mem_nhds (near z hz)).ne'
      (measure_closedBall_lt_top (μ := μ)).ne
    mem_iUnion.2 ⟨C, hz, lt.le⟩
  grw [exhaust, mono.measure_iUnion, iSup_le_iff]
  intro C
  -- The copies `A i` are closed, fill a fixed share of a ball of radius `3 r i` and become small.
  let A (i : E × ℕ) := i.1 +ᵥ (i.2 : ℝ)⁻¹ • K i.1
  let r (i : E × ℕ) := (i.2 : ℝ)⁻¹ * R i.1
  have scale (i) : μ (A i) = .ofReal ((i.2 : ℝ)⁻¹ ^ Module.finrank ℝ E) * μ (K i.1) := by
    rw [measure_vadd, μ.addHaar_smul_of_nonneg (by positivity)]
  let t := {i : E × ℕ | i.1 ∈ S C ∧ P i.1 i.2 ∧ 0 < i.2}
  have inside : ∀ i ∈ t, A i ⊆ closedBall i.1 (r i) := fun i ⟨hi, _, pos⟩ ↦
    (vadd_set_mono (smul_set_mono (hR _ hi.1))).trans_eq (by simp [r, smul_closedBall', pos.ne'])
  have share : ∀ i ∈ t, μ (closedBall i.1 (3 * r i)) ≤ C * μ (A i) := fun i ⟨hi, _, pos⟩ ↦ by
    grw [mul_left_comm, μ.addHaar_closedBall_mul_of_pos _ (by positivity), hi.2, scale,
      mul_left_comm]
  have centre : ∀ i ∈ t, i.1 ∈ interior (A i) := fun i ⟨hi, _, pos⟩ ↦ mem_interior_iff_mem_nhds.2
    (vadd_mem_nhds_self.2 ((set_smul_mem_nhds_zero_iff (by positivity)).2 (near _ hi.1)))
  have small (z) (hz : z ∈ S C) (ε) (hε : 0 < ε) : ∃ i ∈ t, r i ≤ ε ∧ i.1 = z :=
    have ⟨j, mem, small⟩ := (((large z hz.1).and (eventually_gt_atTop 0)).and
      ((tendsto_inv_atTop_nhds_zero_nat.mul_const (R z)).eventually_le_const (by simpa))).exists
    ⟨(z, j), ⟨hz, mem⟩, small, rfl⟩
  obtain ⟨u, hu, countable, disjoint, null⟩ := exists_disjoint_covering_ae μ (S C) t C r _ A inside
    share (⟨_, centre · ·⟩) (fun i ⟨hi, _⟩ ↦ (((compact _ hi.1).smul _).vadd _).isClosed) small
  calc μ (S C) ≤ μ (⋃ i ∈ u, A i) := measure_mono_ae (ae_subset.2 null)
    _ ≤ ∑' i : u, μ (A i) := measure_biUnion_le μ countable _
    _ ≤ a := CompleteLattice.summable.tsum_le_of_sum_le fun I ↦ by
      have subset : ↑(I.map (.subtype _)) ⊆ u := I.map_subtype_subset
      simpa [scale] using
        le _ (fun i hi ↦ ⟨(hu (subset hi)).1.1, (hu (subset hi)).2.1⟩) (disjoint.subset subset)

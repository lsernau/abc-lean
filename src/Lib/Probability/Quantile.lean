import Lib.Probability.Uniform

/-!
# Quantiles and the mean length of random intervals

This file provides medians and a formula for the mean length of a random interval. A random
variable is a function `f : Ω → ℝ`, and probabilities (`Finset.prob`) and means refer to the uniform
law on a finite set `s`.

The quantile `s.quantile f q` is the least value `ρ` of `f` such that `f ≤ ρ` has probability at
least `1 / q` (`quantile_le_iff`); for `q = 2` it is a median. The mean length of a random interval
is the integral over `τ` of the probability that it contains `τ` (`integral_prob_mem_uIoc`). Both
are used in `New.Corollaries.SumProduct`.
-/

open scoped BigOperators Interval

namespace Finset

variable {Ω : Type*} {s : Finset Ω} {f : Ω → ℝ} {q ρ : ℝ}

variable (s f q) in
/-- The `1 / q`-quantile of `f` for the uniform law on `s`: the least value `ρ` of `f` such that
`f ≤ ρ` has probability at least `1 / q`. Such a value exists if `s` is nonempty and `q ≥ 1`. For
`q = 2` it is the lower median. -/
noncomputable def quantile : ℝ := sInf {ρ ∈ f '' s | 1 ≤ q * s.prob (f · ≤ ρ)}

/-- For `s` nonempty and `q ≥ 1`, the `1 / q`-quantile of `f` is at most `ρ` if and only if `f ≤ ρ`
has probability at least `1 / q`. -/
theorem quantile_le_iff (hs : s.Nonempty) (hq : 1 ≤ q) :
    s.quantile f q ≤ ρ ↔ 1 ≤ q * s.prob (f · ≤ ρ) := by
  -- The quantile is the least of finitely many candidates. The largest value of `f` on an event of
  -- probability at least `1 / q` is a candidate.
  classical
  let candidates := {ρ ∈ f '' s | 1 ≤ q * s.prob (f · ≤ ρ)}
  have finite : candidates.Finite := (s.finite_toSet.image f).sep _
  have exists_mem {E : Ω → Prop} (likely : 1 ≤ q * s.prob E) : ∃ ω, E ω ∧ f ω ∈ candidates := by
    have nonempty : {ω ∈ s | E ω}.Nonempty := by grind [prob_eq_zero_iff, filter_nonempty_iff]
    obtain ⟨ω, hω, largest⟩ := exists_max_image _ f nonempty
    simp only [mem_filter, and_imp] at hω largest
    exact ⟨ω, hω.2, ⟨ω, hω.1, rfl⟩, by grw [likely, prob_mono largest]⟩
  refine ⟨fun le ↦ ?_, fun likely ↦ ?_⟩
  · obtain ⟨_, -, mem⟩ := exists_mem (E := ⊤) (by rwa [prob_eq_one hs (by simp), mul_one])
    have likely :
        1 ≤ q * s.prob (f · ≤ s.quantile f q) := (Set.Nonempty.csInf_mem ⟨_, mem⟩ finite).2
    grw [likely, prob_mono fun _ _ ↦ le.trans']
  · obtain ⟨ω, le, mem⟩ := exists_mem likely
    exact csInf_le_of_le finite.bddBelow mem le

theorem quantile_nonneg (hf : ∀ ω ∈ s, 0 ≤ f ω) : 0 ≤ s.quantile f q :=
  Real.sInf_nonneg (by grind)

/-- Let `μ` be the lower median of `f`. A given number `τ` lies in the half-open interval between
`0` and `μ - f` with probability at most `1 / 2`. -/
theorem prob_mem_uIoc_le (hs : s.Nonempty) (τ : ℝ) :
    s.prob (fun ω ↦ τ ∈ Ι 0 (s.quantile f 2 - f ω)) ≤ 2⁻¹ := by
  set μ := s.quantile f 2
  have le_iff (ρ) : μ ≤ ρ ↔ 1 ≤ 2 * s.prob (f · ≤ ρ) := quantile_le_iff hs one_le_two
  obtain nonpos | pos := le_or_gt τ 0
  · calc _ ≤ s.prob (¬f · ≤ μ) := prob_mono (by grind [Set.mem_uIoc])
      _ ≤ 2⁻¹ := by linarith [prob_not (E := (f · ≤ μ)) hs, (le_iff μ).1 le_rfl]
  · calc _ ≤ s.prob (f · ≤ μ - τ) := prob_mono (by grind [Set.mem_uIoc])
      _ ≤ 2⁻¹ := by grind [le_iff (μ - τ)]

open MeasureTheory

theorem _root_.Real.integrable_indicator_uIoc (a b : ℝ) :
    Integrable ((Ι a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_uIoc

@[fun_prop] theorem integrable_prob_mem_uIoc (a b : Ω → ℝ) :
    Integrable fun τ ↦ s.prob fun ω ↦ τ ∈ Ι (a ω) (b ω) := by
  classical
  simp only [prob_eq_expect, expect_eq_sum_div_card]
  exact (integrable_finsetSum s fun _ _ ↦ Real.integrable_indicator_uIoc ..).div_const _

/-- **Layer cake formula.** The probability that a random half-open interval contains `τ` integrates
over `τ` to the mean length of the interval. -/
theorem integral_prob_mem_uIoc (a b : Ω → ℝ) :
    ∫ τ, s.prob (fun ω ↦ τ ∈ Ι (a ω) (b ω)) = 𝔼 ω ∈ s, |b ω - a ω| := by
  classical
  simp only [prob_eq_expect, expect_eq_sum_div_card, integral_div]
  refine congrArg
    (· / _) ((integral_finsetSum s fun _ _ ↦ Real.integrable_indicator_uIoc ..).trans ?_)
  simp [measurableSet_uIoc, Measure.real]

end Finset

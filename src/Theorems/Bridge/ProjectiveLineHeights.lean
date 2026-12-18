import Theorems.Bridge.ProjectiveLine
import Theorems.Bridge.WeilFunction

/-!
# Heights and the counting function on the projective line

This file evaluates the terms of Vojta's conjecture on the projective line over a number field `k`.
Let `x` be the coordinate of a point of the affine line off the divisor `div f + n ∞`. Every Weil
function of this divisor, divided by the local degree, is `n log⁺ |x|_w - log |f(x)|_w` up to an
error whose average over the places is bounded (`exists_abs_normalised_sub_le`). By the product
formula the height of the divisor is `n` times the height of `x`, up to a constant
(`exists_abs_height_sub_le`). For `0 + 1 + ∞` the truncated counting function at a point over `F`
is, up to a constant, the logarithm of the norm of the radical of `x (1 - x)` divided by `[F : ℚ]`
(`exists_abs_truncatedCount_sub_le`).
-/

open AlgebraicGeometry Filter Height IsDedekindDomain Module NumberField Real
open SmoothProperVariety

namespace Theorems.Bridge

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]

/-! ### Places of a number field -/

/-- The local height of `0 + 1 + ∞` at `x`, cut off at multiplicity one, is the step of the value
group at the primes where `x` or `1 - x` is not a unit, and zero at the other places, up to an error
of at most `|log |2|_w|`. So there is no error at the primes not above `2`. -/
theorem abs_min_sub_indicator_le {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (w : Place F) :
    |min (3 * log⁺ (w.abs x) - log (w.abs (x * (1 - x)))) w.valueGroupStep -
      {w : Place F | w.abs x ≠ 1 ∨ w.abs (1 - x) ≠ 1}.indicator Place.valueGroupStep w| ≤
        |log (w.abs 2)| := by
  have pos : 0 < w.abs x := w.abs.pos hx₀
  have pos' : 0 < w.abs (1 - x) := w.abs.pos (sub_ne_zero.2 hx₁.symm)
  have log_le : log (w.abs x) ≤ log⁺ (w.abs x) := le_max_right _ _
  have log_le' : log (w.abs (1 - x)) ≤ w.arch * log 2 + log⁺ (w.abs x) := by
    have triangle : w.abs (1 + -x) ≤ (1 + 1) ^ w.arch * max 1 (w.abs x) :=
      w.abs.add_le_add_pow_mul (by simp) (by simp)
    grw [sub_eq_add_neg] at pos' ⊢
    grw [triangle, log_mul (by positivity) (by positivity), log_pow,
      posLog_eq_log_max_one pos.le, one_add_one_eq_two]
  have nonneg : 0 ≤ log⁺ (w.abs x) := posLog_nonneg
  rw [map_mul, log_mul pos.ne' pos'.ne']
  cases w with
  | infinite v =>
    have error : |log ((Place.infinite v).abs 2)| = log 2 := by
      simp [log_nonneg, ← InfinitePlace.norm_embedding_eq, map_ofNat]
    have : 0 ≤ log 2 := by positivity
    rw [(Set.indicator_apply_eq_zero (f := Place.valueGroupStep)).2 fun _ ↦ rfl, error,
      Place.valueGroupStep_infinite, sub_zero, abs_of_nonpos (min_le_right _ _), neg_le, le_min_iff]
    simp only [Place.arch_infinite, Nat.cast_one, one_mul] at log_le'
    constructor <;> linarith
  | finite v =>
    simp only [Place.arch_finite, Nat.cast_zero, zero_mul, zero_add] at log_le'
    refine le_trans (abs_nonpos_iff.2 (sub_eq_zero.2 ?_)) (abs_nonneg _)
    set w := Place.finite v
    by_cases units : w.abs x = 1 ∧ w.abs (1 - x) = 1
    · simp [units, w.valueGroupStep_nonneg]
    -- Otherwise the local height is positive, hence at least the step.
    have ne : log (w.abs x) ≠ 0 ∨ log (w.abs (1 - x)) ≠ 0 :=
      (not_and_or.1 units).imp (log_ne_zero_of_pos_of_ne_one pos)
        (log_ne_zero_of_pos_of_ne_one pos')
    have posLog_mem : log⁺ (w.abs x) ∈ w.valueGroup := by
      rw [posLog_apply]
      exact max_rec' (· ∈ w.valueGroup) (zero_mem _) (w.log_abs_mem x)
    rw [Set.indicator_of_mem (by exact not_and_or.1 units), min_eq_right]
    exact w.valueGroupStep_le (sub_mem (mod_cast w.natCast_mul_mem posLog_mem 3)
      (add_mem (w.log_abs_mem _) (w.log_abs_mem _))) (by grind)

namespace LineCharts

variable {V : SmoothProperVariety k} (L : LineCharts V) {f : V.K} {hf : f ≠ 0} {n : ℤ}
  {l : V.LocalHeight}

/-! ### Weil functions -/

/-- **Weil functions on the line.** A Weil function of `div f + n ∞`, divided by the local degree,
differs from `n log⁺ |x|_w - log |f(x)|_w` by at most `|log |N|_w|` at the points of the affine line
off the divisor, for one positive integer `N`. -/
theorem exists_abs_normalised_sub_le (hl : (L.divisor f hf n).IsWeilFunction l) :
    ∃ N : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F),
      P.pt ∈ L.U.1 → P.pt ∉ (L.divisor f hf n).support → ∀ w : Place F,
        |l.normalised P w - (n * log⁺ (w.abs (P.value L.t)) - log (w.abs (P.value f)))| ≤
          |log (w.abs N)| := by
  -- Compare with the equation on the chart of `t` if `|x|_w ≤ 1`, and on that of `1 / t` otherwise.
  -- The point then lies in the bounded part of the chart for the bound `1`.
  obtain ⟨m, close, close'⟩ :=
    ((isMBoundedOn_normalised_add_logAbs hl L.coordinates L.isEquationOn 1).eventually.and
      (isMBoundedOn_normalised_add_logAbs hl L.coordinates' L.isEquationOn' 1).eventually).exists
  refine ⟨factorial m, fun F _ _ _ P hP off w ↦ ?_⟩
  have hom := isAlgHomOn_value P
  obtain le | lt := le_or_gt (w.abs (P.value L.t)) 1
  · have zero : log⁺ (w.abs (P.value L.t)) = 0 := (posLog_eq_zero_iff _).2 (by simpa using le)
    simpa [zero] using! close ⟨P, w⟩ ⟨hP, by simpa using! le⟩ off
  have t_ne : P.value L.t ≠ 0 := fun zero ↦ by norm_num [zero] at lt
  have unit : IsUnitIn (localRing P.pt) L.t := (isUnitIn_iff_value_ne_zero (L.mem_iff.1 hP)).2 t_ne
  have hP' := L.mem_iff'.2 unit.inv_mem
  have unit_f := L.isEquationOn.isUnitIn hP off
  have f_ne : P.value f ≠ 0 := Point.specialization_ne_zero unit_f
  have power := L.isUnitIn_zpow hP hP' n
  have value_eq : P.value (f / L.t ^ n) = P.value f / P.value L.t ^ n := by
    rw [hom.map_div unit_f.mem power.mem power.inv_mem, hom.map_zpow unit.mem unit.inv_mem]
  have inv_le : w.abs (P.value L.t⁻¹) ≤ 1 := by
    simpa [hom.map_inv unit.mem unit.inv_mem] using inv_le_one_of_one_le₀ lt.le
  have near_infinity : |l.normalised P w + log (w.abs (P.value (f / L.t ^ n)))| ≤
      |log (w.abs m.factorial)| :=
    close' ⟨P, w⟩ ⟨hP', by simpa using! inv_le⟩ off
  convert! near_infinity using 2
  simp [value_eq, log_div, f_ne, t_ne, zpow_ne_zero, posLog_eq_log, abs_of_nonneg, lt.le]
  ring

/-! ### Heights -/

/-- **Heights on the line.** At the points of the affine line off the divisor `div f + n ∞` of
degree `n`, its height is `n` times the height of the coordinate, up to a constant. -/
theorem exists_abs_height_sub_le (hl : (L.divisor f hf n).IsWeilFunction l) :
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F),
      P.pt ∈ L.U.1 → P.pt ∉ (L.divisor f hf n).support →
        |l.height P - n * absLogHeight₁ (P.value L.t)| ≤ C := by
  obtain ⟨N, close⟩ := L.exists_abs_normalised_sub_le hl
  refine ⟨2 * log (N : ℕ), fun F _ _ _ P hP off ↦ ?_⟩
  -- The term `log |f(x)|_w` has average zero, by the product formula.
  have average := abs_placeAverage_sub_le (by fun_prop) (close F P hP off)
  rwa [placeAverage_sub, placeAverage_const_mul, placeAverage_log_abs, sub_zero,
    ← absLogHeight₁_eq_placeAverage, ← l.height_eq_placeAverage] at average

/-- **The counting function of `0 + 1 + ∞`** is, up to a constant, the sum of `log N v` over the
primes `v` at which `x` or `1 - x` is not a unit, divided by `[F : ℚ]`. -/
theorem exists_abs_truncatedCount_sub_le (hl : L.threePoints.IsWeilFunction l) :
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F),
      P.pt ∉ L.threePoints.support → |l.truncatedCount P ∅ - logRadical (P.value L.t)| ≤ C := by
  obtain ⟨N, close⟩ := L.exists_abs_normalised_sub_le hl
  refine ⟨2 * log ((N : ℕ) * 2 : ℕ), fun F _ _ _ P off ↦ ?_⟩
  obtain ⟨hP, hx₀, hx₁⟩ := L.pt_notMem_support_iff.1 off
  have regular := L.mem_iff.1 hP
  replace close := close F P hP off
  rw [(isAlgHomOn_value P).map_mul regular (sub_mem (one_mem _) regular),
    L.value_one_sub hP] at close
  generalize P.value L.t = x at hx₀ hx₁ close
  let S := {w : Place F | w.abs x ≠ 1 ∨ w.abs (1 - x) ≠ 1}
  have finite : S.Finite :=
    ((Place.hasFiniteSupport_log_abs x).union (Place.hasFiniteSupport_log_abs (1 - x))).subset
      fun w hw ↦ hw.imp (log_ne_zero_of_pos_of_ne_one (w.abs.pos hx₀))
        (log_ne_zero_of_pos_of_ne_one (w.abs.pos (sub_ne_zero.2 hx₁.symm)))
  -- Cutting off two numbers at the same level does not increase their distance.
  have close_min (w : Place F) : |min (l.normalised P w) w.valueGroupStep -
      S.indicator Place.valueGroupStep w| ≤ |log (w.abs (N * 2 : ℕ))| := by
    grw [w.abs_log_abs_mul N.ne_zero two_ne_zero, Nat.cast_two, ← close w,
      ← abs_min_sub_indicator_le hx₀ hx₁ w]
    refine (abs_sub_le _ _ _).trans (add_le_add_left ?_ _)
    simpa using abs_min_sub_min_le_max (l.normalised P w) w.valueGroupStep _ w.valueGroupStep
  convert abs_placeAverage_sub_le (finite.subset Set.support_indicator_subset) close_min using 3
  · simp [l.truncatedCount_eq_placeAverage]
  · simp [placeAverage_indicator_valueGroupStep, logRadical, S, Place.abs_finite_eq_one_iff,
      Valuation.map_sub_swap _ x 1]

/-- **The terms of Vojta's inequality** for `K = -2 ∞`, `D = 0 + 1 + ∞` and `A = ∞` are those of the
`abc` inequality, up to one constant. -/
theorem exists_abs_sub_abc_le {lK lD lA : V.LocalHeight} (hK : (L.infinity (-2)).IsWeilFunction lK)
    (hD : L.threePoints.IsWeilFunction lD) (hA : (L.infinity 1).IsWeilFunction lA) :
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (x : F),
      P.pt ∉ L.threePoints.support → P.value L.t = x →
        |lK.height P + lD.height P - absLogHeight₁ x| ≤ C ∧
        |lA.height P - absLogHeight₁ x| ≤ C ∧
        |lD.truncatedCount P ∅ - logRadical x| ≤ C := by
  obtain ⟨CK, height_K⟩ := L.exists_abs_height_sub_le hK
  obtain ⟨CD, height_D⟩ := L.exists_abs_height_sub_le hD
  obtain ⟨CA, height_A⟩ := L.exists_abs_height_sub_le hA
  obtain ⟨CN, count⟩ := L.exists_abs_truncatedCount_sub_le hD
  refine ⟨max (CK + CD) (max CA CN), ?_⟩
  rintro F _ _ _ P _ off rfl
  obtain ⟨hP, -⟩ := L.pt_notMem_support_iff.1 off
  specialize height_K F P hP ((L.notMem_support_infinity_iff (by simp)).2 hP)
  specialize height_D F P hP off
  specialize height_A F P hP ((L.notMem_support_infinity_iff one_ne_zero).2 hP)
  refine ⟨le_max_of_le_left ?_, le_max_of_le_right (le_max_of_le_left (by simpa using height_A)),
    le_max_of_le_right (le_max_of_le_right (count F P off))⟩
  -- The degrees of `K` and `D` add up to one.
  grw [← height_K, ← height_D, ← abs_add_le]
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring

end LineCharts

end Theorems.Bridge

import Lib.Recurrence.ClassForm
import Lib.Recurrence.Decision
import New.Corollaries.PowerSum.Recurrence.Tame
import New.Corollaries.PowerSum.Recurrence.Sign

/-!
# The sign dichotomy for tame classes of a recurrence sequence

This file joins `Recurrence.Sign` and `Recurrence.Tame` into the explicit bounds that decide
positivity, for `Theorems.Positivity`. Let `u : ℕ → ℤ` solve a linear recurrence with nonzero
characteristic roots, whose order, coefficients and first terms are at most `H` in absolute value
(`IsBoundedSolution`), and let `L ≤ 2 ^ 2 ^ 2 ^ H`. A *class* is a subsequence `m ↦ u (L m + r)`,
`r < L`, written as `∑ Qᵢ(m) βᵢ ^ m`; let no `βᵢ / βⱼ`, `i ≠ j`, be a root of unity. The *dominant
part* `D(x, m)` is `Re ∑ Qᵢ(x) βᵢ ^ m` over the largest `|βᵢ|`. A class is *tame* if `D ≥ 0` for all
large `x`, or the top coefficient of `D` in `x` is negative for some `m`, or `D` has at most seven
roots with multiplicity and avoids one shape with six.

A tame class is nonnegative from a tower of six twos on, or else negative at some index between that
and a tower of seven twos and at infinitely many indices (`signDichotomy_of_isTameClass`). So
finitely many terms decide whether `u` is nonnegative always, or eventually, if all classes are tame
(`exists_computable_nonneg`). This is so modulo `(2 k⁴)!` if the roots are simple or the order `k`
is at most five. The sign of a class that is not tame is not decided.
-/

open Filter Growth Polynomial
open GrowthScale (fixedTower)

namespace Recurrence

variable {E : LinearRecurrence ℤ} {H L r s : ℕ} {u : ℕ → ℤ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

section Bounds

variable (hu : IsBoundedSolution E H u) (order_le : E.order ≤ H) (hL : L ≤ tower 3 H)
include hu order_le hL

/-- **The dominant part decides the sign of a class.** Let `u (L m + r) = ∑ Qᵢ(m) βᵢ ^ m` be a
nonempty non-degenerate sum. Then from a tower of five twos on, the term `u (L m + r)` and the
dominant part `D(m, m)` are nonzero and have the same sign. The algebraic numbers in the closed form
have degree and height at most a tower of three twos (level `H + 45`), and the lower bound for power
sums adds two more twos (and `80` levels). -/
theorem mul_dominantPart_pos (hr : r < L) (form : IsClassForm u L r β Q)
    (nondegenerate : IsNondegenerate β) (hs : 0 < s) {m : ℕ} (hm : tower 5 (H + 125) ≤ m) :
    0 < u (L * m + r) * dominantPart β Q m m :=
  (isSmallPowerSum_fixedTower hu order_le hL hr form nondegenerate).mul_dominantPart_pos hs hm
    (form.right.right.right m)

/-- **The dichotomy for tame classes.** Let the class `u (L m + r) = ∑ Qᵢ(m) βᵢ ^ m` be
non-degenerate and tame. Then either `u (L m + r) ≥ 0` for all `m ≥ tower 6 (H + 222)`, or
`u (L m + r) < 0` for some `m` between this index and `tower 7 (H + 223)` and for arbitrarily large
`m`. -/
theorem signDichotomy_of_isTameClass (hr : r < L) (form : IsClassForm u L r β Q)
    (nondegenerate : IsNondegenerate β) (tame : IsTameClass β Q) :
    SignDichotomy (fun m => u (L * m + r)) (tower 6 (H + 222)) (tower 7 (H + 223)) := by
  obtain rfl | hs := s.eq_zero_or_pos
  · exact .inl fun m _ => ge_of_eq (by simpa [expPolySum] using form.right.right.right m)
  -- Let `τ` be the scale of towers of three twos. The data have the level `H + 45`, the reduction
  -- to the circle adds `32`, and the search for a negative value adds `145`; the sum is `H + 222`.
  let τ := fixedTower 0
  have threshold_eq : tower 6 (H + 222) = τ (τ (H + 222)) := rfl
  have bound_eq : tower 7 (H + 223) = 2 ^ τ (τ (H + 223)) := rfl
  have le_threshold {v} (hv : v ≤ H + 222) : 2 ^ 2 ^ τ v ≤ tower 6 (H + 222) :=
    show tower 5 v ≤ tower 6 _ from tower_mono (by omega) hv
  -- Divide by the power of the largest modulus. What remains has roots on the unit circle.
  have small : IsSmallPowerSum τ (H + 45) β Q :=
    isSmallPowerSum_fixedTower hu order_le hL hr form nondegenerate
  obtain ⟨d, z, P, h : IsSmallPowerSum τ (H + 77) (z ·) P, tame_iff, R, R_pos : 0 < R, part_eq⟩ :=
    small.exists_circle hs
  have same_sign (m) (hm : tower 6 (H + 222) ≤ m) :
      0 < u (L * m + r) * dominantPart (z ·) P m m := by
    simpa [part_eq, mul_left_comm, R_pos] using mul_dominantPart_pos hu order_le hL hr form
      nondegenerate hs ((le_threshold (by omega)).trans hm)
  by_cases stable : IsStableClass (z ·) P
  · -- A stable class is positive from the sign threshold on.
    refine .inl fun m hm => ?_
    have nonneg : 0 ≤ dominantPart (z ·) P m m :=
      h.dominantPart_nonneg_of_isStableClass stable
        (mod_cast (le_threshold (by omega)).trans hm) m
    exact mod_cast (pos_of_mul_pos_left (same_sign m hm) nonneg).le
  -- Otherwise each window `[τ v, 2 ^ τ (v + 80)]` past the threshold has a negative term.
  have window {v} (hv : τ (H + 222) ≤ v) :
      ∃ m, τ v ≤ m ∧ m ≤ 2 ^ τ (v + 80) ∧ u (L * m + r) < 0 := by
    have late : tower 6 (H + 222) ≤ τ v := threshold_eq.trans_le (τ.mono hv)
    obtain ⟨m, le_m, m_le, neg : dominantPart (z ·) P m m < 0⟩ :=
      h.exists_dominantPart_neg_of_isTameClass stable (tame_iff.1 tame)
        ((le_threshold le_rfl).trans late)
    exact ⟨m, le_m, m_le, mod_cast (neg_iff_neg_of_mul_pos (same_sign m (late.trans le_m))).2 neg⟩
  refine .inr ⟨?_, frequently_atTop.2 fun M => ?_⟩
  · -- The first window starts at the threshold and ends before the bound.
    obtain ⟨m, le_m, m_le, neg⟩ := window le_rfl
    have level_le : τ (H + 222) + 80 ≤ τ (H + 223) :=
      τ.add_le le_rfl (τ.strictMono.le_apply.trans' (by omega))
    exact ⟨m, le_m, by grw [m_le, bound_eq, τ.mono level_le], neg⟩
  · -- A window with `v ≥ M` starts beyond `M`.
    obtain ⟨m, le_m, -, neg⟩ := window (le_max_left _ M)
    exact ⟨m, by grw [← le_m, ← τ.strictMono.le_apply, ← le_max_right], neg⟩

variable (tame : HasTameClasses u L)
include tame

theorem signDichotomy_of_hasTameClasses (r : ℕ) (hr : r < L) :
    SignDichotomy (fun m => u (L * m + r)) (tower 6 (H + 222)) (tower 7 (H + 223)) :=
  have ⟨_, _, _, form, nondegenerate, tame⟩ := tame r hr
  signDichotomy_of_isTameClass hu order_le hL hr form nondegenerate tame

/-- If all classes modulo `L > 0` are tame and `u` is eventually nonnegative, then it is nonnegative
from `tower 6 (H + 223)` on. -/
theorem nonneg_of_eventually_nonneg (pos : 0 < L) (eventually : ∀ᶠ n in atTop, 0 ≤ u n) {n : ℕ}
    (hn : tower 6 (H + 223) ≤ n) : 0 ≤ u n := by
  have mul_le : L * tower 6 (H + 222) ≤ tower 6 (H + 223) :=
    (fixedTower 3).mul_le (hL.trans (tower_mono (by omega) (by omega))) le_rfl
  exact (eventually_nonneg_iff pos (signDichotomy_of_hasTameClasses hu order_le hL tame)).1
    eventually n (mul_le.trans hn)

/-- If all classes modulo `L > 0` are tame and `u` is nonnegative below `tower 7 (H + 226)`, then
it is nonnegative. -/
theorem nonneg_of_forall_lt (pos : 0 < L) (initial : ∀ n < tower 7 (H + 226), 0 ≤ u n) (n : ℕ) :
    0 ≤ u n := by
  -- On the scale `τ` of towers of seven twos, a sum or a product costs one level.
  let τ := fixedTower 4
  have threshold_le : tower 6 (H + 222) ≤ τ (H + 223) := tower_mono (by omega) (by omega)
  have sum_le : tower 6 (H + 222) + tower 7 (H + 223) + 1 ≤ τ (H + 225) :=
    τ.add_le (τ.add_le threshold_le le_rfl) (τ.one_le _)
  have mul_le : L * (tower 6 (H + 222) + tower 7 (H + 223) + 1) ≤ tower 7 (H + 226) :=
    τ.mul_le (hL.trans (tower_mono (by omega) (by omega))) sum_le
  exact (forall_nonneg_iff pos (signDichotomy_of_hasTameClasses hu order_le hL tame) zero_le).2
    (fun j hj _ => initial j (hj.trans_le mul_le)) n zero_le

end Bounds

/-- **Positivity and ultimate positivity are decidable** for the integer recurrences with nonzero
characteristic roots whose classes modulo a given `L > 0` are non-degenerate and tame. -/
theorem exists_computable_nonneg :
    ∃ f g : (List ℤ × List ℤ) × ℕ → Bool, Computable f ∧ Computable g ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (L : ℕ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        0 < L → HasTameClasses u L →
          (f (E.toLists u, L) ↔ ∀ n, 0 ≤ u n) ∧ (g (E.toLists u, L) ↔ ∀ᶠ n in atTop, 0 ≤ u n) := by
  -- With the bounds `M`, `M'` of the dichotomy, test the terms below `B = L (M + M' + 1)`, all of
  -- them or those from `A = L M` on.
  let H (x : (List ℤ × List ℤ) × ℕ) := listSize x.1 + x.1.1.length + x.2
  let A (x : (List ℤ × List ℤ) × ℕ) := x.2 * tower 6 (H x + 222)
  let B (x : (List ℤ × List ℤ) × ℕ) := x.2 * (tower 6 (H x + 222) + tower 7 (H x + 223) + 1)
  have hA : Primrec A := by
    simp only [A, tower]
    fun_prop
  have hB : Primrec B := by
    simp only [B, tower]
    fun_prop
  refine ⟨_, _, computable_forall_lt_nonneg .fst (.const 0) hB.to_comp,
    computable_forall_lt_nonneg .fst hA.to_comp hB.to_comp, fun E u L hu coeff_ne pos tame => ?_⟩
  have size_le : (listSize (E.toLists u) : ℤ) ≤ H (E.toLists u, L) := by grind
  have dichotomy := signDichotomy_of_hasTameClasses (H := H (E.toLists u, L))
    ⟨hu, coeff_ne, fun i => (abs_coeffs_le_listSize i).trans size_le,
      fun i hi => (abs_initial_le_listSize hi).trans size_le⟩
    (by grind [length_toLists]) (le_add_self.trans (le_tower 3 _)) tame
  simp only [decide_eq_true_eq, listRecurrence_toLists hu]
  exact ⟨(forall_nonneg_iff pos dichotomy zero_le).symm.trans (by simp),
    ((eventually_nonneg_iff pos dichotomy).trans (forall_nonneg_iff pos dichotomy le_rfl)).symm⟩

/-- The case of the modulus `(2 k⁴)!`, where `k` is the order. -/
theorem exists_computable_nonneg_factorial :
    ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        HasTameClasses u (2 * E.order ^ 4).factorial →
          (f (E.toLists u) ↔ ∀ n, 0 ≤ u n) ∧ (g (E.toLists u) ↔ ∀ᶠ n in atTop, 0 ≤ u n) := by
  obtain ⟨f, g, hf, hg, correct⟩ := exists_computable_nonneg
  have input : Primrec fun p : List ℤ × List ℤ => (p, (2 * p.1.length ^ 4).factorial) := by
    fun_prop
  refine ⟨_, _, hf.comp input.to_comp, hg.comp input.to_comp, fun E u hu coeff_ne tame => ?_⟩
  simpa only [length_toLists] using correct E u _ hu coeff_ne (Nat.factorial_pos _) tame

/-! ### Recurrences with tame classes -/

variable (hu : E.IsSolution u) (coeff_ne : E.charPoly.coeff 0 ≠ 0)
include hu coeff_ne

/-- The classes modulo `(2 k⁴)!` of a recurrence of order `k` with simple nonzero characteristic
roots are tame: the `Qᵢ` are constants, so a class is stable or oscillating. -/
theorem hasTameClasses_of_separable (separable : (E.charPoly.map (Int.castRingHom ℚ)).Separable) :
    HasTameClasses u (2 * E.order ^ 4).factorial := fun r hr =>
  have ⟨s, β, Q, form⟩ := exists_isClassForm _ r hu coeff_ne
  ⟨s, β, Q, form, isNondegenerate_of_factorial_dvd hu coeff_ne form hr.pos dvd_rfl,
    (isStableClass_or_isOscillatingClass
      (dominantDegree_eq_zero_of_separable hu coeff_ne form separable)).imp_right .inl⟩

/-- The classes modulo `(2 k⁴)!` of a recurrence of order `k ≤ 5` with nonzero characteristic roots
are tame, because they have at most `k` roots with multiplicity. -/
theorem hasTameClasses_of_order_le_five (order_le : E.order ≤ 5) :
    HasTameClasses u (2 * E.order ^ 4).factorial := by
  intro r hr
  obtain ⟨s, β, Q, form⟩ := exists_isClassForm _ r hu coeff_ne
  have count_le : dominantCount β Q ≤ 5 :=
    calc dominantCount β Q ≤ ∑ i, ((Q i).natDegree + 1) := dominantCount_le β Q
      _ ≤ E.order := sum_natDegree_add_one_le hu coeff_ne form
      _ ≤ 5 := order_le
  exact ⟨s, β, Q, form, isNondegenerate_of_factorial_dvd hu coeff_ne form hr.pos dvd_rfl,
    by simp only [IsTameClass, count_le, true_or, or_true]⟩

end Recurrence

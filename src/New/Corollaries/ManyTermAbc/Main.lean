import New.WittVanishing.Interpolant.Subrings
import New.Corollaries.ManyTermAbc.Enlarge

/-!
# Vanishing sums and the abc inequality for many terms

This file proves an abc inequality for many terms. It is a by-product of the short tangent
theorem, and `Theorems.AbcManyTerms` states it; `ManyTermAbc.Flag` has the plan and explains the
words. Let `x₀ + ⋯ + xₙ = 0` in a number field `F`, with no vanishing proper subsum, let `h` be
the absolute logarithmic height of `(x₀ : ⋯ : xₙ)`, and let `S` be the set of primes where two of
the `xᵢ` differ in order. For `ε > 0`,

  `(1 - ε) h ≤ (n (n - 1) / 2 + ε) N_S + error`    (`ManyTermAbc.logHeight_le_of_sum_eq_zero`).

Here `N_S = ∑_{v ∈ S} log N v / [F : ℚ]`, and the error depends on `n`, `ε` and the degree and
discriminant of `F`, with a large factor on the log root discriminant. For `n = 2` this is abc over
a fixed field. It imitates the bounds of Brownawell–Masser and Voloch for function fields. The proof
shows that the hyperplane of sum zero has a basis like the rows of a Wronskian
(`isOsculating_sumZero`) and compares an upper and a lower bound for its adelic height.
-/

open Real Module Submodule NumberField IsDedekindDomain AdelicNorm LogTangent Function
  VanishingSum

namespace ManyTermAbc

-- The integer `g` is `1 / ε`, and it is at least the number of echelon entries
-- (`card_echelonBasis_prod_le`). The bound for `κ` is that of the short tangent theorem
-- `exists_ne_zero_isShort`, `2 ^ (2 ^ 160 B ^ 2 g ^ 13)`, for `B = g ^ 3`.
variable {F : Type} [Field F] [NumberField F] {n g κ : ℕ} {x : Fin (n + 1) → F} {ℓ : ℝ}
  (hg : (n + 5) ^ (n + 5) ≤ g) (hκ : 2 ^ (2 ^ 160 * g ^ 19) ≤ κ)
  (sum : ∑ i, x i = 0)
  (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0)
include hg hκ sum subsum

/-- **The hyperplane of sum zero is osculating.** Let `x` have `n + 1` nonzero coordinates, of the
same order at each prime outside the finite set `S`, with sum zero and no vanishing proper subsum.
Let `N_S = ∑_{v ∈ S} log N v / d` (`truncatedCount S`), `g ≥ (n + 5) ^ (n + 5)` and
`κ ≥ 2 ^ (2 ^ 160 g ^ 19)`. Let `ℓ ≥ 1` be at least `(h(x) + N_S) / g ^ 2` and the error term
`2 ^ κ ((1 + log d) ^ κ + log |D| / d)` of the short tangent theorem, for `F` of degree `d` and
discriminant `D`. Then the hyperplane `H` of sum zero has a basis whose `j`-th vector is within mean
log distance `j (N_S + (n + 2) ℓ)` of the span of the earlier ones, for the norm
`max |y i / x i|`. -/
theorem isOsculating_sumZero (hx : ∀ i, x i ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))}
    (finite : S.Finite) (equal : ∀ v ∉ S, ∀ i j, v.valuation F (x i) = v.valuation F (x j))
    (one_le : 1 ≤ ℓ) (height_le : absLogHeight x + truncatedCount S ≤ g ^ 2 * ℓ)
    (large : 2 ^ κ * degreeDiscrError F κ ≤ ℓ) :
    IsOsculating x (truncatedCount S + (n + 2) * ℓ) (sumZero F _) := by
  -- Take a maximal osculating space `V ∋ x` in `H`. If the entries of its echelon bases have small
  -- height, it is `H`.
  set N := truncatedCount S
  have hN : 0 ≤ N := truncatedCount_nonneg
  have hℓ : 0 ≤ ℓ := zero_le_one.trans one_le
  obtain ⟨V, le, maximal⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun W ↦ W ≤ sumZero F _ ∧ IsOsculating x (N + (n + 2) * ℓ) W) (F ∙ x)
    ⟨by simpa, isOsculating_span_singleton hx (ne_iff.2 ⟨0, hx 0⟩)⟩
  have flag : IsOsculating x (N + (n + 2) * ℓ) V := maximal.prop.2
  by_cases! low : ∀ l, absLogHeight₁ (echelonPoint V l) ≤ ℓ
  · have room : (n + 1) * ℓ ≤ N + (n + 2) * ℓ := by linarith
    rwa [← eq_sumZero_of_height_le (by simpa using le) subsum hx hℓ maximal (by simpa) low]
  -- Otherwise one entry is high. The height of `V` bounds those of all entries by `g ^ 3 ℓ`.
  obtain ⟨l, high⟩ := low
  have rank_le : finrank F V ≤ n + 1 := by simpa using V.finrank_le
  have le_g : (n + 5) ^ 2 ≤ g := by grw [← hg, show 2 ≤ n + 5 by omega]
  have g_pos : 0 < g := le_g.trans_lt' (by positivity)
  have hh : 0 ≤ absLogHeight x := absLogHeight_nonneg x
  have entry_le (l) := calc absLogHeight₁ (echelonPoint V l)
    _ ≤ (supNorm F _).height V := l.1.absLogHeight₁_le ..
    _ ≤ ((n + 1) ^ 2 : ℕ) * absLogHeight x + ((n + 1) ^ 2 : ℕ) * (N + (n + 2) * ℓ + 1) := by
        grw [flag.height_supNorm_le hx, Nat.choose_le_pow, rank_le]
        gcongr
        exact Nat.le_self_pow two_ne_zero _
    _ ≤ ((n + 1) ^ 2 * (g ^ 2 + (n + 3)) : ℕ) * ℓ := by
        push_cast
        linear_combination (n + 1) ^ 2 * (height_le + one_le)
    _ ≤ (g ^ 3 : ℕ) * ℓ := by
        obtain ⟨a, rfl⟩ : ∃ a, g = a + 1 := Nat.exists_eq_add_one.2 g_pos
        grw [show (n + 1) ^ 2 ≤ a by linarith, show n + 3 ≤ a + 1 by nlinarith]
        gcongr
        linarith
  -- So there is a short log tangent vector `u ≠ 0`, against the maximality of `V`.
  have B_pos : 0 < g ^ 3 := pow_pos g_pos 3
  have exponent : 2 ^ (2 ^ 160 * (g ^ 3) ^ 2 * g ^ 13) = 2 ^ (2 ^ 160 * g ^ 19) :=
    congrArg _ (by ring)
  obtain ⟨u, tangent, u_ne, short⟩ :=
    exists_ne_zero_isShort ((card_echelonBasis_prod_le (by simp)).trans hg)
      (exponent.trans_le hκ) entry_le (large.trans (le_mul_of_one_le_left hℓ (mod_cast B_pos)))
      high
  -- The size `g` covers the relations among the echelon entries that the last step reads.
  have size_le : Fintype.card (Fin (n + 1)) + 3 ≤ g := by
    rw [Fintype.card_fin]
    nlinarith
  have room : ℓ + (n + 1) ≤ (n + 2) * ℓ := by linear_combination (n + 1) * one_le
  exact absurd (eq_zero_of_isShort (Size.relationTangentSpace_anti size_le le_rfl tangent) hx hℓ
    finite equal (by simpa [N]) short maximal) u_ne

/-- **An abc inequality for many terms.** Let `n ≥ 1`, `g ≥ (n + 5) ^ (n + 5)`, `ε = 1 / g` and
`κ ≥ 2 ^ (2 ^ 160 g ^ 19)`. Let `x₀ + ⋯ + xₙ = 0` in a number field of degree `d` and discriminant
`D`, with no vanishing proper subsum. Then `1 - ε` times the absolute height of `(x₀ : ⋯ : xₙ)` is
at most `n (n - 1) / 2 + ε` times `∑ log N v / d`, summed over the primes `v` where two of the `xᵢ`
differ in order, plus `g 2 ^ κ ((1 + log d) ^ κ + log |D| / d)`.

The coefficient `n (n - 1) / 2` is that of Brownawell–Masser. It equals the `2 n - 3` conjectured by
Browkin and Brzeziński for three and four terms, and is larger from five terms on. The coefficient
of `log |D| / d` is large, so the bound is not uniform in the field in the sense of Vojta. -/
theorem logHeight_le_of_sum_eq_zero (hn : 1 ≤ n) :
    (1 - 1 / g) * (Height.logHeight x / finrank ℚ F) ≤ (n.choose 2 + 1 / g) *
        ((∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ i j, v.valuation F (x i) ≠ v.valuation F (x j)),
          log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
      g * (2 ^ κ * ((1 + log (finrank ℚ F)) ^ κ + log |(discr F : ℝ)| / finrank ℚ F)) := by
  -- Let `h` be the height, `N` the count of the set `S` of these primes, and `E` the error term.
  have hx (i) : x i ≠ 0 := by
    simpa using subsum {i}
      (by simp) fun eq ↦ by simpa [Nat.ne_of_gt hn] using congr(($eq).card).symm
  let S : Set (HeightOneSpectrum (𝓞 F)) := {v | ∃ i j, v.valuation F (x i) ≠ v.valuation F (x j)}
  have finite : S.Finite :=
    (Set.finite_iUnion fun i ↦ HeightOneSpectrum.finite_setOf_valuation_ne_one (hx i)).subset
      fun _ ⟨i, j, ne⟩ ↦ Set.mem_iUnion.2
        (not_forall.1 fun units ↦ ne ((units i).trans (units j).symm))
  let h := absLogHeight x
  let N := truncatedCount S
  let E := 2 ^ κ * degreeDiscrError F κ
  rw [← absLogHeight_eq_logHeight_div_finrank, ← log_rootDiscr]
  show (1 - 1 / g) * h ≤ (n.choose 2 + 1 / g) * N + g * E
  -- Put `ℓ = (h + N) / g ^ 2 + E`. The hyperplane `H` of sum zero, the kernel of the form `φ`, is
  -- osculating of dimension `n`. This bounds its height from above.
  have g_pos : (0 : ℝ) < g := mod_cast hg.trans_lt' (by positivity)
  have E_ge : 1 ≤ E :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_degreeDiscrError ..)
  let ℓ := (h + N) / g ^ 2 + E
  have large : E ≤ ℓ := le_add_of_nonneg_left <|
    div_nonneg (add_nonneg (absLogHeight_nonneg x) truncatedCount_nonneg) (sq_nonneg _)
  have one_le : 1 ≤ ℓ := E_ge.trans large
  have height_le : h + N ≤ g ^ 2 * ℓ :=
    (div_le_iff₀' (by positivity)).1 (le_add_of_nonneg_right (by linarith))
  let φ : Dual F (Fin (n + 1) → F) := ∑ i, .proj i
  have flag : IsOsculating x (N + (n + 2) * ℓ) φ.ker :=
    isOsculating_sumZero hg hκ sum subsum hx finite (by simp [S]) one_le height_le large
  have outside : φ (Pi.single 0 1) ≠ 0 := by simp [φ]
  have rank : finrank F φ.ker = n := by
    simpa using φ.finrank_ker_add_one_of_ne_zero fun zero ↦ by simp [zero] at outside
  have upper : (weightedSupNorm x).height φ.ker ≤ n.choose 2 * (N + (n + 2) * ℓ + 1) := by
    simpa [rank] using flag.height_le (α := fun _ ↦ 0) (by simp)
  -- The unit vectors agree modulo `H`, and the `i`-th has the norm `1 / |x i|`. So they are near
  -- `H`. As the whole space has the height zero, this bounds the height of `H` from below.
  have near : (weightedSupNorm x).MeanLogDistLE φ.ker (-h) (Pi.single 0 1) := by
    refine ⟨fun w ↦ -log (⨆ i, w.abs (x i)), by fun_prop,
      by simp [h, absLogHeight_eq_placeAverage], fun w ↦ ?_⟩
    obtain ⟨i, largest⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
    refine ⟨Pi.single i 1 - Pi.single 0 1, by simp [φ],
      (weightedSupNorm_le_iff hx (exp_nonneg _)).2 fun j ↦ ?_⟩
    obtain rfl | ne := eq_or_ne j i
    · simp [← largest, exp_neg, exp_log, hx]
    · simp [ne, mul_nonneg, exp_nonneg]
  have lower : 0 ≤ (weightedSupNorm x).height φ.ker + (-h + n) := by
    grw [← height_weightedSupNorm_top x, ← φ.span_singleton_sup_ker_eq_top outside, sup_comm,
      near.height_le outside, rank]
  -- The errors add up to at most `g ℓ`.
  have error := calc n.choose 2 * ((n + 2) * ℓ + 1) + n
    _ ≤ (n ^ 2 * (n + 3) + n : ℕ) * ℓ := by
        grw [n.choose_le_pow]
        push_cast
        linear_combination (n ^ 2 + n) * one_le
    _ ≤ ((n + 5) ^ 3 : ℕ) * ℓ := by
        gcongr
        linarith [sq_nonneg n]
    _ ≤ g * ℓ := by grw [← hg, show 3 ≤ n + 5 by omega]
    _ = (h + N) / g + g * E := by simp [ℓ, field]
  linear_combination upper + lower + error

end ManyTermAbc

/-- The inequality for many terms over a fixed field, solved for the height: the coefficient of the
count of primes is `n (n - 1) / 2 + ε`, and the constant depends on `F`, `n` and `ε`. -/
theorem ManyTermAbc.exists_absLogHeight_le (F : Type) [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ x : Fin (n + 1) → F, ∑ i, x i = 0 →
      (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0) →
      absLogHeight x ≤ (n.choose 2 + ε) * truncatedCount
        {v : HeightOneSpectrum (𝓞 F) | ∃ i j, v.valuation F (x i) ≠ v.valuation F (x j)} + C := by
  -- Put `a = n (n - 1) / 2`. For large `g` we have `a + 1 / g ≤ (1 - 1 / g) (a + ε)`.
  set a := (n.choose 2 : ℝ)
  obtain ⟨g, hg, large⟩ : ∃ g : ℕ, (n + 5) ^ (n + 5) ≤ g ∧ (a + ε + 1) / ε ≤ g :=
    ((Filter.eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)).exists
  have one_lt : (1 : ℝ) < g := mod_cast hg.trans_lt' (Nat.one_lt_pow (by omega) (by omega))
  have factor_pos : (0 : ℝ) < 1 - 1 / g := sub_pos.2 ((div_lt_one (by positivity)).2 one_lt)
  have slope_le : a + 1 / g ≤ (1 - 1 / g) * (a + ε) := by
    have share : (a + ε + 1) / g ≤ ε := (div_le_comm₀ (by positivity) hε).2 large
    linear_combination share
  obtain ⟨E, bound⟩ : ∃ E : ℝ, ∀ x : Fin (n + 1) → F, ∑ i, x i = 0 →
      (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0) →
      (1 - 1 / g) * (Height.logHeight x / finrank ℚ F) ≤ (a + 1 / g) * truncatedCount
        {v : HeightOneSpectrum (𝓞 F) | ∃ i j, v.valuation F (x i) ≠ v.valuation F (x j)} + E :=
    ⟨_, fun _ sum subsum ↦ logHeight_le_of_sum_eq_zero hg le_rfl sum subsum hn⟩
  refine ⟨E / (1 - 1 / g), fun x sum subsum ↦ le_of_mul_le_mul_left ?_ factor_pos⟩
  rw [mul_add, mul_div_cancel₀ _ factor_pos.ne', ← mul_assoc, absLogHeight_eq_logHeight_div_finrank]
  exact (bound x sum subsum).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right slope_le truncatedCount_nonneg) _)

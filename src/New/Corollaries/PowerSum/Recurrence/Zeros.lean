import Lib.Recurrence.ClassForm
import Lib.Recurrence.Decision
import New.Corollaries.PowerSum.LargeIndex

/-!
# Zeros of integer recurrence sequences

This file deduces an effective Skolem–Mahler–Lech theorem from `PowerSum.LargeIndex`, for
`Theorems.Skolem`. Let `u : ℕ → ℤ` solve a linear recurrence of order `k` whose coefficients and
first `k` terms are at most `H` in absolute value, and let `L = (2 k⁴)!`. Then
`u n = 0 ↔ u (n + L) = 0` for all `n > C (H + 1) ^ (2 k L)`, with `C` explicit in `k`
(`exists_zerosPeriodicFrom`). So the zero set can be computed (`exists_computable_zeros`).

After a shift the characteristic roots are nonzero; `IsBoundedSolution` bundles this with the bounds
by `H`. Then a *class* `v(m) = u (L m + r)` is a power sum `∑ Qᵢ(m) βᵢ ^ m` of order at most `k` in
which no `βᵢ / βⱼ`, `i ≠ j`, is a root of unity.
At a large zero `m` of `v` all `Qᵢ(m)` vanish: by the effective subspace theorem, past an explicit
index the sum is not much smaller than any nonzero term
(`IsSmallPowerSum.sum_norm_mul_lt_exp_mul_norm_sum` in `LargeIndex`). So `X - m` divides all `Qᵢ`,
as in `v(n) = (n - m) 2 ^ n`, and `v(n) / (n - m)` is again a power sum with the integral roots
`βᵢ`. One step of its recurrence, of order `d ≤ k`, has `d` denominators whose product is `± d!`
modulo `n - m`, so `n - m` divides `d! v(n)` (`sub_dvd_factorial_mul` in `Lib.Recurrence.PowerSum`).
For `k ≤ n < 2 k` the `v(n)` are at most `(H + 1) ^ (2 k L)` in absolute value, which is the source
of the power of `H`. So they are zero if `m` is large against this, and so are all later terms. This
keeps the bound polynomial in `H`. Constants are terms of a fast growing sequence `τ t`, a scale,
with a slower `τ.dim t` for orders (see `LargeIndex`); shifts of the level `t` only count algebraic
operations.
-/

open Growth Polynomial Size
open GrowthScale (fixedTower)

namespace Recurrence

variable {τ : GrowthScale} {t H L N m n r : ℕ} {E : LinearRecurrence ℤ} {u : ℕ → ℤ}

/-- **A progression with a late zero vanishes.** Let `u` be an integer recurrence of order `k` with
nonzero characteristic roots, whose coefficients and first `k` terms are at most `H` in absolute
value. Let `r < L` and `(2 k⁴)! ∣ L`. If `u (L m + r) = 0` for one `m ≥ C (H + 1) ^ (2 k L)`, then
`u (L n + r) = 0` for all `n ≥ k`. The constant `C` depends on `k` and `L` alone. It is
`2 ^ τ (t + 115)`, where `τ.dim ≤ τ` are any two fast growing sequences of natural numbers that form
a `GrowthScale`, and the index `t` is so large that `k ≤ τ.dim t` and `L ≤ τ t`. The shift `115` is
`35`, after which `τ` bounds the degrees and heights of equations, over the integers up to `m`, for
the data in the closed form of `u (L n + r)`, and `80` more, after which the terms of this closed
form cannot cancel. -/
theorem eq_zero_on_progression_of_large_zero (hu : IsBoundedSolution E H u) (hk : E.order ≤ τ.dim t)
    (hL : L ≤ τ t) (dvd : (2 * E.order ^ 4).factorial ∣ L) (hr : r < L)
    (hm : 2 ^ τ (t + 115) * (H + 1) ^ (2 * E.order * L) ≤ m) (zero : u (L * m + r) = 0)
    (hn : E.order ≤ n) : u (L * n + r) = 0 := by
  have ⟨solves, coeff_ne, _, _⟩ := hu
  obtain ⟨s, β, Q, form⟩ := exists_isClassForm L r solves coeff_ne
  set k := E.order
  have eq_sum : ∀ n, u (L * n + r) = expPolySum β Q n := form.right.right.right
  -- The threshold is large against the bound `B` for the first `2 k` terms.
  set B := (H + 1) ^ (2 * k * L)
  have B_pos : 0 < B := by positivity
  have bound (n) (hn : n < 2 * k) : (u (L * n + r)).natAbs ≤ B := natAbs_apply_le hu (by nlinarith)
  have large : k.factorial * B + 2 * k ≤ m :=
    calc _ ≤ (k.factorial + 2 * k) * B := by grw [add_mul, ← Nat.le_mul_of_pos_right (2 * k) B_pos]
      _ ≤ 2 ^ τ (t + 115) * B := Nat.mul_le_mul_right _ (by small)
      _ ≤ m := hm
  -- The first `k` terms of the class are at most `m`, so the power sum has height `O(log m)`.
  have terms_le : (H + 1) ^ (k * L) ≤ m :=
    calc _ ≤ B := Nat.pow_le_pow_right H.succ_pos (by gcongr; omega)
      _ ≤ m := le_of_mul_le_of_one_le_right hm Nat.one_le_two_pow
  have h : IsSmallPowerSum τ (t + 35) β Q (integersUpTo m) :=
    isSmallPowerSum_of_isClassForm hu hk hL hr form
      (isNondegenerate_of_factorial_dvd solves coeff_ne form hr.pos dvd) fun z le =>
        mem_smallPolyValues_of_mem ⟨z, le.trans terms_le, rfl⟩
  -- All coefficients vanish at `m`. Otherwise, as `m` is past the threshold, a positive multiple of
  -- the sum would be strictly larger than a nonnegative number. The multiple plays no role, so we
  -- take the least exponent that the estimate allows.
  have late : 2 ^ τ (t + 115) ≤ m := le_of_mul_le_of_one_le_left hm B_pos
  have root (i) : (Q i).IsRoot m := by
    by_contra ne
    have norm_lt : (∑ j, ‖(Q j).eval (m : ℂ)‖) * ‖β i‖ ^ m < Real.exp _ * ‖expPolySum β Q m‖ :=
      h.sum_norm_mul_lt_exp_mul_norm_sum late (mul_div_cancel₀ _ (τ.cast_pos _).ne').ge ne
    rw [← eq_sum, zero, Int.cast_zero, norm_zero, mul_zero] at norm_lt
    exact norm_lt.not_ge (by positivity)
  -- This is too large a root unless the class vanishes.
  have integral (i) : IsIntegral ℤ (β i) := by
    obtain ⟨α, mem, pow_eq, -⟩ := exists_charRoot_pow_eq_natDegree_lt_count solves coeff_ne form i
    exact pow_eq ▸ (isIntegral_of_mem_charRoots mem).pow L
  exact powerSum_eq_zero_of_large_common_root (v := fun n => u (L * n + r))
    (sum_natDegree_add_one_le solves coeff_ne form) integral eq_sum root bound large hn

/-- The index past which the zeros of an integer recurrence of order at most `N`, with coefficients
and initial terms at most `H` and nonzero characteristic roots, are periodic. It is
`C L (H + 1) ^ (2 N L)`, where `L = (2 N⁴)!` is the period and `C` is a tower of four twos with
`N + 119` on top. So it is polynomial in `H`. The `119` is `4` for the size of the period and `115`
from `eq_zero_on_progression_of_large_zero`. -/
def zeroThreshold (N H : ℕ) : ℕ :=
  2 ^ fixedTower 0 (N + 119) * (H + 1) ^ (2 * N * (2 * N ^ 4).factorial) * (2 * N ^ 4).factorial

/-- The theorem for nonzero characteristic roots. Let `u` solve an integer recurrence of order
`k ≤ N` with nonzero characteristic roots, and with coefficients and first `k` terms at most `H`.
Then its zeros past `zeroThreshold N H` are periodic modulo `(2 N⁴)!`. -/
theorem zerosPeriodicFrom_of_isBoundedSolution (hu : IsBoundedSolution E H u) (le : E.order ≤ N) :
    ZerosPeriodicFrom u (2 * N ^ 4).factorial (zeroThreshold N H) := by
  let L := (2 * N ^ 4).factorial
  have L_pos : 0 < L := Nat.factorial_pos _
  have dvd : (2 * E.order ^ 4).factorial ∣ L := Nat.factorial_dvd_factorial (by grw [le])
  -- The order and `L` are small on the scale `τ`.
  let τ := fixedTower 0
  have order_small : E.order ≤ τ.dim (N + 4) := τ.le_dim_of_le_add_two (by omega)
  have L_small : L ≤ τ (N + 4) := factorial_two_mul_pow_four_le N
  -- Congruent indices past the threshold lie in one class modulo `L`, at late positions.
  have late {n} (hn : zeroThreshold N H < n) :
      2 ^ τ (N + 119) * (H + 1) ^ (2 * E.order * L) ≤ n / L := by
    refine (Nat.le_div_iff_mul_le L_pos).2 (le_trans ?_ hn.le)
    unfold zeroThreshold
    gcongr
  have vanish {n n'} (hn : zeroThreshold N H < n) (hn' : zeroThreshold N H < n')
      (congruent : n % L = n' % L) (zero : u n = 0) : u n' = 0 := by
    rw [← Nat.div_add_mod n L] at zero
    rw [← Nat.div_add_mod n' L, ← congruent]
    have past : E.order ≤ n' / L :=
      (le_mul_of_le_of_one_le (by small) (Nat.one_le_pow' ..)).trans (late hn')
    exact eq_zero_on_progression_of_large_zero hu order_small L_small dvd (n.mod_lt L_pos)
      (late hn) zero past
  exact fun n n' hn hn' congruent => ⟨vanish hn hn' congruent, vanish hn' hn congruent.symm⟩

/-- Let `u` solve an integer recurrence of order `k ≤ N` with coefficients and first `k` terms at
most `H` in absolute value. Then its zeros past `zeroThreshold N H + k` are periodic modulo
`(2 N⁴)!`. -/
theorem zerosPeriodicFrom_of_isSolution (hu : E.IsSolution u) (le : E.order ≤ N)
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H) :
    ZerosPeriodicFrom u (2 * N ^ 4).factorial (zeroThreshold N H + E.order) := by
  -- Shift the sequence until its constant coefficient is nonzero.
  obtain ⟨k, a⟩ := E
  induction k generalizing u with
  | zero => simp [ZerosPeriodicFrom, show ∀ n, u n = 0 from hu]
  | succ k ih =>
    intro n n' (hn : _ + (k + 1) < n) (hn' : _ + (k + 1) < n') congruent
    by_cases coeff_zero : a 0 = 0
    · -- The shifted sequence solves a recurrence of smaller order.
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn.pos
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one.2 hn'.pos
      have shifted : (LinearRecurrence.mk k fun i => a i.succ).IsSolution fun m => u (m + 1) :=
        fun m => by simpa [Fin.sum_univ_succ, coeff_zero, add_assoc] using hu m
      have periodic := ih _ shifted (k.le_succ.trans le) (fun i => coeffs_le i.succ)
        fun i hi => initial_le _ (Nat.succ_lt_succ hi)
      exact periodic n n' (Nat.lt_of_succ_lt_succ hn) (Nat.lt_of_succ_lt_succ hn')
        (Nat.ModEq.add_right_cancel' 1 congruent)
    · have coeff_ne : (LinearRecurrence.mk (k + 1) a).charPoly.coeff 0 ≠ 0 := by
        simpa [charPoly_eq, Fin.sum_univ_succ, coeff_zero_eq_eval_zero, eval_finsetSum]
      exact zerosPeriodicFrom_of_isBoundedSolution ⟨hu, coeff_ne, coeffs_le, initial_le⟩ le n n'
        (by omega) (by omega) congruent

/-- **Effective Skolem–Mahler–Lech theorem.** Let `u` solve an integer recurrence of order `k` with
coefficients and first `k` terms at most `H` in absolute value, and let `L = (2 k⁴)!`. Then the
zeros are periodic modulo `L` past an index `B` with `B + L ≤ C (H + 1) ^ (2 k L)`, where `C` is a
tower of four twos with `k + 121` on top. -/
theorem exists_zerosPeriodicFrom (hu : E.IsSolution u) (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) :
    ∃ B, ZerosPeriodicFrom u (2 * E.order ^ 4).factorial B ∧ B + (2 * E.order ^ 4).factorial ≤
      tower 4 (E.order + 121) * (H + 1) ^ (2 * E.order * (2 * E.order ^ 4).factorial) := by
  refine ⟨_, zerosPeriodicFrom_of_isSolution hu le_rfl coeffs_le initial_le, ?_⟩
  -- Two more levels absorb the factor `L` and the summands `k` and `L`.
  generalize E.order = k
  have L_small := factorial_two_mul_pow_four_le k
  change _ ≤ 2 ^ fixedTower 0 (k + 121) * _
  unfold zeroThreshold
  generalize (2 * k ^ 4).factorial = L, fixedTower 0 = τ at *
  have order_small : k ≤ τ.dim k := τ.le_dim_of_le_add_two le_self_add
  calc _ ≤ (2 ^ τ (k + 119) * L + (k + L)) * (H + 1) ^ (2 * k * L) := by
        nlinarith [Nat.one_le_pow' (2 * k * L) H]
    _ ≤ _ := Nat.mul_le_mul_right _ (by small)

/-- The zero set of an integer recurrence sequence can be computed, as the union of a finite set and
finitely many arithmetic progressions. -/
theorem exists_computable_zeros :
    ∃ Z : List ℤ × List ℤ → List ℕ × List ℕ, Computable Z ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → ∀ n, u n = 0 ↔
        n ∈ (Z (E.toLists u)).1 ∨
          ∃ j ∈ (Z (E.toLists u)).2, j ≤ n ∧ n ≡ j [MOD (2 * E.order ^ 4).factorial] := by
  -- List the zeros up to `B + L`; those past `B` start progressions of difference `L`.
  let L (p : List ℤ × List ℤ) := (2 * p.1.length ^ 4).factorial
  let B (p : List ℤ × List ℤ) := zeroThreshold p.1.length (listSize p) + p.1.length
  let zeros (p) := (List.range (B p + L p + 1)).filter (listRecurrence p · = 0)
  have hB : Primrec B := by
    simp only [B, zeroThreshold, fixedTower, tower]
    fun_prop
  have test : PrimrecRel fun (m : ℕ) (p : List ℤ × List ℤ) => listRecurrence p m = 0 :=
    Primrec.eq.comp (by fun_prop) (.const 0)
  have hz : Primrec zeros := test.listFilter.comp (by fun_prop) .id
  have starts : Primrec fun p => (zeros p).filter (B p < ·) :=
    Primrec.nat_lt.swap.listFilter.comp hz hB
  refine ⟨_, (hz.pair starts).to_comp, fun E u hu n => ?_⟩
  have periodic := zerosPeriodicFrom_of_isSolution hu le_rfl abs_coeffs_le_listSize
    fun _ => abs_initial_le_listSize
  rw [periodic.eq_zero_iff (Nat.factorial_pos _)]
  simp [zeros, B, L, length_toLists, listRecurrence_toLists hu, and_assoc, and_left_comm]

end Recurrence

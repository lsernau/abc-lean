import Lib.Height.Discriminant
import Lib.Recurrence.SmallSum
import New.WittVanishing.Interpolant.Subrings
import New.Corollaries.PowerSum.LowerBound

/-!
# Power sums with polynomial coefficients at a large index

This file carries `PowerSum.LowerBound` over to sums `∑ Qᵢ(n) βᵢ ^ n` with polynomials `Qᵢ`, the
closed form of a recurrence sequence, for `Recurrence.Zeros` and `Sign`. Main result
(`IsSmallPowerSum.sum_norm_mul_lt_exp_mul_norm_sum`): let the sum be real, let the `βᵢ` and
`Qᵢ` be nonzero, let no `βᵢ / βⱼ` with `i ≠ j` be a root of unity, and let the `βᵢ` and the
coefficients of the `Qᵢ` have bounded degrees and heights `O(log n)`. Past an explicit `n`, if
`Qₖ(n) ≠ 0`, then `(∑ |Qᵢ(n)|) |βₖ| ^ n` is less than `exp (ε n)` times the absolute value of the
sum, where `ε` is an explicit small share of `1 + ∑ h(βᵢ)`. This holds as the threshold of
`LowerBound` is linear in the heights, so `O(log n)`. Heights are allowed to grow like `log n` for
the sake of `Zeros`: once `n` exceeds a power of the bound `H` for the data of a recurrence, these
data are integers up to `n`. So the other constants depend on the order alone, and the threshold is
polynomial in `H`.

Bounds are terms of a *scale* (`GrowthScale`): `τ.dim t` bounds numbers of terms, and `τ t` degrees
and heights, as for `τ.dim t = 2 ^ 2 ^ t` and `τ t = 2 ^ 2 ^ 2 ^ t`. An algebraic operation raises
the *level* `t` by a constant; shifts like `t + 35` only count such steps. The sum is *small* of
level `t` over a set `S` of numbers (`IsSmallPowerSum`; this bounds its data, not its value) if
moreover `∑ (deg Qᵢ + 1) ≤ τ.dim t` and the data have equations over `ℤ[S]` of degree and
logarithmic height at most `τ t` in `S` and the unknown. In this file the logarithmic height of an
equation is the binary logarithm of its `ℓ¹`-norm, and `log₂ n` is rounded down.
The Fibonacci numbers in Binet's form are
small over `S = ∅`. Here `S` is the set of the integers of absolute value at most `n`
(`integersUpTo`). This encodes the heights `O(log n)`: an equation over `ℤ[S]` is one over `ℤ` whose
logarithmic height is at most about `τ t (log₂ n + 1)`. The share is `1 / τ (t + 60)`, and
`n ≥ 2 ^ τ (t + 80)`.
-/

open NumberField Module Polynomial Size

namespace Recurrence

variable {τ : GrowthScale} {t n : ℕ}

/-- If `B ≤ 2 ^ τ t` and `n ≥ 2 ^ τ (t + 5)`, then `B (log₂ n + 1) ≤ n`: quantities logarithmic in
`n` are negligible. -/
theorem mul_log_le {B : ℕ} (hB : B ≤ 2 ^ τ t) (hn : 2 ^ τ (t + 5) ≤ n) :
    B * (Nat.log 2 n + 1) ≤ n := by
  -- Otherwise `n < B (log₂ n + 1)`. Solving this implicit bound gives `n ≤ (2 B)²`, which is less
  -- than `2 ^ τ (t + 5)` since adding one and doubling each cost the exponent one level.
  by_contra! lt
  refine hn.not_gt ?_
  calc n ≤ (2 * B) ^ 2 := by simpa using Nat.le_of_le_mul_log_pow (d := 1) (by simpa using lt.le)
    _ ≤ (2 ^ (τ t + 1)) ^ 2 := by grw [hB, pow_succ' 2]
    _ = 2 ^ ((τ t + 1) * 2) := (pow_mul ..).symm
    _ < 2 ^ τ (t + 5) := Nat.pow_lt_pow_right one_lt_two (by small)

variable (n) in
/-- The integers of absolute value at most `n`, as complex numbers. Equations over this set of
constants encode heights `O(log n)`. Example: let `u (m + 2) = a u (m + 1) + b u m` with
`|a|, |b| ≤ H ≤ n`. The polynomial `X ^ 2 - a X - b` is a sum of three products of at most two among
`X`, `a`, `b`, so its roots have size `2` over this set (`smallPolyRoots`), whatever `H` is, and
height at most `12 (log₂ n + 1)` (`absLogHeight₁_le_mul_log`). -/
def integersUpTo : Set ℂ := Int.cast '' {z : ℤ | z.natAbs ≤ n}

/-- A root of an equation over `ℤ[S]` of degree and logarithmic height at most `g`, where `S` is the
set of the integers up to `n`, has height at most `6 g (log₂ n + 1)`. -/
theorem absLogHeight₁_le_mul_log {g : ℕ} {x : ℂ} (hx : x ∈ smallPolyRoots g (integersUpTo n)) :
    absLogHeight₁ x ≤ 6 * g * (Nat.log 2 n + 1) := by
  -- These integers have logarithmic height `log₂ n + 1`. Substitute them into the equation.
  have subset : integersUpTo n ⊆ smallPolyValues (Nat.log 2 n + 1) ∅ :=
    Set.image_subset_iff.2 fun z le =>
      intCast_mem_smallPolyValues (le.trans (Nat.lt_pow_succ_log_self one_lt_two n).le)
  have mem : x ∈ smallPolyRoots (g * (Nat.log 2 n + 1 + 2)) ∅ :=
    smallPolyRoots_smallPolyValues_subset (smallPolyRoots_mono le_rfl subset hx)
  calc absLogHeight₁ x
    _ ≤ 2 * (g * (Nat.log 2 n + 1 + 2) : ℕ) := absLogHeight₁_le_of_mem_smallPolyRoots_empty mem
    _ ≤ 2 * (g * (3 * (Nat.log 2 n + 1)) : ℕ) := by gcongr; omega
    _ = _ := by push_cast; ring

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {k : Fin s} {ε : ℝ}
  (h : IsSmallPowerSum τ t β Q (integersUpTo n))
  (hn : 2 ^ τ (t + 80) ≤ n) (hε : 1 + ∑ i, absLogHeight₁ (β i) ≤ τ (t + 60) * ε)
include h hn hε

open IntermediateField in
/-- The lower bound for power sums with constant coefficients `aᵢ`, over `ℂ`. Let `τ.dim t ≤ τ t`
be fast growing bounds (`GrowthScale`), `n ≥ 2 ^ τ (t + 80)`, and `S` the set of the integers up to
`n`. Let the `βᵢ` be the roots of a small power sum (`h`), which is real. The proof uses only that
there are at most `τ.dim t`, none is zero, no `βᵢ / βⱼ` with `i ≠ j` is a root of unity, and the
`βᵢ` have equations over `ℤ[S]` of degree and logarithmic height at most `τ t`. Let the `aᵢ` have
such equations for `τ (t + 55)`, and let `1 + ∑ h(βᵢ) ≤ τ (t + 60) ε`. If `aₖ ≠ 0`, then
`|βₖ| ^ n < exp (n ε) |∑ aᵢ βᵢ ^ n|`. Here `h` is the logarithmic height, and the shifts of `t`
count algebraic operations. -/
theorem IsSmallPowerSum.norm_pow_lt_exp_mul_norm_sum {a : Fin s → ℂ}
    (ha : ∀ i, a i ∈ smallPolyRoots (τ (t + 55)) (integersUpTo n)) (ne : a k ≠ 0) :
    ‖β k‖ ^ n < Real.exp (n * ε) * ‖∑ i, a i * β i ^ n‖ := by
  -- The coefficients and the roots have heights at most `η = O(log n)`.
  have card_le : s ≤ τ.dim t := h.card_le
  let x := Sum.elim a β
  have mem : ∀ i, x i ∈ smallPolyRoots (τ (t + 55)) (integersUpTo n) :=
    Sum.forall.2 ⟨ha, fun i => mem_smallPolyRoots_of_le (h.root_mem i) le_self_add⟩
  set η := τ (t + 60) * (Nat.log 2 n + 1) with hη
  have one_le : (1 : ℝ) ≤ η := mod_cast mul_pos (τ.one_le _) (Nat.succ_pos _)
  have x_le (i) : absLogHeight₁ (x i) ≤ η := by
    grw [absLogHeight₁_le_mul_log (mem i), hη]
    push_cast
    gcongr
    small
  -- They generate a number field `K` of small degree, with discriminant of logarithm `O(η)`.
  have rational : integersUpTo n ⊆ (algebraMap ℚ ℂ).range :=
    Set.image_subset_iff.2 fun z _ => ⟨z, by simp⟩
  let K := adjoin ℚ (Set.range x)
  have x_mem (i) : x i ∈ K := subset_adjoin _ _ ⟨i, rfl⟩
  obtain ⟨_, finrank_le⟩ : FiniteDimensional ℚ K ∧ finrank ℚ K ≤ τ (t + 56) :=
    finrank_adjoin_range_le rational (by small) mem
  have degree_le : finrank ℚ K ≤ τ (t + 60) := by small
  have discr_le := calc Real.log |(discr K : ℝ)|
    _ ≤ 4 * finrank ℚ K ^ 4 * (η + 1) := log_abs_discr_le_of_generators_height_le
      (adjoin_range_coord_eq_top ℚ x) (by positivity)
      (Set.forall_mem_range.2 fun i ↦ by grw [← absLogHeight₁_coe, x_le])
    _ ≤ 4 * finrank ℚ K ^ 4 * 2 * η := by grw [one_le, ← two_mul, ← mul_assoc]
    _ ≤ τ (t + 70) * η := by gcongr; small
  -- From now on `a` and `β` take values in `K`.
  clear_value K
  lift a to Fin s → K using (x_mem <| .inl ·)
  lift β to Fin s → K using (x_mem <| .inr ·)
  have a_ne : a k ≠ 0 := by simpa using ne
  have β_ne (i) : β i ≠ 0 := by simpa using h.root_ne_zero i
  have nondegenerate (i j) (finite : IsOfFinOrder (β i / β j)) : i = j :=
    h.eq_of_isOfFinOrder_div i j (by simpa using K.val.toMonoidHom.isOfFinOrder finite)
  have β_le : 1 + ∑ i, absLogHeight₁ (β i) ≤ τ (t + 60) * ε := by simpa using hε
  -- The height of `a` is `O(η)` too, and `n` is past the threshold of the lower bound. That bound
  -- is used at the level `t + 60`, whence the levels `t + 67` and `t + 74`.
  have a_le := calc τ (t + 67) * (1 + affineAbsLogHeight a)
    _ ≤ τ (t + 67) * (η + s * η) := by
      grw [one_le, affineAbsLogHeight_le_mul (Fintype.card_fin s).le
        fun i ↦ by simpa [x] using x_le (.inl i)]
    _ = τ (t + 67) * (1 + s) * η := by ring
    _ ≤ τ (t + 70) * η := by gcongr; small
  have large : 2 ^ τ (t + 74) * (τ (t + 70) * η) ≤ n := by
    have factor_le : 2 ^ τ (t + 74) * (τ (t + 70) * τ (t + 60)) ≤ 2 ^ τ (t + 75) := by small
    simpa only [hη, mul_assoc] using mul_log_le factor_le hn
  let v := InfinitePlace.mk (algebraMap K ℂ)
  have lower : v (β k ^ n) < Real.exp (n * ε) * v (a ⬝ᵥ β ^ n) :=
    PowerSum.apply_pow_lt_exp_mul_apply_sum degree_le discr_le (mod_cast large) (by small) β_ne
      nondegenerate a_le β_le v a_ne
  simpa [v, InfinitePlace.apply, dotProduct] using lower

/-- **No cancellation at a large index.** For `n ≥ 2 ^ τ (t + 80)` and `Qₖ(n) ≠ 0` we have
`(∑ |Qᵢ(n)|) |βₖ| ^ n < exp (n ε) |∑ Qᵢ(n) βᵢ ^ n|`, if `1 + ∑ h(βᵢ) ≤ τ (t + 60) ε`. Here
`τ.dim t ≤ τ t` are fast growing sequences of bounds (`GrowthScale`), and the hypothesis `h` says
the following. The sum is real, the `βᵢ` and `Qᵢ` are nonzero, no `βᵢ / βⱼ` with `i ≠ j` is a root
of unity, and `∑ (deg Qᵢ + 1) ≤ τ.dim t`. The `βᵢ` and the coefficients of the `Qᵢ` have equations
over `ℤ[S]`, for the set `S` of the integers up to `n`, of degree and logarithmic height at most
`τ t` in `S` and the unknown. -/
theorem IsSmallPowerSum.sum_norm_mul_lt_exp_mul_norm_sum (ne : (Q k).eval (n : ℂ) ≠ 0) :
    (∑ i, ‖(Q i).eval (n : ℂ)‖) * ‖β k‖ ^ n < Real.exp (n * ε) * ‖expPolySum β Q n‖ := by
  -- Divide the coefficients `a i` by `D`, which is `s` times the largest of them.
  let a (i) := (Q i).eval (n : ℂ)
  obtain ⟨j, -, largest⟩ := Finset.univ.exists_max_image (‖a ·‖) ⟨k, by simp⟩
  let D := s * a j
  have le_D : ∑ i, ‖a i‖ ≤ ‖D‖ := by simpa [D] using Finset.sum_le_sum largest
  have D_ne : D ≠ 0 := by
    simpa [D, k.pos.ne'] using (norm_pos_iff.2 ne).trans_le (largest k (by simp))
  -- The quotients have small equations too.
  have s_mem : (s : ℂ) ∈ smallPolyRoots (τ (t + 35)) (integersUpTo n) := by small [h.card_le]
  have a_mem (i) : a i ∈ smallPolyRoots (τ (t + 35)) (integersUpTo n) :=
    h.eval_mem_roots i ⟨n, by simp, by simp⟩ le_rfl
  have div_mem (i) : a i / D ∈ smallPolyRoots (τ (t + 55)) (integersUpTo n) :=
    div_mem_smallPolyRoots
    (mem_smallPolyRoots_of_le (a_mem i) (by omega)) (mul_mem_smallPolyRoots s_mem (a_mem j))
  have lower : ‖β k‖ ^ n < Real.exp (n * ε) * ‖expPolySum β Q n / D‖ := by
    simpa only [div_mul_eq_mul_div, ← Finset.sum_div] using!
      h.norm_pow_lt_exp_mul_norm_sum hn hε div_mem (div_ne_zero ne D_ne)
  grw [le_D]
  rwa [norm_div, ← mul_div_assoc, lt_div_iff₀' (norm_pos_iff.2 D_ne)] at lower

end Recurrence

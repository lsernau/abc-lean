import Lib.Height.Linear

/-!
# Roots of unity and the height gap

This file proves a weak, explicit lower bound in the direction of Lehmer's problem. In a number
field `K` of degree `d`, a root of unity has order at most `2 d²` (`orderOf_le_two_mul_finrank_sq`),
and any other nonzero number has absolute logarithmic height at least `1 / (2¹⁶ d³)`
(`one_le_mul_absLogHeight₁`). Otherwise many of its powers would have small height. But few numbers
have small height (`not_injective_of_absLogHeight₁_le`): else many would lie close together in the
complex plane, and their Vandermonde determinant would violate Liouville's inequality.
`Lib.Height.MultiplicativeRelations` uses both bounds.

Reference: Loher, Masser, *Uniformly counting points of bounded height*, 2004, Cor. 3.1 and §2,
Lemma 1; Blanksby, Montgomery, *Algebraic integers near the unit circle*, 1971; Dobrowolski, 1979.
All three give stronger bounds.
-/

open Module Real

/-! ### The order of a root of unity -/

/-- Euler's function satisfies `n ≤ φ(2 n)²`. -/
theorem Nat.le_totient_two_mul_sq (n : ℕ) : n ≤ (2 * n).totient ^ 2 := by
  -- A further prime factor `p` multiplies `φ` by `p`, or by `p - 1` with `p` odd.
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p n hp ih =>
    rw [mul_left_comm]
    by_cases dvd : p ∣ 2 * n
    · rw [totient_mul_of_dvd dvd, mul_pow]
      exact Nat.mul_le_mul (Nat.le_self_pow two_ne_zero p) ih
    · have three_le : 3 ≤ p := hp.two_le.lt_of_ne fun two ↦ dvd (by simp [← two])
      have prime_le : p ≤ (p - 1) ^ 2 := by nlinarith [Nat.sub_add_cancel hp.one_le]
      rw [totient_mul_of_prime_of_not_dvd hp dvd, mul_pow]
      exact Nat.mul_le_mul prime_le ih

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- A root of unity in a number field of degree `d` has order at most `2 d²`. -/
theorem orderOf_le_two_mul_finrank_sq (ζ : K) : orderOf ζ ≤ 2 * finrank ℚ K ^ 2 := by
  -- With `-1` it generates a cyclic group of even order `2 m`, and so `φ(2 m) ≤ d`.
  obtain zero | pos := (orderOf ζ).eq_zero_or_pos
  · simp [zero]
  obtain ⟨m, even⟩ : 2 ∣ (orderOf ζ).lcm 2 := Nat.dvd_lcm_right ..
  have totient_le : ((orderOf ζ).lcm 2).totient ≤ finrank ℚ K :=
    (IsPrimitiveRoot.orderOf ζ).lcm_totient_le_finrank (.neg_one 0 two_ne_zero.symm)
      (Polynomial.cyclotomic.irreducible_rat (by positivity))
  calc orderOf ζ ≤ 2 * m := even ▸ Nat.le_lcm_left _ two_pos
    _ ≤ 2 * (2 * m).totient ^ 2 := by grw [← m.le_totient_two_mul_sq]
    _ ≤ 2 * finrank ℚ K ^ 2 := by grw [← even, totient_le]

/-! ### The height gap -/

/-- **Numbers of small height do not cluster.** If `n` distinct numbers of height at most `H` in a
field of degree `d` lie within `1 / e` of each other in some complex embedding, then
`(n - 1) / 2 ≤ d (n H + log n)`. -/
theorem card_le_of_absLogHeight₁_le_of_norm_sub_le {n : ℕ} [NeZero n] {x : Fin n → K}
    (injective : x.Injective) {H : ℝ} (height_le : ∀ i, absLogHeight₁ (x i) ≤ H) (σ : K →+* ℂ)
    (close : ∀ i j, ‖σ (x i) - σ (x j)‖ ≤ exp (-1)) :
    (n - 1) / 2 ≤ finrank ℚ K * (n * H + log n) := by
  -- The Vandermonde determinant has small height and is a product of `n (n - 1) / 2` small factors.
  let V := Matrix.vandermonde x
  have n_pos : (0 : ℝ) < n := mod_cast n.pos_of_neZero
  have det_height : absLogHeight₁ V.det ≤ n * (n * H + log n) := by
    have row_le (i) : affineAbsLogHeight (V i) ≤ n * H := by
      -- The row has the coordinate `1`, so its affine and projective heights agree.
      grw [← height_le i, ← absLogHeight_powers_le (x i) fun j : Fin n ↦ j.2.le]
      simpa [V] using! (absLogHeight_eq_affineAbsLogHeight_div (x := V i) (j := 0) (by simp [V])).ge
    simpa using Matrix.absLogHeight₁_det_le row_le
  have det_small : log ‖σ V.det‖ ≤ -(n * ((n - 1) / 2)) := by
    have pairs : ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, (1 : ℝ) = n * ((n - 1) / 2) := by
      simpa [Finset.card_compl, Nat.cast_sub n.pos_of_neZero, div_eq_mul_inv, ← two_mul]
        using Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag fun _ _ : Fin n ↦ (1 / 2 : ℝ)
    rw [log_le_iff_le_exp (by simpa [V, Matrix.det_vandermonde_ne_zero_iff]), ← pairs]
    simp only [V, Matrix.det_vandermonde, map_prod, map_sub, norm_prod, ← Finset.sum_neg_distrib,
      exp_sum]
    gcongr
    exact close _ _
  have liouville : -log ‖σ V.det‖ ≤ finrank ℚ K * absLogHeight₁ V.det :=
    (neg_le_abs _).trans (abs_log_norm_le_finrank_mul_absLogHeight₁ V.det σ)
  grw [det_small, det_height] at liouville
  exact le_of_mul_le_mul_left (by linarith) n_pos

/-- Among `256 n` points of the open disc of radius `4 / 3`, some `n` lie within `1 / 3` of each
other. -/
theorem _root_.Complex.exists_subfamily_norm_sub_le_of_norm_lt {n : ℕ} (z : Fin (256 * n) → ℂ)
    (hz : ∀ k, ‖z k‖ < 4 / 3) :
    ∃ e : Fin n ↪ Fin (256 * n), ∀ i j, ‖z (e i) - z (e j)‖ ≤ 1 / 3 := by
  -- The disc is covered by `16 × 16` squares of side `1 / 6`.
  let square (k) : ℤ × ℤ := (⌊6 * (z k).re⌋, ⌊6 * (z k).im⌋)
  have square_mem (k) : square k ∈ Finset.Ico (-8) 8 ×ˢ Finset.Ico (-8) 8 := by
    simp only [square, Finset.mem_product, Finset.mem_Ico, Int.le_floor, Int.floor_lt]
    grind [(z k).abs_re_le_norm, (z k).abs_im_le_norm, hz k]
  obtain ⟨q, -, many⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := .univ) (n := n)
    (fun k _ ↦ square_mem k) (by simp) (by simp)
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin n).trans_le many)
  refine ⟨e, fun i j ↦ ?_⟩
  have same : square (e i) = square (e j) := by simp_all [Set.range_subset_iff]
  grw [Complex.norm_le_abs_re_add_abs_im, Complex.sub_re, Complex.sub_im]
  grind [Int.abs_sub_lt_one_of_floor_eq_floor congr(($same).1),
    Int.abs_sub_lt_one_of_floor_eq_floor congr(($same).2)]

/-- **Few numbers have small height.** A number field of degree `d` has fewer than `2¹⁴ d²` numbers
of absolute logarithmic height at most `1 / (4 d)`. -/
theorem not_injective_of_absLogHeight₁_le {x : Fin (256 * (8 * finrank ℚ K) ^ 2) → K}
    (height_le : ∀ k, absLogHeight₁ (x k) ≤ 1 / (4 * finrank ℚ K)) : ¬x.Injective := by
  -- By Liouville's inequality they lie in a small disc, so `n = (8 d)²` of them form a cluster.
  intro distinct
  let d := finrank ℚ K
  have one_le : (1 : ℝ) ≤ d := mod_cast finrank_pos
  let n := (8 * d) ^ 2
  have : NeZero n := ⟨by simpa [n] using finrank_pos.ne'⟩
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have in_disc (k) : ‖σ (x k)‖ < 4 / 3 := calc
    _ ≤ exp (d * (1 / (4 * d))) := le_exp_of_log_le <| by
      grw [← height_le k, ← abs_log_norm_le_finrank_mul_absLogHeight₁ _ σ, ← le_abs_self]
    _ = exp (1 / 4) := by field_simp
    _ < 1 / (1 - 1 / 4) := exp_bound_div_one_sub_of_interval' (by simp) (by norm_num)
    _ = _ := by norm_num
  obtain ⟨e, close⟩ := Complex.exists_subfamily_norm_sub_le_of_norm_lt _ in_disc
  have cluster : (n - 1) / 2 ≤ d * (n * (1 / (4 * d)) + log n) :=
    card_le_of_absLogHeight₁_le_of_norm_sub_le (distinct.comp e.injective)
      (fun i ↦ height_le (e i)) σ fun i j ↦ (close i j).trans (by linarith [exp_neg_one_gt_d9])
  -- But `d log n ≤ 2 d (8 d - 1)` is less than `n / 4 - 1 / 2`.
  push_cast [n] at cluster
  grw [log_pow, log_le_sub_one_of_pos (by positivity)] at cluster
  field_simp at cluster
  norm_num at cluster
  linarith

/-- **The height gap.** In a number field of degree `d`, a nonzero number that is not a root of
unity has absolute logarithmic height at least `1 / (2¹⁶ d³)`. -/
theorem one_le_mul_absLogHeight₁ {x : K} (hx : x ≠ 0) (not_isOfFinOrder : ¬IsOfFinOrder x) :
    1 ≤ 2 ^ 16 * finrank ℚ K ^ 3 * absLogHeight₁ x := by
  -- Otherwise its first `2¹⁴ d²` powers, which are distinct, have height at most `1 / (4 d)`.
  by_contra! small
  have distinct : (x ^ · : ℕ → K).Injective := by
    lift x to Kˣ using hx.isUnit
    rw [Units.isOfFinOrder_val, ← injective_pow_iff_not_isOfFinOrder] at not_isOfFinOrder
    exact Units.val_injective.comp not_isOfFinOrder
  refine not_injective_of_absLogHeight₁_le (fun k ↦ ?_) (distinct.comp Fin.val_injective)
  have nonneg := absLogHeight₁_nonneg x
  grw [Function.comp_apply, absLogHeight₁_pow, k.2.le, le_div_iff₀ (by simp [finrank_pos]), ← small]
  push_cast
  linarith

end NumberField

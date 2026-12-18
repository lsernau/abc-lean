import Lib.Polynomial.ProjectiveLine.RationalMap
import Lib.Polynomial.ProjectiveLine.StandardNodes

/-!
# Rational maps that fix `0, 1, -1, ∞` with high ramification

Let `k` be a field of characteristic zero. There is a rational map of degree `d = 2 (α + i) + 1`
that fixes `0, ∞` with multiplicity at least `2 α + 1` and `1, -1` with multiplicity at least
`2 i + 1`, and takes `√-1` to its power `d` (`RationalMap.exists_fixes_fourMarkedPoints`). The
multiplicity is that of a point in its fibre, the ramification index. The
result is known. Take the divided difference of `m ↦ x ^ m` over the even `m ≤ 2 i` and their
reflections `d - m`. It vanishes at `x = 1` to order `2 i + 1` and has the form `N - D` with `N` odd
and `D` even. The map is `N / D`; the Wronskian has no room for a common root.
`New.Zeta.HeightUpperBound.Tree.OddPullback` pulls curves of filtrations back along these maps.

Reference: Padé approximants of y^(α + 1/2) at 1, y = x²: Padé 1892; divided differences;
cf. Belyi maps.
-/

open Polynomial Finset Function OnePoint

namespace ParabolicBundle

variable {k ι : Type} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **Divided differences.** For `n + 1` distinct exponents `m i`, the sum of the `x ^ m i` with the
weights `∏_{l ≠ i} (m i - m l)⁻¹` is divisible by `(x - 1) ^ n`. -/
theorem sub_one_pow_dvd_sum {m : ι → ℕ} (injective : Injective m)
    (card_eq : Fintype.card ι = n + 1) (x : k[X]) :
    (x - 1) ^ n ∣ ∑ i, Lagrange.nodalWeight univ (m · : ι → k) i • x ^ m i := by
  -- For `x = X` the jet of order `j` is the divided difference of a polynomial `P` of degree
  -- `j < n`.
  suffices (X - C 1 : k[X]) ^ n ∣ ∑ i, Lagrange.nodalWeight univ (m · : ι → k) i • X ^ m i by
    simpa using _root_.map_dvd (aeval x) this
  refine X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j lt => ?_)
  let P := (j.factorial : k)⁻¹ • descPochhammer k j
  have binomial (a : ℕ) : ((X + 1 : k[X]) ^ a).coeff j = P.eval ↑a := by
    simp [P, coeff_X_add_one_pow, Nat.cast_choose_eq_descPochhammer_div, inv_mul_eq_div]
  have low : P.degree < n := ((degree_smul_le ..).trans degree_le_natDegree).trans_lt (by simpa)
  calc _ = ∑ i, P.eval ↑(m i) / ∏ l ∈ univ.erase i, (m i - m l : k) := by
        simp [Polynomial.sum_comp, binomial, Lagrange.nodalWeight, inv_mul_eq_div]
    _ = P.coeff n := by
        simpa [card_eq, eq_comm] using Lagrange.coeff_eq_sum
          (Nat.cast_injective.comp injective).injOn (low.trans (mod_cast card_eq.ge)) (s := univ)
    _ = 0 := coeff_eq_zero_of_degree_lt low

omit [DecidableEq ι] in
/-- Let `N - c i D` vanish to the order `e i + 1` at each of the distinct points `c i`, and let
`deg N + deg D ≤ ∑ e i + 1`. If `D ≠ 0` has a smaller degree than `N`, then the two have no
common root. -/
theorem eval_ne_zero_or_of_pow_dvd {N D : k[X]} (ne : D ≠ 0) (lt : D.natDegree < N.natDegree)
    {c : ι → k} (injective : Injective c) {e : ι → ℕ}
    (fixes : ∀ i, (X - C (c i)) ^ (e i + 1) ∣ N - c i • D)
    (degree : N.natDegree + D.natDegree ≤ ∑ i, e i + 1) (a : k) :
    N.eval a ≠ 0 ∨ D.eval a ≠ 0 := by
  -- The Wronskian is not zero: the leading coefficients of `N D'` and `N' D` are as
  -- `deg D : deg N`.
  have W_ne : wronskian N D ≠ 0 := sub_ne_zero.2 <| ne_of_apply_ne leadingCoeff <| by
    simp [leadingCoeff_derivative, mul_right_comm, mul_assoc, ne, ne_zero_of_natDegree_gt lt, lt.ne]
  -- Let `a` be a common root: `N = P A` and `D = P B` with `P = X - a`. The Wronskian `N D' - N' D`
  -- is `P V`.
  by_contra! root
  obtain ⟨A, hA⟩ := dvd_iff_isRoot.2 root.1
  obtain ⟨B, hB⟩ := dvd_iff_isRoot.2 root.2
  let V := A * derivative D - derivative N * B
  have W_eq : wronskian N D = (X - C a) * V := by
    rw [wronskian]
    linear_combination derivative D * hA - derivative N * hB
  -- If `N - c D = P (A - c B)` vanishes at `c` to the order `r + 1`, then its derivative, its
  -- factor `A - c B` and so `V` vanish to the order `r`.
  have order {c : k} {r} (dvd : (X - C c) ^ (r + 1) ∣ N - c • D) : (X - C c) ^ r ∣ V := by
    have factor : (X - C c) ^ r ∣ A - c • B :=
      (irreducible_X_sub_C a).squarefree.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right
        (prime_X_sub_C c) (by simpa [hA, hB, mul_sub] using dvd)
    calc _ ∣ (A - c • B) * derivative D - derivative (N - c • D) * B :=
          (factor.mul_right _).sub ((pow_sub_one_dvd_derivative_of_pow_dvd dvd).mul_right _)
      _ = V := by simp [V, sub_mul, mul_comm B]
  -- So the Wronskian has degree at least `1 + ∑ e i`, which is too large.
  have dvd : ∏ i, (X - C (c i)) ^ e i ∣ V := Fintype.prod_dvd_of_coprime
    (fun _ _ ne => (pairwise_coprime_X_sub_C injective ne).pow) fun i => order (fixes i)
  have le : 1 + ∑ i, e i ≤ (wronskian N D).natDegree := by
    simpa [natDegree_mul, natDegree_prod, prod_ne_zero_iff, X_sub_C_ne_zero] using
      natDegree_le_of_dvd ((mul_dvd_mul_left _ dvd).trans W_eq.symm.dvd) W_ne
  linarith [natDegree_wronskian_lt_add W_ne]

/-- The value `a` at `0` and `∞`, and `b` at `± 1`. -/
abbrev onAxes {α : Type} (a b : α) (v : Option (Fin 3)) : α := v.elim a ![a, b, b]

variable (k) in
/-- Some rational map of degree `d = 2 (α + i) + 1` fixes `0, ∞` with multiplicity at least
`2 α + 1` and `1, -1` with multiplicity at least `2 i + 1`; these add up to `2 d + 2`. The
multiplicity is that in the fibre, the ramification index. The map takes each
square root `I` of `-1` to `I ^ d`. Examples: `x ^ 3` for `α = 1`, `i = 0`, and
`x ^ 3 (x ^ 2 - 5) / (1 - 5 x ^ 2)` for `α = i = 1`. -/
theorem RationalMap.exists_fixes_fourMarkedPoints (α i : ℕ) :
    ∃ φ : RationalMap k, φ.degree = 2 * (α + i) + 1 ∧
      (∀ v, (onAxes (2 * α + 1) (2 * i + 1) v : ℕ) ≤
        φ.multiplicity (fourMarkedPoints k v) (fourMarkedPoints k v)) ∧
      ∀ I : k, I ^ 2 = -1 → φ I = (I ^ (2 * (α + i) + 1) : k) := by
  -- Take the odd exponents `d - 2 l` and the even exponents `2 l`, `l ≤ i`, with the weights
  -- `w = ∏ (m - m')⁻¹` of a divided difference. The reflection `m ↦ d - m` exchanges the two kinds
  -- and changes the sign of the weights. So the divided difference `∑ w X ^ m` is `N - D`, where
  -- `N` has the odd powers and `D` the even ones, with the same coefficients.
  set d := 2 * (α + i) + 1
  let m : Fin (i + 1) ⊕ Fin (i + 1) → ℕ := Sum.elim (fun l => 2 * (α + i - l) + 1) (2 * ·)
  have injective : Injective m := by
    rintro (l | l) (l' | l') <;> simp [m, Fin.ext_iff] <;> omega
  let w := Lagrange.nodalWeight univ (m · : _ → k)
  have ne (l) : w l ≠ 0 :=
    Lagrange.nodalWeight_ne_zero (Nat.cast_injective.comp injective).injOn (mem_univ l)
  have reflects (l) : m l.swap + m l = d := by
    obtain l | l := l <;> simp [m] <;> omega
  have cast_eq (l) : (m l.swap : k) = d - m l := eq_sub_of_add_eq (mod_cast reflects l)
  have weight (l) := calc w (.inr l)
    _ = ∏ l' ∈ univ.erase (.inl l), (m (Sum.inl l).swap - m l'.swap : k)⁻¹ :=
        (prod_equiv (.sumComm ..) (by simp) (by simp)).symm
    _ = ∏ l' ∈ univ.erase (.inl l), -(m (.inl l) - m l' : k)⁻¹ := by
        simp only [cast_eq, sub_sub_sub_cancel_left, ← inv_neg, neg_sub]
    -- The number `2 i + 1` of factors is odd.
    _ = -w (.inl l) := by simp [prod_neg, ← two_mul, mul_add, pow_succ, w, Lagrange.nodalWeight]
  let N : k[X] := ∑ l, w (.inl l) • X ^ m (.inl l)
  let D : k[X] := ∑ l, w (.inl l) • X ^ m (.inr l)
  -- At `η X`, where `η = ± 1`, the divided difference is `η N - D`, as `N` is odd and `D` even.
  have at_sign (η : k[X]) (square : η ^ 2 = 1) : (X - η) ^ (2 * i + 1) ∣ N - η * D :=
    calc _ ∣ (η * X - 1) ^ (2 * i + 1) := pow_dvd_pow_of_dvd ⟨η, by linear_combination square⟩ _
      _ ∣ ∑ l, w l • (η * X) ^ m l := sub_one_pow_dvd_sum injective (by simp +arith) _
      _ = η * N - D := by
          simp [N, D, m, weight, mul_pow, pow_succ' η (2 * _), pow_mul η, square, mul_sum,
            sub_eq_add_neg]
      _ ∣ N - η * D := ⟨η, by linear_combination -N * square⟩
  -- The exponents of `N` run from `2 α + 1` to `d`, and those of `D` from `0` to `2 i`.
  have at_zero : X ^ (2 * α + 1) ∣ N := dvd_sum fun l _ =>
    dvd_smul_of_dvd _ (pow_dvd_pow _ (by simp [m]; omega))
  have D_ne : D ≠ 0 := ne_of_apply_ne (·.eval 0) <| by
    simpa [D, m, eval_finsetSum, Fin.sum_univ_succ] using ne _
  have N_eq : N.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_smul_le ..).trans (by simp [m, d]))
    (show N.coeff (m (.inl 0)) ≠ 0 by simpa [N, injective.eq_iff] using ne _)
  have D_le : D.natDegree ≤ 2 * i := natDegree_sum_le_of_forall_le _ _ fun l _ =>
    (natDegree_smul_le ..).trans (by simp [m, l.is_le])
  -- Term by term `N I = I ^ d D I`, as `I ^ m = I ^ (-m)` for even `m`.
  have at_root {I : k} (sq_eq : I ^ 2 = -1) : N.eval I = I ^ d * D.eval I := by
    have power (l) : I ^ m (.inl l) = I ^ d * I ^ m (.inr l) := by
      simp [← reflects (.inr l), pow_add, m, pow_mul, sq_eq, mul_assoc, ← mul_pow]
    simp [N, D, eval_finsetSum, mul_sum, power, mul_left_comm]
  -- So `N - c D` has the orders `e v + 1` at `c = 0, 1, -1`, and `N` and `D` have no common root.
  let e := ![2 * α, 2 * i, 2 * i]
  have fixes : ∀ v, (X - C (harmonicNode v : k)) ^ (e v + 1) ∣ N - (harmonicNode v : k) • D
    | 0 => by simpa [e] using at_zero
    | 1 | 2 => smul_eq_C_mul (R := k) _ ▸ at_sign _ (by simp)
  have tight : N.natDegree + D.natDegree ≤ ∑ v, e v + 1 := by
    simp [e, Fin.sum_univ_three]
    omega
  have apart (c) : N.eval c ≠ 0 ∨ D.eval c ≠ 0 := eval_ne_zero_or_of_pow_dvd D_ne (by omega)
    (Int.cast_injective.comp (by decide : Injective harmonicNode)) fixes tight c
  -- The map is `N / D`. Its multiplicity at `c` over `b` is the order of `N - b D` (`finite`).
  obtain ⟨φ, degree_eq, pole, value, finite⟩ :=
    exists_of_eval_ne_zero apart (2 * α).succ_pos (by omega)
  refine ⟨φ, degree_eq.trans N_eq, fun v => ?_, fun I sq_eq => (value ..).2 (at_root sq_eq)⟩
  exact match v with
    | .some 0 | .some 1 | .some 2 => (finite ..).2 (fixes _)
    | none => pole

end ParabolicBundle

import Mathlib

/-!
# Power sums

In a field of characteristic zero, let `x₁, …, xₙ` be not all zero. Then the power sum `∑ᵢ xᵢ ^ m`
is nonzero for some `m` with `1 ≤ m ≤ n` (`Finset.exists_sum_pow_ne_zero`), by Newton's identities.
If the `xᵢ` are distinct integral roots of an integral polynomial `P` over a valued domain, the sums
`∑ᵢ xᵢ ^ m fᵢ`, `m < n`, bound each `P'(xᵢ) fᵢ` (`Valuation.map_eval_derivative_mul_le`).
-/

open MvPolynomial in
/-- In a field of characteristic zero, if the `x i` with `i ∈ T` are not all zero, then
`∑ i ∈ T, x i ^ m` is nonzero for some `m` with `1 ≤ m ≤ |T|`. -/
theorem Finset.exists_sum_pow_ne_zero {ι K : Type*} [Field K] [CharZero K] {T : Finset ι}
    {x : ι → K} (ne : ∃ i ∈ T, x i ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ T.card ∧ ∑ i ∈ T, x i ^ m ≠ 0 := by
  -- Keep the nonzero `x j`, `j ∈ S`. By Newton's identity `|S|` times their product is a
  -- combination of their power sums with the exponents `1, …, |S|`.
  classical
  contrapose! ne with sum_eq
  let S := {j ∈ T | x j ≠ 0}
  let value := eval fun j : S ↦ x j
  have power (m) (pos : 0 < m) (le : m ≤ S.card) : value (psum S K m) = 0 := by
    simpa [value, psum, sum_attach S (x · ^ m)] using
      (sum_filter_of_ne (by simp [pos.ne'])).trans (sum_eq m pos (le.trans (card_filter_le ..)))
  have newton : value (S.card * esymm S K S.card) = 0 := by
    rw [mul_esymm_eq_sum, map_mul, map_sum, sum_eq_zero fun a mem ↦ ?_, mul_zero]
    have exponent : a.1 + a.2 = S.card ∧ a.1 < S.card := by simpa using mem
    simp [power a.2 (by lia) (by lia)]
  -- The product is not zero, so `S` is empty.
  rw [esymm, univ_eq_attach, ← S.card_attach, powersetCard_self] at newton
  simpa [value, prod_eq_zero_iff, S, and_assoc] using newton

open Polynomial in
/-- **From power sums to single terms.** Let the `a i` be distinct roots of a polynomial `P` over a
valued domain, and let them and the coefficients of `P` have value at most `1`. If the sums
`∑ i, a i ^ k * f i` have value at most `γ` for all `k` below the number of terms, then so has each
`P' (a i) * f i`. -/
theorem Valuation.map_eval_derivative_mul_le {L Γ κ : Type*} [CommRing L] [IsDomain L]
    [LinearOrderedCommGroupWithZero Γ] [Fintype κ] (v : Valuation L Γ) {a f : κ → L} {P : L[X]}
    (a_le : ∀ i, v (a i) ≤ 1) (coeff_le : ∀ k : ℕ, v (P.coeff k) ≤ 1) (distinct : a.Injective)
    (root : ∀ i, P.IsRoot (a i)) {γ : Γ}
    (sums : ∀ k < Fintype.card κ, v (∑ i, a i ^ k * f i) ≤ γ) (i : κ) :
    v (P.derivative.eval (a i) * f i) ≤ γ := by
  -- Work over the ring `O` of integers. The quotient `G = P / (X - a i)` has the value `P' (a i)`
  -- at `a i` and vanishes at the other roots.
  classical
  let O := v.integer
  lift a to κ → O using a_le
  obtain ⟨P, rfl⟩ : P ∈ lifts O.subtype :=
    (lifts_iff_coeff_lifts P).2 fun k ↦ ⟨⟨_, coeff_le k⟩, rfl⟩
  replace root (j) : P.IsRoot (a j) := (isRoot_map_iff O.subtype_injective).1 (root j)
  obtain ⟨G, rfl⟩ := dvd_iff_isRoot.2 (root i)
  have others (j) (ne : j ≠ i) : G.eval (a j) = 0 := by
    simpa [sub_eq_zero, distinct.of_comp.ne ne] using root j
  -- Its remainder `H` modulo `∏ j, (X - a j)` has the same values, and low degree.
  let H := G %ₘ Lagrange.nodal .univ a
  have same (j) : H.eval (a j) = G.eval (a j) :=
    eval₂_modByMonic_eq_self_of_root (Lagrange.eval_nodal_at_node (Finset.mem_univ j))
  have low : H ∈ degreeLT O (Fintype.card κ) := mem_degreeLT.2 <|
    (degree_modByMonic_lt G Lagrange.nodal_monic).trans_eq Lagrange.degree_nodal
  -- The linear map `T Q = ∑ j, Q (a j) f j` is small at the low powers of `X`, so also at `H`.
  let T := ∑ j, (leval (a j)).smulRight (f j)
  have maps : degreeLT O (Fintype.card κ) ≤ (v.leSubmodule γ).comap T := by
    simpa [degreeLT_eq_span_X_pow, Submodule.span_le, Set.subset_def, T] using! sums
  have value : (G.map O.subtype).eval ↑(a i) = G.eval (a i) := eval_map_apply ..
  calc _ = v (T H) := by
        simp +contextual [T, value, same, others, Fintype.sum_eq_single i, Subring.smul_def]
    _ ≤ γ := maps low

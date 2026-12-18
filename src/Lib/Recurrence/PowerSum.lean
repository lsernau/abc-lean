import Definitions.Recurrence
import Lib.LinearAlgebra.Subspace.Independent

/-!
# Power sums and linear recurrences

This file proves the closed form of the solutions of a linear recurrence, and its uniqueness.
A *power sum* is a sequence `n ↦ ∑ Qⱼ(n) βⱼ ^ n` (`expPolySum β Q`) with polynomial *coefficients*
`Qⱼ` and *roots* `βⱼ`; its *order* is `∑ (deg Qⱼ + 1)`. A recurrence is written `g(S) w = 0`, with
`g` a monic polynomial and `S` the shift of sequences (`leftShift`).

Everything is over the complex numbers. Every solution of a recurrence with `g(0) ≠ 0` is a power
sum in the roots of `g` (`exists_eq_expPolySum`), and a power sum with distinct nonzero roots
determines its coefficients (`eq_sum_filter`). The reason is that
`n ↦ Q(n) β ^ n` lies in the generalised eigenspace of `S` for `β`. A last section shows, for use in
the Skolem–Mahler–Lech theorem, that an integer-valued power sum with algebraic integers `βⱼ` is
ultimately zero if its coefficients have a large common integer root
(`powerSum_eq_zero_of_large_common_root`). `Lib.Recurrence.SmallSum` adds height bounds.

The folder works with the notions of `Definitions.Recurrence`.

Reference: Everest–van der Poorten–Shparlinski–Ward, Recurrence Sequences, 2003, ch. 1.
-/

open Polynomial

namespace Recurrence

variable {s d : ℕ} {g : ℂ[X]} {w : ℕ → ℂ}
variable {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {μ : Fin s → ℕ}

/-- Every finite set is numbered by an embedding of some `Fin d`. -/
theorem _root_.Finset.exists_eq_map_univ {α : Type*} (T : Finset α) :
    ∃ (d : ℕ) (e : Fin d ↪ α), T = .map e .univ :=
  ⟨_, (Function.Embedding.exists_of_card_eq_finset (Fintype.card_fin _)).imp fun _ ↦ .symm⟩

/-! ### The shift -/

/-- The shift `S`: the linear operator that takes a sequence `n ↦ u n` to `n ↦ u (n + 1)`. -/
abbrev leftShift : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ

theorem leftShift_pow_apply (u : ℕ → ℂ) (k n : ℕ) : (leftShift ^ k) u n = u (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [pow_succ', ih, add_assoc, add_comm 1]

/-- With `S` the shift, `(S - α) ^ d` annihilates `n ↦ P(n) α ^ n` if `deg P < d`. -/
theorem aeval_shift_eval_mul_pow_eq_zero (α : ℂ) {P : ℂ[X]} (degree_lt : P.degree < d) :
    aeval leftShift ((X - C α) ^ d) (fun n : ℕ ↦ P.eval (n : ℂ) * α ^ n) = 0 := by
  -- `S - α` acts on the coefficient as `α` times the forward difference.
  have iterate (d : ℕ) (f : ℂ → ℂ) :
      aeval leftShift ((X - C α) ^ d) (fun n : ℕ ↦ f n * α ^ n) =
        fun n : ℕ ↦ (fwdDiff 1)^[d] f n * α ^ (n + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      ext n
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, Function.iterate_succ_apply']
      simp [fwdDiff]
      ring
  obtain rfl | hP := eq_or_ne P 0
  · simp [← Pi.zero_def]
  have natDegree_lt : P.natDegree < d := (natDegree_lt_iff_degree_lt hP).2 degree_lt
  simp [iterate d P.eval, fwdDiff_iter_eq_zero_of_degree_lt natDegree_lt, ← Pi.zero_def, -map_pow]

/-- If `deg Qⱼ < μⱼ` for all `j`, the power sum `∑ Qⱼ(n) βⱼ ^ n` solves the recurrence given by the
polynomial `∏ (X - βⱼ) ^ μⱼ`. -/
theorem aeval_shift_expPolySum_eq_zero (degree_lt : ∀ j, (Q j).degree < μ j) :
    aeval leftShift (∏ j, (X - C (β j)) ^ μ j) (expPolySum β Q) = 0 := by
  unfold expPolySum
  rw [← Finset.sum_fn, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [← Finset.prod_erase_mul _ _ hj, map_mul, mul_apply_eq_comp,
    aeval_shift_eval_mul_pow_eq_zero _ (degree_lt j), map_zero]

/-- The polynomial with the roots `βⱼ` of multiplicity `μⱼ` is monic. -/
theorem monic_prod_X_sub_C_pow : (∏ j, (X - C (β j)) ^ μ j).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _

/-- The polynomial with the roots `βⱼ` of multiplicity `μⱼ` has degree `∑ μⱼ`. -/
theorem natDegree_prod_X_sub_C_pow : (∏ j, (X - C (β j)) ^ μ j).natDegree = ∑ j, μ j := by
  simp [natDegree_prod, X_sub_C_ne_zero]

/-- The recurrence given by a monic polynomial `g` expresses each term by the `deg g` terms before
it. -/
theorem apply_add_natDegree (monic : g.Monic) (solves : aeval leftShift g w = 0) (n : ℕ) :
    w (n + g.natDegree) = -∑ i ∈ .range g.natDegree, g.coeff i * w (n + i) := by
  simpa [aeval_eq_sum_range, Finset.sum_range_succ_comm, leftShift_pow_apply, monic.leadingCoeff,
    add_eq_zero_iff_eq_neg] using congrFun solves n

/-- If a solution `w` of the recurrence given by a monic polynomial `g` has `deg g` consecutive
zeros from the index `r` on, then all its terms from `r` on vanish. -/
theorem eq_zero_of_consecutive (monic : g.Monic) (solves : aeval leftShift g w = 0) {r n : ℕ}
    (initial : ∀ n, r ≤ n → n < g.natDegree + r → w n = 0) (hn : r ≤ n) : w n = 0 := by
  induction n using Nat.strong_induction_on with | _ n ih
  obtain early | late := lt_or_ge n (g.natDegree + r)
  · exact initial n hn early
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_left late)
  rw [apply_add_natDegree monic solves, neg_eq_zero]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [ih _ (by simpa using hi) (by omega), mul_zero]

/-! ### The first values of a power sum -/

variable (β μ) in
/-- The confluent Vandermonde matrix. Its columns list the values at `n < ∑ μ j` of the sequences
`n ↦ n ^ l * β j ^ n` with `l < μ j`, so it takes the coefficients of a power sum to its first
values. If all `μ j` are `1` it is the Vandermonde matrix. -/
def confluentVandermonde : Matrix (Fin (∑ j, μ j)) (Σ j, Fin (μ j)) ℂ :=
  .of fun n x ↦ n ^ (x.2 : ℕ) * β x.1 ^ (n : ℕ)

/-- The confluent Vandermonde matrix takes `c` to the first values of the power sum whose `j`-th
polynomial is `∑ c ⟨j, l⟩ X ^ l`. -/
theorem confluentVandermonde_mulVec (c : (Σ j, Fin (μ j)) → ℂ) (n) :
    (confluentVandermonde β μ).mulVec c n = expPolySum β (fun j ↦ ofFn _ (c ⟨j, ·⟩)) n := by
  simp [confluentVandermonde, expPolySum, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    ofFn_eq_sum_monomial, eval_finsetSum, Finset.sum_mul, mul_assoc, mul_comm _ (c _)]

/-- **The first values determine a solution.** A solution of the recurrence given by
`∏ (X - βⱼ) ^ μⱼ` that starts like the power sum with the coefficients `c` is this power sum. -/
theorem eq_expPolySum_of_mulVec_eq {c : (Σ j, Fin (μ j)) → ℂ}
    (solves : aeval leftShift (∏ j, (X - C (β j)) ^ μ j) w = 0)
    (starts : (confluentVandermonde β μ).mulVec c = fun n ↦ w n.1) :
    w = expPolySum β fun j ↦ ofFn _ (c ⟨j, ·⟩) := by
  -- The difference is a solution whose first values vanish.
  refine sub_eq_zero.1 <| funext fun n ↦
    eq_zero_of_consecutive (monic_prod_X_sub_C_pow (β := β) (μ := μ)) ?_ (fun n _ hn ↦ ?_) n.zero_le
  · rw [map_sub, solves, aeval_shift_expPolySum_eq_zero fun _ ↦ ofFn_degree_lt _, sub_zero]
  · rw [natDegree_prod_X_sub_C_pow] at hn
    exact sub_eq_zero.2 ((congrFun starts ⟨n, hn⟩).symm.trans (confluentVandermonde_mulVec ..))

/-! ### Uniqueness and existence of the closed form -/

/-- **Uniqueness.** Let `∑ Qⱼ(n) βⱼ ^ n = ∑ Pᵢ(n) αᵢ ^ n` for all `n`, with the `βⱼ` distinct and
nonzero. Then `Qⱼ` is the sum of the `Pᵢ` with `αᵢ = βⱼ`. -/
theorem eq_sum_filter (injective : Function.Injective β) (hβ : ∀ j, β j ≠ 0) {s' : ℕ}
    {α : Fin s' → ℂ} {P : Fin s' → ℂ[X]} (sum_eq : ∀ n, expPolySum β Q n = expPolySum α P n)
    (j : Fin s) : Q j = ∑ i with α i = β j, P i := by
  -- Each term lies in the generalised eigenspace of the shift for its root. These spaces are
  -- independent, so the terms with the root `β j` have equal sums.
  let term (b : ℂ) (R : ℂ[X]) (n : ℕ) : ℂ := R.eval (n : ℂ) * b ^ n
  have mem (b R) : term b R ∈ leftShift.maxGenEigenspace b := by
    refine (Module.End.mem_maxGenEigenspace ..).2 ⟨R.natDegree + 1, ?_⟩
    simpa [Algebra.algebraMap_eq_smul_one] using aeval_shift_eval_mul_pow_eq_zero b
      (degree_le_natDegree.trans_lt (Nat.cast_lt.2 R.natDegree.lt_succ_self))
  have part : ∑ i with β i = β j, term (β i) (Q i) = ∑ i with α i = β j, term (α i) (P i) :=
    leftShift.independent_maxGenEigenspace.sum_filter_eq (fun _ ↦ mem _ _) (fun _ ↦ mem _ _)
      (funext fun n ↦ by simpa using! sum_eq n) _
  -- Cancel `β j ^ n`: the two polynomials agree at all natural numbers.
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem Nat.cast_injective
    fun n ↦ mul_right_cancel₀ (pow_ne_zero n (hβ j)) ?_)
  rw [eval_finsetSum, Finset.sum_mul]
  simpa +contextual [term, injective.eq_iff, Finset.sum_filter] using congrFun part n

/-- The confluent Vandermonde matrix of distinct nonzero roots has trivial kernel: polynomials with
`deg Qⱼ < μⱼ` are determined by the first `∑ μⱼ` values of `∑ Qⱼ(n) βⱼ ^ n`. -/
theorem confluentVandermonde_injective (injective : Function.Injective β) (hβ : ∀ j, β j ≠ 0) :
    Function.Injective (confluentVandermonde β μ).mulVecLin := by
  refine (injective_iff_map_eq_zero _).2 fun c zero ↦ funext fun ⟨j, l⟩ ↦ ?_
  -- If these values vanish, the power sum is the empty one. Then its polynomials vanish.
  let Q (j) := ofFn _ (c ⟨j, ·⟩)
  have vanishes : 0 = expPolySum β Q := eq_expPolySum_of_mulVec_eq (map_zero _) zero
  have coeff_eq_zero : Q j = 0 :=
    eq_sum_filter injective hβ (α := ![]) (P := ![]) (congrFun vanishes.symm) j
  simpa [Q] using congr(($coeff_eq_zero).coeff l)

/-- **The closed form.** Every solution of the recurrence given by a monic polynomial `g` without
the root zero is a power sum `∑ Qⱼ(n) βⱼ ^ n`, where each `βⱼ` is a root of `g` whose multiplicity
exceeds `deg Qⱼ`. -/
theorem exists_eq_expPolySum (monic : g.Monic) (zero_notMem : 0 ∉ g.roots)
    (solves : aeval leftShift g w = 0) : ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      (∀ j, (Q j).natDegree < g.roots.count (β j)) ∧ w = expPolySum β Q := by
  -- Number the distinct roots. Their confluent Vandermonde matrix is square and injective, so some
  -- power sum starts like `w`.
  obtain ⟨s, β, roots_eq⟩ := g.roots.toFinset.exists_eq_map_univ
  let μ (j) := g.roots.count (β j)
  have mem (j) : β j ∈ g.roots := Multiset.mem_toFinset.1 (by simp [roots_eq])
  have factors : g = ∏ j, (X - C (β j)) ^ μ j :=
    ((IsAlgClosed.splits g).eq_prod_roots_of_monic monic).trans <| by
      rw [Finset.prod_multiset_map_count, roots_eq, Finset.prod_map]
  have injective : Function.Injective (confluentVandermonde β μ).mulVecLin :=
    confluentVandermonde_injective β.injective fun j ↦ ne_of_mem_of_not_mem (mem j) zero_notMem
  obtain ⟨c, starts⟩ : ∃ c, (confluentVandermonde β μ).mulVec c = fun n ↦ w n.1 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 injective _
  exact ⟨s, β, fun j ↦ ofFn _ (c ⟨j, ·⟩), fun j ↦
    ofFn_natDegree_lt (Multiset.count_pos.2 (mem j)) _,
    eq_expPolySum_of_mulVec_eq (factors ▸ solves) starts⟩

/-! ### A common root of the coefficients -/

/-- Let `v` be an integer sequence with `v n = (n - m) w n` for all `n`, where `w` solves a monic
recurrence of order `d` with algebraic integers as coefficients. Then `n - m` divides `d! · v n` for
all `n ≥ d` other than `m`. -/
theorem sub_dvd_factorial_mul {v : ℕ → ℤ} {m n : ℕ} (monic : g.Monic)
    (coefficient : ∀ i, IsIntegral ℤ (g.coeff i)) (solves : aeval leftShift g w = 0)
    (v_eq : ∀ n, v n = (n - m) * w n) (le : g.natDegree ≤ n) (ne : n ≠ m) :
    (n - m : ℤ) ∣ g.natDegree.factorial * v n := by
  -- The recurrence expresses `w n` by the `d` terms from the index `r = n - d` on. The product `c`
  -- of their denominators clears them, so `c · w n` is an algebraic integer.
  set d := g.natDegree
  obtain ⟨r, n_eq⟩ := Nat.exists_eq_add_of_le' le
  let c : ℤ := ∏ i ∈ .range d, (m - (r + i) : ℤ)
  have integral : IsIntegral ℤ (c * w n) := by
    rw [n_eq, apply_add_natDegree monic solves, mul_neg, Finset.mul_sum]
    refine .neg (.sum _ fun i hi ↦ ?_)
    obtain ⟨q, hq⟩ : (m - (r + i) : ℤ) ∣ c := Finset.dvd_prod_of_mem _ hi
    convert (coefficient i).mul (isIntegral_intCast (-q * v (r + i))) using 1
    push_cast [hq, v_eq]
    ring
  -- It is rational, hence an integer. So `n - m` divides `c · v n`.
  obtain ⟨z, hz⟩ : c * w n ∈ Set.range Int.cast :=
    integral.mem_range_ratCast_iff.1 ⟨c * (v n / (n - m)), by simp [v_eq, sub_eq_zero, ne]⟩
  have dvd : (n - m : ℤ) ∣ c * v n :=
    ⟨z, Int.cast_injective (α := ℂ) (by simp [hz, v_eq, mul_left_comm])⟩
  -- Modulo `n - m` the factors of `c` are `d, d - 1, …, 1`, with product `d!`.
  have congruent : c ≡ ∏ i ∈ .range d, (d - i : ℤ) [ZMOD n - m] :=
    .prod fun i _ ↦ Int.modEq_iff_dvd.2 (dvd_of_eq (by omega))
  rw [Finset.prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    at congruent
  exact (congruent.mul_right _).dvd_iff.1 dvd

/-- Let the integer sequence `v` be a power sum of order at most `k` with coefficients `Qⱼ` and with
algebraic integers as roots, and let `|v n| ≤ B` for `n < 2 k`. If all `Qⱼ` vanish at a natural
number `m ≥ k! B + 2 k`, then `v n = 0` for all `n ≥ k`. -/
theorem powerSum_eq_zero_of_large_common_root {k m B n : ℕ} {v : ℕ → ℤ}
    (order_le : ∑ j, ((Q j).natDegree + 1) ≤ k) (integral : ∀ j, IsIntegral ℤ (β j))
    (eq_sum : ∀ n, v n = expPolySum β Q n) (root : ∀ j, (Q j).IsRoot m)
    (bound : ∀ n < 2 * k, (v n).natAbs ≤ B) (large : k.factorial * B + 2 * k ≤ m)
    (hn : k ≤ n) : v n = 0 := by
  -- The quotients `w n = v n / (n - m)` form a power sum with the same roots.
  let P (j) := Q j /ₘ (X - C (m : ℂ))
  have hP (j) : (X - C (m : ℂ)) * P j = Q j := mul_divByMonic_eq_iff_isRoot.2 (root j)
  let w := expPolySum β P
  have v_eq (n : ℕ) : v n = (n - m) * w n := by
    simp [w, eq_sum, expPolySum, ← hP, Finset.mul_sum, mul_assoc]
  -- They solve a recurrence `g` of order at most `k` with algebraic integers as coefficients.
  let g := ∏ j, (X - C (β j)) ^ ((Q j).natDegree + 1)
  have monic : g.Monic := monic_prod_X_sub_C_pow
  have degree_le : g.natDegree ≤ k := natDegree_prod_X_sub_C_pow.trans_le order_le
  have solves : aeval leftShift g w = 0 :=
    aeval_shift_expPolySum_eq_zero fun j ↦ by
      grw [degree_divByMonic_le, degree_le_natDegree]
      exact mod_cast lt_add_one _
  have coefficient : ∀ i, IsIntegral ℤ (g.coeff i) :=
    isIntegral_coeff_of_factors g (by simp [monic.leadingCoeff, isIntegral_one])
      (IsAlgClosed.splits g)
      (by simp +contextual [g, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, integral])
  -- For the `deg g ≤ k` indices `n` from `k` on, `(deg g)! · v n` is a multiple of `m - n` that is
  -- smaller than `m - n`. So it is zero.
  have initial (n) (le : k ≤ n) (lt : n < g.natDegree + k) : w n = 0 := by
    have ne : n ≠ m := by omega
    have small : (g.natDegree.factorial * v n).natAbs ≤ k.factorial * B := by
      grw [Int.natAbs_mul, Int.natAbs_natCast, degree_le, bound n (by omega)]
    have zero : g.natDegree.factorial * v n = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (sub_dvd_factorial_mul monic coefficient solves v_eq (by omega) ne) (by omega)
    simpa [Nat.factorial_ne_zero, v_eq, sub_eq_zero, ne] using congr(($zero : ℂ))
  -- By the recurrence all later terms vanish too.
  have zero : w n = 0 := eq_zero_of_consecutive monic solves initial hn
  simpa [zero] using v_eq n

end Recurrence

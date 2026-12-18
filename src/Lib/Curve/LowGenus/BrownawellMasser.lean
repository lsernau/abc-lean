import Lib.Curve.VectorField.Basic
import Lib.Derivation.Wronskian
import Lib.LinearAlgebra.Determinant.Bounds

/-!
# Powers of functions on curves of genus at most one are independent

This file shows that high powers of functions on a curve of genus at most one satisfy no linear
relation, unless two of the functions are proportional. Let `K/k` be a function field of genus at
most one, with `k` algebraically closed of characteristic zero. If no two of `x₀, …, xₙ ≠ 0` are
proportional and `N ≥ n²`, then `x₀ ^ N, …, xₙ ^ N` are linearly independent over `k`
(`linearIndependent_pow`).

The curve has a nonzero derivation `D` without poles. Suppose that the powers are dependent; by
induction any `n` of them are independent. These span the same space, so up to a constant they have
the same Wronskian `W ≠ 0` for `D`. The quotient `W / (x₀ ⋯ xₙ) ^ (N + 1 - n)` is homogeneous of the
negative degree `n² - 1 - N` in the `xᵢ`, and its product with a monomial of the opposite degree has
no pole. This makes all ratios of the `xᵢ` constant. The result is used in
`New.Corollaries.FourTerm.Main` to find the curves of genus at most one on a Fermat surface.

Reference: Brownawell, Masser, Vanishing sums in function fields, 1986; for the bound `n²`, J. T.-Y.
Wang, A note on Wronskians and the ABC theorem in function fields of prime characteristic, 1998,
Theorem 2.
-/

open Set

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n N d : ℕ}

/-- If the `n` functions `ψ j` are combinations of the `n` functions `φ i` with constant
coefficients, then their Wronskian is a constant multiple of that of the `φ i`. -/
theorem Derivation.exists_iterateWronskian_eq_smul (D : Derivation k K K) {φ ψ : Fin n → K}
    (mem : ∀ j, ψ j ∈ Submodule.span k (range φ)) :
    ∃ c : k, D.iterateWronskian ψ = c • D.iterateWronskian φ := by
  -- The derivatives are the same combinations. The constant is the determinant of the coefficients.
  choose a eq using fun j ↦ (Submodule.mem_span_range_iff_exists_fun k).1 (mem j)
  have derivatives : (.of fun i : Fin n ↦ fun j ↦ D^[i] (ψ j)) =
      .of (fun i : Fin n ↦ fun j ↦ D^[i] (φ j)) * (algebraMap k K).mapMatrix (.of (flip a)) := by
    ext i j
    simpa [pow_apply_eq_iterate, Matrix.mul_apply, mul_comm, ← Algebra.smul_def] using!
      congr((D.toLinearMap ^ i.1) $(eq j)).symm
  exact ⟨_, by rw [iterateWronskian, derivatives, Matrix.det_mul, ← RingHom.map_det, mul_comm,
    Algebra.smul_def, iterateWronskian]⟩

namespace Derivation

variable {D : Derivation k K K} {O : ValuationSubring K} (stable : MapsTo D O O)
include stable

/-- Let the derivation `D` map the ring `O` to itself, and let `x` lie in `O`. If `d + i ≤ N`, then
the `i`-th derivative of `x ^ N` is divisible by `x ^ d` in `O`. -/
theorem exists_iterate_pow_eq {x : K} (hx : x ∈ O) {i : ℕ} (le : d + i ≤ N) :
    ∃ b ∈ O, D^[i] (x ^ N) = x ^ d * b := by
  induction i generalizing d with
  | zero => exact ⟨_, pow_mem hx _, (pow_mul_pow_sub x le).symm⟩
  | succ i ih =>
    obtain ⟨b, hb, eq⟩ : ∃ b ∈ O, D^[i] (x ^ N) = x ^ (d + 1) * b := ih (by omega)
    refine ⟨x * D b + (d + 1) * D x * b,
      by apply_rules [add_mem, mul_mem, natCast_mem, one_mem, stable hb, stable hx], ?_⟩
    simp [Function.iterate_succ_apply', eq, -Function.iterate_succ]
    ring

/-- Let `D` map `O` to itself, let the `n` functions `y j` lie in `O`, and let `n + d ≤ N + 1`.
Then the Wronskian of the `y j ^ N` is divisible by `(∏ y j) ^ d` in `O`. -/
theorem exists_iterateWronskian_pow_eq {y : Fin n → K} (hy : ∀ j, y j ∈ O) (hd : n + d ≤ N + 1) :
    ∃ b ∈ O, D.iterateWronskian (y · ^ N) = (∏ j, y j) ^ d * b := by
  -- The column `j` holds derivatives of order below `n`, so it is divisible by `y j ^ d`.
  have column (i j : Fin n) : ∃ b ∈ O, D^[i] (y j ^ N) = y j ^ d * b :=
    exists_iterate_pow_eq stable (hy j) (by omega)
  choose B mem eq using column
  refine ⟨(Matrix.of B).det, Matrix.det_mem_of_forall_mem mem, ?_⟩
  rw [← Finset.prod_pow, ← Matrix.det_mul_row]
  exact congrArg _ (Matrix.ext eq)

end Derivation

namespace Curve

variable {x : Fin (n + 1) → K}

/-- **The local bound of Brownawell–Masser.** Let `D` have no pole at `P`, let the `xᵢ` be nonzero,
and let `W` be a constant multiple of the Wronskian of any `n` of `x₀ ^ N, …, xₙ ^ N`. Put
`d = N + 1 - n` and `e = N - n² ≥ 0`. Then `W / (x₀ ⋯ xₙ) ^ d * x₀ ^ e * xⱼ`, which is homogeneous
of degree zero in the `xᵢ`, is regular at `P`. -/
theorem Place.div_prod_pow_mul_mem_ring (P : Place k K) {D : Derivation k K K}
    (stable : MapsTo D P.ring P.ring) (hx : ∀ o, x o ≠ 0) {W : K}
    (hW : ∀ m : Fin (n + 1), ∃ c : k, W = c • D.iterateWronskian fun i ↦ x (m.succAbove i) ^ N)
    (hd : N + 1 = n + d) {e : ℕ} (he : N = n ^ 2 + e) (j) :
    W / (∏ o, x o) ^ d * x 0 ^ e * x j ∈ P.ring := by
  -- Write `x = g y` for the largest base `g = x m`, and leave this base out of the Wronskian.
  obtain ⟨m, largest⟩ := Finite.exists_max fun o ↦ P.ring.valuation (x o)
  obtain ⟨g, y, rfl, integral, one⟩ : ∃ g y, x = (g * y ·) ∧ (∀ o, y o ∈ P.ring) ∧ y m = 1 :=
    ⟨x m, (x · / x m), by simp [mul_div_cancel₀ _ (hx m)],
      (P.ring.div_mem_of_valuation_le <| largest ·), div_self (hx m)⟩
  obtain ⟨c, rfl⟩ := hW m
  obtain ⟨b, b_mem, divisible⟩ : ∃ b ∈ P.ring,
      D.iterateWronskian (fun i ↦ y (m.succAbove i) ^ N) = (∏ i, y (m.succAbove i)) ^ d * b :=
    D.exists_iterateWronskian_pow_eq stable (integral <| m.succAbove ·) hd.ge
  have mem : algebraMap k K c * b * y 0 ^ e * y j ∈ P.ring := by
    apply_rules [mul_mem, pow_mem, P.algebraMap_mem_ring]
  -- The Wronskian and the product are homogeneous, of the degrees `N n` and `n + 1`. So the powers
  -- of `g` cancel.
  have exponent : (n + 1) * d = N * n + e + 1 := by nlinarith
  have prod_ne : ∏ i, y (m.succAbove i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ ↦ right_ne_zero_of_mul (hx _)
  convert mem using 1
  simp only [mul_pow, D.iterateWronskian_mul, divisible, Finset.prod_mul_distrib, Fin.prod_const,
    m.prod_univ_succAbove y, one, ← pow_mul, exponent, Algebra.smul_def]
  field [left_ne_zero_of_mul (hx m)]

variable [IsAlgClosed k] [IsFunctionField k K]

/-- **Independence of powers**, by the method of Brownawell–Masser. On a curve of genus at most one
over an algebraically closed field of characteristic zero, let `x₀, …, xₙ` be nonzero functions of
which no two are proportional. If `N ≥ n²`, then `x₀ ^ N, …, xₙ ^ N` are linearly independent over
the constants. -/
theorem linearIndependent_pow [CharZero k] (genus_le : genus k K ≤ 1) (hN : n ^ 2 ≤ N)
    (hx : ∀ i, x i ≠ 0) (not_multiple : Pairwise fun i j ↦ ∀ a : k, a • x j ≠ x i) :
    LinearIndependent k fun i ↦ x i ^ N := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
  -- By induction any `n + 1` of the powers are independent. So the Wronskian `W` of the last ones
  -- is not zero. If all are dependent, any `n + 1` span, so `W` is a constant multiple of
  -- their Wronskian.
  obtain ⟨D, ne, regular⟩ := exists_regular_derivation_of_genus_le_one genus_le
  have fewer (m : Fin (n + 2)) : LinearIndependent k fun i ↦ x (m.succAbove i) ^ N :=
    ih (hN.trans' (by gcongr; omega)) (fun _ ↦ hx _)
      (not_multiple.comp_of_injective m.succAbove_right_injective)
  let W := D.iterateWronskian fun i ↦ x i.succ ^ N
  have W_ne : W ≠ 0 :=
    Derivation.iterateWronskian_ne_zero (fun _ ↦ mem_range_of_derivation_eq_zero ne) (fewer 0)
  by_contra dependent
  have spans (m : Fin (n + 2)) :
      ∀ j, x j ^ N ∈ Submodule.span k (range fun i ↦ x (m.succAbove i) ^ N) :=
    m.forall_iff_succAbove.2 ⟨by simpa [linearIndependent_iff_succAbove m, fewer m] using dependent,
      fun i ↦ Submodule.subset_span ⟨i, rfl⟩⟩
  -- Divide `W` by the power `d` of `∏ xᵢ` that the local bound allows, and make the degree `-1` by
  -- a power of `x 0`. For this function `c ≠ 0` no `c xᵢ` has a pole, so all are constant.
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ N + 1 by nlinarith)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hN
  let c := W / (∏ o, x o) ^ d * x 0 ^ e
  have c_ne : c ≠ 0 := by simp [c, W_ne, Finset.prod_eq_zero_iff, hx]
  have constant (i) : ∃ a, algebraMap k K a = c * x i :=
    exists_algebraMap_eq_of_valuation_le_one fun P ↦ P.div_prod_pow_mul_mem_ring (regular P) hx
      (fun m ↦ D.exists_iterateWronskian_eq_smul fun _ ↦ spans m _) hd he i
  choose a ha using constant
  refine not_multiple zero_ne_one (a 0 / a 1) ?_
  rw [Algebra.smul_def, map_div₀, ha, ha]
  field_simp [hx 1]

end Curve

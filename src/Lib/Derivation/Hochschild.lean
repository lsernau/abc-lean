import Lib.Derivation.Wronskian

/-!
# Powers of a derivation in characteristic `p`

This file computes the iterate `D^[p - 1]` of a derivation `D` of a commutative ring of prime
characteristic `p` on the elements `z ^ i * D z`, `i ≤ p - 1`. The iterate `D^[p]` is again a
derivation. For `i < p - 1` the element `z ^ i * D z` is a derivative, and so is mapped to
`z ^ i * D^[p] z` (`iterate_pow_mul`).

The main result is Hochschild's formula for the remaining exponent (`iterate_pow_pred_mul`):
`D^[p - 1] (z ^ (p - 1) * D z) = z ^ (p - 1) * D^[p] z - (D z) ^ p`. The difference of the first two
terms does not change when a constant indeterminate `X` is added to `z`; one puts `X = -z` and uses
Wilson's theorem. Let `f = ∑ a_α^p z^α`, with exponents less than `p`, and let `c` be its
coefficient of `zⱼ^(p-1)`. It follows that `D^[p - 1] (f * D zⱼ) = f * D^[p] zⱼ - (D zⱼ) ^ p * c` if
`D` kills all `zᵢ` but `zⱼ` (`iterate_mul_of_eq_sum`). This is applied to the Cartier operator in
`Lib.Cartier.Operator`, `Lib.Cartier.Degree` and `Lib.Curve.Differential.Cartier`.

Reference: Hochschild, Simple algebras with purely inseparable splitting fields of exponent 1,
Trans. AMS 1955; Matsumura, Commutative Ring Theory, 1986, Thm 25.5 (the form for `(a D) ^ p`).
-/

open Polynomial

namespace Derivation

variable {k F : Type*} [CommRing k] [CommRing F] [Algebra k F] (D : Derivation k F F) (z : F)

/-- The iterates of a derivation commute with multiplication by a constant. -/
theorem iterate_mul_of_eq_zero {c : F} (hc : D c = 0) (n : ℕ) : D^[n] (c * z) = c * D^[n] z :=
  Function.Commute.iterate_left (g := (c * ·)) (fun f ↦ by simp [hc]) n z

/-- The `n`-th derivative of `u ^ n * h` is congruent to `n! * (D u) ^ n * h` modulo `u`. -/
theorem dvd_iterate_pow_mul_sub (u : F) (n : ℕ) (h : F) :
    u ∣ D^[n] (u ^ n * h) - n.factorial * D u ^ n * h := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have step : D (u ^ (n + 1) * h) = u ^ n * ((n + 1) * D u * h + u * D h) := by
      simp
      ring
    convert (ih ((n + 1) * D u * h + u * D h)).add
      (dvd_mul_right u (n.factorial * D u ^ n * D h)) using 1
    rw [Function.iterate_succ_apply, step, Nat.factorial_succ]
    push_cast
    ring

variable {p : ℕ} [prime : Fact p.Prime]

/-- If `D z` is constant, as for `D = d/dz`, then `D^[p] z = 0`. -/
theorem iterate_char_eq_zero (constant : D (D z) = 0) : D^[p] z = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' prime.out.two_le
  simp [constant]

variable [CharP F p]

/-- In prime characteristic `p` the `p`-th iterate of a derivation is a derivation, as `p` divides
the middle terms in Leibniz's rule. -/
theorem exists_coe_eq_iterate : ∃ E : Derivation k F F, E = D^[p] := by
  have coe_eq : ⇑(D.toLinearMap ^ p) = D^[p] := FunLike.coe_pow_eq_iterate ..
  refine ⟨.mk' (D.toLinearMap ^ p) fun y z ↦ ?_, coe_eq⟩
  rw [coe_eq, D.iterate_apply_mul, Finset.sum_eq_add 0 p prime.out.pos.ne ?_ (by simp) (by simp)]
  · simp [mul_comm, add_comm]
  · intro i mem ne
    simp [(CharP.cast_eq_zero_iff F p _).2 (prime.out.dvd_choose_self ne.1 (by grind))]

/-- In characteristic `p` the `(p - 1)`-st derivative of `u ^ (p - 1) * D u * g` is congruent to
`-(D u) ^ p * g` modulo `u`, by Wilson's theorem. -/
theorem dvd_iterate_pow_pred_mul_add (u g : F) :
    u ∣ D^[p - 1] (u ^ (p - 1) * (D u * g)) + D u ^ p * g := by
  have wilson : ((p - 1).factorial : F) = -1 := by
    rw [← _root_.map_natCast (ZMod.castHom dvd_rfl F), ZMod.wilsons_lemma, map_neg, map_one]
  rw [← pow_sub_one_mul prime.out.ne_zero (D u), mul_assoc]
  simpa [wilson] using D.dvd_iterate_pow_mul_sub u (p - 1) (D u * g)

/-- In characteristic `p`, for `i < p - 1`, the iterate `D^[p - 1]` maps `z ^ i * D z` to
`z ^ i * D^[p] z`. -/
theorem iterate_pow_mul {i : ℕ} (lt : i < p - 1) : D^[p - 1] (z ^ i * D z) = z ^ i * D^[p] z := by
  -- Both sides times the unit `i + 1` are the `p`-th derivative of `z ^ (i + 1)`.
  obtain ⟨E, eq⟩ := D.exists_coe_eq_iterate (p := p)
  have unit : IsUnit ((i + 1 : ℕ) : F) :=
    (CharP.isUnit_natCast_iff prime.out).2 (Nat.not_dvd_of_pos_of_lt i.succ_pos (by omega))
  refine unit.mul_left_cancel ?_
  calc _ = D^[p - 1] (D (z ^ (i + 1))) := by simp [← D.iterate_mul_of_eq_zero]
    _ = E (z ^ (i + 1)) := eq ▸ congrFun (Function.iterate_pred_comp_of_pos D prime.out.pos) _
    _ = _ := by simp [← eq]

/-- **Hochschild's formula**, in the form for `z ^ (p - 1) * D z` and not the usual one for
`(a D) ^ p`. In characteristic `p` the iterate `D^[p - 1]` maps `z ^ (p - 1) * D z` to
`z ^ (p - 1) * D^[p] z - (D z) ^ p`. -/
theorem iterate_pow_pred_mul : D^[p - 1] (z ^ (p - 1) * D z) = z ^ (p - 1) * D^[p] z - D z ^ p := by
  -- Let `D'` act on the coefficients of polynomials, and replace `z` by `u = X + z`.
  let D' : Derivation k F[X] F[X] := D.onCoeffs
  have coeff_iterate (q i n) : (D'^[n] q).coeff i = D^[n] (q.coeff i) :=
    Function.Semiconj.iterate_right (f := fun q : F[X] ↦ q.coeff i) (fun _ ↦ rfl) n q
  let u := X + C z
  have coeff_pow (i) : (u ^ (p - 1)).coeff i = (p - 1).choose i * z ^ (p - 1 - i) := by
    rw [coeff_X_add_C_pow, mul_comm]
  -- This adds only lower powers of `z`. So the difference `e` of the first two terms remains the
  -- same.
  let e := D^[p - 1] (z ^ (p - 1) * D z) - z ^ (p - 1) * D^[p] z
  have same : D'^[p - 1] (u ^ (p - 1) * C (D z)) = u ^ (p - 1) * C (D^[p] z) + C e := by
    ext i
    rw [coeff_iterate, coeff_add, coeff_mul_C, coeff_mul_C, coeff_pow, mul_assoc,
      D.iterate_mul_of_eq_zero _ (by simp)]
    obtain _ | i := i
    · simp [e, -map_sub]
    · rw [D.iterate_pow_mul z (by grind [prime.out.two_le]), coeff_C_succ, add_zero, mul_assoc]
  -- Put `X = -z`.
  have dvd : u ∣ u ^ (p - 1) * C (D^[p] z) + C e + C (D z) ^ p := by
    simpa [same, show D' u = C (D z) by simp [u, D']] using
      D'.dvd_iterate_pow_pred_mul_add (p := p) u 1
  have value : 0 = e + D z ^ p := by
    simpa [u, zero_pow (Nat.sub_ne_zero_of_lt prime.out.one_lt), eq_comm (b := (0 : F))] using
      map_dvd (evalRingHom (-z)) dvd
  linear_combination -value

/-- **Hochschild's formula for a sum of monomials.** Let `f = ∑ a_α^p z^α`, with exponents less than
`p`, and let `D` kill all `zᵢ` but `zⱼ`. Then `D^(p-1) (f D zⱼ) = f D^p zⱼ - (D zⱼ)^p c`, where `c`
is the coefficient of `zⱼ^(p-1)` in the sum. Here `F` has prime characteristic `p`. -/
theorem iterate_mul_of_eq_sum {σ : Type*} [Fintype σ] [DecidableEq σ] {z : σ → F} {j : σ}
    (kills : ∀ i ≠ j, D (z i) = 0) {a : (σ → Fin p) → F} {f : F}
    (expansion : f = ∑ α, a α ^ p * ∏ i, z i ^ (α i : ℕ)) :
    D^[p - 1] (f * D (z j)) = f * D^[p] (z j) -
      D (z j) ^ p * ∑ α with (α j : ℕ) + 1 = p, a α ^ p * ∏ i ∈ {j}ᶜ, z i ^ (α i : ℕ) := by
  -- Each term is a constant `c` times a power of `zⱼ`.
  let c (α : σ → Fin p) := a α ^ p * ∏ i ∈ {j}ᶜ, z i ^ (α i : ℕ)
  have constant (α) : D (c α) = 0 := by
    simp +contextual [c, leibniz_finsetProd, kills, Finset.sum_eq_zero]
  replace expansion : f = ∑ α, c α * z j ^ (α j : ℕ) := by
    simp only [expansion, c, mul_assoc, Fintype.prod_eq_prod_compl_mul j]
  have term (α : σ → Fin p) : D^[p - 1] (c α * z j ^ (α j : ℕ) * D (z j)) =
      c α * z j ^ (α j : ℕ) * D^[p] (z j) - D (z j) ^ p * if (α j : ℕ) + 1 = p then c α else 0 := by
    rw [mul_assoc, D.iterate_mul_of_eq_zero _ (constant α)]
    split_ifs with top
    · rw [Nat.eq_sub_of_add_eq top, iterate_pow_pred_mul]
      ring
    · rw [D.iterate_pow_mul _ (by omega)]
      ring
  have additive (g : (σ → Fin p) → F) : D^[p - 1] (∑ α, g α) = ∑ α, D^[p - 1] (g α) := by
    simpa only [pow_apply_eq_iterate, coeFn_coe] using map_sum (D.toLinearMap ^ (p - 1)) g .univ
  rw [Finset.sum_filter, expansion, Finset.sum_mul, additive]
  simp only [term, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, c]

end Derivation

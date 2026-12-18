import Theorems.Bridge.Thue

/-!
# Thue's theorem

Let `f` be an integer polynomial of degree `d ≥ 3` that is irreducible over `ℚ`, and
`F (x, y) = y ^ d f (x / y)` its binary form. The equation `F (x, y) = m` has finitely many integer
solutions. A large solution would make `x / y` too good an approximation to a root of `f`,
against Roth's theorem.
-/

open Polynomial

namespace Theorems

/-- **Thue's theorem** (1909). Let `F (x, y) = y ^ d f (x / y)` be an integer binary form of degree
`d ≥ 3` that is irreducible over `ℚ` (every such form is the homogenization of `f = F (X, 1)`).
For every integer `m`, the equation `F (x, y) = m` has finitely many integer solutions. No bound
on the solutions is stated, and reducible forms are not covered. -/
theorem thue {f : ℤ[X]} (three_le : 3 ≤ f.natDegree)
    (irreducible : Irreducible (f.map (Int.castRingHom ℚ))) (m : ℤ) :
    {(x, y) : ℤ × ℤ | MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = m}.Finite := by
  -- By Roth's theorem `|F (x, y)| > |m|` for all but finitely many `y`, whatever `x` is. For each
  -- `y`, the form is a nonconstant polynomial in `x`, namely `f.scaleRoots y`.
  have form (x y : ℤ) :
      MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = (f.scaleRoots y).eval x := by
    simp [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype, eval_eq_sum_range, mul_assoc, mul_comm (x ^ _)]
  have no_solution : ∀ᶠ y : ℤ in Filter.cofinite, ∀ x, (f.scaleRoots y).eval x ≠ m := by
    have degree_eq := natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int f
    filter_upwards [Bridge.eventually_lt_pow_mul_norm_aeval_div (by omega) irreducible
      |(m : ℝ)|, Filter.eventually_cofinite_ne 0] with y large hy x solution
    have value : (m : ℂ) = y ^ f.natDegree * aeval (x / y : ℂ) f := by
      simpa [mul_div_cancel₀, hy, solution, aeval_def] using
        scaleRoots_eval₂_mul (p := f) (Int.castRingHom ℂ) (x / y) y
    refine (large x).ne ?_
    rw [degree_eq, ← algebraMap_int_eq, aeval_map_algebraMap]
    simpa using congrArg norm value
  have finite_fiber (y : ℤ) : {x | (f.scaleRoots y).eval x = m}.Finite := by
    have ne_const : f.scaleRoots y - C m ≠ 0 :=
      ne_zero_of_natDegree_gt (n := 2) (by rwa [natDegree_sub_C, natDegree_scaleRoots])
    simpa [sub_eq_zero] using finite_setOfPred_isRoot ne_const
  simp only [form]
  refine ((Filter.eventually_cofinite.mp no_solution).biUnion fun y _ ↦
    (finite_fiber y).image (·, y)).subset ?_
  rintro ⟨x, y⟩ solution
  exact Set.mem_biUnion (x := y) (fun none ↦ none x solution) ⟨x, solution, rfl⟩

end Theorems

import Lib.Curve.PlaneModel.Genus
import New.Corollaries.Mordell.PlaneCurve

/-!
# Effective Mordell for smooth plane curves and superelliptic curves

Let `F` be a number field of degree `d`. Smooth projective plane curves of degree at least four,
and the curves `y ^ N = f(x)` with `f` squarefree and `(N - 1) deg f > 2 N`, have genus at least
two (`Lib.Curve.PlaneModel.Genus`). So `absLogHeight₁_le_of_two_le_genus` bounds the heights of
their `F`-points by `n ^ (2 · 10⁸) (H + log |disc F| / d) + (n (1 + log d)) ^ 10 ^ 15`, where `n` is
`15` times the degree of the equation and `H` bounds the heights of its coefficients
(`absLogHeight₁_div_le_of_smooth`, `absLogHeight₁_le_of_superelliptic`). `Theorems.Mordell` reads
both.
-/

open NumberField Module Real Curve

namespace PlaneModel

variable {F : Type} [Field F] [NumberField F] {N δ : ℕ} {H : ℝ}

open MvPolynomial in
/-- **Effective Mordell for smooth plane curves.** Let `G` be a ternary form of degree `N ≥ 4` over
`F`, with coefficients of height at most `H`, such that the curve `G = 0` has no singular point over
the algebraic closure. The ratios of the coordinates of an `F`-point have height at most
`(15 N) ^ (2 · 10⁸) (H + log |disc F| / d) + (15 N (1 + log d)) ^ 10 ^ 15`. -/
theorem absLogHeight₁_div_le_of_smooth {G : MvPolynomial (Fin 3) F}
    (homogeneous : G.IsHomogeneous N) (hN : 4 ≤ N)
    (smooth : ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 →
      ∃ l, aeval P (pderiv l G) ≠ 0)
    (height_le : ∀ e, absLogHeight₁ (G.coeff e) ≤ H) {P : Fin 3 → F} (hP : eval P G = 0)
    {i : Fin 3} (hi : P i ≠ 0) (j : Fin 3) :
    absLogHeight₁ (P j / P i) ≤ (15 * N) ^ (2 * 10 ^ 8) * (H + log (rootDiscr F)) +
      (15 * N * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by
  -- By Euler's identity `∑ l, X l * pderiv l G = N • G`, the partial derivatives have no common
  -- zero off the curve either.
  have pderiv_ne_zero (p : Fin 3 → AlgebraicClosure F) (hp : p ≠ 0) :
      ∃ l, aeval p (pderiv l G) ≠ 0 := by
    by_contra! pderiv_eq_zero
    have on_curve : aeval p G = 0 := by
      have euler := congrArg (aeval p) homogeneous.sum_X_mul_pderiv
      simpa [pderiv_eq_zero, show N ≠ 0 by omega] using euler
    simpa [pderiv_eq_zero] using smooth p hp on_curve
  -- Number the variables so that `i` becomes `none`, and set this variable to one. This gives the
  -- equation `A` of the curve in the chart `P i ≠ 0`.
  let e := finSuccEquiv' i
  let A := dehomogenize (G.rename e)
  have form : (G.rename e).IsHomogeneous N := homogeneous.rename_isHomogeneous
  -- The renamed form is still smooth, so the curve has genus at least two.
  have smooth' (p : Option (Fin 2) → AlgebraicClosure F) (hp : p ≠ 0) :
      ∃ l, eval p (pderiv l ((G.rename e).map (algebraMap F _))) ≠ 0 := by
    obtain ⟨l, hl⟩ := pderiv_ne_zero (p ∘ e) (e.surjective.injective_comp_right.ne hp)
    refine ⟨e l, ?_⟩
    rwa [map_rename, pderiv_rename e.injective, eval_rename, pderiv_map, eval_map, ← aeval_def]
  obtain ⟨Ω, _, _, x, y, model, genus⟩ := exists_isPlaneModel_of_smooth (form.map _) hN smooth'
  replace model : IsPlaneModel (A.map (algebraMap F (AlgebraicClosure F))) x y := by
    rwa [← map_dehomogenize] at model
  -- Each coefficient of `A` is one of `G`: complete `μ` to a monomial `ν` of degree `N`.
  have chart_height_le (μ : Fin 2 →₀ ℕ) : absLogHeight₁ (A.coeff μ) ≤ H := by
    obtain ⟨ν, hν⟩ := Finsupp.mapDomain_surjective e.surjective (μ.optionElim (N - μ.degree))
    rw [form.coeff_dehomogenize, ← hν, coeff_rename_mapDomain _ e.injective]
    exact height_le ν
  have on_curve : eval (fun l ↦ P (i.succAbove l) / P i) A = 0 := by
    simpa [A, e, eval_rename, Function.comp_assoc, hP] using
      form.aeval_div_dehomogenize (y := P ∘ e.symm) (by simpa [e])
  have bound := absLogHeight₁_le_of_two_le_genus model form.totalDegree_dehomogenize_le
    chart_height_le genus on_curve
  obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove j
  · -- For `j = i` the ratio is `1`, of height zero.
    rw [div_self hi, absLogHeight₁_one]
    exact (absLogHeight₁_nonneg _).trans (bound 0)
  · exact bound j

open Polynomial Bivariate in
/-- **Effective Mordell for superelliptic curves.** Let `f ∈ F[X]` be squarefree, with coefficients
of height at most `H`, let `(N - 1) deg f > 2 N`, and let `δ` be at least `N` and `deg f`. The
coordinates of an `F`-point of `y ^ N = f(x)` have height at most
`(15 δ) ^ (2 · 10⁸) (H + log |disc F| / d) + (15 δ (1 + log d)) ^ 10 ^ 15`. -/
theorem absLogHeight₁_le_of_superelliptic {f : F[X]} (squarefree : Squarefree f)
    (large : 2 * N < (N - 1) * f.natDegree) (N_le : N ≤ δ) (natDegree_le : f.natDegree ≤ δ)
    (height_le : ∀ n, absLogHeight₁ (f.coeff n) ≤ H) {x y : F} (hxy : y ^ N = f.eval x)
    (j : Fin 2) :
    absLogHeight₁ (![x, y] j) ≤ (15 * δ) ^ (2 * 10 ^ 8) * (H + log (rootDiscr F)) +
      (15 * δ * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by
  -- Apply the bound in genus at least two to the plane curve `G = Y ^ N - f(X)`.
  let i := algebraMap F (AlgebraicClosure F)
  let G := equivMvPolynomial F (X ^ N - C f)
  obtain ⟨Ω, _, _, s, t, model, genus⟩ := exists_superelliptic_two_le_genus (f := f.map i)
    (PerfectField.separable_iff_squarefree.2 squarefree).map (N := N) (by simpa using large)
  have map_eq : G.map i = equivMvPolynomial _ (X ^ N - C (f.map i)) :=
    (equivMvPolynomial_map ..).symm.trans (by simp)
  replace model : IsPlaneModel (G.map i) s t := by rwa [map_eq]
  -- The terms of `G` are `Y ^ N` and those of `-f`; they are distinct since `N ≠ 0`.
  have N_ne : N ≠ 0 := by
    rintro rfl
    simp at large
  have coeff_eq (e : Fin 2 →₀ ℕ) : G.coeff e =
      if e 1 = N ∧ e 0 = 0 then 1 else if e 1 = 0 then -f.coeff (e 0) else 0 := by
    simp only [G, coeff_equivMvPolynomial, coeff_sub, coeff_X_pow, coeff_C]
    grind [coeff_one, coeff_zero]
  -- So `G` has degree at most `δ`, and coefficients of height at most `H`.
  have degree_le : G.totalDegree ≤ δ :=
    MvPolynomial.totalDegree_le_iff_fin_two.2 fun e he ↦ by
      rw [MvPolynomial.mem_support_iff, coeff_eq] at he
      split_ifs at he
      · -- The term `Y ^ N`.
        omega
      · -- A term of `-f`.
        have : e 0 ≤ f.natDegree := le_natDegree_of_ne_zero (neg_ne_zero.1 he)
        omega
      · exact absurd rfl he
  have nonneg : 0 ≤ H := (absLogHeight₁_nonneg _).trans (height_le 0)
  have equation_height_le (e : Fin 2 →₀ ℕ) : absLogHeight₁ (G.coeff e) ≤ H := by
    rw [coeff_eq]
    split_ifs
    · rwa [absLogHeight₁_one]
    · exact (absLogHeight₁_neg _).trans_le (height_le _)
    · rwa [absLogHeight₁_zero]
  have on_curve : MvPolynomial.eval ![x, y] G = 0 :=
    (eval_equivMvPolynomial ..).trans (by simp [hxy, evalEval_C])
  exact absLogHeight₁_le_of_two_le_genus model degree_le equation_height_le genus on_curve j

end PlaneModel

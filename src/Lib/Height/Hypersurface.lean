import Lib.Combinatorics.CardBound
import Lib.Elimination.Arithmetic.CommonHypersurface

/-!
# Points on a hypersurface of small height

This file bounds the size of a set of rational numbers all of whose tuples satisfy polynomial
equations of bounded degree and height. A point `t` with coordinates in a number field `F` has a
*relation of bounded degree and height* (`HasBoundedHeightRelation`), for short a relation of degree
`D` and height `H`, if it is a zero of a nonzero polynomial of total degree at most `D` whose
coefficients have absolute logarithmic height at most `H`.

If every `k`-tuple from `U ⊆ ℚ` has a relation of degree `κ` and height `H`, where `k ≥ 1` and
`H ≥ 1`, then `U` has at most `exp (49 (κ + 1) ^ k H)` elements
(`cardLE_of_forall_hasBoundedHeightRelation`). Indeed Northcott's theorem bounds the number of such
polynomials, and their zeros cover the grid `U ^ k` only if `U` has at most `κ` times that many
elements. The count is used in `New.Corollaries.FieldCount.RigidPoints`.
-/

open MvPolynomial NumberField Real

namespace NumberField

variable {σ F : Type*} [Field F] [NumberField F]

/-- The point `t` has a *relation of bounded degree and height*, with the bounds `D` and `H`: it
lies on a hypersurface of degree at most `D` whose coefficients have height at most `H`. -/
def HasBoundedHeightRelation (D : ℕ) (H : ℝ) (t : σ → F) : Prop :=
  ∃ P : MvPolynomial σ F, P ≠ 0 ∧ P.totalDegree ≤ D ∧ (∀ a, absLogHeight₁ (P.coeff a) ≤ H) ∧
    eval t P = 0

theorem HasBoundedHeightRelation.mono {t : σ → F} {D D' : ℕ} {H H' : ℝ}
    (h : HasBoundedHeightRelation D H t) (hD : D ≤ D')
    (hH : H ≤ H') : HasBoundedHeightRelation D' H' t := by
  obtain ⟨P, ne_zero, degree_le, height_le, eval_eq⟩ := h
  exact ⟨P, ne_zero, degree_le.trans hD, fun a ↦ (height_le a).trans hH, eval_eq⟩

/-- If distinct monomials in `t` of degree at most `D`, with exponents `e i`, satisfy a nonzero
linear relation `c` of projective height at most `H`, then `t` has a relation of degree `D` and
height `H`. -/
theorem hasBoundedHeightRelation_of_dotProduct_eq_zero {ι : Type*} [Fintype ι] {e : ι → σ →₀ ℕ}
    (he : e.Injective) {D : ℕ} {H : ℝ} (degree_le : ∀ i, (e i).degree ≤ D) {t : σ → F} {c : ι → F}
    (hc : c ≠ 0) (height_le : absLogHeight c ≤ H)
    (relation : c ⬝ᵥ (fun i ↦ eval t (monomial (e i) 1)) = 0) : HasBoundedHeightRelation D H t := by
  -- Divide the relation by a nonzero coefficient; the ratios have height at most `H`.
  classical
  obtain ⟨j, hj : c j ≠ 0⟩ := Function.ne_iff.1 hc
  let P : MvPolynomial σ F := ∑ i, monomial (e i) (c i / c j)
  have coeff_eq (i) : P.coeff (e i) = c i / c j := by simp [P, coeff_monomial, he.eq_iff]
  refine ⟨P, fun P_eq ↦ by simpa [P_eq, hj] using coeff_eq j, totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_monomial_le ..).trans (degree_le i), fun a ↦ ?_, ?_⟩
  · grw [← height_le]
    obtain ⟨i, rfl⟩ | ne := em (∃ i, e i = a)
    · exact coeff_eq i ▸ absLogHeight₁_div_le_absLogHeight c i j
    · simp [P, coeff_monomial, not_exists.1 ne, absLogHeight_nonneg]
  · simpa [P, dotProduct, eval_monomial, div_mul_eq_mul_div, ← Finset.sum_div, hj] using relation

/-- A number with a relation `a t + b = 0` of degree one and height `H` has height at most `2 H`. -/
theorem HasBoundedHeightRelation.absLogHeight₁_le {H : ℝ} {t : F}
    (h : HasBoundedHeightRelation 1 H fun _ : Unit ↦ t) :
    absLogHeight₁ t ≤ 2 * H := by
  -- Substitute `X` for the variable: the relation becomes a polynomial `Q = a X + b`.
  obtain ⟨P, ne_zero, degree_le, height_le, root⟩ := h
  let Q := uniqueAlgEquiv F Unit P
  have coeff_le (n) : absLogHeight₁ (Q.coeff n) ≤ H := coeff_uniqueAlgEquiv F P n ▸ height_le _
  have Q_degree : Q.natDegree ≤ 1 :=
    aeval_natDegree_le P degree_le (fun _ ↦ .X) fun _ ↦ Polynomial.natDegree_X_le
  have Q_root : Q.IsRoot t := (eval₂_const_uniqueAlgEquiv ..).trans root
  grw [Q.absLogHeight₁_le_of_isRoot (EmbeddingLike.map_ne_zero_iff.2 ne_zero) Q_root Q_degree,
    affineAbsLogHeight_le_sum, coeff_le]
  simp [two_mul]

/-- If every `k`-tuple from a set `U` of rational numbers has a relation of degree `κ` and height
`H`, where `k ≥ 1` and `H ≥ 1`, then `U` is finite with at most `exp (49 (κ + 1) ^ k H)` elements.
-/
theorem cardLE_of_forall_hasBoundedHeightRelation {k κ : ℕ} {U : Set ℚ} {H : ℝ} (hk : k ≠ 0)
    (hH : 1 ≤ H) (relation : ∀ t : Fin k → ℚ, (∀ j, t j ∈ U) → HasBoundedHeightRelation κ H t) :
    U.CardLE (exp (49 * (κ + 1) ^ k * H)) := by
  -- By Northcott's theorem the relations lie in a set `S` of at most `exp (48 T H)` polynomials,
  -- where `T = (κ + 1) ^ k`. Their product vanishes on the grid `U ^ k`, so its degree bounds the
  -- size of `U`. A relation has degree at most `κ ≤ exp (T H)`.
  obtain ⟨S, card_S, mem_S⟩ := exists_finset_card_le_of_coeff_le ℚ (Fin k) κ (H := H) (by linarith)
  let relations := {P ∈ S | P ≠ 0 ∧ P.totalDegree ≤ κ}
  have product_ne : ∏ P ∈ relations, P ≠ 0 := by simp [Finset.prod_eq_zero_iff, relations]
  have product_le : (∏ P ∈ relations, P).totalDegree ≤ S.card * κ := by
    grw [totalDegree_finsetProd, Finset.sum_le_card_nsmul _ _ κ (by simp [relations]),
      Finset.card_filter_le, smul_eq_mul]
  have vanish (t : Fin k → ℚ) (ht : ∀ j, t j ∈ U) : eval t (∏ P ∈ relations, P) = 0 := by
    obtain ⟨P, ne_zero, degree_le, height_le, root⟩ := relation t ht
    have mem : P ∈ relations :=
      Finset.mem_filter.2 ⟨mem_S P degree_le height_le, ne_zero, degree_le⟩
    rw [map_prod, Finset.prod_eq_zero mem root]
  have card_U : U.CardLE (S.card * κ : ℕ) := by
    rw [Set.cardLE_natCast_iff]
    grw [encard_le_totalDegree_of_eval_eq_zero product_ne vanish, product_le]
  set T : ℝ := (κ + 1) ^ k
  have S_le : S.card ≤ exp (48 * T * H) := by
    grw [card_S, show H + 2 ≤ 3 * H by linarith]
    simp [T]
    linarith
  have κ_le : κ ≤ exp (T * H) := by
    grw [← add_one_le_exp, ← hH]
    linarith [show κ + 1 ≤ T from le_self_pow₀ (by simp) hk]
  refine card_U.mono subset_rfl ?_
  grw [Nat.cast_mul, S_le, κ_le, ← exp_add]
  exact exp_le_exp.2 (by linarith)

end NumberField

import Lib.Elimination.Polynomial.Support
import Lib.Elimination.Root.Sign
import Lib.Recurrence.PowerSum

/-!
# Power sums with algebraic data of bounded size

This file isolates what the study of signs and zeros needs to know about an integer recurrence
sequence along an arithmetic progression. Such a sequence is a power sum `∑ Qᵢ(m) βᵢ ^ m` over `ℂ`,
with polynomials `Qᵢ`, characteristic *roots* `βᵢ` and *order* `∑ (deg Qᵢ + 1)`. Bounds are taken
from a scale `τ` (`GrowthScale`), a pair of increasing sequences `τ.dim t ≤ τ t` indexed by a
*level* `t`. A *small root over `S`* (`smallPolyRoots`) is a root of a nonzero polynomial built from
`S` with bounded degree and bounded integer coefficients. For `S = ∅` this is an algebraic number of
bounded degree and height; "small" does not refer to its absolute value.

`IsSmallPowerSum` says that the `βᵢ` and `Qᵢ` are nonzero, that the sum is real, non-degenerate and
of bounded order, and that the `βᵢ` and the coefficients of the `Qᵢ` are small roots. The condition
on the coefficients follows from that on the `βᵢ` and from the first values, by Cramer's rule
(`coeff_mem_smallPolyRoots`). For `S = ∅` it implies that the `Qᵢ` have no large zero in `ℕ`
(`IsSmallPowerSum.eval_ne_zero`). `Lib.Recurrence.ClassForm` shows that integer recurrences give
such sums, and `Lib.Recurrence.Dominant` begins the study of their signs.
-/

open Polynomial Complex ComplexConjugate Size

namespace Recurrence

variable {s t : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {τ : GrowthScale} {S : Set ℂ}

/-- The coefficients of a power sum are algebraic of bounded degree and height, if its roots and
first values are. Let `τ` be a fast growing sequence (`GrowthScale`), and let `∑ Qᵢ(n) βᵢ ^ n` have
order `d ≤ τ.dim t`. Let its first `d` terms be values on `S` of integer polynomials of degree and
logarithmic height at most `τ t`, and let the `βᵢ` be distinct nonzero roots of nonzero polynomials
over `ℤ[S]` with the same bound. Then each coefficient of a `Qᵢ` is such a root too, with the bound
`τ (t + 20)`. The shift `20` comes from Cramer's rule and from eliminating the `βᵢ`. -/
theorem coeff_mem_smallPolyRoots (injective : Function.Injective β) (hβ : ∀ i, β i ≠ 0)
    (order_le : ∑ i, ((Q i).natDegree + 1) ≤ τ.dim t) (root_mem : ∀ i, β i ∈ smallPolyRoots (τ t) S)
    (values : ∀ n < ∑ i, ((Q i).natDegree + 1), expPolySum β Q n ∈ smallPolyValues (τ t) S)
    (i l) : (Q i).coeff l ∈ smallPolyRoots (τ (t + 20)) S := by
  obtain le | lt := le_or_gt ((Q i).natDegree + 1) l
  · exact coeff_eq_zero_of_natDegree_lt le ▸ zero_mem_smallPolyRoots
  -- The coefficients are the only solution of a linear system of size `d`. Its entries
  -- `n ^ l β j ^ n` are a few ring operations away from the roots, and its right side consists of
  -- values on `S` of small integer polynomials.
  let μ (i) := (Q i).natDegree + 1
  have entry_mem (x n) :
      confluentVandermonde β μ n x ∈ smallPolyValues (τ (t + 5)) (S ∪ Set.range β) := by
    have row_lt : n.1 < τ.dim t := n.2.trans_le order_le
    have μ_le : μ x.1 ≤ τ.dim t :=
      (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ x.1)).trans order_le
    unfold confluentVandermonde
    small
  have value_mem (n) : (confluentVandermonde β μ).mulVec (fun x => toFn _ (Q x.1) x.2) n ∈
      smallPolyValues (τ t) S := by
    simpa only [μ, confluentVandermonde_mulVec, ofFn_comp_toFn_eq_id_of_natDegree_lt (lt_add_one _)]
      using values n n.2
  -- Cramer's rule costs five levels.
  have unknowns_le : Fintype.card (Σ j, Fin (μ j)) ≤ τ (t + 5) := by
    simpa using order_le.trans (by small)
  have root : (Q i).coeff l ∈ smallPolyRoots (τ (t + 10)) (S ∪ Set.range β) :=
    mem_smallPolyRoots_of_linearIndependent unknowns_le
      (Matrix.mulVec_injective_iff.1 (confluentVandermonde_injective injective hβ)) entry_mem
      (fun n => smallPolyValues_mono (τ.mono le_self_add) (by simp)
        (Set.mem_of_eq_of_mem (dotProduct_comm ..) (value_mem n))) ⟨i, l, lt⟩
  -- The at most `d` roots `β j` are small roots over `S`. Eliminating them costs ten levels.
  have s_le : s ≤ τ.dim t := by
    simpa using (Finset.card_nsmul_le_sum _ _ 1 (by simp)).trans order_le
  exact mem_smallPolyRoots_trans_range (by small) root
    fun j => mem_smallPolyRoots_of_le (root_mem j) le_self_add

/-- The power sum `∑ Qᵢ(m) βᵢ ^ m` is *small* of level `t` over `S`: it is real and non-degenerate,
its order is bounded, and its roots and coefficients are algebraic of bounded size over `S` (by
default `S = ∅`, so over `ℚ`). The data are bounded, not the value of the sum. The model is a
non-degenerate integer recurrence sequence of bounded order and bounded data, such as the Fibonacci
numbers in Binet's form. -/
structure IsSmallPowerSum (τ : GrowthScale) (t : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X])
    (S : Set ℂ := ∅) : Prop where
  root_ne_zero : ∀ i, β i ≠ 0
  /-- No `Qᵢ` is the zero polynomial. -/
  coeff_ne_zero : ∀ i, Q i ≠ 0
  /-- The sum is real. -/
  conj_eq : ∀ m, conj (expPolySum β Q m) = expPolySum β Q m
  /-- The sum is non-degenerate: no quotient of two different roots is a root of unity. -/
  eq_of_isOfFinOrder_div : IsNondegenerate β
  /-- The order of the sum is at most `τ.dim t`. -/
  order_le : ∑ i, ((Q i).natDegree + 1) ≤ τ.dim t
  /-- The `βᵢ` satisfy equations of size `τ t` over `S` (`smallPolyRoots`). -/
  root_mem : ∀ i, β i ∈ smallPolyRoots (τ t) S
  /-- The coefficients of the `Qᵢ` satisfy equations of size `τ t` over `S`. -/
  coeff_mem : ∀ i l, (Q i).coeff l ∈ smallPolyRoots (τ t) S

namespace IsSmallPowerSum

section Constants

variable (h : IsSmallPowerSum τ t β Q S)
include h

/-- The roots of a small power sum are distinct, as it is non-degenerate. -/
theorem injective : Function.Injective β := fun i j eq =>
  h.eq_of_isOfFinOrder_div i j (by simp [eq, h.root_ne_zero])

/-- Complex conjugation permutes the terms of a small power sum by an involution `κ`, as the sum is
real. -/
theorem exists_conj : ∃ κ : Fin s → Fin s, (∀ i, κ (κ i) = i) ∧
    (∀ i, β (κ i) = conj (β i)) ∧ ∀ i, Q (κ i) = (Q i).map conj := by
  suffices ∀ i, ∃ j, β j = conj (β i) ∧ Q j = (Q i).map conj by
    choose κ root_conj coeff_conj using this
    exact ⟨κ, fun i => h.injective (by simp [root_conj]), root_conj, coeff_conj⟩
  -- The conjugate terms have the same sum. By uniqueness the `i`-th is a term of the sum.
  intro i
  have same_sum (m) : expPolySum (conj ∘ β) (fun i => (Q i).map conj) m = expPolySum β Q m := by
    simpa [expPolySum] using h.conj_eq m
  have collected : (Q i).map conj = ∑ j with β j = conj (β i), Q j :=
    eq_sum_filter (star_injective.comp h.injective) (by simpa using h.root_ne_zero) same_sum i
  obtain ⟨j, hj, -⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (collected.symm.trans_ne (by simp [h.coeff_ne_zero]))
  have root_eq : β j = conj (β i) := (Finset.mem_filter.1 hj).2
  exact ⟨j, root_eq, by simp [collected, ← root_eq, h.injective.eq_iff, Finset.sum_filter]⟩

/-- A small power sum of level `t` has at most `τ.dim t` terms. -/
theorem card_le : s ≤ τ.dim t := by
  simpa using (Finset.card_nsmul_le_sum _ _ 1 (by simp)).trans h.order_le

/-- The polynomials of a small power sum of level `t` have degree less than `τ.dim t`. -/
theorem natDegree_lt (i : Fin s) : (Q i).natDegree < τ.dim t :=
  (Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (by simp) (Finset.mem_univ i)).trans
    h.order_le

/-- The value `Qᵢ(x)` is a small root of level `t + 35` over every set that contains `S` and `x`. -/
theorem eval_mem_roots (i : Fin s) {x : ℂ} {T : Set ℂ} (hx : x ∈ T) (subset : S ⊆ T) :
    (Q i).eval x ∈ smallPolyRoots (τ (t + 35)) T := by
  rw [eval_eq_sum_range' (h.natDegree_lt i)]
  refine sum_mem_smallPolyRoots (s := t + 24) (by small) fun l hl => ?_
  have l_le : l ≤ τ.dim t := (Finset.mem_range.1 hl).le
  small [smallPolyRoots_mono le_rfl subset (h.coeff_mem i l)]

end Constants

variable (h : IsSmallPowerSum τ t β Q)
include h

/-- **The coefficients have no large zero in `ℕ`.** In a small power sum (`IsSmallPowerSum`) the
`Qᵢ` are nonzero and of bounded degree, and their coefficients are algebraic of degree and
logarithmic height at most `τ t`. So no `Qᵢ` vanishes at a natural number `m ≥ 2 ^ τ (t + 20)`, by
Cauchy's bound for the zeros of a polynomial. -/
theorem eval_ne_zero {m : ℕ} (hm : 2 ^ τ (t + 20) ≤ m) (i : Fin s) : (Q i).eval ↑m ≠ 0 := by
  -- The quotients of the coefficients are small roots, so they are bounded, and so are the zeros.
  intro root
  have ratio_le (l) : ‖(Q i).coeff l / (Q i).leadingCoeff‖₊ ≤ 2 ^ (τ (t + 10) + 1) :=
    norm_le_of_mem_smallPolyRoots (div_mem_smallPolyRoots (h.coeff_mem i l) (h.coeff_mem i _))
  have bound_le : (Q i).cauchyBound ≤ 2 ^ (τ (t + 10) + 1) + 1 := by
    simpa [cauchyBound, NNReal.finset_sup_div] using fun l _ => ratio_le l
  have m_lt : m < 2 ^ (τ (t + 10) + 1) + 1 :=
    mod_cast (IsRoot.norm_lt_cauchyBound (h.coeff_ne_zero i) root).trans_le bound_le
  exact hm.not_gt (m_lt.trans_le (by small))

end IsSmallPowerSum

end Recurrence

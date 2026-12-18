import Lib.Definable.Correspond.Basic
import Lib.Valuation.LinearAlgebra.MatrixNorm

/-!
# Degeneration to residue characteristic zero

This file transfers finitely many numbers from a valued field `(K, v)` to a valued field `(K', w)`
of residue characteristic zero, so that bounded numbers become integral and very small ones fall
into the maximal ideal. It is an effective substitute for an ultraproduct followed by a coarsening
of the valuation. A finite set `G ⊆ K × K'` pairs numbers `x` with their *partners* `x'`. For a fast
growing sequence `σ` (`GrowthScale`), an integer polynomial has *level* `t` if it is a sum of at
most `2 ^ σ t` signed monomials of degree at most `σ t`. The pairs *preserve integrality* at level
`t` if the same such polynomials vanish at the `x` and at the `x'`, and a quotient of two that is
integral at the `x` is integral at the `x'`. The two values of a quotient *correspond*
(`SameFraction`).

Such pairs keep the inequalities `|x| ≤ |y|` (`PreservesIntegrality.abs_le`). Let both fields be
algebraically closed of characteristic zero, and `w` nontrivial. If `|b|` bounds the inverses of the
integers `1, …, 2 ^ g` and `|b| ^ g < |c|` for a large `g`, then there are such pairs in which `b`
becomes a unit and `c` does not become integral (`exists_preservesIntegrality_abs_eq_one`). So
vectors of norm at most `|b|` become integral, and those that come to lie in the maximal ideal had
a norm below `1 / |b|`. By effective quantifier elimination for algebraically closed valued fields
(`Lib.Elimination.Specialization.SmallPartner`), only inequalities for rational numbers have to be
checked. `New.Period.Denominator.Envelope.BorelTits` uses the result.

Reference: Robinson, *Complete Theories*, 1956; Kuhlmann, Lombardi, Perdry, *Dynamic computations
inside the algebraic closure of a valued field*, 2003, Thm 3.1; for coarsening, van den Dries,
*Lectures on the model theory of valued fields*, 2014.
-/

open Set Pointwise AbsoluteValue

namespace Size

variable {K K' : Type} [Field K] [Field K'] {σ : GrowthScale} {g s t : ℕ} {v : AbsoluteValue K ℝ}
  {w : AbsoluteValue K' ℝ} {b δ x y : K} {e x' y' : K'} {G : Set (K × K')}

namespace PreservesIntegrality

variable {hv : IsNonarchimedean v} {hw : IsNonarchimedean w}
  (h : PreservesIntegrality σ t (v.valuationSubring hv) (w.valuationSubring hw) G)
include h

/-- Let `G` preserve integrality at level `t` for the valuation rings of `v` and `w`. Let `x`
correspond to `x'` and `y` to `y'` at a level `s < t`. Then `|x| ≤ |y|` implies `|x'| ≤ |y'|`. -/
theorem abs_le (hx : SameFraction σ G s x x') (hy : SameFraction σ G s y y') (le : v x ≤ v y)
    (lt : s < t := by omega) : w x' ≤ w y' :=
  valuation_le_valuation_iff.1 (h.valuation_le hx hy (valuation_le_valuation_iff.2 le) lt)

variable {ι : Type} [Fintype ι] {z : ι → K} {z' : ι → K'}
  (same : ∀ i, SameFraction σ G s (z i) (z' i)) (hy : SameFraction σ G 0 y y')
include same hy

/-- **Bounds pass to `K'`.** Let the entries of `z` correspond to those of `z'` at a level `s < t`,
and `y` to `y'` at level `0`. Then `‖z‖ ≤ |y|` implies `‖z'‖ ≤ |y'|`, in the sup norms. -/
theorem supNorm_le (le : v.supNorm z ≤ v y) (lt : s < t := by omega) : w.supNorm z' ≤ w y' :=
  (supNorm_le_iff (w.nonneg y')).2 fun i ↦
    h.abs_le (same i) (hy.of_le zero_le) ((le_supNorm i).trans le)

/-- **Strict bounds pass back to `K`.** Let the entries of `z` correspond to those of `z'` at a
level `s < t`, and `y` to `y'` at level `0`. Then `‖z'‖ < |y'|` implies `‖z‖ < |y|`, in the sup
norms. -/
theorem supNorm_lt (small : w.supNorm z' < w y') (lt : s < t := by omega) : v.supNorm z < v y := by
  -- As `y' ≠ 0`, also `y ≠ 0`. If the claim failed, then `|y| ≤ |z i|` for some `i`, and so
  -- `|y'| ≤ |z' i|`.
  have ne : y' ≠ 0 := w.pos_iff.1 (supNorm_nonneg.trans_lt small)
  have pos : 0 < v y := v.pos (mt (hy.agree_eq_zero (h.of_le zero_le)).1 ne)
  by_contra! large
  obtain ⟨i, entry : v y ≤ v (z i)⟩ := exists_le_of_le_supNorm pos large
  have entry' : w y' ≤ w (z' i) := h.abs_le (hy.of_le zero_le) (same i) entry
  exact small.not_ge (entry'.trans (le_supNorm i))

end PreservesIntegrality

variable [Fact (IsNonarchimedean v)]

/-- **Bounds for rational numbers carry over to `K'`.** Let `K` have characteristic zero, let `v` be
nonarchimedean, and let `w` be `1` on the positive integers. Let `v b` bound the inverses of the
integers `1, …, 2 ^ g`, and let `v b ^ g * v δ < 1`. Let `x` be a quotient of two integers in
`[-2 ^ g, 2 ^ g]`, and let `i + j ≤ g`. If `v x ≤ v (b ^ i * δ ^ j)` in `K`, then `w x ≤ w (e ^ j)`
in `K'`. This is the condition for `b` and `δ` to have partners in `K'` with absolute values at most
`1` and `w e`. -/
theorem abs_le_of_mem_pair_pow [CharZero K] (unit : ∀ k : ℕ, k ≠ 0 → w k = 1)
    (large : ∀ k : ℕ, 0 < k → k ≤ 2 ^ g → (v k)⁻¹ ≤ v b)
    (tiny : v b ^ g * v δ < 1) :
    ∀ x ∈ smallFractions g (∅ : Set (K × K')), ∀ k ≤ g,
      ∀ u ∈ ({(b, 1), (δ, e)} : Set (K × K')) ^ k, v x.1 ≤ v u.1 → w x.2 ≤ w u.2 := by
  -- Let `x = p / q`. In `K'` it has the absolute value of `p`, which is `0` or `1`.
  simp only [smallFractions, mem_smallPolyValues_empty]
  rintro x ⟨_, ⟨p, p_le, rfl⟩, _, ⟨q, -, rfl⟩, q_unit, eq⟩ k k_le u hu le
  obtain ⟨eq : q * x.1 = p, eq' : q * x.2 = p⟩ := Prod.ext_iff.1 eq
  have unit' {k : ℤ} (ne : k ≠ 0) : w k = 1 := by rw [← w.apply_natAbs_eq, unit _ (by simpa)]
  have value : w x.2 = w p := by rw [← eq', map_mul, unit' (by rintro rfl; simp at q_unit), one_mul]
  obtain rfl | p_ne := eq_or_ne p 0
  · simp [value]
  -- If all factors `f i` of `u` are `b`, the claim is `1 ≤ 1`. Otherwise one of them is `δ`.
  obtain ⟨f, mem, rfl⟩ := mem_pow_iff_prod.1 hu
  by_cases! all : ∀ i, f i = (b, 1)
  · simp [value, unit' p_ne, all]
  obtain ⟨i, hi⟩ : ∃ i, f i = (δ, e) := all.imp fun i ↦ (mem i).resolve_left
  -- As `p ≠ 0` is a small integer, `1 ≤ |b p|`. Hence `1 ≤ |b|`.
  have lower : 1 ≤ v b * v p := by
    grw [← large p.natAbs (by simpa) p_le, v.apply_natAbs_eq, inv_mul_cancel₀ (by simpa)]
  have one_le : 1 ≤ v b := by grw [lower, v.apply_intCast_le_one, mul_one]
  have δ_le : v δ ≤ v b := by grw [← one_le, ← tiny, ← one_le_pow₀ one_le, one_mul]
  have factor (j) : v (f j).1 ≤ v b := by obtain eq | eq := mem j <;> simp_all
  -- So the factor `δ` would make `x` too small.
  refine absurd ?_ tiny.not_ge
  calc 1 ≤ v b * (v q * v x.1) := by rwa [← map_mul, eq]
    _ ≤ v b * (∏ j ∈ {i}ᶜ, v (f j).1) * v δ := by
      grw [v.apply_intCast_le_one, le]
      simp [Prod.fst_prod, Fintype.prod_eq_prod_compl_mul i, hi, mul_assoc]
    _ ≤ v b ^ k * v δ := by
      grw [factor]
      simp [Finset.card_compl, mul_pow_sub_one i.pos.ne']
    _ ≤ v b ^ g * v δ := by gcongr

variable [IsAlgClosed K] [IsAlgClosed K'] [Fact (IsNonarchimedean w)]

/-- **Degeneration to residue characteristic zero.** Let `K` and `K'` be algebraically closed of
characteristic zero, with nonarchimedean absolute values, and let `w` be nontrivial and `1` on the
positive integers. Let `σ s ≤ σ.dim (s + 1)` for all `s` (`Absorbs id`), so that
`2 ^ σ s ≤ σ (s + 2)`. For `g = σ (t + 11)` let `|k|⁻¹ ≤ |b|` for `k = 1, …, 2 ^ g`, and let
`|b| ^ g < |c|`. Then some pairs preserve integrality at the level `t > 0`, while `b` corresponds
to a unit `b'` and `c` to a number `c'` that is not integral. The model is the passage from `v` to
a coarser valuation of `K`, for which `b` is a unit. The gap of `11` levels is the growth of degrees
and heights in quantifier elimination (`SameSmallRelationsAt.exists_union_pairs_valuation_le`). -/
theorem exists_preservesIntegrality_abs_eq_one [CharZero K] [CharZero K'] {c} (hσ : σ.Absorbs id)
    (unit : ∀ k : ℕ, k ≠ 0 → w k = 1) (nontrivial : w.IsNontrivial)
    (large : ∀ k : ℕ, 0 < k → k ≤ 2 ^ σ (t + 11) → (v k)⁻¹ ≤ v b)
    (pole : v b ^ σ (t + 11) < v c) (pos : 0 < t := by omega) : ∃ G b' c',
      PreservesIntegrality σ t (v.valuationSubring Fact.out) (w.valuationSubring Fact.out) G ∧
        SameFraction σ G 0 b b' ∧ SameFraction σ G 0 c c' ∧ w b' = 1 ∧ 1 < w c' := by
  -- Fix `e` with `0 < |e| < 1`, and extend the empty set of pairs by partners of `b` and `1 / c`
  -- with absolute values at most `1` and `|e|`. By `abs_le_of_mem_pair_pow` the rational numbers
  -- allow this.
  obtain ⟨e, e_ne, e_lt⟩ := nontrivial.exists_abv_lt_one
  have c_pos : 0 < v c := pole.trans_le' (by positivity)
  have tiny : v b ^ σ (t + 11) * v c⁻¹ < 1 := by rwa [map_inv₀, mul_inv_lt_iff₀ c_pos, one_mul]
  have alike : SameSmallRelationsAt σ (∅ : Set (K × K')) (t + 11) :=
    ⟨hσ, finite_empty, by simp [SameSmallRelations, mem_smallPolyValues_empty]⟩
  have obeys := abs_le_of_mem_pair_pow (e := e) unit large tiny
  simp only [← valuation_le_valuation_iff (hv := Fact.out)] at obeys
  -- So quantifier elimination gives the partners `z 0` and `z 1`.
  obtain ⟨z, -, keeps : PreservesIntegrality σ t _ _ (∅ ∪ pairs ![b, c⁻¹] z), bound⟩ :=
    alike.exists_union_pairs_valuation_le (V := {(b, 1), (c⁻¹, e)}) (by small) (toFinite _)
      (by simpa) obeys le_rfl (by small) ![b, c⁻¹]
  -- As `|b| ≤ |b|` and `|1 / c| ≤ |1 / c|`, the partners are bounded by the second entries of `V`.
  have b_le : w (z 0) ≤ w 1 := valuation_le_valuation_iff.1 (bound 0 (b, 1) (by simp) le_rfl)
  have inv_le : w (z 1) ≤ w e := valuation_le_valuation_iff.1 (bound 1 (c⁻¹, e) (by simp) le_rfl)
  -- As `1 ≤ |b|`, the partner of `b` is a unit.
  have same_b : SameFraction σ (∅ ∪ pairs ![b, c⁻¹] z) 0 b (z 0) := .of_mem (.inr ⟨0, rfl⟩)
  have one_le : w 1 ≤ w (z 0) :=
    keeps.abs_le .one same_b (by simpa using large 1 one_pos Nat.one_le_two_pow)
  -- The partner of `1 / c` is not zero, and its inverse corresponds to `c`.
  have same : SameFraction σ (∅ ∪ pairs ![b, c⁻¹] z) 0 c⁻¹ (z 1) := .of_mem (.inr ⟨1, rfl⟩)
  have ne : z 1 ≠ 0 := mt (same.agree_eq_zero (keeps.of_le zero_le)).2 (by simpa using c_pos)
  refine ⟨_, z 0, (z 1)⁻¹, keeps, same_b, by simpa using same.inv,
    (b_le.antisymm one_le).trans w.map_one, ?_⟩
  rw [map_inv₀, one_lt_inv₀ (w.pos ne)]
  exact inv_le.trans_lt e_lt

/-- The form of `PreservesIntegrality.exists_partners` for the entries of a matrix. -/
theorem PreservesIntegrality.exists_matrix {O O' m n} (h : PreservesIntegrality σ (t + 11) O O' G)
    (A : Matrix (Fin m) (Fin n) K) (card : m * n ≤ σ t) :
    ∃ H ⊇ G, PreservesIntegrality σ t O O' H ∧
      ∃ A' : Matrix (Fin m) (Fin n) K', ∀ i j, SameFraction σ H 0 (A i j) (A' i j) := by
  obtain ⟨H, sub, hH, z, same⟩ := h.exists_partners A.uncurry (by simpa)
  exact ⟨H, sub, hH, z.curry, fun i j ↦ same (i, j)⟩

end Size

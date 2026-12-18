import Lib.Combinatorics.CardBound
import Lib.Height.Canonical
import Lib.GeometryOfNumbers.Minkowski
import Lib.GeometryOfNumbers.SmallKernel
import Lib.LinearAlgebra.PositiveForm.Basic

/-!
# Small points and regulators

This file counts points of small height and finds generators of small height, for an abstract
canonical height. It is a quadratic form `q` on an abelian group `G` with a gap: it is at least
`1 / B` at every element of infinite order, as is the Néron–Tate height on a Mordell–Weil group.

If `G` has at most `N` torsion points and `4 B T < n²`, a subgroup of rank at most `r` has at most
`N n ^ r` points with `q ≤ T` (`encard_le_mul_pow_of_rank_le`), because two of them that are
congruent modulo `n` and torsion differ by torsion. By a bound for the last successive minimum,
as in Minkowski's second theorem, the points where `q` is at most an explicit multiple of the
regulator of `r` independent points generate a group that contains nonzero multiples of these
(`exists_nsmul_mem_closure_le_regulator`). Both results are used in
`New.Abelian.LangSilverman.SmallPoints`.

Reference: Pazuki, *Heights, ranks and regulators of abelian varieties*, arXiv 1506.05165, proof of
Prop. 4.3; for the count of small points, Néron, 1965.
-/

open Matrix

/-- A real symmetric matrix whose quadratic form is nonnegative on the integer vectors is positive
semidefinite. -/
theorem Matrix.IsSymm.posSemidef_of_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (symm : A.IsSymm)
    (nonneg : ∀ a : ι → ℤ, 0 ≤ (↑) ∘ a ⬝ᵥ A *ᵥ (↑) ∘ a) : A.PosSemidef := by
  -- It is nonnegative at the vectors `a / d`, which are dense.
  have closed : IsClosed {v : ι → ℝ | 0 ≤ v ⬝ᵥ A *ᵥ v} := isClosed_le (by fun_prop) (by fun_prop)
  refine .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.2 symm)
    (closed.mem_of_forall_div_mem fun d _ a ↦ ?_)
  have scale : (a · / d : ι → ℝ) = (d : ℝ)⁻¹ • (↑) ∘ a := funext fun _ ↦ div_eq_inv_mul ..
  simpa [scale, mulVec_smul, NeZero.pos] using nonneg a

namespace QuadraticMap

variable {G : Type*} [AddCommGroup G] (q : QuadraticMap ℤ G ℝ)

/-- A real-valued quadratic form is invariant under translation by torsion. -/
theorem map_add_of_isOfFinAddOrder (a : G) {t : G} (ht : IsOfFinAddOrder t) : q (t + a) = q a := by
  obtain ⟨n, n_ne, kills⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 ht
  rw [← smul_right_inj (mul_ne_zero n_ne n_ne), ← q.map_smul, ← q.map_smul, smul_add, kills,
    zero_add]

theorem map_eq_zero_of_isOfFinAddOrder {t : G} (ht : IsOfFinAddOrder t) : q t = 0 := by
  simpa using q.map_add_of_isOfFinAddOrder 0 ht

variable {B : ℕ} (gap : ∀ a, ¬IsOfFinAddOrder a → 1 ≤ B * q a)
include gap

theorem nonneg_of_gap (a : G) : 0 ≤ q a := by
  by_cases torsion : IsOfFinAddOrder a
  · exact (q.map_eq_zero_of_isOfFinAddOrder torsion).ge
  · exact (pos_of_mul_pos_right (one_pos.trans_le (gap a torsion)) B.cast_nonneg).le

/-- If two points with `q ≤ T` differ by the sum of a torsion point and a multiple of `n`, they
differ by a torsion point, provided that `4 B T < n²`, where `1 / B` is the gap of `q`. -/
theorem isOfFinAddOrder_sub_of_congruent {T : ℝ} {n : ℕ} (large : 4 * B * T < n ^ 2)
    {a b t δ : G} (ha : q a ≤ T) (hb : q b ≤ T) (ht : IsOfFinAddOrder t)
    (congruent : t + n • δ = a - b) : IsOfFinAddOrder (a - b) := by
  have torsion : IsOfFinAddOrder δ := by
    by_contra infinite
    refine large.not_ge ?_
    calc (n : ℝ) ^ 2 ≤ n ^ 2 * (B * q δ) := by grw [← gap δ infinite, mul_one]
      _ = B * q (n • δ) := by rw [q.map_nsmul_eq, mul_left_comm]
      _ = B * q (a - b) := by rw [← q.map_add_of_isOfFinAddOrder _ ht, congruent]
      _ ≤ B * (2 * q a + 2 * q b) := by
          grw [← q.map_add_add_map_sub, ← q.nonneg_of_gap gap (a + b), zero_add]
      _ ≤ 4 * B * T := by
          grw [ha, hb]
          linarith
  exact congruent ▸ ht.add torsion.nsmul

/-- If the group has at most `N` torsion points and `4 B T < n²`, then a subgroup of rank at most
`r` has at most `N n ^ r` points with `q ≤ T`. -/
theorem encard_le_mul_pow_of_rank_le {N : ℕ}
    (torsion : {a : G | IsOfFinAddOrder a}.encard ≤ N) {r T n : ℕ} {Γ : AddSubgroup G}
    (rank_le : Module.rank ℤ Γ ≤ r) (large : 4 * B * T < n ^ 2) :
    {a ∈ Γ | q a ≤ T}.encard ≤ (N * n ^ r : ℕ) := by
  -- There are at most `n ^ r` classes modulo `n` and torsion, each with at most `N` small points.
  let S := {a : Γ | q a ≤ T}
  let H := AddCommGroup.torsion Γ ⊔ (nsmulAddMonoidHom n).range
  obtain ⟨pos, index_le⟩ : H.index ∈ Set.Icc 1 (n ^ r) := by
    -- Count the classes modulo `n` of the torsion-free group `Γ` modulo torsion.
    unfold H
    rw [← Submodule.torsion_int, ← AddSubgroup.index_range_nsmul_quotient]
    exact AddSubgroup.index_range_nsmul_mem_Icc (M := Γ ⧸ Submodule.torsion ℤ Γ)
      ((rank_quotient_le _).trans rank_le) (by grind)
  have : H.FiniteIndex := ⟨Nat.one_le_iff_ne_zero.1 pos⟩
  let cls : Γ → Γ ⧸ H := (↑)
  have classes : (cls '' S).CardLE (n ^ r : ℕ) :=
    ⟨Set.toFinite _, mod_cast (Set.ncard_le_card _).trans index_le⟩
  have fiber (b) (hb : b ∈ S) : {a ∈ S | cls a = cls b}.CardLE N := by
    -- The map `a ↦ a - b` embeds these points in the torsion points.
    have maps (a) (ha : a ∈ {a ∈ S | cls a = cls b}) : IsOfFinAddOrder (a - b : G) := by
      obtain ⟨t, ht, _, ⟨δ, rfl⟩, congruent⟩ :=
        AddSubgroup.mem_sup.1 (QuotientAddGroup.eq_iff_sub_mem.1 ha.2)
      exact q.isOfFinAddOrder_sub_of_congruent gap (mod_cast large) ha.1 hb
        (Γ.subtype.isOfFinAddOrder ht) congr(($congruent : G))
    exact (Set.cardLE_natCast_iff.2 torsion).of_injOn maps
      (sub_left_injective.comp Subtype.val_injective).injOn
  have few := classes.of_fibers (S.mapsTo_image cls) N.cast_nonneg (Set.forall_mem_image.2 fiber)
  exact Set.cardLE_natCast_iff.1 <|
    (few.image Subtype.val).mono (fun a ha ↦ ⟨⟨a, ha.1⟩, ha.2, rfl⟩) (by simp [mul_comm])

/-- **Generators bounded by the regulator.** Let the quadratic form `q` be at least `1 / B` at all
points of infinite order. Let `P` be `r` independent points, `R` the determinant of their pairings
under `q`, and `C > B`. Then for some `k ≠ 0` every `k P i` lies in the subgroup generated by the
points `a` with `q a ≤ (C r) ^ r R / B`. -/
theorem exists_nsmul_mem_closure_le_regulator {r C : ℕ} {P : Fin r → G}
    (independent : LinearIndependent ℤ P) (pos : 0 < B) (hC : B < C) :
    ∃ k ≠ 0, ∀ i, k • P i ∈ AddSubgroup.closure
      {a | q a ≤ (C * r) ^ r * (of fun i j => polar q (P i) (P j) / 2).det / B} := by
  -- On the combinations `p x` of the `P i` the form `q` has the matrix `gram`.
  set gram := of fun i j => polar q (P i) (P j) / 2
  let p := Fintype.linearCombination ℤ P
  have value_eq (x : Fin r → ℤ) : (↑) ∘ x ⬝ᵥ gram *ᵥ (↑) ∘ x = q (p x) := by
    rw [Fintype.linearCombination_apply, ← mul_right_inj' two_ne_zero, ← q.sum_sum_polarBilin]
    simp [gram, dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_div_cancel₀]
  have symm : gram.IsSymm := .ext fun i j => by simp [gram, polar_comm q (P i)]
  have posSemidef := symm.posSemidef_of_nonneg fun x ↦ value_eq x ▸ q.nonneg_of_gap gap _
  have injective : Function.Injective p.toAddMonoidHom :=
    independent.fintypeLinearCombination_injective
  have long (x) (ne : x ≠ 0) : 1 ≤ B * q (p x) :=
    gap _ fun finite ↦ ne (injective.isOfFinAddOrder_iff.1 finite).eq_zero'
  -- So the combinations of small height generate a group `L` of finite index in `ℤ ^ r`.
  let L := Submodule.span ℤ (p ⁻¹' {a | q a ≤ (C * r) ^ r * gram.det / B})
  have finite : Finite (_ ⧸ L.toAddSubgroup) := by
    simpa [L, value_eq, le_div_iff₀', pos] using!
      posSemidef.finite_quotient_span_setOf_mul_dotProduct_le (C := C) (mod_cast pos) (mod_cast hC)
        (by simpa only [value_eq] using long)
  refine ⟨_, L.toAddSubgroup.index_ne_zero_of_finite, fun i ↦ ?_⟩
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  simpa [p, -nsmul_eq_mul] using
    Submodule.span_preimage_le p _ (L.toAddSubgroup.nsmul_index_mem (Pi.single i 1))

end QuadraticMap

import Mathlib

/-!
# Hyperplanes over a finite field that contain one of many subspaces

This file counts the linear forms over a finite field that vanish on at least one of many subspaces.
Let `K` be a finite field, and `U` and `E` vector spaces of finite dimension over `K`. Let `|U|`
copies of `U` lie in `E`, any two of which meet in zero. Then at least half of the linear forms on
`E` vanish on one of the copies (`Module.card_dual_le_two_mul`). For a random form vanishes on a
given copy with probability `1 / |U|`, these events are pairwise independent, and Bonferroni's
inequality applies.

A second result holds over any field: if each vector of a set lies in at least the proportion
`1 / c` of a finite family of subspaces, then the dimension of its span is at most `c` times their
mean dimension (`Submodule.card_mul_finrank_span_le`). The two results are used in
`New.Period.Translates.SliceIsogeny.Colour`.
-/

open Finset Module

/-- Let each of `k > 0` subsets `A p` of a finite set contain the proportion `1 / k` of its
elements, and let any two have at most the proportion `1 / k ^ 2` in common. Then they cover at
least half of the set. This is a case of Bonferroni's inequality. -/
theorem Nat.card_le_two_mul_card_iUnion {Ω P : Type} [Finite Ω] [Finite P] [Nonempty P]
    {A : P → Set Ω} (one : ∀ p, Nat.card (A p) * Nat.card P = Nat.card Ω)
    (two : Pairwise fun p p' ↦ Nat.card ↥(A p ∩ A p') * Nat.card P ^ 2 ≤ Nat.card Ω) :
    Nat.card Ω ≤ 2 * Nat.card (⋃ p, A p) := by
  -- The union of `j` of the sets has density at least `j / k - j ^ 2 / (2 k ^ 2)`: a further set
  -- adds `1 / k`, less the overlap of at most `j / k ^ 2`.
  classical
  cases nonempty_fintype P
  simp only [Pairwise, Nat.card_coe_set_eq] at *
  set e := Nat.card Ω
  set k := Nat.card P
  have bound (s : Finset P) :
      2 * k * #s * e ≤ 2 * (⋃ p ∈ s, A p).ncard * k ^ 2 + #s ^ 2 * e := by
    induction s using Finset.induction with
    | empty => simp
    | insert p s new ih =>
      have overlap : (A p ∩ ⋃ q ∈ s, A q).ncard * k ^ 2 ≤ #s * e := by
        grw [Set.inter_iUnion₂, set_ncard_biUnion_le, sum_mul]
        exact sum_le_card_nsmul _ _ _ fun q hq ↦ two (ne_of_mem_of_not_mem hq new).symm
      have union := Set.ncard_union_add_ncard_inter (A p) (⋃ q ∈ s, A q)
      rw [set_biUnion_insert, card_insert_of_notMem new]
      linarith [congr($union * k ^ 2), congr($(one p) * k), e.zero_le]
  have all : 2 * k * k * e ≤ 2 * (⋃ p, A p).ncard * k ^ 2 + k ^ 2 * e := by
    simpa [k] using bound univ
  exact Nat.le_of_mul_le_mul_right (by linarith) (pow_pos Nat.card_pos 2 : 0 < k ^ 2)

variable {K U E : Type} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]
  [AddCommGroup E] [Module K E]

/-- Over a finite field, the linear forms on `E` that vanish on the image of an injective linear map
`U → E` make up the proportion `1 / |U|` of all forms. -/
theorem LinearMap.card_comp_eq_zero_mul {L : U →ₗ[K] E} (injective : Function.Injective L) :
    Nat.card {f : Dual K E | f ∘ₗ L = 0} * Nat.card U = Nat.card (Dual K E) := by
  rw [Nat.card_congr (finBasis K U).toDualEquiv.toEquiv]
  exact AddSubgroup.card_ker_mul_card_of_surjective (f := L.dualMap.toAddMonoidHom)
    (L.dualMap_surjective_of_injective injective)

/-- Over a finite field `K`, the linear forms that vanish at a given nonzero vector make up the
proportion `1 / |K|` of all forms. -/
theorem Module.card_mul_card_apply_eq_zero {v : E} (ne : v ≠ 0) :
    Nat.card K * Nat.card {f : Dual K E | f v = 0} = Nat.card (Dual K E) := by
  have line : Function.Injective (LinearMap.toSpanSingleton K E v) := smul_left_injective K ne
  simpa [mul_comm, LinearMap.ext_ring_iff] using LinearMap.card_comp_eq_zero_mul line

variable [Module.Finite K E]

/-- Over a finite field let injective maps `T p : U → E`, `p ∈ U`, be given, any two of whose images
meet in zero. Then at least half of the linear forms on `E` vanish on one of the images. -/
theorem Module.card_dual_le_two_mul [Finite K] {T : U → U →ₗ[K] E}
    (apart : ∀ p p' u u', T p u = T p' u' → u = u' ∧ (p = p' ∨ u = 0)) :
    Nat.card (Dual K E) ≤ 2 * Nat.card {f : Dual K E | ∃ p, f ∘ₗ T p = 0} := by
  have := finite_of_finite K (M := U)
  have := finite_of_finite K (M := Dual K E)
  rw [Set.ofPred_exists]
  refine Nat.card_le_two_mul_card_iUnion (fun p ↦ ?_) fun p p' ne ↦ ?_
  · exact LinearMap.card_comp_eq_zero_mul fun _ _ eq ↦ (apart p p _ _ eq).1
  -- A form vanishes on two images if it vanishes on that of the injective map `L` on `U × U`.
  let L := (T p).coprod (-T p')
  have both : Function.Injective L := (injective_iff_map_eq_zero L).2 fun u zero ↦ by
    obtain ⟨eq, zero⟩ := apart p p' u.1 u.2 (add_neg_eq_zero.1 zero)
    exact Prod.ext (zero.resolve_left ne) (eq ▸ zero.resolve_left ne)
  have eq : {f : Dual K E | f ∘ₗ T p = 0} ∩ {f | f ∘ₗ T p' = 0} = {f | f ∘ₗ L = 0} := by
    ext
    simp [L, LinearMap.prod_ext_iff, LinearMap.comp_coprod]
  simpa only [eq, sq, Nat.card_prod] using (LinearMap.card_comp_eq_zero_mul both).le

/-- If each vector of a set `s` lies in at least the proportion `1 / c` of the finitely many
subspaces `S o`, then their mean dimension is at least `1 / c` times that of the span of `s`. -/
theorem Submodule.card_mul_finrank_span_le {O : Type} [Fintype O] {s : Set E}
    {S : O → Submodule K E} {c : ℕ} (share : ∀ v ∈ s, Nat.card O ≤ c * Nat.card {o | v ∈ S o}) :
    Nat.card O * finrank K (span K s) ≤ c * ∑ o, finrank K (S o) := by
  -- Choose a basis `b` of the span in `s`, and count the pairs with `b j ∈ S o`.
  classical
  obtain ⟨b, mem, -, independent⟩ := exists_fun_fin_finrank_span_eq K s
  have few (o) : #{j | b j ∈ S o} ≤ finrank K (S o) := by
    rw [← Fintype.card_subtype, ← finrank_span_eq_card (independent.comp _ Subtype.val_injective)]
    exact finrank_mono (span_le.2 (Set.range_subset_iff.2 (·.2)))
  calc _ ≤ ∑ j, c * #{o | b j ∈ S o} := by
        simpa [mul_comm, Fintype.card_subtype] using
          card_nsmul_le_sum univ _ _ fun j _ ↦ share _ (mem j)
    _ = c * ∑ o, #{j | b j ∈ S o} := by simp only [← mul_sum, card_filter, sum_comm (γ := O)]
    _ ≤ _ := by grw [few]

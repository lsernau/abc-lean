import Lib.LinearAlgebra.Determinant.Bounds
import Lib.LinearAlgebra.Determinant.Cramer

/-!
# Cross ratios of points in projective space

This file attaches projective invariants to a family of points of projective space. The points
`p i`, `i : I`, are vectors with `r` coordinates in a field `L ⊇ k`. A *bracket* is the determinant
of `r` of them. Divide `2 r` of the points into two blocks of `r` in two ways; the *cross ratio* is
the quotient of the two products of brackets. For `r = 2` the quotient `[13] [24] / [12] [34]` is
a classical cross ratio of four points on a line. The field of invariants is generated over `k` by
all cross ratios.

If the points are in general position and `2 r` of them have coordinates in `k`, then the
coordinates of each point, scaled so that one of them is `1`, lie in the field of invariants
(`InGeneralPosition.adjoin_le_invariantField`). Indeed, by Cramer's rule its cross ratios with
`2 r - 1` of the known points give its barycentric coordinates for a simplex and a hyperplane at
infinity spanned by these. Products of brackets arise from multilinear forms by alternation
(`exists_smul_blockProduct_mem`). The invariants of generic points of a pluricanonical model serve
as moduli in `Lib.Pluricanonical`.

Reference: Dolgachev–Ortland, Point Sets in Projective Spaces and Theta Functions, 1988; Weyl, The
Classical Groups, 1939, ch. II §6, Thm (2.6.A) (the brackets are the basic invariants).
-/

open Set Function Equiv

namespace Matrix

variable {k L I J B : Type} [Field k] [Field L] [Algebra k L] [Fintype B] {r : ℕ}
    {p : I → Fin r → L}

/-- The bracket of classical invariant theory: the determinant of the `r` vectors `p (s a)` that `s`
selects from the family. -/
noncomputable def bracket (p : I → Fin r → L) (s : Fin r → I) : L :=
  (of fun a b ↦ p (s a) b).det

/-- The points are in general linear position: any `r` of the vectors `p i` with distinct indices
are a basis. This holds vacuously if there are fewer than `r` indices. -/
def InGeneralPosition (p : I → Fin r → L) : Prop := ∀ s, Injective s → bracket p s ≠ 0

variable (p) in
/-- The block product of the arrangement `e`: the product, over the blocks `b`, of the determinants
of the `r` vectors `p (e (b, a))`. For `r = 2` and two blocks it is `[p₁ p₂] [p₃ p₄]`. -/
noncomputable def blockProduct (e : B × Fin r → I) : L := ∏ b, bracket p fun a ↦ e (b, a)

/-- The block products of distinct vectors in general position are not zero. -/
theorem InGeneralPosition.blockProduct_ne_zero (general : InGeneralPosition p) {e : B × Fin r → I}
    (he : Injective e) : blockProduct p e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun b _ ↦ general _ (he.comp (Prod.mk_right_injective b))

open Submodule in
/-- **Alternation.** For each permutation `π` of the vectors `p i`, let the `k`-algebra map `α π`
take `p i` to `p (π i)`. Let `T` be an additive group that these maps preserve and that has the
same span over `k` as the monomials `∏ i, p i (c i)`. Let `e` arrange all the vectors in blocks of
`r`. Then for some `a ≠ 0` in `k`, the group `T` contains `a` times the block product of every
rearrangement. Indeed, up to a constant the block product is the only multilinear form that
alternates in each block. -/
theorem exists_smul_blockProduct_mem [Fintype I] (α : Perm I → L →ₐ[k] L)
    (moves : ∀ π i c, α π (p i c) = p (π i) c)
    {T : AddSubgroup L} (stable : ∀ π, ∀ f ∈ T, α π f ∈ T)
    (spans : span k T = span k (range fun c : I → Fin r ↦ ∏ i, p i (c i))) (e : B × Fin r ≃ I) :
    ∃ a ≠ (0 : k), ∀ π : Perm I, a • blockProduct p (π ∘ e) ∈ T := by
  -- The maps `α π` fix constants and rearrange the points, so one arrangement is enough.
  classical
  have rearranged (π) : α π (blockProduct p e) = blockProduct p (π ∘ e) := by
    simp [blockProduct, bracket, det_apply', moves]
  suffices ∃ a ≠ (0 : k), a • blockProduct p e ∈ T by
    obtain ⟨a, a_ne, mem⟩ := this
    exact ⟨a, a_ne, fun π ↦ by simpa only [map_smul, rearranged] using stable π _ mem⟩
  -- The map `A` alternates in each block.
  obtain zero | product_ne := eq_or_ne (blockProduct p e) 0
  · exact ⟨1, one_ne_zero, by simp [zero]⟩
  let A : L →ₗ[k] L := ∑ σ : B → Perm (Fin r),
    (∏ b, Perm.sign (σ b) : ℤ) • (α (e.permCongr (prodCongrRight σ))).toLinearMap
  let s (c : I → Fin r) : k := ∏ b, ((1 : Matrix _ _ k).submatrix id fun a ↦ c (e (b, a))).det
  -- On a monomial it gives determinants whose columns are chosen by `c`.
  have monomial (c) : A (∏ i, p i (c i)) = s c • blockProduct p e := calc
    _ = ∏ b, (of fun a a' ↦ p (e (b, a)) (c (e (b, a')))).det := by
      -- Expand each determinant as a signed sum over permutations and multiply out.
      simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_prod,
        moves, det_apply', Fintype.prod_sum]
      simp [← e.prod_comp, Fintype.prod_prod_type, Finset.prod_mul_distrib]
    _ = _ := by
      -- Each matrix is the block times the matrix of zeros and ones that chooses the columns.
      simp only [s, blockProduct, bracket, Algebra.smul_def, map_prod, RingHom.map_det,
        ← Finset.prod_mul_distrib, ← det_mul]
      refine Fintype.prod_congr _ _ fun b ↦ .trans (congrArg det ?_) (det_mul_comm ..)
      ext
      simp [Matrix.mul_apply, Matrix.one_apply, apply_ite]
  -- So it does not kill all monomials, nor all `f ∈ T`, and `A f` is a multiple of the block
  -- product.
  have diagonal : A (∏ i, p i (e.symm i).2) = blockProduct p e := by
    simp [monomial, s, ← Function.id_def]
  obtain ⟨f, hf, ne⟩ : ∃ f ∈ T, A f ≠ 0 := exists_apply_ne_zero_of_mem_span
    (spans.ge (subset_span ⟨_, rfl⟩)) A (diagonal.trans_ne product_ne)
  obtain ⟨a, expansion⟩ := (mem_span_range_iff_exists_fun k).1 (spans.le (subset_span hf))
  have eq : A f = (∑ c, a c * s c) • blockProduct p e := by
    simp [← expansion, monomial, Finset.sum_smul, mul_smul]
  refine ⟨_, left_ne_zero_of_smul (eq ▸ ne), ?_⟩
  simpa only [← eq, A, LinearMap.sum_apply] using! sum_mem fun σ _ ↦ zsmul_mem (stable _ f hf) _

/-! ### The invariants of a family -/

variable (r I) in
/-- The choices that name one cross ratio: `2 r` distinct indices, listed in two blocks, and a
rearrangement of the list. -/
abbrev CrossRatioIndex : Type := (Fin 2 × Fin r ↪ I) × Perm (Fin 2 × Fin r)

/-- The name, in the whole family, of a cross ratio of the subfamily listed by `e`. -/
abbrev CrossRatioIndex.map (e : J ↪ I) (u : CrossRatioIndex J r) : CrossRatioIndex I r :=
  (u.1.trans e, u.2)

variable (p) in
/-- The cross ratio named by `u`: the factor `[e'] [f'] / [e] [f]` by which the product of the
brackets of two blocks `e`, `f` of `r` points changes when the `2 r` points are rearranged. It
depends only on the points of projective space, up to a projective transformation. For `r = 2` the
values other than `±1` are, up to sign, the classical cross ratios of four points of the projective
line. The value is `0` if `[e] [f] = 0`. -/
noncomputable def crossRatio (u : CrossRatioIndex I r) : L :=
  blockProduct p (u.1 ∘ u.2) / blockProduct p u.1

/-- A family of `#I` points has at most `(#I * (2 r)) ^ (2 r)` indices of cross ratios. -/
theorem card_crossRatioIndex_le [Fintype I] [DecidableEq I] :
    Fintype.card (CrossRatioIndex I r) ≤ (Fintype.card I * (2 * r)) ^ (2 * r) := by
  simpa [Fintype.card_perm, mul_pow _ (2 * r)] using
    Nat.mul_le_mul ((Fintype.card I).descFactorial_le_pow (2 * r)) (2 * r).factorial_le_pow

variable (k p) in
/-- The field of invariants of the points `p`: the field generated over `k` by their cross ratios.
It need not contain every projective invariant: with fewer than `2 r` points there is no cross
ratio, and the field is `k`. -/
noncomputable abbrev invariantField : IntermediateField k L := .adjoin k (range (crossRatio p))

/-- A field that contains the coordinates of `2 r` points contains their cross ratios. -/
theorem crossRatio_mem {E : IntermediateField k L} {u : CrossRatioIndex I r}
    (mem : ∀ o a, p (u.1 o) a ∈ E) : crossRatio p u ∈ E :=
  have product (π : Perm _) : blockProduct p (u.1 ∘ π) ∈ E :=
    prod_mem fun _ _ ↦ det_mem_of_forall_mem fun _ _ ↦ mem ..
  div_mem (product u.2) (product 1)

/-- A homomorphism of fields that sends the points `p` to some of the points `p'`, as listed by `e`,
sends the cross ratios of `p` to the corresponding ones of `p'`. -/
theorem map_crossRatio {L' : Type} [Field L'] [Algebra k L'] (f : L →ₐ[k] L') (e : I ↪ J)
    {p' : J → Fin r → L'} (hf : ∀ i a, f (p i a) = p' (e i) a) (u) :
    f (crossRatio p u) = crossRatio p' (u.map e) := by
  simp [crossRatio, blockProduct, bracket, det_apply', hf]

/-- **Projective invariance.** Cross ratios do not change if all vectors are transformed by an
invertible matrix `g` and each is multiplied by a nonzero number. -/
theorem crossRatio_mul_sum_smul {g : Matrix (Fin r) (Fin r) k} (hg : g.det ≠ 0) {c : I → L}
    (hc : ∀ i, c i ≠ 0) : crossRatio (fun i a ↦ c i * ∑ b, g a b • p i b) = crossRatio p := by
  -- Both products of brackets change by `(det g)²` and the product of the `c i` over the same
  -- points.
  set p' := fun i a ↦ c i * ∑ b, g a b • p i b
  have block (e) : bracket p' e = (∏ a, c (e a)) * (algebraMap k L g.det * bracket p e) := by
    rw [bracket, bracket, ← det_transpose, ← det_transpose (of _), RingHom.map_det, ← det_mul]
    simpa only [p', Algebra.smul_def] using! det_mul_row ..
  have product (e : Fin 2 × Fin r → I) :
      blockProduct p' e = (∏ o, c (e o)) * algebraMap k L g.det ^ 2 * blockProduct p e := by
    simp only [blockProduct, block, Fintype.prod_prod_type, Fin.prod_univ_two]
    ring
  ext u
  rw [crossRatio, product, product, show ∏ o, c ((u.1 ∘ u.2) o) = _ from prod_comp u.2 (c ∘ u.1)]
  exact mul_div_mul_left _ _ (by simp [hg, hc, Finset.prod_eq_zero_iff])

/-! ### The invariants determine a point -/

/-- By Cramer's rule: take points in general position. Let at least `2 r` of them, listed by
`g`, have coordinates in `k`, and let `p i` have a coordinate equal to `1`. Then the coordinates of
`p i` generate a subfield of the field of invariants. -/
theorem InGeneralPosition.adjoin_le_invariantField (general : InGeneralPosition p) [Fintype J]
    (g : J ↪ I) (many : 2 * r ≤ Fintype.card J)
    (rational : ∀ j a, p (g j) a ∈ range (algebraMap k L)) {i : I} (one : 1 ∈ range (p i)) :
    .adjoin k (range (p i)) ≤ invariantField k p := by
  -- List `2 r` points in two blocks: the point at a place `(1, c)`, known points elsewhere.
  classical
  let E := invariantField k p
  obtain ⟨ψ⟩ : Nonempty (Fin 2 × Fin r ↪ J) := Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨c, one⟩ := one
  obtain ⟨e, rfl, known⟩ :
      ∃ e : Fin 2 × Fin r ↪ I, e (1, c) = i ∧ ∀ o ≠ (1, c), ∀ a, p (e o) a ∈ E :=
    ⟨(ψ.trans g).setValue (1, c) i, Embedding.setValue_eq .., fun o ne a ↦ E.set_range_subset <| by
      grind [Embedding.setValue, Embedding.coeFn_mk, Embedding.trans_apply]⟩
  -- Let `β π o ≠ 0` be the bracket of the block `o` after the rearrangement `π` of the list.
  set P := e (1, c)
  let β (π : Perm (Fin 2 × Fin r)) (o) := bracket p fun a ↦ e (π (o, a))
  have β_ne (π o) : β π o ≠ 0 :=
    general _ ((e.injective.comp π.injective).comp (Prod.mk_right_injective o))
  -- Let `w` be the coordinates of `P` in the basis `A` given by the first block.
  let A := of fun b d ↦ p (e (0, b)) d
  have A_ne : A.det ≠ 0 := β_ne 1 0
  have basis : IsUnit A := (isUnit_iff_isUnit_det A).2 A_ne.isUnit
  obtain ⟨w, hw : w ᵥ* A = p P⟩ := vecMul_surjective_iff_isUnit.2 basis (p P)
  rw [vecMul_eq_sum] at hw
  -- Exchange `P` with the vector `b` of `A`. The first block becomes `A` with `P` in the row `b`,
  -- which has the determinant `w b * det A`: this is Cramer's rule.
  let π (b) := Equiv.swap ((0 : Fin 2), b) (1, c)
  have first (b) : β (π b) 0 = w b * A.det := by
    have rows : (of fun a d ↦ p (e (π b (0, a))) d) = A.updateRow b (p P) := by
      ext
      grind [updateRow_apply, of_apply]
    simpa only [hw, ← rows] using! det_updateRow_sum A b w
  have exchange (b) : w b / β 1 1 = crossRatio p (e, π b) / β (π b) 1 := calc
    _ = β (π b) 0 * β (π b) 1 / (A.det * β 1 1) / β (π b) 1 := by
      rw [first]
      field [β_ne]
    _ = _ := by
      simp only [crossRatio, blockProduct, Fin.prod_univ_two]
      rfl
  -- The second block then has known points only. So `E` contains the coordinates of `P / β 1 1`,
  -- in the basis `A` and hence in the standard basis.
  have second_mem (b) : β (π b) 1 ∈ E :=
    det_mem_of_forall_mem fun _ _ ↦ known _ (by simp [π, swap_apply_eq_iff]) _
  have w_mem (b) : w b / β 1 1 ∈ E :=
    exchange b ▸ div_mem (IntermediateField.subset_adjoin k _ ⟨_, rfl⟩) (second_mem b)
  have expand (d) : ∑ b, w b / β 1 1 * A b d = p P d / β 1 1 := by
    simp [← hw, Finset.sum_div, mul_div_right_comm]
  have mem (d) : p P d / β 1 1 ∈ E :=
    expand d ▸ sum_mem fun b _ ↦ mul_mem (w_mem b) (known _ (by simp) d)
  -- Divide by the coordinate `c`.
  refine IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun a ↦ ?_)
  have quotient : p P a = (p P a / β 1 1) / (p P c / β 1 1) := by simp [one, β_ne]
  exact quotient ▸ div_mem (mem a) (mem c)

end Matrix

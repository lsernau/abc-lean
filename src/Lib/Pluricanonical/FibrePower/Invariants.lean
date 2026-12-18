import Lib.CommAlg.Affine.Nullstellensatz
import Lib.Elimination.Ideal.Relation
import Lib.Elimination.Root.FieldOfDefinition
import Lib.Field.Transcendence.RelationDegree
import Lib.Field.PointSpecialization
import Lib.Elimination.Specialization.GenericUpTo
import Lib.Pluricanonical.FibrePower.CanonicalPoint
import Lib.Pluricanonical.Rigidity

/-!
# Cross-ratios of generic points of a pluricanonical image

This file shows that one of many independent generic points of a variety of general type is
determined by the projective invariants of all of them, up to finitely many choices.

Let `R / K` be the function field of the variety, of dimension `n` and characteristic zero, with `K`
algebraically closed in `R`. Let `ξ` be the generic point of a birational pluricanonical image in
`ℙ^(r - 1)`. Algebraically independent embeddings `ι i` of `R` in a field `L` give independent
copies of `ξ`. Their *cross-ratios*, or *invariants*, are the quotients `[e'] [f'] / [e] [f]` of
products of two determinants formed from the same `2 r` points.

Add the points one by one. At some step the new point brings only `n` independent cross-ratios
(`IntermediateField.exists_trdeg_insert_le`). By Cramer's rule the cross-ratios of the points so far
determine the new point if the others are known, so they give a second model of the variety. As the
pluricanonical map cannot move in a family, the point is algebraic over them
(`IsPluricanonicalGenericPoint.exists_isAlgebraic_invariantField`). The file ends with bounds for
the equations of `ξ` and of the cross-ratios. These are terms `σ s` of a fast increasing sequence,
and `s` is their *level*. An element is *small over* a set if it has an equation over it of bounded
degree and height. With these bounds Cramer's rule passes to the values at a general point of a
family (`Matrix.InGeneralPosition.adjoin_comp_crossRatio_eq`). The folder `Moduli` uses the results.

Reference: Abramovich, A high fibered power of a family of varieties of general type dominates a
variety of general type, alg-geom/9604024, Thm 3.1, parts 2-3 (after Kollár), Lemma 3.2.
-/

open Set Function Matrix FunctionField IntermediateField Uniform Size Equiv

variable {K R L E I : Type} [Field K] [Field R] [Field L] [Field E] [Algebra K R] [Algebra K L]
  [Algebra E L] {σ : GrowthScale} {s u m n r : ℕ} {b : Finset K} {S : Set K} {ξ : Fin r → R}
  {z : Fin n → R} {ι : I → R →ₐ[K] L}

open Algebra in
/-- **One more index.** Let the subfields `W S` of `L / K` increase with the finite set `S` of
indices, let `L / K` have transcendence degree `n` times the number of indices, and let there be
more than `(n + 1) a` indices. Then there are a set `S` of at least `a` indices and a further index
`i` that adds at most `n` to the transcendence degree of `W S`. -/
theorem IntermediateField.exists_trdeg_insert_le [Fintype I] [DecidableEq I] {a : ℕ}
    {W : Finset I → IntermediateField K L} (mono : Monotone W)
    (dim : trdeg K L = Fintype.card I * n) (many : (n + 1) * a < Fintype.card I) :
    ∃ S : Finset I, ∃ i ∉ S, a ≤ S.card ∧
      trdeg (W S) (extendScalars (mono (S.subset_insert i))) ≤ n := by
  -- Otherwise each index beyond the first `a` adds `n + 1` to the transcendence degree.
  by_contra! fast
  have grows (S : Finset I) :
      ((n + 1) * S.card : Cardinal) ≤ trdeg K (W S) + (n + 1) * a := by
    induction S using Finset.induction with
    | empty => simp
    | insert i S new ih =>
      rw [Finset.card_insert_of_notMem new]
      obtain few | large := lt_or_ge S.card a
      · exact le_add_left (mod_cast Nat.mul_le_mul_left _ few)
      have step : trdeg K (W S) + (n + 1) ≤ trdeg K (W (insert i S)) := by
        grw [Cardinal.natCast_add_one_le_iff.2 (fast S i new large), trdeg_add_eq]
        rfl
      grw [Nat.cast_succ, mul_add_one, ih, add_right_comm, step]
  -- For all indices together this is too much.
  have all : ((n + 1) * Fintype.card I : Cardinal) ≤ Fintype.card I * n + (n + 1) * a := by
    grw [← dim, ← trdeg_le_of_injective (W .univ).val Subtype.val_injective]
    exact grows .univ
  norm_cast at all
  linarith

namespace FunctionField.IsPluricanonicalGenericPoint

variable (canonical : IsPluricanonicalGenericPoint K m ξ)
include canonical

/-- The regular `m`-canonical forms `ω a (dz)^m` have a basis `ω` whose copies have the same
cross-ratios as the copies of `ξ`. -/
theorem exists_span_eq_and_crossRatio_eq (hz : IsTranscendenceBasis K z) (ι : I → R →ₐ[K] L) :
    ∃ ω : Fin r → R, LinearIndependent K ω ∧ Submodule.span K (range ω) = pluriforms K z m ∧
      crossRatio (ι · ∘ ξ) = crossRatio (ι · ∘ ω) := by
  -- A multiple `u • ξ` is a basis.
  obtain ⟨u, u_ne, spans⟩ := canonical.exists_span_eq hz
  have linear : LinearIndependent K (u • ξ) :=
    .of_comp (.mulLeft K u⁻¹) (by simpa [comp_def, u_ne] using canonical.linearIndependent)
  refine ⟨u • ξ, linear, spans, ?_⟩
  -- Its copy at the point `i` is that of `ξ` times the scalar `ι i u`.
  rw [← crossRatio_mul_sum_smul (k := K) (g := 1) (c := (ι · u)) (by simp) (by simp [u_ne])]
  simp [comp_def, Matrix.one_apply]

variable [CharZero K] [IsIntegrallyClosedIn K R]

/-- **Cramer's rule for generic points.** Let `K` be algebraically closed in `R`, and let a field
`E` contain the coordinates of at least `2 r` of the independent copies of `ξ`, listed by `g`. If
copies of `R`, listed by `f`, generate `L` over `E`, then so do the cross-ratios. -/
theorem invariantField_eq_top (free : IsFreeFamily K ι) [Algebra K E] [IsScalarTower K E L]
    {J : Type} [Fintype J] (g : J ↪ I) (many : 2 * r ≤ Fintype.card J)
    (rational : ∀ j a, ι (g j) (ξ a) ∈ range (algebraMap E L)) {Γ : Type} (f : Γ → I)
    (top : adjoin E (⋃ l, range (ι (f l))) = ⊤) : invariantField E (ι · ∘ ξ) = ⊤ := by
  -- The cross-ratios generate each copy.
  refine eq_top_mono (adjoin_le_iff.2 <| iUnion_subset fun l ↦ (adjoin_le_iff (F := E)).1 ?_) top
  rw [← adjoin_range_comp_of_adjoin_eq_top _ canonical.adjoin_eq_top]
  exact (free.inGeneralPosition canonical.linearIndependent).adjoin_le_invariantField g many
    rational (canonical.one_mem.imp fun _ one ↦ by simp [one])

/-- **Rigidity.** On a given geometrically irreducible variety of general type, one of many
independent generic points is determined by the cross-ratios of all of them up to finitely many
choices. Precisely, let `R / K` have dimension `n`, with `K` algebraically closed in `R`, let the
pluricanonical generic point `ξ` have `r` coordinates, and let there be more than `2 r (n + 1)`
copies of it. Then the coordinates of one of them are algebraic over the field that the cross-ratios
generate over `K`. By symmetry this holds for all points, which is not proved here. -/
theorem exists_isAlgebraic_invariantField [Fintype I] (power : IsFibrePower K ι)
    (hz : IsTranscendenceBasis K z) (many : (n + 1) * (2 * r) < Fintype.card I) :
    ∃ i, ∀ a, IsAlgebraic (invariantField K (ι · ∘ ξ)) (ι i (ξ a)) := by
  -- Let `W S` be the field of the cross-ratios of the points in `S`. Fewer points have fewer of
  -- them.
  classical
  set p := (ι · ∘ ξ)
  let W (S : Finset I) := invariantField K (S.restrict p)
  have fewer {J J' : Type} (e : J ↪ J') (q : J' → Fin r → L) :
      invariantField K (q ∘ e) ≤ invariantField K q :=
    adjoin.mono _ _ _ (range_subset_iff.2 fun u ↦ ⟨u.map e, rfl⟩)
  have mono : Monotone W := fun _ T le ↦ fewer (embeddingOfSubset _ _ le) (T.restrict p)
  -- Some point `i` adds only `n` to the dimension of some `W S`. Call the larger field `M`.
  obtain ⟨S, i, new, room, few⟩ := exists_trdeg_insert_le mono
    (by simp [(power.isTranscendenceBasis hz).trdeg_eq_fintypeCard]) many
  refine ⟨i, fun a ↦ ?_⟩
  let M := extendScalars (mono (S.subset_insert i))
  -- Over the field `F ⊇ W S` of the other points, `L` is the base change of the copy `i` of `R`.
  let others := adjoin K (⋃ j : {j // j ≠ i}, range (ι j))
  have known (j : S) (a) : ι j (ξ a) ∈ others :=
    subset_adjoin K _ (mem_iUnion_of_mem ⟨j, ne_of_mem_of_not_mem j.2 new⟩ ⟨_, rfl⟩)
  have le : W S ≤ others :=
    adjoin_le_iff.2 (range_subset_iff.2 fun u ↦ crossRatio_mem fun _ ↦ known _)
  let F := extendScalars le
  have point : IsFieldBaseChange F (ι i) :=
    power.tower_top (E := F) (fieldRange_val others)
      (by simp [Bijective, Injective, Surjective, eq_comm, em])
  -- It is also the base change of `M / W S`, by Cramer's rule and the bound for the dimension.
  have cramer : invariantField F ((insert i S).restrict p) = ⊤ :=
    canonical.invariantField_eq_top (power.2.comp Subtype.val_injective)
      (embeddingOfSubset _ _ (S.subset_insert i)) (by simpa) (fun j a ↦ ⟨⟨_, known j a⟩, rfl⟩)
      (fun _ ↦ ⟨i, S.mem_insert_self i⟩) point.adjoin_eq_top
  have ratios : range (crossRatio ((insert i S).restrict p)) ⊆ range M.val :=
    fun _ ha ↦ ⟨⟨_, subset_adjoin K _ ha⟩, rfl⟩
  have top : adjoin F (range M.val) = ⊤ := eq_top_mono (adjoin.mono _ _ _ ratios) cramer
  have : FinTrdeg (W S) M := .of_trdeg (few.trans_lt Cardinal.natCast_lt_aleph0)
  have model : IsFieldBaseChange F M.val :=
    .of_trdeg_le top (by simpa [point.trdeg_eq, hz.trdeg_eq_fintypeCard])
  -- The coordinates of the point are ratios of forms, so they are algebraic over `M`.
  obtain ⟨q, ne, spans⟩ := canonical.exists_span_eq hz
  obtain ⟨c, one : ξ c = 1⟩ := canonical.one_mem
  have form (a) : q * ξ a ∈ pluriforms K z m := spans.le (Submodule.subset_span ⟨a, rfl⟩)
  have over_M : IsAlgebraic (M.restrictScalars K) (ι i (ξ a)) := by
    simpa [one, ne] using! model.isAlgebraic_div_of_mem_pluriforms (power.fg canonical.fg) hz
      (point.isTranscendenceBasis hz) (form a) (form c)
  -- This field is generated by some of the cross-ratios.
  exact over_M.tower_top_of_subalgebra_le (fewer (.subtype _) p)

end FunctionField.IsPluricanonicalGenericPoint

/-! ### Sizes -/

namespace Shafarevich

variable (σ s m b ξ z) in
/-- The point `ξ` is the generic point of a birational `m`-canonical image of `R / K`, for an
`m ≤ σ s`, and has equations of size `σ s` over parameters `b` of the base `K` and a transcendence
basis `z` of the fibre. One may think of the generic point of a member of a family of pluricanonical
varieties over the `b`-space, defined over `ℚ` by equations of bounded degree and height. -/
structure IsSmallPluricanonicalPoint : Prop extends IsPluricanonicalGenericPoint K m ξ where
  /-- The power of the canonical class is at most `σ s`. -/
  m_le : m ≤ σ s
  /-- The functions `z` are a transcendence basis of `R / K`. -/
  fibre : IsTranscendenceBasis K z
  /-- There are at most `σ s` parameters `b`. -/
  card_le : b.card ≤ σ s
  /-- The dimension of the fibre is at most `σ s`. -/
  n_le : n ≤ σ s
  /-- The point has at most `σ s` coordinates. -/
  r_le : r ≤ σ s
  /-- The coordinates of the point are roots of size `σ s` over `b` and `z`. -/
  subset_smallPolyRoots : range ξ ⊆ smallPolyRoots (σ s) (algebraMap K R '' b ∪ range z)

/-- **A variety with bounded equations and a generically finite `l`-canonical map, for a bounded
`l`, has a birational pluricanonical image with bounded equations.** Bounds are terms of a fast
increasing sequence `σ`, and *size* bounds degree and logarithmic height. Let the coordinates of `X`
have equations of size `σ s` over the transcendence basis of `X` and the finite set `b ⊆ K`, and
let them and `b` number at most `σ.dim s` together
(`IsSmallModel`). Let the `l`-canonical map be generically finite for some
`l ≤ σ s`. Then for some `m ≤ σ (s + 1470)` the `m`-canonical map is birational, and the generic
point `ξ` of its image has few coordinates with equations of size `σ (s + 1470)` over the same basis
and `b` (`IsSmallPluricanonicalPoint`). The shift counts the steps of the estimates; most come from
effective resolution of singularities. -/
theorem _root_.FunctionField.AffineModel.IsSmallModel.exists_isSmallPluricanonicalPoint
    [CharZero K] {ν : Type} [Finite ν] {X : AffineModel K R ν b} (hX : X.IsSmallModel σ s)
    (hσ : σ.Absorbs (ack 4)) {l : ℕ} (big : HasBigPluricanonicalSystem K R l) (hl : l ≤ σ s) :
    ∃ (m r : ℕ) (ξ : Fin r → R), IsSmallPluricanonicalPoint σ (s + 1470) m b ξ X.parameters := by
  -- The `m`-canonical system `V` is nonzero and birational for a small `m`.
  let m := (X.n + 2) * l + 1
  have m_le : m ≤ σ (s + 10) := by small [hX.n_le]
  let V := pluriforms K X.parameters m
  obtain ⟨⟨e, he : e ∈ V, e_ne⟩, birational : IsBirationalSystem K (V : Set R)⟩ :=
    big.exists_ne_zero_and_isBirationalSystem X.basis
  -- It is spanned by its small members `S`, which are few. Take a basis `ψ` among them.
  let S := ↑V ∩ X.smallFunctions σ (s + 1460)
  have spans : Submodule.span K S = V :=
    (hX.mono le_self_add).span_pluriforms_inter_smallFunctions hσ m_le
  have finite : S.Finite := X.finite_smallFunctions.inter_of_right _
  have := Module.Finite.span_of_finite K finite
  obtain ⟨ψ, mem, span_eq, independent⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  replace span_eq : Submodule.span K (range ψ) = V := span_eq.trans spans
  have r_le : Module.finrank K (Submodule.span K S) ≤ σ (s + 1466) :=
    (finrank_span_le_ncard S finite).trans (hX.ncard_le hσ.id_of_ack inter_subset_right)
  -- Divide by a member `ψ c`.
  obtain ⟨_, ⟨c, rfl⟩, -⟩ := Submodule.exists_apply_ne_zero_of_mem_span (span_eq.ge he) .id e_ne
  exact ⟨m, _, _,
    { IsPluricanonicalGenericPoint.of_span_eq (by omega) X.basis birational independent span_eq
        c with
      m_le := by small
      fibre := X.basis
      card_le := by small [le_of_add_le_right hX.dim_le]
      n_le := by small [hX.n_le]
      r_le := by small
      subset_smallPolyRoots :=
        range_subset_iff.2 fun a ↦ div_mem_smallPolyRoots (mem a).2 (mem c).2 }⟩

variable (S z ι) in
/-- The parameters of the fibre power: the parameters `S` of the base, together with the images of
the transcendence basis `z` under all embeddings `ι i`. -/
abbrev fibrePowerParameters : Set L :=
  algebraMap K L '' S ∪ range (uncurry (ι · ∘ z))

/-- If `a` is a root of size `g` over `S` and `z`, then each copy `ι j a` is a root of size `g` over
the parameters of the fibre power. A *root of size `g`* over a set is a root of a nonzero polynomial
over it, given by an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. -/
theorem map_mem_smallPolyRoots_fibrePowerParameters (ι : I → R →ₐ[K] L) (j : I) {g : ℕ} {a : R}
    (ha : a ∈ smallPolyRoots g (algebraMap K R '' S ∪ range z)) :
    ι j a ∈ smallPolyRoots g (fibrePowerParameters S z ι) :=
  map_mem_smallPolyRoots (ι j).injective (by simp [image_union, image_image, range_subset_iff]) ha

namespace IsSmallPluricanonicalPoint

variable (h : IsSmallPluricanonicalPoint σ s m b ξ z)
include h

theorem mono (le : s ≤ u) : IsSmallPluricanonicalPoint σ u m b ξ z :=
  { h with
    m_le := h.m_le.trans (σ.mono le)
    card_le := h.card_le.trans (σ.mono le)
    n_le := h.n_le.trans (σ.mono le)
    r_le := h.r_le.trans (σ.mono le)
    subset_smallPolyRoots := subset_smallPolyRoots_of_le h.subset_smallPolyRoots le }

/-- The coordinates of the copies of `ξ` are roots of size `σ s` over the parameters of the fibre
power. -/
theorem copy_mem_smallPolyRoots (ι : I → R →ₐ[K] L) (i a) :
    ι i (ξ a) ∈ smallPolyRoots (σ s) (fibrePowerParameters b z ι) :=
  map_mem_smallPolyRoots_fibrePowerParameters ι i (h.subset_smallPolyRoots ⟨a, rfl⟩)

end IsSmallPluricanonicalPoint

end Shafarevich

namespace Matrix

variable {Y : Set L} (hσ : σ.Absorbs id) (r_le : r ≤ σ s)
include hσ r_le

section

variable {p : I → Fin r → L} (small : ∀ i a, p i a ∈ smallPolyRoots (σ s) Y)
include small

/-- If points with at most `σ s` coordinates have roots of size `σ s` over `Y` as coordinates, then
their determinants are roots of size `σ (s + 20)` over `Y`. -/
theorem bracket_mem_smallPolyRoots (e) : bracket p e ∈ smallPolyRoots (σ (s + 20)) Y :=
  det_mem_smallPolyRoots (by simpa using by small) fun _ a ↦
    mem_smallPolyRoots_of_le (small _ a) le_self_add

/-- If points with at most `σ s` coordinates have roots of size `σ s` over `Y` as coordinates, then
their cross-ratios are roots of size `σ (s + 40)` over `Y`. The `40` steps cover one determinant,
one product and one division. -/
theorem crossRatio_mem_smallPolyRoots (v) : crossRatio p v ∈ smallPolyRoots (σ (s + 40)) Y := by
  have root := bracket_mem_smallPolyRoots hσ r_le small
  have product (e : Fin 2 × Fin r → I) : blockProduct p e ∈ smallPolyRoots (σ (s + 30)) Y := by
    rw [blockProduct, Fin.prod_univ_two]
    small
  exact div_mem_smallPolyRoots (product _) (product _)

end

/-- **Cramer's rule after specialization.** Take points `p` of `ℙ^(r - 1)` in general position, with
`r ≤ σ s`: one distinguished point, indexed by `none`, which has a coordinate `1`, and at least
`2 r` others. Let their coordinates be roots of equations of degree and logarithmic height at most
`σ s` over a set `Y`. Let `π` be evaluation at a point over a field `Ω`, defined on all such roots
for the bound `σ (s + 40)`; the `40` steps cover one determinant and its inverse. If the other
points have their values in `F ⊆ Ω`, then the values of the cross-ratios generate the same field
over `F` as the value of the distinguished point. -/
theorem InGeneralPosition.adjoin_comp_crossRatio_eq [Fintype I] {p : Option I → Fin r → L}
    (general : InGeneralPosition p) (one : 1 ∈ range (p none))
    (small : ∀ i a, p i a ∈ smallPolyRoots (σ s) Y)
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {π : Specialization L Ω}
    (tame : π.IsGenericUpTo (σ (s + 40)) Y) (many : 2 * r ≤ Fintype.card I)
    (rational : ∀ i a, π (p (some i) a) ∈ range (algebraMap F Ω)) :
    adjoin F (range (π ∘ crossRatio p)) = adjoin F (range (π ∘ p none)) := by
  -- The determinants and their inverses are small, so defined at `π`. Hence the values `P` of the
  -- points `p` are in general position, and their cross-ratios are the values of those of `p`.
  let P (i) := π ∘ p i
  have root := bracket_mem_smallPolyRoots hσ r_le small
  have regular (c) : bracket p c ∈ π.domain ∧ (bracket p c)⁻¹ ∈ π.domain :=
    ⟨tame (by small), tame (by small)⟩
  have value (c) : π (bracket p c) = bracket P c :=
    π.map_det fun _ a ↦ tame (mem_smallPolyRoots_of_le (small _ a) le_self_add)
  have values_general : InGeneralPosition P := fun c hc ↦
    value c ▸ π.map_ne_zero (regular c).1 (regular c).2 (general c hc)
  have invariant : π ∘ crossRatio p = crossRatio P := funext fun u ↦ by
    simp [crossRatio, blockProduct, div_eq_mul_inv, π.map_mul, π.map_inv, mul_mem, regular, value]
  -- The field of `P none` contains all coordinates. The converse is Cramer's rule.
  have coordinate : ∀ i a, P i a ∈ adjoin F (range (P none))
    | none, a => subset_adjoin F _ ⟨a, rfl⟩
    | some i, a => set_range_subset _ (rational i a)
  rw [invariant]
  exact le_antisymm
    (adjoin_le_iff.2 (range_subset_iff.2 fun _ ↦ crossRatio_mem fun _ ↦ coordinate _))
    (values_general.adjoin_le_invariantField .some many rational
      (one.imp fun _ eq ↦ by simp [P, eq]))

end Matrix

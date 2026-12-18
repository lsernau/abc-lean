import Lib.Definable.Correspond.Basic
import Lib.Valuation.AbsoluteValue.Basic
import Lib.Valuation.AbsoluteValue.NormedAlgClosed
import Lib.Elimination.Arithmetic.HeightBound

/-!
# Close absolute values

This file proves an approximate back-and-forth lemma for fields with absolute values. Take two
finite tuples, in fields `K` and `K'`, given as a set `G` of pairs of partners. Suppose that the
same small integer polynomials vanish at both; small, or of level `t`, means of degree and
logarithmic length at most `𝒮 t`, for the fast-growing sequence `Size.𝒮`. Let `v` on `K`
and `v'` on `K'` be nontrivial absolute values, each nonarchimedean or with `|2| = 2`, and one of
them trivial on `ℤ`. They are `ε`-close (`IsClose`), for `ε > 0`, if each quotient of small
polynomials has the same absolute value at both tuples up to a factor `exp ε`.

If the fields are algebraically closed, any extension of the first tuple to at most `𝒮 (t - 90)`
numbers is matched by an extension of the second such that `v` and `v'` are `9 ε`-close, for
polynomials of level `t - 90` (`IsClose.exists_union_pairs`). Indeed one can bound the absolute
values of the partners of the finitely many small quotients
(`Lib.Elimination.Specialization.Bounds`). `Lib.Height.Transfer.Places` uses `IsClose` to pass from
function fields to number fields, and `New.Curves.CanonicalClass.Cover.Copy` uses the lemma.

Reference: Ben Yaacov, *Model theoretic properties of metric valued fields*, 2009, Thm 2.4; cf.
Robinson, 1956; Weispfenning, 1984; Ben Yaacov, Hrushovski, arXiv 2212.07269, 2022, Thm 2.1.
-/

open Real Set Size AbsoluteValue Pointwise

variable {K K' ι : Type} [Field K] [Field K'] [Fintype ι] {s t : ℕ} {ε : ℝ}
  {G : Set (K × K')} {v : AbsoluteValue K ℝ} {v' : AbsoluteValue K' ℝ} {x : K} {x' : K'}

namespace Size

variable (t ε G v v') in
/-- The absolute values `v` and `v'` are `ε`-close on `G` at level `t`: the two families satisfy the
same relations of size `𝒮 t`, and corresponding quotients of integer polynomials of this size have
the same absolute value up to a factor `exp ε`. One of the two is trivial on the nonzero integers,
so that a place of a number field can be imitated by a valuation of a function field. -/
structure IsClose : Prop extends SameSmallRelationsAt 𝒮 G t where
  /-- The tolerance is positive. -/
  pos : 0 < ε
  /-- Neither absolute value is trivial. -/
  nontrivial : v.IsNontrivial ∧ v'.IsNontrivial
  /-- Each absolute value is nonarchimedean or has the usual normalization `|2| = 2`. -/
  isNonarchimedean_or_map_two : (IsNonarchimedean v ∨ v 2 = 2) ∧ (IsNonarchimedean v' ∨ v' 2 = 2)
  /-- One of the absolute values is `1` at all nonzero integers. -/
  trivial_on_nat : (∀ m : ℕ, m ≠ 0 → v m = 1) ∨ ∀ m : ℕ, m ≠ 0 → v' m = 1
  /-- Corresponding quotients satisfy `v' z' ≤ exp ε * v z`. The reverse bound follows by taking
  inverses. -/
  le {z z'} : SameFraction 𝒮 G t z z' → v' z' ≤ exp ε * v z

namespace IsClose

variable (h : IsClose t ε G v v')
include h

/-- If `v` and `v'` are `ε`-close on `G`, then `v'` and `v` are `ε`-close on the swapped pairs:
apply the bound to the inverses of the two quotients. -/
theorem symm : IsClose t ε (Prod.swap ⁻¹' G) v' v where
  toSameSmallRelationsAt := h.swap
  pos := h.pos
  nontrivial := h.nontrivial.symm
  isNonarchimedean_or_map_two := h.isNonarchimedean_or_map_two.symm
  trivial_on_nat := h.trivial_on_nat.symm
  le {x' x} same := by
    obtain rfl | ne := eq_or_ne x 0
    · simpa using by positivity
    have ne' : x' ≠ 0 := (same.swap.agree_eq_zero h.toSameSmallRelationsAt).not.1 ne
    have inverse : (v' x')⁻¹ ≤ exp ε * (v x)⁻¹ := by simpa using h.le same.swap.inv
    rwa [le_mul_inv_iff₀ (v.pos ne), inv_mul_le_iff₀' (v'.pos ne')] at inverse

/-- The reverse bound `v x ≤ exp ε * v' x'` holds for corresponding quotients of any level
`s ≤ t`. -/
theorem abs_le_of_sameFraction (same : SameFraction 𝒮 G s x x')
    (le : s ≤ t := by omega) : v x ≤ exp ε * v' x' :=
  h.symm.le (same.of_le le).swap

omit h in
/-- Closeness at the place of a complex embedding `τ` of `K'` persists when the second family is
mapped to `ℂ` by `τ`. -/
theorem map {τ : K' →+* ℂ} (h : IsClose t ε G v (NumberField.place τ)) :
    IsClose t ε (Prod.map (RingHom.id K) τ '' G) v (NormedField.toAbsoluteValue ℂ) where
  toSameSmallRelationsAt := (SameSmallRelationsAt.image_prodMap_iff ..).2 h.toSameSmallRelationsAt
  pos := h.pos
  nontrivial := h.nontrivial.imp_right fun ⟨a, ha⟩ ↦ ⟨τ a, by simpa⟩
  isNonarchimedean_or_map_two := ⟨h.isNonarchimedean_or_map_two.1, .inr Complex.norm_two⟩
  trivial_on_nat := by simpa using h.trivial_on_nat
  le same := by
    -- A small quotient over the image of `G` is the image of a small quotient over `G`.
    obtain ⟨y, hy, ⟨⟩⟩ := (h.sameSmallRelations.image_smallFractions ((RingHom.id K).prodMap τ)).ge
      (same ((SameSmallRelationsAt.image_prodMap_iff ..).2 h.toSameSmallRelationsAt))
    exact h.le fun _ ↦ hy

/-- A natural number `m ≤ 2 ^ 𝒮 t` has `v m ≤ exp ε` and `(v m)⁻¹ ≤ exp ε`, where `0⁻¹ = 0`. -/
theorem natCast_le {m : ℕ} (le : m ≤ 2 ^ 𝒮 t) : v m ≤ exp ε ∧ (v m)⁻¹ ≤ exp ε := by
  obtain rfl | ne := eq_or_ne m 0
  · simp [exp_nonneg]
  have same : SameFraction 𝒮 G t m m :=
    .of_mem_smallPolyValues (natCast_mem_smallPolyValues_of_le_two_pow le)
  obtain tame | tame := h.trivial_on_nat
  · simpa [tame m ne] using h.pos.le
  · simpa [tame m ne] using And.intro (h.abs_le_of_sameFraction same)
      (h.abs_le_of_sameFraction same.inv)

/-! ### Forth -/

/-- Some number `τ`, namely `1` or `2`, has `|τ| ^ 𝒮 t ≤ exp ε` and serves as the constant in
Artin's inequality `|a + b| ≤ |τ| max(|a|, |b|)`. -/
theorem exists_add_le_mul_max : ∃ τ, 1 ≤ v τ ∧ v τ ^ 𝒮 t ≤ exp ε ∧
    ∀ a b, v (a + b) ≤ v τ * max (v a) (v b) := by
  obtain ultrametric | two := h.isNonarchimedean_or_map_two.1
  · exact ⟨1, by simp, by simp [h.pos.le], fun a b ↦ by simpa using ultrametric a b⟩
  · refine ⟨2, by simp [two], by simpa using (h.natCast_le le_rfl).1, fun a b ↦ ?_⟩
    rw [two, two_mul]
    exact (v.add_le a b).trans (add_le_add (le_max_left ..) (le_max_right ..))

/-- **Closeness extends to more numbers.** Let both fields be algebraically closed, and let `v` and
`v'` be `ε`-close on `G` at a level `t ≥ s + 90`: corresponding quotients of polynomials of size
`𝒮 t` have the same absolute value up to the factor `exp ε`. A tuple `z` in `K`, with
`#G + #z ≤ 𝒮 s`, is matched by a tuple `z'` in `K'` such that `v` and `v'` are `9 ε`-close at level
`s` on the enlarged families. -/
theorem exists_union_pairs (few : G.ncard + Fintype.card ι ≤ 𝒮 s) [IsAlgClosed K] [IsAlgClosed K']
    (z : ι → K) (le : s + 90 ≤ t := by omega) :
    ∃ z', IsClose s (9 * ε) (G ∪ pairs z z') v v' := by
  -- Bound the partner of each small quotient `x ≠ 0` by a number `c x` of about the same size.
  -- The pairs of `G` obey these bounds and their products, so some extension to `z` does too.
  have pos := h.pos
  have dense (x : K) (ne : x ≠ 0) : ∃ y, v x < v' y ∧ v' y < exp ε * v x :=
    h.nontrivial.2.exists_mem_Ioo (by positivity [v.pos ne]) (by simp [v.pos ne, pos])
  choose! c lower upper using dense
  let X := smallFractions (𝒮 s) (Prod.fst '' G ∪ range z) \ {0}
  -- One more bound `θ` covers the losses in sums; `τ` and `τ'` are `1` or `2`.
  obtain ⟨τ, one_le : 1 ≤ v τ, τ_le : v τ ^ 𝒮 t ≤ exp ε, add_le⟩ := h.exists_add_le_mul_max
  obtain ⟨τ', one_le' : 1 ≤ v' τ', τ'_le : v' τ' ^ 𝒮 t ≤ exp ε, add_le'⟩ :=
    h.symm.exists_add_le_mul_max
  let N := 𝒮 (s + 21)
  let θ := (τ, τ'⁻¹) ^ N
  let V := insert θ (graphOn c X)
  -- Small quotients are small roots, of which there are finitely many.
  have finite : V.Finite :=
    (((finite_smallPolyRoots ((h.finite.image _).union (finite_range z))).subset
      fun _ ↦ mem_smallPolyRoots_of_mem_smallFractions).sdiff.image _).insert _
  -- The bounds shrink sizes at most by a factor `η`, whose small powers are below `exp (2 ε)`.
  let η := (v τ * v' τ') ^ N
  have one_le_η : 1 ≤ η := one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le one_le')
  have shrinks : ∀ u ∈ V, 0 < v u.1 ∧ v u.1 ≤ η * v' u.2 := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · -- For `θ` both sides equal `v τ ^ N`.
      simp [θ, η, mul_pow, (one_pos.trans_le one_le').ne', one_pos.trans_le one_le]
    · exact ⟨v.pos hx.2, show v x ≤ η * v' (c x) by grw [← one_le_η, ← lower x hx.2, one_mul]⟩
  have exponent : N * 𝒮 (s + 11) ≤ 𝒮 t := 𝒮.le_size_of_level_le (by small) le
  have η_le := calc η ^ 𝒮 (s + 11)
    _ ≤ v τ ^ 𝒮 t * v' τ' ^ 𝒮 t := by grw [← pow_mul, mul_pow, exponent, exponent]
    _ ≤ exp ε * exp ε := by grw [τ_le, τ'_le]
  let ℬ : PartnerBounds K K' NNReal NNReal N :=
    { abs := nnabs.comp v, abs' := nnabs.comp v', bounds := V, tolerance := nnabs (exp (3 * ε))
      finite
      ne_zero u hu zero := by simpa [zero] using (shrinks u hu).elim LT.lt.trans_le
      one_le := by simp [← NNReal.coe_le_coe, pos.le]
      τ, τ', pow_mem := .inr (mem_insert ..)
      add_le := by simpa [← NNReal.coe_le_coe] using add_le
      add_le' := by simpa [← NNReal.coe_le_coe] using add_le' }
  have obeys_iff {g H} : ℬ.IsObeyedBy g H ↔ SameSmallRelations g H ∧ ∀ x ∈ smallFractions g H,
      ∀ k ≤ g, ∀ u ∈ V ^ k, v x.1 ≤ v u.1 → v' x.2 ≤ exp (3 * ε) * v' u.2 := by
    simp [PartnerBounds.isObeyedBy_def, ℬ, ← NNReal.coe_le_coe]
  -- A product of `k` bounds costs `η ^ k ≤ exp (2 ε)`, and closeness on `G` costs `exp ε`.
  have start : ℬ.IsObeyedBy (𝒮 (s + 11)) G := by
    refine obeys_iff.2 ⟨(h.of_le (by omega)).sameSmallRelations, fun x hx k hk u hu below ↦ ?_⟩
    obtain ⟨f, hf, rfl⟩ := mem_pow_iff_prod.1 hu
    calc v' x.2 ≤ exp ε * v x.1 := h.le (.of_le (fun _ ↦ hx) (by omega))
      _ ≤ exp ε * ∏ i, v (f i).1 := by grw [below, Prod.fst_prod, v.map_prod]
      _ ≤ exp ε * ∏ i, η * v' (f i).2 := by grw [(shrinks _ (hf _)).2]
      _ = exp ε * η ^ k * v' (∏ i, f i).2 := by
          simp [Finset.prod_mul_distrib, Prod.snd_prod, mul_assoc]
      _ ≤ exp (3 * ε) * v' (∏ i, f i).2 := by
          grw [hk, η_le, ← exp_add, ← exp_add, show ε + (ε + ε) = 3 * ε by ring]
  obtain ⟨z', extended : ℬ.IsObeyedBy (𝒮 s) (G ∪ pairs z z'), -⟩ :=
    start.exists_union_pairs h.absorbs h.finite (by omega) le_rfl (by small) z
  obtain ⟨alike, keeps⟩ := obeys_iff.1 extended
  -- It remains to compare a small fraction `x` of the enlarged family with its partner `x'`.
  have alike' : SameSmallRelationsAt 𝒮 (G ∪ pairs z z') s :=
    ⟨h.absorbs, h.finite.union (finite_range _), alike⟩
  refine ⟨z',
    { h with toSameSmallRelationsAt := alike', pos := by positivity, le {x x'} same := ?_ }⟩
  have hx := same alike'
  obtain zero | ne := eq_or_ne x 0
  · -- The partner of `0` is `0`.
    simp [zero, (same.agree_eq_zero alike').1 zero]
  have mem : x ∈ X :=
    ⟨by simpa [image_union] using (alike.image_smallFractions (.fst K K')).le ⟨_, hx, rfl⟩, ne⟩
  calc v' x' ≤ exp (3 * ε) * v' (c x) :=
        keeps _ hx 1 (𝒮.one_le s) (x, c x) (by simp [V, graphOn, mem]) le_rfl
    _ ≤ exp (9 * ε) * v x := by
        grw [upper x ne, ← mul_assoc, ← exp_add, show 3 * ε + ε ≤ 9 * ε by linarith]

end IsClose

end Size

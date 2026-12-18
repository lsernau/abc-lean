import Lib.Elimination.Specialization.SmallPartner

/-!
# Back and forth in algebraically closed fields, with bounds

This file proves quantifier elimination for algebraically closed fields, with bounds, as an
extension property. A set `G ⊆ K × K'` is regarded as two families in the fields `K` and `K'`; the
two entries of a pair are partners. The families have the same relations of size `g`
(`SameSmallRelations`) if the same integer polynomials of degree at most `g` and `ℓ¹`-norm at most
`2 ^ g` vanish at both. Sizes come from a scale `σ`, a rapidly increasing sequence of bounds; level
`t` means size `σ t`.

Let `K'` be algebraically closed, `G` finite, and let the scale absorb exponentials
(`σ.Absorbs id`). Then `σ t` further elements of `K` have partners, at the cost of a fixed number of
levels (`SameSmallRelationsAt.exists_union_pairs`). This is the case of trivial valuations of the
extension theorem for valued fields (`PreservesIntegrality.exists_union_pairs`). It transfers
algebraic properties from one family to the other, as in `Lib.Curve.Determined.Pair` and
`Lib.Elimination.Polynomial.Factor`.

Reference: Tarski, Chevalley; with degree bounds: Heintz, Definability and fast quantifier
elimination in algebraically closed fields, 1983.
-/

open Set

namespace Size

variable {K K' ι : Type*} [Field K] [Field K'] [Fintype ι] {σ : GrowthScale} {G : Set (K × K')}
    {s t : ℕ}

namespace SameSmallRelationsAt

/-- Having the same relations at level `t` is symmetric in the two families. -/
theorem swap (h : SameSmallRelationsAt σ G t) : SameSmallRelationsAt σ (Prod.swap ⁻¹' G) t :=
  image_swap_eq_preimage_swap ▸ ⟨h.absorbs, h.finite.image _, h.sameSmallRelations.swap⟩

/-- Two families have the same relations at level `t` if and only if their images in larger fields
do. -/
theorem image_prodMap_iff {L L' : Type*} [Field L] [Field L'] (φ : K →+* L) (ψ : K' →+* L') :
    SameSmallRelationsAt σ (Prod.map φ ψ '' G) t ↔ SameSmallRelationsAt σ G t := by
  simp only [sameSmallRelationsAt_iff, finite_image_iff (φ.injective.prodMap ψ.injective).injOn,
    sameSmallRelations_image_prodMap_iff φ.injective ψ.injective]

/-- Let some pairs `G` have the same relations at a level `t ≥ s + 2`. If the characteristic of `K`
is zero or exceeds a number `m ≤ σ s`, then the same holds for `K'`. -/
theorem factorial_ne_zero (h : SameSmallRelationsAt σ G t) {m : ℕ} (m_le : m ≤ σ s)
    (ne : (m.factorial : K) ≠ 0) (le : s + 2 ≤ t := by omega) : (m.factorial : K') ≠ 0 :=
  have small : m.factorial ≤ σ (s + 2) := σ.factorial_le (h.absorbs.le_dim_succ_of_le_size m_le)
  ((h.of_le le).sameSmallRelations _ (natCast_mem_smallPolyValues small)).ne.1 ne

/-- **Forth**, the extension step of a back-and-forth argument. Let `K'` be algebraically closed,
and let `G` have the same relations at level `t + 11`. Then any at most `σ t` elements of `K` have
partners in `K'` such that the enlarged families have the same relations at level `t`. -/
theorem exists_union_pairs [IsAlgClosed K'] (h : SameSmallRelationsAt σ G (t + 11))
    (card : Fintype.card ι ≤ σ t) (z : ι → K) :
    ∃ z', SameSmallRelationsAt σ (G ∪ pairs z z') t := by
  -- Pass to an algebraic closure of `K`, and take the trivial valuations.
  let j := algebraMap K (AlgebraicClosure K)
  have trivial : PreservesIntegrality σ (t + 11) ⊤ ⊤ _ :=
    ⟨(image_prodMap_iff j (.id K')).2 h, fun _ _ ↦ id⟩
  obtain ⟨z', alike, -⟩ := trivial.exists_union_pairs card (j ∘ z)
  refine ⟨z', (image_prodMap_iff j (.id K')).1 ?_⟩
  simpa only [image_union, pairs, ← range_comp] using! alike

/-- **Back.** Let `K` be algebraically closed, and let `G` have the same relations at level
`t + 11`. Then any at most `σ t` elements of `K'` have partners in `K` such that the enlarged
families have the same relations at level `t`. -/
theorem exists_union_pairs_left [IsAlgClosed K] (h : SameSmallRelationsAt σ G (t + 11))
    (card : Fintype.card ι ≤ σ t) (z' : ι → K') :
    ∃ z, SameSmallRelationsAt σ (G ∪ pairs z z') t := by
  obtain ⟨z, alike⟩ := h.swap.exists_union_pairs card z'
  use z
  simpa [← image_swap_eq_preimage_swap, swap_image_pairs, image_image] using alike.swap

open MvPolynomial in
/-- **A generic point transfers to a generic point.** Let the first and the second entries of the
finitely many pairs `G ⊆ K × K'` satisfy the same integer equations of size (degree and logarithmic
height) `σ (t + 11)`, where `σ` absorbs exponentials (`SameSmallRelationsAt`).
Let `y` be a point with at most `σ t` coordinates in an extension of `K'`,
whose coordinates `e` are algebraically independent over `K'`. Then some point `w` over an extension
of `K`, with independent coordinates `e`, satisfies the same equations of size `σ t` as `y`, with
the first entries of `G` as constants in place of the second. -/
theorem exists_algebraicIndependent_aeval_eq_zero_iff {L κ : Type*} [Field L] [Algebra K' L]
    [Finite κ] (h : SameSmallRelationsAt σ G (t + 11)) (card : Fintype.card ι ≤ σ t) {y : ι → L}
    {e : κ → ι} (free : AlgebraicIndependent K' (y <| e ·)) :
    ∃ w : ι → AlgebraicClosure (FractionRing (MvPolynomial κ K)),
      AlgebraicIndependent K (w <| e ·) ∧ ∀ P ∈ smallPolysOver (σ t) G ι,
        aeval w (map (.fst K K') P) = 0 ↔ aeval y (map (.snd K K') P) = 0 := by
  -- Take indeterminates `u` in a field `Ω` and read `G` in `Ω × L`. Only the zero polynomial
  -- vanishes at independent elements, and the two components of a small polynomial over `G` are
  -- zero together. So add the pairs `(u j, y (e j))`.
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial κ K))
  obtain ⟨u, free'⟩ : ∃ u : κ → Ω, AlgebraicIndependent K u :=
    ⟨_, algebraicIndependent_X_algebraicClosure κ K⟩
  let G' := Prod.map (algebraMap K Ω) (algebraMap K' L) '' G
  have extended : SameSmallRelationsAt σ (G' ∪ pairs u (y <| e ·)) (t + 11) :=
    ⟨h.absorbs, (h.finite.image _).union (finite_range _),
      sameSmallRelations_image_algebraMap_union_pairs.2 fun P hP ↦ by
        rw [map_eq_zero_iff _ free, map_eq_zero_iff _ free',
          h.sameSmallRelations.map_eq_zero_iff hP]⟩
  -- Then `y` has a partner `w`. Both `w (e j)` and `u j` are partners of `y (e j)`, so they agree.
  obtain ⟨w, -, -, alike : SameSmallRelations (σ t) (G' ∪ pairs u (y <| e ·) ∪ pairs w y)⟩ :=
    extended.exists_union_pairs_left card y
  have value (j) : w (e j) = u j :=
    (alike.eq_iff_eq (.inr ⟨e j, rfl⟩) (.inl (.inr ⟨j, rfl⟩))).2 rfl
  exact ⟨w, by simpa only [value], sameSmallRelations_image_algebraMap_union_pairs.1
    (alike.mono le_rfl (union_subset_union_left _ subset_union_left))⟩

/-- **Polynomials of bounded degree lift to pairs.** Let `K` be algebraically closed, let the two
sides of a finite set `G ⊆ K × K'` satisfy the same integer equations of size `σ (t + 11)`, where
`σ` absorbs exponentials (`SameSmallRelationsAt`), and let `s + 9 ≤ t`.
Let at most `σ s` polynomials `F j` over `K'` have total degree at most `σ s` in at most `σ s`
variables. Then there is `H ⊇ G` whose two sides satisfy the same equations of size `σ t`, and each
`F j` is the projection to `K'` of a polynomial over `K × K'` of size `σ (s + 2)` over `H`. -/
theorem exists_small_polynomial_of_totalDegree_le [IsAlgClosed K] {κ : Type*} [Fintype κ]
    (h : SameSmallRelationsAt σ G (t + 11)) (card : Fintype.card ι ≤ σ s)
    {F : κ → MvPolynomial ι K'}
    (deg : ∀ j, (F j).totalDegree ≤ σ s) (few : Fintype.card κ ≤ σ s) (le : s + 9 ≤ t := by omega) :
    ∃ H ⊇ G, SameSmallRelationsAt σ H t ∧
      ∀ j, ∃ P ∈ smallPolysOver (σ (s + 2)) H ι, P.map (RingHom.snd K K') = F j := by
  -- The `F j` involve only a small set `T` of elements of `K'`. Add these with partners to `G`.
  have small (j) : F j ∈ smallPolysOver (σ (s + 2)) univ ι :=
    mem_smallPolysOver_univ card (deg j)
  obtain ⟨T, -, short, mem⟩ := exists_finset_forall_mem_smallPolyValues small
  replace short : T.card ≤ σ (s + 7) := short.trans (by small [h.absorbs])
  obtain ⟨c, alike : SameSmallRelationsAt σ (G ∪ pairs c ((↑) : T → K')) t⟩ :=
    h.exists_union_pairs_left (by small) ((↑) : T → K')
  exact ⟨_, subset_union_left, alike, fun j ↦ (image_map_smallPolysOver (.snd K K')).ge
    (smallPolysOver_mono le_rfl (by simp [image_union]) (mem j))⟩

end SameSmallRelationsAt

end Size

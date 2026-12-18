import Lib.Elimination.Arithmetic.Height
import Lib.Elimination.Tactic
import Lib.LinearAlgebra.Subspace.Avoidance

/-!
# The constants that a polynomial of bounded size involves

This file extends the bounds for algebraic elements to arbitrarily large sets of constants. An
element or polynomial has *size* `g` over a set `S` of *constants* (`smallPolyValues g S`) if it
arises, by substituting constants, from an integer polynomial of degree at most `g` and `ℓ¹`-norm at
most `2 ^ g`. A *root of size* `g` (`smallPolyRoots g S`) is a root of a nonzero one-variable
polynomial of that size. *Small* means of size `σ s`, for an increasing sequence of bounds `σ`
(`GrowthScale`); each result raises `s` by an absolute constant. Mostly `σ` *grows fast* (`σ.Absorbs
id`), which gives `2 ^ σ s ≤ σ (s + 2)`.

An element of size `g` involves at most `g * 2 ^ g` constants, by counting terms
(`IsSignedMonomialSum.exists_card_le`). Hence, in a domain, a small root over any set of small
roots is a small root (`mem_smallPolyRoots_of_subset_smallPolyRoots`). By Cramer's rule the unique
solution of a linear system in at most `σ s` unknowns, with small entries, consists of small
roots (`mem_smallPolyRoots_of_linearIndependent`). In characteristic zero, and for boundedly many
constants and variables, counting the nonzero small polynomials gives a point with bounded natural
coordinates at which none of them vanishes (`exists_not_hasSmallRelation_natCast`). These facts
are used throughout effective elimination, for example in `Lib.Elimination.Root.PrimitiveElement`.
-/

open MvPolynomial Set

namespace Size

variable {R F : Type*} [CommRing R] {σ : GrowthScale} {s g : ℕ} {S V : Set R} {a : R}
  {φ : F → R}

/-! ### Counting the constants -/

/-- A sum of `N` signed products of `d` factors, taken from `V` and the constants `φ c` with
`c ∈ S`, is such a sum with `S` replaced by a subset of at most `d * N` elements. For size `g` these
are `g * 2 ^ g`. -/
theorem IsSignedMonomialSum.exists_card_le {S : Set F} {N d : ℕ}
    (ha : IsSignedMonomialSum (φ '' S ∪ V) N d a) :
    ∃ T : Finset F, ↑T ⊆ S ∧ T.card ≤ d * N ∧ IsSignedMonomialSum (φ '' T ∪ V) N d a := by
  -- Collect the constants along the construction of the sum.
  classical
  induction ha with
  | intCast n hn => exact ⟨∅, by simp, zero_le, intCast n hn⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨T, hT, card, sum⟩, T', hT', card', sum'⟩ := And.intro ih ih'
    exact ⟨T ∪ T', by simp [*], by grw [T.card_union_le, card, card', mul_add],
      (sum.mono_left (by gcongr; simp)).add (sum'.mono_left (by gcongr; simp))⟩
  | @mul_left N _ x _ hx ha ih =>
    -- A new factor is at most one new constant, and none is needed if there is no term.
    obtain rfl | pos := N.eq_zero_or_pos
    · exact ⟨∅, by simp [ha.eq_zero rfl, zero]⟩
    obtain ⟨T, hT, card, sum⟩ := ih
    obtain ⟨c, hc, rfl⟩ | hx := hx
    · exact ⟨insert c T, by simp [*, insert_subset], (T.card_insert_le c).trans (by lia),
        (sum.mono_left (by gcongr; simp)).mul_left (by simp)⟩
    · exact ⟨T, hT, by lia, sum.mul_left (.inr hx)⟩

section Family

variable {τ : Type*} [Finite τ]

/-- **Finitely many polynomial expressions of bounded size involve boundedly many constants.** Let
each member of the finite family `b` be the value of an integer polynomial of degree at most `g` and
`ℓ¹`-norm at most `2 ^ g` at elements of `V` and constants `φ c` with `c ∈ S`. Then a subset `T` of
`S` with at most `g * 2 ^ g` elements for each member serves in place of `S`. -/
theorem exists_finset_forall_mem_smallPolyValues {b : τ → R} {S : Set F}
    (small : ∀ i, b i ∈ smallPolyValues g (φ '' S ∪ V)) :
    ∃ T : Finset F, ↑T ⊆ S ∧ T.card ≤ Nat.card τ * (g * 2 ^ g) ∧
      ∀ i, b i ∈ smallPolyValues g (φ '' T ∪ V) := by
  -- Take the union of the sets `T i` of constants of the `b i`.
  classical
  have := Fintype.ofFinite τ
  choose T subset card over_T using fun i ↦ (small i).exists_card_le
  refine ⟨Finset.univ.biUnion T, by simpa, ?_, fun i ↦ (over_T i).mono_left ?_⟩
  · simpa using Finset.univ.card_biUnion_le_card_mul T _ fun i _ ↦ card i
  · gcongr
    exact Finset.subset_biUnion_of_mem T (Finset.mem_univ i)

/-- **Finitely many algebraic elements of bounded size need boundedly many constants.** Let each
member of the finite family `b` be a root of a nonzero polynomial of degree and logarithmic height
at most `g` over a set `V` and the values of `φ` on `S`. Then a subset `T` of `S` with at most
`g * 2 ^ g` elements for each member serves in place of `S`. -/
theorem exists_finset_forall_mem_smallPolyRoots {b : τ → R} {S : Set F}
    (small : ∀ i, b i ∈ smallPolyRoots g (φ '' S ∪ V)) :
    ∃ T : Finset F, ↑T ⊆ S ∧ T.card ≤ Nat.card τ * (g * 2 ^ g) ∧
      ∀ i, b i ∈ smallPolyRoots g (φ '' T ∪ V) := by
  -- Their equations `P i` involve few constants.
  simp only [smallPolyRoots, smallUnivariatePolys, image_union, image_image, ← union_insert]
    at small ⊢
  choose P hP root using small
  obtain ⟨T, subset, few, over_T⟩ := exists_finset_forall_mem_smallPolyValues hP
  exact ⟨T, subset, few, fun i ↦ ⟨P i, over_T i, root i⟩⟩

end Family

/-- A root of size `g` over `S` is a root of size `g` over a subset of at most `g * 2 ^ g`
elements. -/
theorem exists_finset_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g S) :
    ∃ T : Finset R, ↑T ⊆ S ∧ T.card ≤ g * 2 ^ g ∧ a ∈ smallPolyRoots g T := by
  simpa using exists_finset_forall_mem_smallPolyRoots (b := fun _ : Unit ↦ a) (φ := id) (V := ∅)
    (by simpa using ha)

/-! ### Heights of small roots -/

section Height

open NumberField

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E] {S : Set E} {a : E} {K : ℝ}

/-- A root of size `σ s` over algebraic numbers of absolute logarithmic height at most `K`, where
`1 ≤ K`, has height at most `2 ^ σ (s + 3) * K`: its equation involves boundedly many of them. -/
theorem absLogHeight₁_le_two_pow_mul_of_mem_smallPolyRoots (ha : a ∈ smallPolyRoots (σ s) S)
    (hK : 1 ≤ K)
    (low : ∀ b ∈ S, absLogHeight₁ b ≤ K) : absLogHeight₁ a ≤ (2 ^ σ (s + 3) : ℕ) * K := by
  obtain ⟨T, subset, few, root⟩ := exists_finset_mem_smallPolyRoots ha
  grw [absLogHeight₁_le_card_mul_of_mem_smallPolyRoots root hK fun b hb ↦ low b (subset hb), few]
  gcongr
  exact mod_cast by small

/-- Let at most `a = σ s` algebraic numbers `y` have height at most `a K` each, where `1 ≤ K`. Then
a root of size `σ (s + 1)` over `y` has height at most `σ (s + 3) * K`. -/
theorem absLogHeight₁_le_mul_of_mem_smallPolyRoots_range {κ : Type*} [Fintype κ] {y : κ → E}
    (ha : a ∈ smallPolyRoots (σ (s + 1)) (range y)) (hK : 1 ≤ K) (card : Fintype.card κ ≤ σ s)
    (low : ∀ l, absLogHeight₁ (y l) ≤ σ s * K) : absLogHeight₁ a ≤ σ (s + 3) * K :=
  calc absLogHeight₁ a ≤ 2 * σ (s + 1) * (σ (s + 2) * K) := by
        grw [absLogHeight₁_le_of_mem_smallPolyRoots ha, σ.affineAbsLogHeight_add_one_le hK card low]
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by small) (by positivity)

/-- If `σ` grows fast (`σ.Absorbs id`), a root of size `σ s` over algebraic numbers of absolute
logarithmic height at most `K`, where `1 ≤ K`, has height at most `σ (s + 10) * K`. -/
theorem absLogHeight₁_le_mul_of_mem_smallPolyRoots (hσ : σ.Absorbs id)
    (ha : a ∈ smallPolyRoots (σ s) S)
    (hK : 1 ≤ K) (low : ∀ b ∈ S, absLogHeight₁ b ≤ K) : absLogHeight₁ a ≤ σ (s + 10) * K := by
  grw [absLogHeight₁_le_two_pow_mul_of_mem_smallPolyRoots ha hK low,
    hσ.le_of_le_two_pow (s := s + 8) (show 2 ^ σ (s + 3) ≤ _ by small)]

/-- If `σ` grows fast, the heights of at most `σ (s + 10)` roots of size `σ s` over algebraic
numbers of height at most `K`, where `1 ≤ K`, add up to at most `σ (s + 11) * K`. -/
theorem sum_absLogHeight₁_le_mul_of_mem_smallPolyRoots (hσ : σ.Absorbs id) {κ : Type*} [Fintype κ]
    (card : Fintype.card κ ≤ σ (s + 10)) {y : κ → E} (hy : ∀ l, y l ∈ smallPolyRoots (σ s) S)
    (hK : 1 ≤ K) (low : ∀ b ∈ S, absLogHeight₁ b ≤ K) :
    ∑ l, absLogHeight₁ (y l) ≤ σ (s + 11) * K :=
  calc _ ≤ σ (s + 10) * (σ (s + 10) * K) := σ.sum_le_size_mul_of_card_le card (by positivity)
        fun l ↦ absLogHeight₁_le_mul_of_mem_smallPolyRoots hσ (hy l) hK low
    _ ≤ _ := σ.mul_mul_le (by positivity) (by omega)

end Height

/-! ### Avoiding all small relations -/

/-- One hypersurface of small degree contains all small hypersurfaces. Let there be at most `σ s`
constants `S` and variables together. Then one nonzero polynomial over `k` of degree at most
`σ (s + 10)` vanishes at every point over `k` that is a zero of a nonzero polynomial of degree and
logarithmic height at most `σ s` over `S` (`HasSmallRelation`). The scale `σ` absorbs
exponentials (`hσ`), so that ten steps exceed the number of these polynomials. -/
theorem exists_forall_hasSmallRelation_eval_eq_zero {k : Type} {τ : Type*} [Field k] [Fintype τ]
    {S : Set k} (hσ : σ.Absorbs id) (finite : S.Finite) (card : S.ncard + Fintype.card τ ≤ σ s) :
    ∃ Q : MvPolynomial τ k, Q ≠ 0 ∧ Q.totalDegree ≤ σ (s + 10) ∧
      ∀ y, HasSmallRelation (σ s) S y → eval y Q = 0 := by
  obtain ⟨Q, ne, small, vanishes⟩ := exists_common_equation_of_hasSmallRelation finite card (σ s)
  exact ⟨Q, ne, (totalDegree_le_of_mem_smallPolysOver small).trans (by small),
    fun y related ↦ vanishes k y (by simpa)⟩

/-- **Lattice points without small relations.** Let `S` be a finite subset of a field of
characteristic zero, whose members and the coordinates number at most `σ s` together, in a scale
that absorbs exponentials. Then some point `n` with natural coordinates `n j ≤ σ (s + 10)` has no
relation of size `σ s` over `S`. -/
theorem exists_not_hasSmallRelation_natCast {K : Type} {ρ : Type*} [Field K] [CharZero K]
    [Fintype ρ] (hσ : σ.Absorbs id) {S : Set K} (finite : S.Finite)
    (card : S.ncard + Fintype.card ρ ≤ σ s) :
    ∃ n : ρ → ℕ, (∀ j, n j ≤ σ (s + 10)) ∧ ¬ HasSmallRelation (σ s) S ((↑) ∘ n) := by
  -- One polynomial `Q ≠ 0` of bounded degree vanishes at all points with such a relation. Avoid its
  -- zeros.
  obtain ⟨Q, ne, degree, vanishes⟩ := exists_forall_hasSmallRelation_eval_eq_zero hσ finite card
  obtain ⟨n, n_le, avoids⟩ := exists_eval_add_natCast_ne_zero ne degree Nat.cast_injective.injOn 0
  exact ⟨n, n_le, by simpa using! mt (vanishes _) avoids⟩

/-! ### Small roots over small roots -/

/-- **Transitivity** over a set `T` of any cardinality, in a domain. If `σ` grows fast
(`σ.Absorbs id`) and `T` consists of roots of size `σ r` over `S`, then a root of size `σ s` over
`T` is a root of size `σ t` over `S`, for `t` at least `r + 10` and `s + 14`. -/
theorem mem_smallPolyRoots_of_subset_smallPolyRoots [IsDomain R] (hσ : σ.Absorbs id) {T : Set R}
    {r t : ℕ} (ha : a ∈ smallPolyRoots (σ s) T) (hT : T ⊆ smallPolyRoots (σ r) S)
    (le : r + 10 ≤ t ∧ s + 14 ≤ t := by omega) :
    a ∈ smallPolyRoots (σ t) S := by
  -- The equation of `a` involves a small finite part `W` of `T`. Use transitivity over `W`.
  obtain ⟨W, subset, few, root : a ∈ smallPolyRoots (σ s) (W : Set R)⟩ :=
    exists_finset_mem_smallPolyRoots ha
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 10 := Nat.exists_eq_add_of_le' (by omega)
  have card_le : (W : Set R).ncard ≤ σ.dim (s + 4) := by
    grw [ncard_coe_finset, few]
    small
  have over_S : ↑W ⊆ smallPolyRoots (σ u) S :=
    subset_smallPolyRoots_of_le (subset.trans hT) (by omega)
  exact mem_smallPolyRoots_trans W.finite_toSet (by small) root over_S

/-- In a domain, if `σ` grows fast (`σ.Absorbs id`), an element of size `σ s` over a set `Y` of
roots of size `σ s` over `S` is a root of size `σ (s + 20)` over `S`. -/
theorem smallPolyValues_subset_smallPolyRoots [IsDomain R] (hσ : σ.Absorbs id) {Y : Set R}
    (hY : Y ⊆ smallPolyRoots (σ s) S) : smallPolyValues (σ s) Y ⊆ smallPolyRoots (σ (s + 20)) S :=
  fun _ ha ↦ mem_smallPolyRoots_of_subset_smallPolyRoots hσ
    (mem_smallPolyRoots_of_mem_smallPolyValues ha) hY

/-- Let `R` be a domain and let `σ` grow fast (`σ.Absorbs id`). Let `Q` be a polynomial of size
`σ s` over constants `C`, and let these and the `x i` be roots of size `σ s` over `S`. Then `Q(x)`
is a root of size `σ (s + 20)` over `S`. -/
theorem aeval_mem_smallPolyRoots [IsDomain R] {k τ : Type*} [CommRing k] [Algebra k R] {C : Set k}
    (hσ : σ.Absorbs id) {Q : MvPolynomial τ k} (hQ : Q ∈ smallPolysOver (σ s) C τ)
    (hC : algebraMap k R '' C ⊆ smallPolyRoots (σ s) S) {x : τ → R}
    (hx : ∀ i, x i ∈ smallPolyRoots (σ s) S) : aeval x Q ∈ smallPolyRoots (σ (s + 20)) S :=
  smallPolyValues_subset_smallPolyRoots hσ (union_subset hC (range_subset_iff.2 hx))
    (mem_smallPolyValues_iff_exists_aeval.2 ⟨Q, hQ, rfl⟩)

/-! ### Linear systems -/

variable {K ι κ : Type*} [Field K] [Fintype ι] {B : Set K}

/-- **Cramer's rule** with sizes. Let at most `σ s` linearly independent vectors `v i`, and their
combination with coefficients `x i`, have entries of size `σ s` over `B`. Each `x i` is a root of
size `σ (s + 5)` over `B`, being a quotient of two small elements. -/
theorem mem_smallPolyRoots_of_linearIndependent (card : Fintype.card ι ≤ σ s) {v : ι → κ → K}
    (free : LinearIndependent K v) (hv : ∀ i t, v i t ∈ smallPolyValues (σ s) B) {x : ι → K}
    (hx : ∀ t, ∑ i, x i * v i t ∈ smallPolyValues (σ s) B) (i : ι) :
    x i ∈ smallPolyRoots (σ (s + 5)) B := by
  -- Relations between small vectors are spanned by small ones.
  have relations : HasSmallLinearRelations (σ (s + 1)) (smallPolyValues (σ (s + 3)) B)
      {f : κ → K | ∀ t, f t ∈ smallPolyValues (σ (s + 1)) B} :=
    hasSmallLinearRelations_pi κ (σ.two_mul_sq_le _)
  -- Apply this to the `v i` and `-∑ x i v i`: the `x i` have a small common denominator.
  obtain ⟨q, small, ne, multiple⟩ : ∃ q ∈ smallPolyValues (σ (s + 3)) B, q ≠ 0 ∧
      ∀ i, q * x i ∈ smallPolyValues (σ (s + 3)) B :=
    relations.exists_mul_mem (card.trans_lt (σ.strictMono s.lt_succ_self))
      (fun i t ↦ by small [hv i t]) free
      fun t ↦ by simpa using neg_mem_smallPolyValues (by small [hx t])
  exact mem_smallPolyRoots_of_mul_pow_mem 1 small ne (by simpa using multiple i) (by small)

end Size

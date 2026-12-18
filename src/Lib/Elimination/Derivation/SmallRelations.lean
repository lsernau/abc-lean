import Lib.Definable.Correspond.Basic
import Lib.Elimination.Specialization.Evaluation
import Lib.Valuation.Place.ResIndependent

/-!
# Derivations and the tangent space to the relations of bounded size

This file compares derivations with the tangent space `relationTangentSpace g x` of a tuple `x` in a
field `F`. This is the Zariski tangent space at `x` to the zero set of its *relations of size* `g`:
the integer polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` that vanish at `x`.
*Small* means of size `σ s`, a given term of a fast growing sequence.

Derivations give tangent vectors, and in characteristic zero they give all of them when `g` is large
(`Derivation.exists_comp_eq_of_mem_relationTangent`). Over algebraically closed fields, and for at
most `σ s` vectors and coordinates, if the span of the vectors `u` contains the tangent space at
`x`, and `(x', u')` satisfies the same relations of size `σ (s + 25)` as `(x, u)`, then the span of
`u'` contains the tangent space at `x'` (`SameSmallRelationsAt.relationTangentSpace_le_span`); the
proof goes back and forth between the two fields. The two theorems are used in
`New.Corollaries.IntegerValues.Derivations` and in
`New.Curves.CanonicalClass.NumberField.KappaBound`.
-/

open MvPolynomial Module Size FunctionField

variable {F F' ι τ : Type} [Field F] [Field F'] [Fintype ι] [Fintype τ] {σ : GrowthScale}
  {s : ℕ} {x : ι → F} {u : τ → ι → F}

/-! ### Tangent vectors from derivations -/

open IntermediateField in
/-- **Tangent vectors come from derivations.** Let `F` have characteristic zero, and let `S`
generate the subfield `k`. For each tuple `y` there are a bound `g > 0` and a finite part `C` of `S`
such that every vector tangent at `y` to the hypersurfaces given by integer polynomials in the
variables and `C`, of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`, is `δ ∘ y` for a derivation
`δ` over `k`. -/
theorem Derivation.exists_comp_eq_of_mem_relationTangent [CharZero F] {S : Set F}
    {k : IntermediateField ℚ F} (hk : adjoin ℚ S = k) (y : ι → F) :
    ∃ g > 0, ∃ C : Finset F, ↑C ⊆ S ∧
      ∀ v ∈ relationTangentSpace g y C, ∃ δ : Derivation k F F, δ ∘ y = v := by
  -- The coordinates are algebraic over `S` and a transcendence basis `y ∘ e` over `k`, so they are
  -- roots of some size `σ s`, in any scale `σ`.
  subst hk
  obtain ⟨T, -, independent, algebraic⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := adjoin ℚ S) y
  let e : T → ι := (↑)
  let σ := GrowthScale.slowest
  have over_union (l) : IsAlgebraic (adjoin ℚ (S ∪ .range (y ∘ e))) (y l) := by
    rw [← adjoin_adjoin_left]
    exact algebraic l
  obtain ⟨s, small⟩ : ∃ s, ∀ l, y l ∈ smallPolyRoots (σ s) (S ∪ .range (y ∘ e)) :=
    (Filter.eventually_all.2 fun l ↦
      σ.strictMono.tendsto_atTop.eventually (eventually_mem_smallPolyRoots (over_union l))).exists
  -- A finite part `C` of `S` suffices.
  rw [← S.image_id] at small
  obtain ⟨C, constants, -, root⟩ := exists_finset_forall_mem_smallPolyRoots small
  rw [Set.image_id] at root
  refine ⟨σ (s + 2), σ.one_le _, C, constants, fun v hv ↦ ?_⟩
  -- Prescribe `δ` on the basis. It kills `C`, so `δ ∘ y` is tangent to the relations over `C`.
  obtain ⟨δ, agree : ∀ t, δ (y (e t)) = v (e t)⟩ :=
    Derivation.exists_apply_eq_of_algebraicIndependent independent (v ∘ e)
  have tangent : δ ∘ y ∈ relationTangentSpace (σ (s + 2)) y C := δ.comp_mem_relationTangentSpace
    (fun c hc ↦ ⟨⟨c, subset_adjoin ℚ S (constants hc)⟩, rfl⟩) y
  -- Two tangent vectors that agree on the basis are equal.
  exact ⟨δ, injOn_funLeft_relationTangentSpace root tangent hv (funext agree)⟩

/-! ### Spanning families -/

/-- **Spanning the tangent space is an algebraic condition.** A *relation of size* `g` is an integer
equation of degree and logarithmic height at most `g`, and `σ` is a fast growing sequence of sizes.
Let the span of the vectors `u` contain the tangent space to the relations of size `σ s` of `x`,
where the numbers of vectors and of coordinates are at most `σ s`. Let `x'` and `u'` satisfy the
same relations of size `σ (s + 25)` as `x` and `u`; here `S` pairs the corresponding entries, and
both fields are algebraically closed. Then the span of `u'` contains the tangent space to the
relations of size `σ s` of `x'`. Each of the two choices of partners costs `11` of the `25`
steps. -/
theorem Size.SameSmallRelationsAt.relationTangentSpace_le_span [IsAlgClosed F] [IsAlgClosed F']
    {S : Set (F × F')} (same : SameSmallRelationsAt σ S (s + 25))
    (spans : relationTangentSpace (σ s) x ≤ .span F (Set.range u))
    (card_τ : Fintype.card τ ≤ σ s) (card : Fintype.card ι ≤ σ s)
    {x' : ι → F'} (hx : ∀ i, (x i, x' i) ∈ S)
    {u' : τ → ι → F'} (hu : ∀ a i, (u a i, u' a i) ∈ S) :
    relationTangentSpace (σ s) x' ≤ .span F' (Set.range u') := by
  -- A tangent vector `w'` at `x'` has a partner `w`, which is tangent at `x`.
  intro w' tangent'
  obtain ⟨w, back : SameSmallRelationsAt σ (S ∪ pairs w w') (s + 14)⟩ :=
    same.exists_union_pairs_left (by small) w'
  have hw (i) : (w i, w' i) ∈ pairs w w' := ⟨i, rfl⟩
  have tangent : w ∈ relationTangentSpace (σ s) x := by
    rw [mem_relationTangentSpace] at tangent' ⊢
    intro ρ size root
    have root' : aeval x' ρ = 0 := ((same.of_le le_self_add).sameSmallRelations _
      (size.aeval_mem_smallPolyValues_pairs hx)).1 root
    exact ((back.of_le
      (by omega)).sameSmallRelations.derivAlong_eq_zero_iff card size (.inl <| hx ·)
      (.inr <| hw ·)).2 (tangent' ρ size root')
  -- So `w = ∑ c a • u a`. The `c a` have partners `c' a`, which satisfy the same equations.
  obtain ⟨c, sum⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (spans tangent)
  obtain ⟨c', -, -, forth : SameSmallRelations (σ (s + 3)) (S ∪ pairs w w' ∪ pairs c c')⟩ :=
    back.exists_union_pairs (by small) c
  have hc (a) : (c a, c' a) ∈ pairs c c' := ⟨a, rfl⟩
  have entry (i) : ∑ a, c' a * u' a i = w' i := by
    simpa [← sum, Prod.fst_sum, Prod.snd_sum, sub_eq_zero] using
      forth (∑ a, (c a, c' a) * (u a i, u' a i) - (w i, w' i)) (by small)
  exact (Submodule.mem_span_range_iff_exists_fun F').2 ⟨c', funext (by simpa using entry)⟩

import New.Period.Translates.Determinant.Liouville

/-!
# The interpolation determinant

This is the determinant argument in step 16, *Large orbits*, on which the two translates lemma
rests. Let `x` be isogenous to the algebraic point `y` modulo `p`. By Liouville's inequality a form
of small degree and height with zeros of high order at the *neighbours* of `x`, certain Hecke images
of its Galois conjugates, vanishes at `y` (`ForcesZeroAt`). Take spaces `V x j` of vectors; in use,
these are the linear conditions for a combination of auxiliary forms to vanish to order `j` at the
images of `x` under a set of Hecke maps. Let `V y j` lie in the span of values at `y` of vectors of
such forms whose jets at each `x` lie in the `V x` (`HasDominatedJets`). Let the forms have degree
and logarithmic height `e`, and the vectors at most `2 ^ e` entries.

Main result (`ForcesZeroAt.exists_sum_finrank_le`): the dimension `ρ` of `V y j` is at most twice
that of `V z j'` at some neighbour `z`, if `j' ≥ 2 c (3 e + 1) + e` for the slope `c` of
`ForcesZeroAt`; the same holds for the sums of the dimensions over finitely many families. Otherwise
a minor of size `ρ` of the matrix of these vectors that is nonzero at `y` has degree and height at
most `2 ρ e`, but an order at least `(j' - e) ρ / 2` at all neighbours. The hypothesis passes to
sums and tensor products of families (`JetConditions.Defs`), which is how
`SliceIsogeny.DeterminantOnPowers` uses the theorem.
-/

open Matrix Module Submodule

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {y : D.domain} {ι : Type}
  {j e ρ : ℕ}

namespace HasDominatedJets

variable {V : D.domain → ℕ → Submodule ℂ (ι → ℂ)}

/-- **The auxiliary form.** Let spaces `V x j` of conditions have dominated jets: `V y j` lies in
the span of the values at `y` of vectors of forms of degree and logarithmic height `e`
(`IsDominatedForm`), whose jets of order below `m` at `x` lie in `V x i` for `i ≥ m + e`. Let
`ρ ≤ 2 ^ e` be the dimension of `V y j`. Then some function `f`, in the proof a minor of size `ρ` of
the matrix of these vectors, has the following properties.
* It is a form of degree `ρ e` and logarithmic height `2 ρ e`.
* It is not zero at `y`.
* At each `x` it is a sum of products of `ρ - c` functions of order `≥ m`, if `V x i` has the
  dimension `c < ρ` for some `i ≥ m + e`. -/
theorem exists_form_ne_zero_vanishing [Finite ι]
    (h : T.HasDominatedJets V y j e) (hρ : ρ = finrank ℂ (V y j)) (ρ_le : ρ ≤ 2 ^ e) :
    ∃ f, T.IsDominatedForm (ρ * (e + e)) (ρ * e) f ∧ f.1 y ≠ 0 ∧
      ∀ (x : D.domain) m, ∀ i ≥ m + e, f ∈ D.vanishingIdeal x m ^ (ρ - finrank ℂ (V x i)) := by
  -- At `y` some `ρ` columns `g` have a nonzero minor `M`, in some rows `p`.
  obtain ⟨column, mem, p, det_ne⟩ := exists_det_ne_zero_of_le_finrank (hρ.trans_le (finrank_mono h))
  choose g dominated jets column_eq using mem
  let M := (of g)ᵀ.submatrix p id
  replace det_ne : evalAtPoint y M.det ≠ 0 := by
    rw [AlgHom.map_det]
    simpa only [← column_eq] using! det_ne
  -- The jets of order below `m` at `x` of the columns are among the `c` conditions there. So after
  -- row operations `ρ - c` rows vanish to order `m`.
  exact ⟨M.det, .det (fun i i' ↦ dominated i' (p i)) ρ_le, det_ne,
    fun x m i le ↦ det_submatrix_mem_pow_of_jets_col_le (jets · x m i le) p⟩

end HasDominatedJets

/-- **The determinant step.** Let the set `Z` force dominated forms to vanish at `y` with the slope
`c` (`ForcesZeroAt`). Let finitely many families `V o` of spaces of vectors with at most `2 ^ e`
entries have dominated jets, of degree and logarithmic height `e` (`HasDominatedJets`). Then for
each order `j' ≥ 2 c (3 e + 1) + e` there is a `z ∈ Z`, depending on `j'`, at which the dimensions
of the `V o z j'` add up to at least half the sum of those of the `V o y j`. -/
theorem ForcesZeroAt.exists_sum_finrank_le [Fintype ι] {c Z} (forces : T.ForcesZeroAt c Z y)
    {O : Type} [Fintype O] {V : O → D.domain → ℕ → Submodule ℂ (ι → ℂ)}
    (jets : ∀ o, T.HasDominatedJets (V o) y j e) (card : Fintype.card ι ≤ 2 ^ e) {j'}
    (order : 2 * c * (3 * e + 1) + e ≤ j') :
    ∃ z ∈ Z, ∑ o, finrank ℂ (V o y j) ≤ 2 * ∑ o, finrank ℂ (V o z j') := by
  -- Suppose not. For each `o` take a minor `f o` of the size `dim (V o y j)`. These add up to `ρ`.
  by_contra! lt
  set ρ := ∑ o, finrank ℂ (V o y j)
  have rank_le (o) : finrank ℂ (V o y j) ≤ 2 ^ e := (finrank_le _).trans (by simpa)
  choose f dominated ne vanishes using fun o ↦
    (jets o).exists_form_ne_zero_vanishing rfl (rank_le o)
  -- Their product is a dominated form, nonzero at `y`; degrees and heights add.
  have product : T.IsDominatedForm (ρ * (e + e)) (ρ * e) (∏ o, f o) := by
    simpa only [ρ, Finset.sum_mul] using .prod dominated
  have F_ne : evalAtPoint y (∏ o, f o) ≠ 0 :=
    (map_prod ..).trans_ne (Finset.prod_ne_zero_iff.2 fun o _ ↦ ne o)
  refine F_ne (forces _ _ _ product fun z hz ↦ ?_)
  -- At `z ∈ Z` it is a product of `k > ρ / 2` functions of order `2 c (3 e + 1)`.
  let k := ∑ o, (finrank ℂ (V o y j) - finrank ℂ (V o z j'))
  have power : ∏ o, f o ∈ D.vanishingIdeal z (2 * c * (3 * e + 1)) ^ k := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun o _ ↦ vanishes o z _ j' order
  have left : ρ ≤ k + ∑ o, finrank ℂ (V o z j') :=
    (Finset.sum_le_sum fun o _ ↦ le_tsub_add).trans_eq Finset.sum_add_distrib
  have half : ρ + 1 ≤ 2 * k := by linarith [lt z hz]
  have high := calc c * (ρ * (e + e) + ρ * e + 1)
    _ ≤ c * ((ρ + 1) * (3 * e + 1)) := Nat.mul_le_mul_left c (by lia)
    _ ≤ 2 * c * (3 * e + 1) * k := by grw [half]; lia
  exact Ideal.pow_le_pow_right high (by rwa [pow_mul])

end HermitianDatum.CongruenceTower

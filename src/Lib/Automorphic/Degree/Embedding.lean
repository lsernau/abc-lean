import Lib.Automorphic.Series.Generation

/-!
# Projective embeddings of bounded size

This file collects in one predicate the bounds that describe the Baily–Borel embedding of `Γ \ X`,
for the hermitian symmetric domain `X = D.domain` and an arithmetic group `Γ` of level three.
`IsEmbeddingOfSizeLE Γ w Δ z` says that the cusp forms `z` of weight `w` are generators
(`GeneratesForms`), which embed `Γ \ X` by `Lib.Automorphic.BailyBorel.Embedding`, and that `Δ`
bounds `w`, their number and the index of `Γ`. As only cusp forms are used, the closure of the image
need not be the Baily–Borel compactification.

In each large weight every basis of the cusp forms is such a family, with `Δ` bounded in terms of
the weight, the rank and discriminant of `D`, and the index of `Γ`
(`IsFormBasis.isEmbeddingOfSizeLE`). The predicate is the standing hypothesis of the effective
results on Shimura varieties.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10 (as stated in Milne, Shimura varieties and moduli, 2011, Thm 4.2; Introduction to Shimura
varieties, Thm 3.12).
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The forms `z` of weight `w` are generators (`GeneratesForms`) for the group `Γ` of level three,
so they map `Γ \ X` to projective space, and `Δ` bounds the *size* of this embedding: the index of
`Γ`, the weight and the number of forms. With the discriminant of `D` these bound the degree of the
image (`finrank_formSpace_le`). -/
structure IsEmbeddingOfSizeLE (Γ : Subgroup D.aut) (w Δ : ℕ) {κ : Type} [Fintype κ]
    (z : (Fin n → ℝ) → κ → ℂ) : Prop extends D.GeneratesForms Γ w z where
  index_le : Γ.index ≤ Δ
  weight_le : w ≤ Δ
  card_le : Fintype.card κ ≤ Δ

variable {D} {Γ : Subgroup D.aut} {w Δ : ℕ} {κ : Type} [Fintype κ]
    {z : (Fin n → ℝ) → κ → ℂ}

/-- An embedding of size at most `Δ` has size at most every larger number. -/
theorem IsEmbeddingOfSizeLE.mono (hz : D.IsEmbeddingOfSizeLE Γ w Δ z) {Δ' : ℕ} (le : Δ ≤ Δ') :
    D.IsEmbeddingOfSizeLE Γ w Δ' z :=
  { hz with
    index_le := hz.index_le.trans le
    weight_le := hz.weight_le.trans le
    card_le := hz.card_le.trans le }

/-- **Effective Baily–Borel embedding.** Let `Γ` be an arithmetic group of level three. In each
large weight (`IsLargeWeight`) a basis of the cusp forms is a family of generators
(`GeneratesForms`), so it embeds `Γ \ X` in projective space (`GeneratesFormsLocally.toModel`). The
bounds are terms of a fast growing sequence `τ`: if `τ s` bounds the discriminant, and `τ (s + 80)`
the weight and the index, the size is at most `τ (s + 90)`. The rank `n` has `3 ^ n ≤ τ.dim s`. -/
theorem IsFormBasis.isEmbeddingOfSizeLE {τ : GrowthScale} {s : ℕ} (hz : D.IsFormBasis Γ w z)
    (disc : D.DiscrLE τ s) (large : D.IsLargeWeight w) (three : Γ ≤ D.congruenceSubgroup 3)
    [Γ.FiniteIndex] (hΓ : Γ.index ≤ τ (s + 80)) (hw : w ≤ τ (s + 80)) :
    D.IsEmbeddingOfSizeLE Γ w (τ (s + 90)) z where
  toGeneratesForms := ⟨hz.toSpansCuspForms, large, inferInstance, three⟩
  index_le := hΓ.trans (by small)
  weight_le := hw.trans (by small)
  -- The dimension of the space of forms of weight `w` bounds the number of the `z_i`.
  card_le := (hz.card_le.trans (finrank_formSpace_le disc w)).trans
    (by small [D.dim_le_rank.trans disc.dim_le])

end HermitianDatum

import Lib.Elimination.Ideal.Cramer
import Lib.Elimination.Specialization.Partner

/-!
# Factors of polynomials of bounded size in two fields

Absolute irreducibility passes from one field to another. A polynomial has *size* `g` over a set `S`
of constants if it is an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` in
the variables and in elements of `S`. A set `S` of pairs in `K × K'` is viewed as two families, one
in each field. They have the *same relations* of size `g` (`SameSmallRelations`) if the same integer
polynomials of size `g` vanish at both. A polynomial over `S` has two projections. If `K` is
algebraically closed and the families have the same relations of a large enough size, then
irreducibility of the first projection implies that of the second
(`SameSmallRelationsAt.irreducible_map_snd`). Indeed the factors of the second have boundedly many
coefficients, so these can be matched in `K` with the same relations, which factors the first. This
is used for copies of plane curves over a second field.

Reference: E. Noether, 1922; Ostrowski, *Zur arithmetischen Theorie der algebraischen Größen*, 1919.
-/

open MvPolynomial Set

namespace Size

variable {K K' τ : Type*} [Field K] [Field K'] {σ : GrowthScale} {s g : ℕ}

/-- If two families have the same relations of size `g`, one projection of a polynomial of size `g`
over them is a nonzero constant if and only if the other is. -/
theorem SameSmallRelations.isUnit_map_iff {S : Set (K × K')} {G : MvPolynomial τ (K × K')}
    (h : SameSmallRelations g S) (hG : G ∈ smallPolysOver g S τ) :
    IsUnit (map (RingHom.fst K K') G) ↔ IsUnit (map (RingHom.snd K K') G) := by
  simp only [isUnit_iff_totalDegree_of_isReduced, isUnit_iff_ne_zero, ← mem_support_iff,
    totalDegree, h.support_map_eq hG]

/-- **Transfer of absolute irreducibility.** Let `K` be algebraically closed, and let `S` be a
finite family of pairs at whose two projections the same integer polynomials of size `σ t` vanish,
where `t ≥ s + 20`; the scale `σ` absorbs exponentials (`σ.Absorbs id`). Let `G` have size `σ s`
over `S` and at most `σ s` variables. If its projection to `K` is irreducible, then so is its
projection to `K'`. The twenty spare steps allow adjoining the coefficients of two factors to
`S`. -/
theorem SameSmallRelationsAt.irreducible_map_snd {S : Set (K × K')} [Fintype τ] [IsAlgClosed K]
    {t : ℕ} (h : SameSmallRelationsAt σ S t) (card : Fintype.card τ ≤ σ s)
    {G : MvPolynomial τ (K × K')} (hG : G ∈ smallPolysOver (σ s) S τ)
    (irreducible : Irreducible (map (RingHom.fst K K') G)) (le : s + 20 ≤ t := by omega) :
    Irreducible (map (RingHom.snd K K') G) := by
  -- The factors over `K'` have bounded degree, so they lift to polynomials `H` of bounded size
  -- over more pairs. The projections of the `H` to `K` are then factors over `K`.
  replace h := h.of_le le
  have low : SameSmallRelations (σ s) S := (h.of_le le_self_add).sameSmallRelations
  refine ⟨(low.isUnit_map_iff hG).not.1 irreducible.not_isUnit, fun B D factors ↦ ?_⟩
  have ne_zero : map (.snd K K') G ≠ 0 := (low.map_eq_zero_iff hG).not.1 irreducible.ne_zero
  have deg (i) : (![B, D] i).totalDegree ≤ σ s :=
    calc (![B, D] i).totalDegree ≤ (map (.snd K K') G).totalDegree :=
          totalDegree_le_of_dvd_of_isDomain (by fin_cases i <;> simp [factors]) ne_zero
      _ ≤ G.totalDegree := totalDegree_map_le ..
      _ ≤ σ s := totalDegree_le_of_mem_smallPolysOver hG
  obtain ⟨S', subset, ⟨-, -, alike⟩, lift⟩ :=
    h.exists_small_polynomial_of_totalDegree_le card deg (σ.two_le s)
  choose H hH snd_H using lift
  -- The small polynomial `G - H₀ H₁` vanishes over `K'`, hence over `K`.
  have small : G - H 0 * H 1 ∈ smallPolysOver (σ (s + 9)) S' τ := by
    small [smallPolysOver_mono le_rfl subset hG]
  have zero : map (.snd K K') (G - H 0 * H 1) = 0 := by simp [snd_H, factors]
  have copy : map (.fst K K') G = map (.fst K K') (H 0) * map (.fst K K') (H 1) := by
    simpa [sub_eq_zero] using (alike.map_eq_zero_iff small).2 zero
  have unit (i) : IsUnit (map (.fst K K') (H i)) ↔ IsUnit (![B, D] i) :=
    snd_H i ▸ alike.isUnit_map_iff (mem_smallPolyValues_of_le (hH i) (by omega))
  exact (irreducible.isUnit_or_isUnit copy).imp (unit 0).1 (unit 1).1

end Size

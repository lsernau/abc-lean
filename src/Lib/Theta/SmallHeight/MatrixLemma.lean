import Lib.Theta.Height.Canonical
import Lib.Theta.Estimates.Size

/-!
# The matrix lemma: an abelian variety of small height has small periods

This file proves a polynomial form of the matrix lemma: the periods of a principally polarised
abelian variety are bounded by a polynomial in its height and in the degree of its field of
definition. Let `τ` be a
period matrix of genus `g` that is reduced (`Re τ` has entries in `[-1/2, 1/2]`, and `Im τ` is
bounded below). Its *theta nulls* of level `M` are the values at `0` of the theta functions with
characteristics `c / M`, `c ∈ (ℤ/M)^(2g)`. For `M = 4` their ratios lie in the field of moduli `k`
of level `2 M² = 32`. Suppose that `τ` has finitely many conjugates with level-`32` structure, `d`
in number, so that `k` is a number field of degree at most `d`.

Then the matrix of multiplication by `i` in the basis of periods has entries bounded by a
polynomial, depending only on `g`, in `d` and the height of these theta nulls
(`IsReduced.abs_complexStructure_le_of_height_le`). The statement expresses this by a sequence of
bounds `σ`, each at least a power of the one before (`GrowthScale`): data at most `σ s` give entries
at most `σ (s + 20)`. For the proof, Liouville's inequality bounds from below the theta nulls in a
product that is a cusp form, and this bounds `det Im τ` from above. The lemma is used for bounds on
endomorphisms and for the Lang–Silverman inequality.

Reference: Masser's matrix lemma (Small values of heights on families of abelian varieties, 1987),
as in Pazuki, Theta height and Faltings height, 2012; Autissier, Un lemme matriciel effectif, 2013,
Thm 1.1.
-/

open Matrix Module NumberField

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {M : ℕ} [NeZero M]
    {σ : GrowthScale} {s : ℕ}

/-- If `4 ∣ M` and the theta nulls of level `M` have algebraic ratios, then the height
of the theta nulls of level four, which are among them, is at most the height of those of level
`M`. -/
theorem absLogHeight_thetaNull_four_le {k : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ k]
    (ratios : HasRatiosIn k (τ.thetaNull M)) (dvd : 4 ∣ M) :
    absLogHeight (τ.thetaNull 4) ≤ absLogHeight (τ.thetaNull M) :=
  ratios.absLogHeight_le_of_proportional (f := (·.raiseLevel M))
    ⟨1, one_ne_zero, funext fun c => by simpa using τ.thetaNull_raiseLevel dvd c⟩

/-- The periods are polynomially bounded by a measure `Y ≥ 0` of how near `τ` is to the boundary of
the moduli space. Let `4 ∣ M`. Suppose that in each class modulo two some theta constant of level
four is at least `exp (-Y)` times the largest one of level `M` (`far`). Then at every reduced point
`γ • τ` the matrix of multiplication by `i` on the periods has entries at most `C (1 + Y) ^ (2 g)`
in absolute value. The constant `C` depends only on `g`. It is stated as the term `σ (s + 18)` of
any fast-growing sequence of bounds `σ` (`GrowthScale`) for which `g` is small (`g ≤ σ.dim s`). -/
theorem IsReduced.abs_complexStructure_le_of_isFarFromZeroLocus {γ : symplecticGroup ι ℤ}
    (reduced : (γ • τ).IsReduced) (dvd : 4 ∣ M)
    (card_le : Fintype.card ι ≤ σ.dim s) {Y : ℝ} (hY : 0 ≤ Y)
    (far : IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y) (i j) :
    |(γ • τ).complexStructure i j| ≤ σ (s + 18) * ((1 + Y) ^ Fintype.card ι) ^ 2 := by
  -- The error of the naive height is at most linear in `Y`. So `det Im τ`, and with it each entry,
  -- is at most a constant times this power `P`.
  set g := Fintype.card ι
  set P := ((1 + Y) ^ g) ^ 2
  have error_le : τ.localHeightError (NormedField.toAbsoluteValue ℂ) 2 + 1 ≤
      5 * (g + 1) * (1 + Y) := by
    linarith [localHeightError_le_of_isFarFromZeroLocus dvd far, mul_nonneg g.cast_nonneg hY,
      g.cast_nonneg (α := ℝ)]
  have det_le : (γ • τ).imPart.det ≤ σ (s + 12) * P := by
    have nonneg := τ.localHeightError_nonneg (w := NormedField.toAbsoluteValue ℂ)
    grw [det_imPart_smul_le, error_le, ← mul_assoc, mul_pow _ (1 + Y), ← mul_assoc, mul_pow]
    gcongr
    small
  have one_le : 1 ≤ P := one_le_pow₀ (one_le_pow₀ (le_add_of_nonneg_right hY))
  let c : ℝ := 2 * reductionConstant g
  calc _ ≤ (c ^ g * σ (s + 12) + c * g) * P := by
        grw [reduced.abs_complexStructure_le, det_le, add_mul, mul_assoc (c ^ g),
          ← le_mul_of_one_le_right (a := c * g) (by positivity) one_le]
    _ ≤ σ (s + 18) * P := by
      gcongr
      small [c, reductionConstant_le σ card_le]

/-- **The matrix lemma**, in a polynomial form: the periods are polynomially bounded by the degree
and the height. Let `τ`
be reduced of genus at most `σ.dim s`, let it have at most `σ s` conjugates with level-`32`
structure, and let its theta nulls of level four have height at most `σ s`. Then the entries of its
complex structure are at most `σ (s + 20)` in absolute value. -/
theorem IsReduced.abs_complexStructure_le_of_height_le (reduced : τ.IsReduced)
    (card_le : Fintype.card ι ≤ σ.dim s)
    (index : (τ.levelStabilizer 32).index ∈ Set.Icc 1 (σ s))
    (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s) (i j) :
    |τ.complexStructure i j| ≤ σ (s + 20) := by
  -- The ratios of the theta nulls lie in the field of moduli `k`, which has small degree.
  let k := τ.fieldOfModuli 32
  obtain ⟨_, degree_le⟩ : NumberField k ∧ finrank ℚ k ≤ σ s := numberField_fixedPoints index
  have ratios : HasRatiosIn k (τ.thetaNull 4) := hasRatiosIn_fieldOfModuli
  -- Some product of theta nulls that is a cusp form does not vanish at `τ`. By Liouville's
  -- inequality none of its factors is small.
  have far : IsFarFromZeroLocus (cuspSupports ι 4) (τ.thetaNull 4)
      (finrank ℚ k * absLogHeight (τ.thetaNull 4)) :=
    (ratios.closedBall_of_finrank_mul_absLogHeight_le le_rfl).isOffZeroLocus
      (τ.isOffZeroLocus_thetaNull dvd_rfl)
  have nonneg : 0 ≤ absLogHeight (τ.thetaNull 4) := absLogHeight_nonneg _
  rw [← one_smul (symplecticGroup ι ℤ) τ] at reduced ⊢
  refine (reduced.abs_complexStructure_le_of_isFarFromZeroLocus dvd_rfl card_le
    (by positivity) far i j).trans ?_
  small

end SiegelSpace

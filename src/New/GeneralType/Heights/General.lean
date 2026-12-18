import Lib.Birational.Effective.Theorem
import Lib.Elimination.Specialization.GenericUpTo
import Lib.Projective.FinitePoints
import New.GeneralType.BigPairs.BoundaryPrimes
import New.GeneralType.BigPairs.Main

/-!
# Heights on varieties of logarithmic general type

**The folder** puts the general type bound of `BigPairs.Main` into
forms in the direction of the Bombieri–Lang and Lang–Vojta conjectures. This file, the main one,
makes its constants explicit. `Projective` derives, in positive dimension and without boundary,
one hypersurface that contains all points over fields of bounded degree and discriminant,
`Hyperbolic` the bound on hyperbolic varieties (from the folder
`New.GeneralType.Hyperbolic`), `Algorithm` its computability, and `IntegralPoints` finiteness over
finitely generated fields. `Algorithm` reads `Hyperbolic`, which reads `IntegralPoints`.

A variety `X` over `k` is given by generators `X.x` of its function field `K`. The boundary `Δ` is
the set of common zeros of forms `B j` in the `X.x`, read as homogeneous coordinates
(`commonZeroValuations`). Let the data have size `g`, and let `y` be a point over a number field
`F ⊇ k`, which meets `Δ` at the primes `S` whose valuation rings lie in
`commonZeroValuations y B e`. The bound (`RelativeHeightLE`) is
`h_F(y) ≤ G g · ∑_{v ∈ S} log N(v) + G (g + [F : ℚ]) (1 + log |D_F|)`, where `h_F = [F : ℚ] h`. For
`ℙ¹` minus `0`, `1`, `∞` it is a weak form of the abc conjecture. There are two main results.
* If `|m (K_X + Δ)|` is generically finite for a bounded `m`, the bound holds off small
  hypersurfaces, where `y` is generic (`AffineModel.exceptional_or_relativeHeightLE`, the
  version to quote). If `K_X + Δ` is big, effective bigness gives such an `m`
  (`IsOfLogGeneralType.exists_hasBigPluricanonicalSystem`).
* Any point off `Δ` is generic on some small variety: impose its small equations, one after
  another. If that variety is of logarithmic general type, the point satisfies the bound
  (`exists_subvariety_relativeHeightLE_of_isOfLogGeneralType`).

## Glossary

* Size `g` (`PolySizeLE`): degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. In `smallPolysOver g C`
  members of `C` may be substituted for further variables.
* Small root (`smallPolyRoots g C`): a root of a nonzero polynomial of size `g` over `C`. So
  `smallPolyRoots g ∅` consists of the algebraic numbers *of size* `g`, such as `√2` for `g = 2`. On
  the curve `x² = t⁵ + 1` the function `x` lies in `smallPolyRoots 5 {t}`.
* Exceptional (`HasSmallRelation g ∅ t`): the tuple `t` is a zero of a nonzero integer polynomial
  of size `g`.
* Parameters: the transcendence basis chosen among the coordinates of `X`.
* Level `s` (`AffineModel.smallFunctions`): a small root of size `σ s` over the parameters,
  where `σ` is a fast growing sequence; `IsSmallModel` says that the coordinates have level `s`.
  The data have level `O(g)`, and *small* means of such a level. There are no constants.
* Point: a tuple `y` that satisfies the equations of `X.x` (`SpecializesOver`), or the evaluation
  `z` of the functions defined there, a homomorphism from a subring of `K` to `F`
  (`Specialization`).
* Generic up to level `t` (`AffineModel.IsGenericAtLevel`, hypothesis `tame`): all functions
  of level `t` are defined at the point; so it lies on no small hypersurface.
* `HasBigPluricanonicalSystem k K m Δ`: the map given by `|m (K_X + Δ)|` is generically finite.
* `G`: any function with `ack 8 (g + 1) ≤ G g`. Each row of the Ackermann function pays for the one
  below, and only their computability matters: `ack 6` bounds `m` (effective bigness), applying it
  costs one level of `σ`, and `ack 8` bounds `σ` at the levels in use.
-/

namespace FunctionField

open MvPolynomial NumberField IsDedekindDomain Module Height Size Set

variable {k K F ν ρ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Field F] [NumberField F]
  [Algebra k F] [Finite ν] {g : ℕ} {y : ν → F} {B : ρ → MvPolynomial ν k} {e : ρ → ℕ}

/-- The shape of the height bounds for data of size `g`, an inequality of Vojta's type:
the height of `y` relative to `F`, that is, not divided by `[F : ℚ]`, is at most
`G g · ∑ log N(v) + G (g + [F : ℚ]) · (1 + log |D_F|)`, summed over the primes `v` modulo which `y`
is a common zero of the forms `B j` of degrees `e j`. For `ℙ¹` minus three points, these are the
primes of `a b c`. -/
def RelativeHeightLE (G : ℕ → ℕ) (g : ℕ) (B : ρ → MvPolynomial ν k) (e : ρ → ℕ) (y : ν → F) :
    Prop :=
  logHeight y ≤
    G g * boundaryPrimeSum y B e + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

variable {G : ℕ → ℕ}

omit [CharZero k] in
/-- The bound depends only on the projective point `y`, so it may be proved in an affine chart. -/
theorem RelativeHeightLE.of_div (hB : ∀ j, (B j).IsHomogeneous (e j)) {c : F} (hc : c ≠ 0)
    (bound : RelativeHeightLE G g B e (y · / c)) : RelativeHeightLE G g B e y := by
  have height_eq : logHeight (y · / c) = logHeight y := by
    simpa only [div_eq_inv_mul] using! logHeight_smul_eq_logHeight y (inv_ne_zero hc)
  rwa [RelativeHeightLE, height_eq, boundaryPrimeSum, commonZeroValuations_div hB hc] at bound

/-- **The height bound at a generic point**, from which the two main results follow. Let `Δ` be the
common zeros on a variety `X` of forms `B j`, not all zero on `X`, and let `|m (K_X + Δ)|` be
generically finite. Then a generic point `z` of `X` over `F` has relative height at most
`G g ∑ log N(v) + G (g + [F : ℚ]) (1 + log |D_F|)`, where `v` runs over the primes modulo which it
lies in `Δ`.

The `B j` have size `g` over algebraic numbers of size `g` (`forms`). The coordinates have a level
`t ≥ g` on a scale `σ` that absorbs `ack 6` (`hσ`). The general type bound is applied at the level
`t + 30` of the quotients `x i ^ e j / B j (x)`. It asks for a point generic for `1000` more levels
(`tame`) and gives the factor `σ (t + 50)`; passing to relative heights over a field of degree `d`
costs `d + 20` levels, and `G` exceeds these sizes (`room`). Evaluation at the point is
`k`-linear (`hom`). By effective bigness, the bound `m ≤ ack 6 (g + 4)` can be met on every pair of
logarithmic general type in `g + 1` coordinates. -/
theorem AffineModel.IsGenericAtLevel.relativeHeightLE {σ : GrowthScale}
    {X : AffineModel k K ν} {t : ℕ} {z : Specialization K F}
    (tame : X.IsGenericAtLevel σ t (t + 1030) z) (hσ : σ.Absorbs (ack 6))
    (hom : IsAlgHomOn k z z.domain) (le_t : g ≤ t)
    (room : ∀ d, σ (t + 50 + d + 20) ≤ G (g + d))
    (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ B j ∈ smallPolys g ν)
    (proper : ∃ j, aeval X.x (B j) ≠ 0)
    (big : ∃ m ≤ ack 6 (g + 4), HasBigPluricanonicalSystem k K m (commonZeroValuations X.x B e)) :
    RelativeHeightLE G g B e (z ∘ X.x) := by
  -- The forms have level `t`. So their values, and powers of coordinates over these, are small.
  have g_le : g ≤ σ t := le_t.trans σ.strictMono.le_apply
  have small (j) : B j ∈ smallPolysOver (σ t) (smallPolyRoots (σ t) (∅ : Finset k)) ν :=
    smallPolysOver_mono g_le (smallPolyRoots_mono g_le (empty_subset _)) (forms j).2
  have value_small (j) : aeval X.x (B j) ∈ X.smallFunctions σ (t + 20) :=
    tame.aeval_mem_smallFunctions hσ.id_of_ack (small j)
  have quotient (i j) : X.x i ^ e j / aeval X.x (B j) ∈ X.smallFunctions σ (t + 30) := by
    obtain zero | ne := eq_or_ne (B j) 0
    · simp [zero, zero_mem_smallPolyRoots]
    -- The exponent is bounded, and powers and quotients cost a few levels each.
    have degree_le : e j ≤ σ t :=
      ((forms j).1.totalDegree ne).ge.trans (totalDegree_le_of_mem_smallPolysOver (small j))
    small [tame.x_mem i, value_small j, degree_le]
  -- So the point meets the boundary only at the finitely many boundary primes `S`.
  set S := {v : HeightOneSpectrum (𝓞 F) | v.valuationRing ∈ commonZeroValuations (z ∘ X.x) B e}
  have off : ∃ j, aeval (z ∘ X.x) (B j) ≠ 0 :=
    proper.imp fun j ↦ mt (tame.aeval_eq_zero hom (small j) ·)
  have tame' : X.IsGenericAtLevel σ (t + 30) (t + 30 + 1000) z := tame.mono le_self_add
  have good : X.MeetsBoundaryOnlyAt σ (t + 30) (commonZeroValuations X.x B e) z S :=
    tame'.meetsBoundaryOnlyAt_commonZeroValuations hom quotient off
  -- Applying `ack 6` costs one level, so `m` is below the size at level `t + 30`.
  obtain ⟨m, hm, big⟩ := big
  replace hm : m ≤ σ.dim (g + 4 + 1) := hm.trans (hσ _ _ σ.strictMono.le_apply)
  replace hm : m ≤ σ (t + 30) := by small
  -- The general type bound at level `t + 30` holds for the absolute height, with the factor
  -- `σ (t + 30 + 20)`, and with `H = 0` as there are no constants.
  have absolute : absLogHeight (z ∘ X.x) ≤
      σ (t + 50) * (truncatedCount S + degreeDiscrError F (σ (t + 50))) := by
    grw [absLogHeight_le_affineAbsLogHeight]
    simpa using tame'.affineAbsLogHeight_le_of_big hσ good big hm
      (H := 0) (hH := le_rfl) (low := by simp) (hb := le_rfl)
  -- Multiply by the degree. This turns the error term of the field into the discriminant term, and
  -- `G` has room for the factors.
  have factor_le : σ (t + 50) ≤ G g := (σ.mono (by omega)).trans (room 0)
  have relative : finrank ℚ F * absLogHeight (z ∘ X.x) ≤ G g * (finrank ℚ F * truncatedCount S) +
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
    hσ.id_of_ack.finrank_mul_le_of_le_degreeDiscrError truncatedCount_nonneg absolute
      factor_le (room _)
  rwa [finrank_mul_absLogHeight, finrank_mul_truncatedCount] at relative

/-! ### The two main results -/

variable (hG : ∀ g, ack 8 (g + 1) ≤ G g)
include hG

/-- **A point lies on a small variety, and satisfies the bound if that variety is of logarithmic
general type.** The other small varieties stand in for the special set of Lang's conjectures. Let
`y` have at most `g + 1` coordinates, with `y o = 1`, and be off the common zeros `Δ` of forms `B j`
of size `g` over the set `A` of algebraic numbers in `k` of size `g`. Then `y` lies
(`SpecializesOver`) on a variety `X` in the chart `x o = 1`, with integer equations of size `G g`.
The polynomials of size `g` over `A` that vanish at `y` vanish on `X`. If `K_X + Δ` is big, then `y`
has relative height at most `G g ∑ log N(v) + G (g + [F : ℚ]) (1 + log |D_F|)`, summed over the
primes modulo which it lies in `Δ`. -/
theorem exists_subvariety_relativeHeightLE_of_isOfLogGeneralType (card : Nat.card ν ≤ g + 1)
    (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ B j ∈ smallPolys g ν)
    {o : ν} (one : y o = 1) (off : ∃ j, aeval y (B j) ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (X : AffineModel k K ν), X.x o = 1 ∧
      (∀ i, X.x i ∈ smallPolyRoots (G g) (range X.parameters)) ∧
      SpecializesOver k X.x y ∧
      (∀ P ∈ smallPolys (R := k) g ν, aeval y P = 0 → aeval X.x P = 0) ∧
      (IsOfLogGeneralType k K (commonZeroValuations X.x B e) → RelativeHeightLE G g B e y) := by
  -- The point is a point `z`, generic up to a high level, of a variety `X` of some level `t`, which
  -- is linear in `g`.
  obtain ⟨σ, hσ, le_ack⟩ := GrowthScale.exists_absorbs_le_ack 6 8
  obtain ⟨t, ⟨le_t : g ≤ t, t_le⟩, K, _, _, X, z,
      tame : X.IsGenericAtLevel σ t (t + 1030) z, rfl : z ∘ X.x = y,
      hom : IsAlgHomOn k z z.domain⟩ :=
    AffineModel.exists_isGenericAtLevel_comp_eq k hσ.id_of_ack
      (σ.le_dim_of_le_add_two (card.trans g.succ.le_succ)) 1030 y
  have point : SpecializesOver k X.x (z ∘ X.x) :=
    hom.specializesOver fun i ↦ tame.mem_domain (tame.x_mem i)
  have size_le : σ t ≤ G g := (le_ack (by omega)).trans (hG g)
  -- As the point is generic, its small equations hold on `X`.
  have x_one : X.x o = 1 := tame.x_eq_one one
  have le_size : g ≤ σ t := le_t.trans σ.strictMono.le_apply
  have keeps (P) (hP : P ∈ smallPolys g ν) :
      aeval (z ∘ X.x) P = 0 → aeval X.x P = 0 :=
    (tame.aeval_eq_zero hom
      (smallPolysOver_mono le_size (smallPolyRoots_mono le_size (empty_subset _)) hP) ·)
  refine ⟨K, _, _, X, x_one, fun i ↦ smallPolyRoots_mono size_le
    (by simp) (tame.x_mem i), point, keeps,
    fun big ↦ ?_⟩
  -- If `X` is of logarithmic general type, then effectively so (effective bigness), and the bound
  -- at a generic point applies.
  exact tame.relativeHeightLE hσ hom le_t (fun _ ↦ (le_ack (by omega)).trans (hG _)) forms
    (off.imp fun j ↦ mt (point _))
    (big.exists_hasBigPluricanonicalSystem (trdeg_le_of_adjoin_eq_top X.adjoin_x card))

/-- **The height bound off a hypersurface.** Let `X` have at most `g + 1` coordinates, with integer
equations of size `g` over its parameters. Let `Δ` be the common zeros of forms `B j` of size `g`
over algebraic numbers of size `g`, not all zero on `X`, and let `|m (K_X + Δ)|` be generically
finite for some `m ≤ ack 6 (g + 4)`. Then at a point `y` of `X` either the parameters satisfy a
nonzero integer polynomial of size `G g`, or the relative height is at most
`G g ∑ log N(v) + G (g + [F : ℚ]) (1 + log |D_F|)`, summed over the primes modulo which `y` lies in
`Δ`. -/
theorem AffineModel.exceptional_or_relativeHeightLE (X : AffineModel k K ν)
    (card_le : Nat.card ν ≤ g + 1)
    (size : ∀ j, X.x j ∈ smallPolyRoots g (range X.parameters)) (hy : SpecializesOver k X.x y)
    (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ B j ∈ smallPolys g ν)
    (proper : ∃ j, aeval X.x (B j) ≠ 0)
    (big : ∃ m ≤ ack 6 (g + 4), HasBigPluricanonicalSystem k K m (commonZeroValuations X.x B e)) :
    HasSmallRelation (G g) ∅ (y ∘ X.basisIndex) ∨ RelativeHeightLE G g B e y := by
  -- The variety `X` has level `g`.
  obtain ⟨σ, hσ, le_ack⟩ := GrowthScale.exists_absorbs_le_ack 6 8
  have hX : X.IsSmallModel σ g :=
    ⟨σ.le_dim_of_le_add_two (card_le.trans g.succ.le_succ),
      fun j ↦ smallPolyRoots_mono σ.strictMono.le_apply subset_union_right (size j)⟩
  -- If the parameters of `y` have no relation of level `g + 1150`, then `y` is generic up to level
  -- `g + 1030`.
  refine or_iff_not_imp_left.2 fun general ↦ ?_
  have free :
      ¬ HasSmallRelation (σ (g + 1150)) (algebraMap k F '' (∅ : Finset k)) (y ∘ X.basisIndex) :=
    fun relation ↦ general <| relation.mono ((le_ack (by omega)).trans (hG g)) (by simp)
  obtain ⟨z, tame : X.IsGenericAtLevel σ g (g + 1030) z, rfl, hom⟩ :=
    hX.exists_isGenericAtLevel hσ.id_of_ack hy free
  exact tame.relativeHeightLE hσ hom le_rfl (fun _ ↦ (le_ack (by omega)).trans (hG _)) forms proper
    big

end FunctionField

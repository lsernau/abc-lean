import Lib.Curve.PlaneModel.Small
import New.GeneralType.UniformBounds.Cover

/-!
# Curves: the number of rational points, and a model of small height

This file deduces two uniform forms of Mordell's conjecture from the uniform Bombieri–Lang bounds.
Let `K` be the function field of a curve of genus `g ≥ 2` over a number field `F` that is
algebraically closed in `K`, of degree `d` and discriminant `D`. The number of *rational places*,
those of degree one, is at most `ack 11 (g + d + 1)`, where `ack` is Ackermann's function
(`uniform_mordell`). If it exceeds `A = ack 9 (g + 1)`, the curve has a plane model of at most
that degree and of height at most `A ((1 + log d) ^ A + log |D| / d)`
(`exists_isPlaneModel_coeffHeight_le`).

The ratios of the regular 3-canonical forms give an affine model whose coordinates have at most
`6 g - 6` poles. With many rational places, every hypersurface of bounded degree through its
`F`-points contains it, by Bézout's theorem. On a variety of general type this is impossible if the
degree exceeds a bound that involves `d` (`not_isDenseUpToDegree_of_numberField`); with a bound free
of `d` it gives equations of small height (`exists_isSmallFamily_of_isDenseUpToDegree`). Both come
from the general type bound on a variety that a fibre power dominates (`ModuliHeight`). In the
proofs, bounds are values `σ s` of a sequence (`GrowthScale`) that *absorbs* a row of `ack`:
`ack m (σ s) ≤ σ.dim (s + 1)`, as `σ = σ.dim = ack (m + 1)` does; here `σ.dim ≤ σ` bounds numbers
of variables. Offsets such as `120` are crude counts of
steps. `Theorems.Mordell` reads the results. That the weak Lang conjecture implies
a bound in `g` and `d`, without a value, is known (Pacelli 1997, after Caporaso, Harris, Mazur).
-/

namespace Curve

open MvPolynomial IntermediateField Set Module FunctionField Size Uniform NumberField

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsFunctionField F K]

/-- Let the functions `z i` on a curve over any field `F` lie in `L(E)`, where `E` is effective of
degree at most `e`, and let there be more than `(b + 1) e` places of degree one. Then every
polynomial of degree at most `b` that vanishes at all `F`-points of the affine variety with
generic point `z` (`rationalPoints F z`) vanishes at `z`. -/
theorem isDenseUpToDegree_of_mem_sections {ι : Type} {z : ι → K} {E : Divisor F K} {b e : ℕ}
    (effective : 0 ≤ E) (deg : E.deg ≤ e) (mem : ∀ i, z i ∈ E.sections)
    (many : ((b + 1) * e : ℕ) < {P : Place F K | P.deg = 1}.encard) :
    IsDenseUpToDegree F b z (rationalPoints F z) := by
  -- The function `q = Q(z)` vanishes at every rational place outside `E`, since the values `a` of
  -- the `z i` there form an `F`-point. If `q ≠ 0`, these are more zeros than `q` has poles
  -- (Bézout).
  intro Q vanishes hQ
  by_contra ne
  set q := aeval z Q
  have zero (P : Place F K) (hP : P.deg = 1) (away : E P = 0) : P.1 q < 1 := by
    have regular (i) : P.1 (z i) ≤ 1 := by simpa [away] using mem i P
    let a (i) := P.value (z i)
    have value (i) : P ∈ fibre F (z i) (a i) := P.mem_fibre_value hP (regular i)
    have root : eval a Q = 0 := vanishes a (P.specializesOver_of_mem_fibre value)
    exact (P.valuation_lt_one_iff_of_mem_fibre (P.aeval_mem_fibre value Q)).2 root
  -- So every rational place occurs in the effective divisor `D`, of degree `(b + 1) deg E`.
  have regular : 0 ≤ div F q + b • E := (Divisor.mem_sections_iff_div_add_nonneg ne).1
    (Divisor.aeval_mem_sections_nsmul effective mem hQ)
  let D := div F q + b • E + E
  have subset : {P : Place F K | P.deg = 1} ⊆ D.support := fun P hP ↦ by
    obtain away | on := (effective P).eq_or_lt
    · simpa [D, ← away] using ((P.valuation_lt_one_iff ne).1 (zero P hP away.symm)).ne'
    · simpa [D] using (add_pos_of_nonneg_of_pos (regular P) on).ne'
  have few : (D.support.card : ℤ) ≤ (b + 1) * e := by
    grw [Divisor.card_support_le_deg (add_nonneg regular effective), ← deg]
    simp [deg_div, add_mul]
  grw [subset] at many
  exact many.not_ge (mod_cast few)

variable [NumberField F] [IsIntegrallyClosedIn F K] {σ : GrowthScale} {s n : ℕ}

/-- A curve with many rational places has a model of bounded degree with dense rational points. Let
the sequence of bounds `σ` grow fast (`hσ`); the shifts of its index, such as `120`, are not sharp.
Let `2 ≤ g ≤ s` for the genus `g`, and let there be more than `n ≥ σ (s + 120)` places of degree
one. Then `K` has at most `σ (s + 20)` generators `z`, each a root of a polynomial over `F[u]`,
for a fixed parameter `u`, of total degree at most `σ (s + 20)` (`IsSmallFamily`). The set `univ`
allows all of `F` as coefficients, so no height is bounded. Every polynomial of degree at most
`σ (s + 110)` that vanishes at the `F`-points of this affine model vanishes at `z`. -/
theorem exists_isSmallFamily_isDenseUpToDegree (hσ : σ.Absorbs id) (hg : 2 ≤ genus F K)
    (genus_le : genus F K ≤ s) (enough : σ (s + 120) ≤ n)
    (many : n < {P : Place F K | P.deg = 1}.encard) :
    ∃ N ≤ σ (s + 20), ∃ z : Fin N → K, adjoin F (range z) = ⊤ ∧
      IsSmallFamily σ (s + 20) (univ : Set F) (range z) ∧
      IsDenseUpToDegree F (σ (s + 110)) z (rationalPoints F z) := by
  -- Take the tricanonical model. Its coordinates `z` have at most `6 g - 6` poles.
  obtain ⟨x, hx⟩ := IsFunctionField.exists_isSeparating (k := F) (K := K)
  obtain ⟨N, φ, basis⟩ := exists_isPluricanonicalBasis F x 3
  have card : N ≤ σ (s + 5) := basis.rank_le hx.diff_ne_zero hg (by small)
  obtain ⟨i, top, E, effective, deg_eq, mem⟩ :=
    exists_adjoin_div_eq_top hx.diff_ne_zero hg basis.span_eq
  set z := (φ · / φ i)
  have deg : E.deg ≤ (6 * genus F K : ℕ) := by omega
  obtain ⟨j, nonconstant⟩ := exists_diff_ne_zero_of_adjoin_eq_top top
  have free : Transcendental F (z j) := transcendental_of_diff_ne_zero nonconstant
  -- Each coordinate has an equation of small degree over `z j`.
  have root (l) : z l ∈ smallPolyRoots (σ (s + 8)) (algebraMap F K '' univ ∪ {z j}) :=
    basis.div_mem_smallPolyRoots hx.diff_ne_zero (by small) free l
  have family : IsSmallFamily σ (s + 20) (univ : Set F) (range z) :=
    .of_transcendental free (finite_range z) (by small)
      (range_subset_iff.2 fun l ↦ mem_smallPolyRoots_of_le (root l) (by omega))
  -- There are enough places for Bézout's theorem.
  replace enough : (σ (s + 110) + 1) * (6 * genus F K) ≤ n := enough.trans' (by small)
  exact ⟨N, by small, z, top, family,
    isDenseUpToDegree_of_mem_sections effective deg mem ((Nat.cast_le.2 enough).trans_lt many)⟩

/-- **Uniform Mordell.** A curve of genus `g ≥ 2` over a number field of degree `d` has at most
`ack 11 (g + d + 1)` places of degree one. -/
theorem uniform_mordell (hg : 2 ≤ genus F K) :
    {P : Place F K | P.deg = 1}.encard ≤ ack 11 (genus F K + finrank ℚ F + 1) := by
  -- Otherwise the rational points of a small model are dense. But the curve is of general type.
  -- The level is `s = g + d`.
  by_contra! many
  set s := genus F K + finrank ℚ F
  obtain ⟨σ, hσ, le⟩ := GrowthScale.exists_absorbs_le_ack 9 11
  have degree_le : finrank ℚ F ≤ s := le_add_self
  have genus_le : genus F K ≤ s := le_self_add
  have enough : σ (s + 120) ≤ ack 11 (s + 1) := le (by omega)
  obtain ⟨N, card, z, top, family, dense⟩ :=
    exists_isSmallFamily_isDenseUpToDegree hσ.id_of_ack hg genus_le enough many
  have big : IsOfLogGeneralType F K := ⟨_, hasBigPluricanonicalSystem_one hg⟩
  exact not_isDenseUpToDegree_of_numberField (by simp [IsFunctionField.trdeg_eq]) hσ (by small)
    card top family big dense

/-- **A curve with many rational points has a model of small degree and height.** A curve of genus
`g ≥ 2` with more than `A = ack 9 (g + 1)` places of degree one has a plane model: `K = F(x, y)`
with `G(x, y) = 0` for an irreducible `G`. The degree of `G` is at most `A`, and the heights of its
coefficients have sum at most `A ((1 + log d) ^ A + log |D| / d)`, for the degree `d` and the
discriminant `D` of `F`. -/
theorem exists_isPlaneModel_coeffHeight_le (hg : 2 ≤ genus F K)
    (many : ack 9 (genus F K + 1) < {P : Place F K | P.deg = 1}.encard) :
    ∃ (G : MvPolynomial (Fin 2) F) (x y : K), IsPlaneModel G x y ∧
      G.totalDegree ≤ ack 9 (genus F K + 1) ∧
      G.coeffHeight ≤ ack 9 (genus F K + 1) * degreeDiscrError F (ack 9 (genus F K + 1)) := by
  -- The rational points of a small model are dense. The level is `g`.
  set g := genus F K
  obtain ⟨σ, hσ, le⟩ := GrowthScale.exists_absorbs_le_ack 7 9
  have absorbs := hσ.id_of_ack
  obtain ⟨N, N_le, z, top_z, family, dense⟩ :=
    exists_isSmallFamily_isDenseUpToDegree absorbs hg le_rfl (le (by omega)) many
  -- So the function field has generators `W` with small equations over parameters and over numbers
  -- of height at most `H`, which is `B` times the error term `(1 + log d) ^ B + log |D| / d`.
  let B := σ (g + 110)
  let H := B * degreeDiscrError F B
  obtain ⟨W, top, small : IsSmallFamily σ (g + 110) (numbersOfHeightLE F H) W⟩ :=
    exists_isSmallFamily_of_isDenseUpToDegree top_z (by simpa) family
      (hasBigPluricanonicalSystem_one hg) (by small) hσ dense
  -- A nonconstant generator and a primitive element give the plane model.
  have one_le : 1 ≤ H :=
    one_le_mul_of_one_le_of_one_le (σ.one_le_cast _) (one_le_degreeDiscrError ..)
  obtain ⟨x, nonconstant⟩ : ∃ x : W, diff F x.1 ≠ 0 :=
    exists_diff_ne_zero_of_adjoin_eq_top (by simpa using top)
  obtain ⟨y, -, G, plane, deg : G.totalDegree ≤ σ (g + 185),
      height_le : G.coeffHeight ≤ σ (g + 234) * H⟩ :=
    exists_isPlaneModel_coeffHeight_le_of_isSmallFamily absorbs (s := g + 110)
      (transcendental_of_diff_ne_zero nonconstant) top one_le (by simpa)
  -- The factor and the exponent are both at most `ack 9 (g + 1)`.
  refine ⟨G, _, y, plane, deg.trans (le (by omega)), ?_⟩
  have mul_le : (σ (g + 234) * B : ℝ) ≤ σ (g + 260) := by small [B]
  have room : σ (g + 260) ≤ ack 9 (g + 1) := le (by omega)
  have B_le : B ≤ ack 9 (g + 1) := le (by omega)
  have := one_le_one_add_log_finrank F
  have := log_rootDiscr_nonneg F
  refine height_le.trans ?_
  simp only [H, degreeDiscrError]
  rw [← mul_assoc]
  gcongr
  exact mul_le.trans (mod_cast room)

end Curve

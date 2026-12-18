import Lib.Curve.PlaneModel.Small
import Lib.NumberField.Ideal.Conductor
import New.Curves.CanonicalClass.Cover.Exists
import New.Curves.CanonicalClass.NumberField.KappaBound
import New.Faltings.Shafarevich.GeneralType.GaloisDescent

/-!
# The effective Shafarevich theorem for curves

This file deduces the effective Shafarevich theorem for curves (`Theorems.shafarevich_effective`)
from the height bound for moduli, `BranchedCover.absLogHeight₁_le`, by a descent to the base field.
Let `C` be a curve of genus `g ≥ 2` over a number field `F` of degree `d`, with good reduction
outside a finite set `S` of primes. Main result, `exists_isPlaneModel_coeffHeight_le`: `C` has a
plane model over `F` of degree at most `8 g - 8` whose coefficients have absolute logarithmic
heights of sum at most `ack 6 (g + d + 2) * cond S / d`, with the Ackermann function `ack`.

Over the algebraic closure, `C` is a cover of the line with equations of bounded size in finitely
many numbers `b i`. These are moduli: invariants of the curve, like `j` for an elliptic curve. Good
reduction is used twice. First, it gives the `b i` height `O(cond S)`; this follows from the
canonical class inequality (`NumberField.KappaBound`). Second, it makes the pluricanonical
forms with small equations unramified outside few primes, so that they descend to `F` with control
of heights, as on any variety of general type (`HasModuli.exists_span_eq_pluriforms`). A ratio
of canonical forms, of degree at most `2 g - 2`, and a combination of ratios of tricanonical forms,
of degree at most `6 g - 6`, give the plane model.

## Glossary

* *conductor size* `cond S`: the number `1 + ∑_{l ∈ S} log N l + log |D_F|`.
* *scale* `𝒮`: the fast-growing sequence of bounds `𝒮 s = ack 5 s`, whose index `s` is the *level*.
  Each step but the height bound for moduli raises the level by a fixed, generous numeral.
* *size* `m`: an integer polynomial has size `m` if its degree is at most `m` and its `ℓ¹`-norm at
  most `2 ^ m`. *Small* means of size bounded in terms of `g` and `d`, by some `𝒮 s`.
* *root of size `m` over `T`* (`smallPolyRoots m T`), or *small root*: a root of a nonzero
  polynomial in `X` that is an integer polynomial of size `m` in `X` and members of `T`. Its
  absolute value need not be small.
* *low*: of height `O(cond S)`. The set `lowNumbersOfLevel S 𝒮 s` consists of the numbers of `F`
  with absolute logarithmic height at most `(d + 2) ^ 𝒮 s * cond S`.
* *form of weight `n`* (`pluricanonical F x n`): a function `φ` such that `φ (dx)ⁿ` is regular.
* *cover* (`BranchedCover`): generators `x`, `y` of the function field and numbers `b i` that
  include the finite branch values of `x`.
* *moduli* (`moduliOfSize`): the numbers that are small roots over the coefficients of the plane
  projections of the tricanonical curve, in every basis, as `j` is over every Weierstrass equation.
  Some of them lie in `F` and, with the values of one function at general points, determine the
  cross ratios of these points up to small equations (`HasModuli`).
* *plane model* (`IsPlaneModel G x y`): `x`, `y` generate the function field, and `G` is their
  irreducible equation. `G.coeffHeight` is the sum of the heights of its coefficients.
-/

open Module Set NumberField IsDedekindDomain Curve FunctionField Size CanonicalClass Submodule
open scoped IntermediateField
open NodalModel (reductionWeight)

/-! ### Consequences of good reduction -/

/-- Let the curve `C` have a smooth proper model over `O`. Then each valuation ring of its function
field over `O` contains a ring with one étale coordinate: the local ring at its centre. -/
theorem SmoothCurve.HasGoodReduction.hasLocalCoordinates {F : Type} [Field F] {C : SmoothCurve F}
    {O : ValuationSubring F} (good : C.HasGoodReduction O) : HasLocalCoordinates O C.field 1 := by
  -- As the model is proper, a valuation ring `V` has a centre `y`. It holds the local ring `B`.
  intro V hV
  obtain ⟨𝒳, f, i, smooth, proper, fibre⟩ := good
  have model := C.isModel.of_isPullback fibre
  obtain ⟨y, centre⟩ := model.exists_isCentre_of_isOver hV
  let B := model.stalk y
  have inside : (B : Set C.field) ⊆ V := (model.dominates_stalk centre).subset
  -- As the model is smooth, one member of `B` is an étale coordinate.
  have := AlgebraicGeometry.surjectiveOnStalks_comp_of_isPullback (ξ := C.generic) fibre
  obtain ⟨u, chart⟩ := exists_isLocalCoordinates_of_formallySmooth (k := F) (ι := Fin 1) B
    (by simp [Curve.IsFunctionField.trdeg_eq])
  exact ⟨B, u, inside, chart⟩

namespace Shafarevich

variable {F : Type} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- Let `C₀` have genus `g ≥ 2` and good reduction outside `S`. Then the main term
`((2 g - 2) log |D_F| + ∑ τ_l log N l) / [F : ℚ]` of the canonical class inequality (`kappaBound`,
with the weights `τ_l = reductionWeight C₀ l` of the nodes) is at most `(2 g - 2) cond S`. -/
theorem kappaBound_le {C₀ : SmoothCurve F} (hg : 2 ≤ C₀.genus) (good : C₀.IsGoodOutside S) :
    kappaBound C₀ ≤ (2 * C₀.genus - 2) * cond S := by
  -- The weight `τ_l` is zero outside `S` and at most `2 g - 2` everywhere.
  set χ : ℝ := 2 * C₀.genus - 2
  have sum_le : ∑ l ∈ S, reductionWeight C₀ l * l.logNorm ≤ ∑ l ∈ S, χ * l.logNorm :=
    Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
      (reductionWeight_le_two_mul_genus_sub_two hg l) l.logNorm_pos.le
  calc kappaBound C₀ ≤ χ * Real.log (rootDiscr F) + (∑ l ∈ S, χ * l.logNorm) / finrank ℚ F := by
        grw [kappaBound, primeAverage_eq_sum fun l hl ↦ reductionWeight_eq_zero hg (good l hl),
          sum_le]
    _ = χ * (truncatedCount (K := F) S + Real.log (rootDiscr F)) := by
      rw [truncatedCount_coe, ← Finset.mul_sum]
      ring
    _ ≤ χ * cond S := mul_le_mul_of_nonneg_left truncatedCount_add_log_rootDiscr_le_cond
      (two_mul_sub_two_nonneg hg)

variable (C : SmoothCurve F) (good : C.IsGoodOutside S) (hg : 2 ≤ C.genus)
include good hg

/-- **Moduli have height linear in the conductor size**, by Parshin's remark that the canonical
class inequality bounds them. Let `C` have genus `g ≥ 2` and good reduction outside `S`, and let
`g + [F : ℚ] ≤ 𝒮 s`. Then moduli `τ` of the tricanonical curve in the sense of varieties of
general type, as `exists_hasModuli` gives them, have absolute logarithmic height at most
`([F : ℚ] + 2) ^ 𝒮 (𝒮 (s + 6430) + 5) * cond S` (`lowNumbersOfLevel`). The level is itself a value
of `𝒮` because the constant in the height bound for the numbers of a cover
(`BranchedCover.absLogHeight₁_le`) contains the term `𝒮 (𝒮 (s + 6430))`. -/
theorem subset_lowNumbersOfLevel_of_hasModuli {s r : ℕ} (hs : C.genus + finrank ℚ F ≤ 𝒮 s)
    {x : C.field} {ξ : Fin r → C.field} {A : Finset F} {τ : Set F}
    (hτ : HasModuli 𝒮 (s + 515) 3 A ξ τ fun _ : Fin 1 ↦ x) :
    τ ⊆ lowNumbersOfLevel S 𝒮 (𝒮 (s + 6430) + 5) := by
  -- Over the algebraic closure the curve is a small cover `D`, and the `τ` are among its numbers.
  intro a ha
  obtain ⟨K, _, _, _, _, ext⟩ := exists_isConstantExtension F C.field (AlgebraicClosure F)
  obtain ⟨N, D, rational : D.IsDefinedOver F C.field, bounded : D.IsSmall (s + 5000),
      moduli : range D.b ⊆ Curve.moduliOfSize _ D.x (𝒮 (s + 5000)), among⟩ :=
    exists_branchedCover hg C.genus_eq_genus_field.symm ext hτ
  obtain ⟨i, eq : D.b i = algebraMap F _ a⟩ := among ⟨a, ha, rfl⟩
  -- A smooth model has no nodes, so the main term is linear in the conductor size.
  have le_e : s + 6430 ≤ 𝒮 (s + 6430) := 𝒮.strictMono.le_apply
  set e := 𝒮 (s + 6430)
  have one_le : 1 ≤ cond S := one_le_cond
  have main_le : kappaBound C ≤ (2 * C.genus - 2) * cond S := kappaBound_le hg good
  -- The height bound adds `20` and `1430` to the level `s + 5000` of the cover, and its factors
  -- together are at most `𝒮 (e + 5)`.
  have factor_le := calc 2 * 𝒮 (s + 5020) * (2 * C.genus) + 𝒮 e ≤ 𝒮 (e + 5) := by small
    _ ≤ (finrank ℚ F + 2) ^ 𝒮 (e + 5) := (Nat.lt_pow_self (by omega)).le
  calc absLogHeight₁ a = absLogHeight₁ (D.b i) := by rw [eq, absLogHeight₁_map]
    _ ≤ 2 * 𝒮 (s + 5020) * kappaBound C + 𝒮 e :=
      D.absLogHeight₁_le (C₀ := C) rational bounded
        (hs.trans (𝒮.mono le_self_add)) moduli i
    _ ≤ 2 * 𝒮 (s + 5020) * (2 * C.genus * cond S) + 𝒮 e * cond S := by
      grw [main_le, sub_le_self _ zero_le_two, ← le_mul_of_one_le_right (Nat.cast_nonneg _) one_le]
    _ ≤ ((finrank ℚ F + 2) ^ 𝒮 (e + 5) : ℕ) * cond S := by
      grw [← factor_le, ← mul_assoc, ← add_mul]
      norm_cast

/-! ### The plane model -/

/-- **Effective Shafarevich theorem.** Let `C` be a smooth projective curve over a number field `F`,
of genus `g ≥ 2` and with good reduction outside `S` (the section variables `hg` and `good`). Then
`C` has a plane model over `F` of degree at most `8 g - 8` whose coefficients have absolute
logarithmic heights of sum at most `ack 6 (g + d + 2) * cond S / d`. Here `d = [F : ℚ]`, `ack` is
the Ackermann function, and `cond S = 1 + ∑_{l ∈ S} log N l + log |D_F|`. -/
theorem exists_isPlaneModel_coeffHeight_le :
    ∃ (G : MvPolynomial (Fin 2) F) (x y : C.field), IsPlaneModel G x y ∧
      G.totalDegree ≤ 8 * C.genus - 8 ∧
        G.coeffHeight ≤ ack 6 (C.genus + finrank ℚ F + 2) * (cond S / finrank ℚ F) := by
  -- Start at the level `s = g + d`. The numerals add up the levels that the steps cost.
  set s := C.genus + finrank ℚ F
  have hs : C.genus + finrank ℚ F ≤ 𝒮 s := 𝒮.strictMono.le_apply
  have le_e : s + 6430 ≤ 𝒮 (s + 6430) := 𝒮.strictMono.le_apply
  set e := 𝒮 (s + 6430)
  -- The tricanonical curve, with the coordinate `x`, has low moduli `τ`.
  have genus_eq := C.genus_eq_genus_field
  obtain ⟨_, ξ, τ, x, A, hτ⟩ :=
    exists_hasModuli (s := s) (hg.trans_eq genus_eq) (by omega)
  have low : τ ⊆ lowNumbersOfLevel S 𝒮 (e + 5) :=
    subset_lowNumbersOfLevel_of_hasModuli C good hg hs hτ
  rw [genus_eq] at hg hs ⊢
  have hx : Transcendental F x := hτ.fibre.1.transcendental 0
  set r := finrank ℚ F
  -- So small forms `u` over `F` span in each weight `m ≤ 3`. Here functions are evaluated at the
  -- generic point of the curve itself. The descent costs `2460` levels from `e + 5`.
  have forms (m) (hm : m ≤ 3) : ∃ q ≤ 𝒮 (e + 2465), ∃ u : Fin q → C.field,
      span F (range u) = pluricanonical F x m ∧ ∀ a, u a ∈ smallPolyRoots (𝒮 (e + 2465))
        (algebraMap F _ '' lowNumbersOfLevel S 𝒮 (e + 2465) ∪ {x}) := by
    obtain ⟨q, q_le : q ≤ 𝒮 (e + 2425), u, spans, root⟩ :=
      hτ.exists_span_eq_pluriforms (K := F) (m := m) absorbs_ack
        (tame := Specialization.isGenericUpTo_ofRingHom (.id _)) (value := fun _ _ ↦ rfl)
        (top := hτ.adjoin_eq_top) (basis := hτ.fibre)
        (good := fun l off ↦ (good l off).hasLocalCoordinates) (le := by omega) low (by small)
    exact ⟨q, by small [q_le], u, spans.trans (pluricanonical_eq_pluriforms hx.diff_ne_zero m).symm,
      by simpa using! root⟩
  -- They project the curve to the plane, at the cost of `150` levels. `H` bounds the low numbers.
  let H : ℝ := ((r + 2) ^ 𝒮 (e + 2465) : ℕ) * cond S
  have one_le : 1 ≤ H :=
    one_le_mul_of_one_le_of_one_le (mod_cast Nat.one_le_pow' ..) one_le_cond
  obtain ⟨G, y, y', plane, degree, height_le : G.coeffHeight ≤ 𝒮 (e + 2615) * H⟩ :=
    exists_isPlaneModel_coeffHeight_le_of_span_eq (s := e + 2465) absorbs_id hg hx one_le forms
  -- Fifteen more levels hold the powers of `r + 2` in `H` and one more factor `r = [F : ℚ]`.
  refine ⟨G, y, y', plane, degree, ?_⟩
  have factor_le : (r : ℝ) * 𝒮 (e + 2615) * ((r + 2) ^ 𝒮 (e + 2465) : ℕ) ≤ 𝒮 (e + 2630) := by small
  -- The scale is `𝒮 = ack 5`, and it is applied twice.
  have constant_le : 𝒮 (e + 2630) ≤ ack 6 (s + 2) := Growth.ack_ack_add_le_ack_succ (by omega)
  have pos : (0 : ℝ) < r := mod_cast finrank_pos
  calc G.coeffHeight ≤ 𝒮 (e + 2615) * H := height_le
    _ = r * 𝒮 (e + 2615) * ((r + 2) ^ 𝒮 (e + 2465) : ℕ) * (cond S / r) := by field
    _ ≤ _ := mul_le_mul_of_nonneg_right (factor_le.trans (Nat.cast_le.2 constant_le))
        (by positivity [one_le_cond (S := S)])

end Shafarevich

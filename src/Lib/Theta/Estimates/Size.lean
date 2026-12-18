import Lib.Complex.HermitianNorm
import Lib.Theta.Height.LocalDifference
import Lib.Theta.SiegelSpace.Reduction

/-!
# The size of the theta functions at the complex place

This file compares, for the usual absolute value, the theta functions at any point of the torus with
the maximum of `|θ|` (`thetaMax`). Let `τ` be a point of Siegel space of genus `g`. The unitary
theta functions are the theta functions times the Gaussian that makes their moduli periodic. They
are all at most this maximum. By Riemann's relation the largest theta null (theta constant) of an
even level `M` reaches it up to a constant (`thetaMax_le_mul_norm_thetaNull`), and at every point a
function of level `M` reaches it up to the factor `Λ = exp E_M`, where `E_M` is the error of the
naive local height (`localHeightError`). The error `E = E_2` measures how degenerate the torus is,
and at the level `2 ^ (a + 1)` the factor `Λ` is at most `exp (g + E / 4 ^ a)`.

The mean square of `θ` turns this into an upper bound for `det Im τ`
(`thetaMax_pow_four_mul_det_imPart_le`), which is polynomial in `E` on the whole orbit
(`det_imPart_smul_le`). As `E` grows, the nulls of level `4` in some class modulo `2` become small.
So points at which no class is small have representatives in a compact set
(`exists_isCompact_smul_mem`), and a product of nulls, one from each class, outweighs any fixed
power of `Λ`, if `a` is large (`norm_prod_thetaNull_mul_pow_le`). The results are used for the cone
of theta nulls (`Lib.Theta.NullCone`) and for the matrix lemma
(`Lib.Theta.SmallHeight.MatrixLemma`).

Reference: David and Philippon, *Minorations des hauteurs normalisées des sous-variétés de variétés
abéliennes II*, 2002, Lemme 6.5; Pazuki, *Theta height and Faltings height*, 2012, Prop. 5.5; for
properness, Freitag, Salvati Manni, On the variety associated to the ring of theta constants in
genus 3, 2019 (abstract, introduction), crediting Igusa 1972 and Mumford 1966-67.
-/

open Matrix

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

namespace SiegelSpace

variable {τ : SiegelSpace ι}

/-- The theta nulls of every level are at most the maximum of `|θ|`. -/
theorem norm_thetaNull_le_thetaMax : ‖τ.thetaNull M‖ ≤ τ.thetaMax :=
  (pi_norm_le_iff_of_nonempty _).2 fun _ ↦ τ.norm_theta_le_thetaMax _

/-! ### Lower bounds on the torus -/

local notation "∞" => NormedField.toAbsoluteValue ℂ
local notation "g" => Fintype.card ι

omit [DecidableEq ι] in
/-- At the usual absolute value the error of Riemann's relation is at most the genus. -/
theorem riemannRelationError_complex_le_card : riemannRelationError ι ∞ ≤ g := by
  have two : ∞ 2 = 2 := Complex.norm_two
  have eq : riemannRelationError ι ∞ = g * Real.log 2 := by
    simp [riemannRelationError, AbsoluteValue.arch_eq_one two, two, Real.log_four_eq, two_mul]
  grw [eq, Real.log_two_le_one, mul_one]

section Bounds

variable (τ)

/-- At a point `x` the largest unitary theta function of an even level falls short of the maximum of
`|θ|` by at most the exponential of the local height difference at `x`. -/
theorem thetaMax_le_exp_mul (even : Even M) (x : ι ⊕ ι → ℝ) :
    τ.thetaMax ≤ Real.exp (τ.localHeightDiff ∞ M x) * ‖τ.unitaryThetaVector M x‖ := by
  -- All theta constants are at most `exp logThetaBound`.
  have bound : τ.thetaMax ≤ Real.exp (τ.logThetaBound ∞) := ciSup_le fun x ↦ by
    simpa [canonicalLocalHeight_complex, norm_unitaryThetaVector_apply, ThetaChar.toReal_zero]
      using τ.apply_unitaryThetaVector_le ∞ x (0 : ThetaChar ι 2)
  simpa [← τ.exp_logMaxTheta_complex even, ← Real.exp_add, localHeightDiff,
    canonicalLocalHeight_complex] using bound

/-- The theta constants of all real characteristics have modulus at most `exp g` times the largest
theta null of any even level. -/
theorem thetaMax_le_mul_norm_thetaNull (even : Even M) :
    τ.thetaMax ≤ Real.exp g * ‖τ.thetaNull M‖ := by
  grw [τ.thetaMax_le_exp_mul even 0, localHeightDiff, map_zero, add_zero,
    τ.logThetaBound_le _ even, add_sub_cancel_left, half_le_self (riemannRelationError_nonneg _),
    riemannRelationError_complex_le_card, unitaryThetaVector_zero]

/-- **The theta functions have nearly constant norm.** Let `Λ` be the exponential of the error of
the naive local height of an even level `M`. At every point some unitary theta function of level `M`
is at least the maximum of `|θ|` divided by `Λ`. -/
theorem thetaMax_le_exp_localHeightError_mul (even : Even M) (x : ι ⊕ ι → ℝ) :
    τ.thetaMax ≤ Real.exp (τ.localHeightError ∞ M) * ‖τ.unitaryThetaVector M x‖ := by
  grw [τ.thetaMax_le_exp_mul even x, τ.localHeightDiff_le_localHeightError ∞ x even]

open MeasureTheory SeveralVariables in
/-- The product `max |θ|⁴ det Im τ`, which is invariant under `Sp(2g, ℤ)`, is at most `(n Λ²)²`.
Here `n` is the number of characteristics of an even level `M`, and `Λ` is the exponential of the
error of the naive local height of level `M`. -/
theorem thetaMax_pow_four_mul_det_imPart_le (even : Even M) : τ.thetaMax ^ 4 * τ.imPart.det ≤
    (Fintype.card (ThetaChar ι M) * Real.exp (τ.localHeightError ∞ M) ^ 2) ^ 2 := by
  -- At each point one of `n` translates of `|θ|` is at least `max |θ| / Λ`. Integrate the sum of
  -- their squares over the torus.
  set Λ := Real.exp (τ.localHeightError ∞ M)
  set d := ((2 : ℝ) • τ.imPart).det
  have d_pos : 0 < d := (τ.posDef_im.smul two_pos).det_pos
  let f (c : ThetaChar ι M) (x) := ‖τ.theta (x + c.toReal) 0‖ ^ 2
  have mean (c) : ∫ x in Set.Icc 0 1, f c x = (√d)⁻¹ := by
    simpa [d] using τ.integral_norm_theta_mulVec_add_sq isUnit_one c.toReal
  have integrable (c) : IntegrableOn (f c) (Set.Icc 0 1) :=
    .of_integral_ne_zero (by simpa [mean] using (Real.sqrt_pos.2 d_pos).ne')
  have le_sum (x) : τ.thetaMax ^ 2 ≤ Λ ^ 2 * ∑ c, f c x := by
    have pos := τ.thetaMax_pos
    grw [τ.thetaMax_le_exp_localHeightError_mul even x, mul_pow, norm_sq_le_normSq]
    simp [normSq, norm_unitaryThetaVector_apply, f, Λ]
  have le_mean : τ.thetaMax ^ 2 ≤ Λ ^ 2 * (Fintype.card (ThetaChar ι M) * (√d)⁻¹) := by
    simpa [Measure.real, Real.volume_Icc_pi, mean, integral_const_mul,
      integral_finsetSum _ fun c _ ↦ integrable c] using integral_mono
        continuous_const.integrableOn_Icc
        ((integrable_finsetSum _ fun c _ ↦ integrable c).const_mul _) le_sum
  have det_le : τ.imPart.det ≤ d :=
    (le_mul_of_one_le_left τ.posDef_im.det_pos.le (one_le_pow₀ one_le_two)).trans (det_smul ..).ge
  grw [det_le, pow_mul τ.thetaMax 2 2, le_mean]
  simp [mul_pow, d_pos.le, field]

/-- On the orbit of `τ` under `Sp(2g, ℤ)`, the determinant of the imaginary part is at most
`(9 (144 (E + 1)) ^ g)²`. Here the error `E` of level two (`localHeightError`) says, in logarithm,
how far the largest theta function of level two can fall below its upper bound on the torus. -/
theorem det_imPart_smul_le (γ : symplecticGroup ι ℤ) :
    (γ • τ).imPart.det ≤ (9 * (144 * (τ.localHeightError ∞ 2 + 1)) ^ g) ^ 2 := by
  -- Take a level `2 ^ (k + 2)` of the size of `√E`, so that `Λ` is bounded.
  set E := τ.localHeightError ∞ 2
  obtain ⟨k, pow_le, lt_pow⟩ : ∃ k : ℕ, 4 ^ k ≤ E + 1 ∧ E + 1 < 4 ^ (k + 1) :=
    exists_nat_pow_near (le_add_of_nonneg_left localHeightError_nonneg) (by norm_num)
  have Λ_le : Real.exp (τ.localHeightError ∞ (2 ^ (k + 2))) ≤ 3 ^ (g + 1) := by
    grw [τ.localHeightError_two_pow_le ∞ (k + 1), riemannRelationError_complex_le_card,
      div_le_one_of_le₀ (by linarith : E ≤ _) (by positivity), ← Real.exp_one_lt_three]
    simp
  calc _ ≤ τ.thetaMax ^ 4 * τ.imPart.det := τ.det_imPart_smul_le_thetaMax_pow_mul_det γ
    _ ≤ ((2 ^ (k + 2)) ^ (g + g) * (3 ^ (g + 1)) ^ 2) ^ 2 := by
        grw [τ.thetaMax_pow_four_mul_det_imPart_le (M := 2 ^ (k + 2)) (by simp [parity_simps]),
          Λ_le]
        simp
    _ = (9 * (144 * 4 ^ k) ^ g) ^ 2 := by
        simp only [show (4 : ℝ) = 2 ^ 2 by norm_num, show (144 : ℝ) = 2 ^ 4 * 3 ^ 2 by norm_num,
          mul_pow, ← pow_mul]
        ring
    _ ≤ _ := by grw [pow_le]

end Bounds

/-! ### Near the boundary -/

/-- **Far from the boundary the error is small.** Let `4 ∣ M`. Suppose that each class of
characteristics modulo `2` has a null of level `4` that is at least `exp (-Y)` times the largest
null of level `M` (`far`; a member of `cuspSupports` picks such a characteristic in each class).
Then the error of the naive local height of level two is at most `4 (g + Y / 3)`. -/
theorem localHeightError_le_of_isFarFromZeroLocus (dvd : 4 ∣ M) {Y : ℝ}
    (far : IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y) :
    τ.localHeightError ∞ 2 ≤ 4 * (g + Y / 3) := by
  -- Let `exp m` be the largest null of level `M`. The nulls in some class `s` are small compared
  -- with it, while `far` gives a null `d` in this class that is large.
  set E := τ.localHeightError ∞ 2
  let m := τ.logMaxTheta ∞ M 0
  have even : Even M := by grind
  obtain ⟨s, small : ∀ d, ThetaChar.parity d = s →
      ∞ (τ.thetaNull 4 d) ≤ Real.exp (m + (2 * riemannRelationError ι ∞ - 3 / 4 * E))⟩ :=
    τ.exists_forall_apply_thetaNull_le ∞ even
  obtain ⟨d, parity, chart⟩ := exists_mem_cuspSupports_iff.1 far s
  have le : m ≤ Y + (m + (2 * g - 3 / 4 * E)) := Real.exp_le_exp.1 <| calc
    _ = ‖τ.thetaNull M‖ := by simp [m, τ.exp_logMaxTheta_complex even]
    _ ≤ Real.exp Y * ∞ (τ.thetaNull 4 d) := by
      simpa [τ.thetaNull_raiseLevel dvd] using (inChart_closedBall.1 chart).2
    _ ≤ _ := by grw [small d parity, riemannRelationError_complex_le_card, ← Real.exp_add]
  linarith [show (0 : ℝ) ≤ g by positivity]

/-- Far from the boundary, in the same sense, the largest unitary theta function of level `M` is at
every point within the factor `exp (4 (g + Y / 3))` of the maximum of `|θ|`. -/
theorem thetaMax_le_of_isFarFromZeroLocus (dvd : 4 ∣ M) {Y : ℝ}
    (far : IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y) (x : ι ⊕ ι → ℝ) :
    τ.thetaMax ≤ Real.exp (4 * (g + Y / 3)) * ‖τ.unitaryThetaVector M x‖ := by
  have even : Even M := by grind
  grw [τ.thetaMax_le_exp_mul even x, τ.localHeightDiff_le_localHeightError_two ∞ x even,
    localHeightError_le_of_isFarFromZeroLocus dvd far]

/-- **Tori whose theta nulls do not degenerate lie in a compact set.** Let `4 ∣ M`. Call `τ` far
from the boundary if each class of characteristics modulo two contains one of level four whose theta
null is at least `exp (-Y)` times the largest null of level `M`. Such points have representatives
modulo `Sp(2g, ℤ)` in one compact set. -/
theorem _root_.exists_isCompact_smul_mem (dvd : 4 ∣ M) (Y : ℝ) :
    ∃ K : Set (SiegelSpace ι), IsCompact K ∧
      ∀ τ : SiegelSpace ι, IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y →
        ∃ γ : symplecticGroup ι ℤ, γ • τ ∈ K := by
  -- At a reduced representative the determinant of `Im τ` bounds the complex structure.
  obtain ⟨r, bounded⟩ : ∃ r : ℝ, ∀ (τ : SiegelSpace ι) (γ : symplecticGroup ι ℤ),
      (γ • τ).IsReduced → IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) Y →
        ∀ i j, |(γ • τ).complexStructure i j| ≤ r :=
    ⟨_, fun τ γ reduced far i j ↦ by
      have nonneg : 0 ≤ τ.localHeightError ∞ 2 := localHeightError_nonneg
      grw [reduced.abs_complexStructure_le, det_imPart_smul_le,
        localHeightError_le_of_isFarFromZeroLocus dvd far]⟩
  refine ⟨complexStructure ⁻¹' (Set.Icc (-r) r).matrix,
    isClosedEmbedding_complexStructure.isCompact_preimage isCompact_Icc.matrix, fun τ far ↦ ?_⟩
  obtain ⟨γ, reduced⟩ := τ.exists_isReduced_smul
  exact ⟨γ, fun i j ↦ abs_le.1 (bounded τ γ reduced far i j)⟩

/-- **A product of theta constants decays as the torus degenerates.** Let `4 ∣ M`, let `θ` be the
vector of theta nulls of level `M`, and let `d` pick a characteristic of level `4` in each class
modulo `2`. If `2 e ≤ 4 ^ a`, the product of these `4 ^ g` entries of `θ / ‖θ‖` has modulus at most
a constant divided by `Λ ^ e`, where `Λ` is the exponential of the error of the naive local height
of level `2 ^ (a + 1)`. -/
theorem norm_prod_thetaNull_mul_pow_le (dvd : 4 ∣ M)
    {d : ThetaChar ι 2 → ThetaChar ι 4} (parity : ∀ s, (d s).parity = s) {e a : ℕ}
    (le : 2 * e ≤ 4 ^ a) :
    ‖∏ s, τ.thetaNull 4 (d s)‖ / ‖τ.thetaNull M‖ ^ 4 ^ g *
      Real.exp (τ.localHeightError ∞ (2 ^ (a + 1))) ^ e ≤ Real.exp ((e + 2) * g) := by
  -- The product decays like `exp (-3 E / 4)`, and the power grows at most like `exp (E / 2)`.
  set E := τ.localHeightError ∞ 2
  have product : ‖∏ s, τ.thetaNull 4 (d s)‖ / ‖τ.thetaNull M‖ ^ 4 ^ g ≤
      Real.exp (2 * g - 3 / 4 * E) := by
    have norm_eq : ‖τ.thetaNull M‖ ^ 4 ^ g = Real.exp (4 ^ g * τ.logMaxTheta ∞ M 0) := by
      simp [← τ.unitaryThetaVector_zero, ← exp_logMaxTheta_complex (M := M) (by grind),
        ← Real.exp_nat_mul, -unitaryThetaVector_zero]
    grw [norm_eq, div_le_iff₀' (Real.exp_pos _), ← Real.exp_add,
      ← riemannRelationError_complex_le_card]
    exact τ.apply_prod_thetaNull_le ∞ dvd parity
  have E_nonneg : 0 ≤ E := localHeightError_nonneg
  have share : e * (E / 4 ^ a) ≤ E * (1 / 2) := by
    grw [mul_div_left_comm,
      show (e : ℝ) / 4 ^ a ≤ 1 / 2 by field_simp; exact_mod_cast mul_comm 2 e ▸ le]
  calc _ ≤ Real.exp (2 * g - 3 / 4 * E + e * (g + E / 4 ^ a)) := by
        grw [product, localHeightError_two_pow_le, riemannRelationError_complex_le_card,
          ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end SiegelSpace

end

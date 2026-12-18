import Lib.Complex.Plurisubharmonic.Average
import Lib.Curve.Pointed.Monic
import Lib.Mass.Parameter
import Lib.Polynomial.Norm.RootBound

/-!
# The sub-mean value inequality above a disc

This file bounds the value of a function on a complex curve by its values nearby. Let `x` be a
nonconstant function, `Q` a place where `x` has the value `z₀`, and let `φ` have no pole above the
disc of radius `ρ` about `z₀`. Then `|φ(Q)|^r ρ²` is at most the integral over the disc of the sum
of `|φ|^r` over the fibres of `x` (`eNorm_value_rpow_mul_sq_le`); the map `x` may be ramified. The
proof applies the sub-mean value inequality to a coefficient of the equation of a power of `φ` over
`ℂ(x)`. So the mass of a form bounds its value at the only pole of a function `y`, where `x = 1 / y`
is totally ramified, if the form has no pole and `dy` no zero where `|y| > 1`
(`Place.IsMonic.norm_value_le_of_mass_le_one`). Used in `Lib.Mass.Value` and
`New.Curves.SharpMordell.Pair.Sections`.
-/

open IntermediateField MeasureTheory Metric Module Polynomial Bivariate Real
open scoped ENNReal

namespace Curve

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {x φ : F} {Q : Place ℂ F} {z₀ : ℂ}

/-- If `φ` has no pole above `z`, then the equation `G(x, φ) = 0` keeps its degree in `φ` at
`x = z`: its leading coefficient does not vanish there. -/
theorem IsIrreducibleEquation.eval_leadingCoeff_ne_zero {G : ℂ[X][Y]} {z : ℂ}
    (hG : IsIrreducibleEquation (equivMvPolynomial ℂ G) x φ)
    (no_pole : ∀ P ∈ fibre ℂ x z, P.1 φ ≤ 1) : G.leadingCoeff.eval z ≠ 0 := by
  -- For `φ = 0` the equation `G` divides `Y`, so its leading coefficient divides `1`.
  obtain rfl | hφ := eq_or_ne φ 0
  · have dvd : G ∣ Y := hG.aevalAeval_eq_zero_iff_dvd_of_irreducible.1 (by simp)
    exact ne_zero_of_dvd_ne_zero (by simp) (eval_dvd (leadingCoeff_dvd_leadingCoeff dvd))
  -- Otherwise the equation `H` of `1 / φ` has no root `0` at `z`, and `G` divides its reverse.
  obtain ⟨H, hH⟩ := (equivMvPolynomial ℂ).surjective.exists.1
    (exists_isIrreducibleEquation hG.transcendental φ⁻¹)
  have constant_ne : (H.coeff 0).eval z ≠ 0 := fun zero ↦ by
    obtain ⟨P, above, vanishes⟩ := (hH.evalEval_eq_zero_iff (a := z) (b := 0)).1 <| by
      simpa [evalEval, ← coeff_zero_eq_eval_zero]
    have pole : P.1 φ⁻¹ < 1 := by simpa [mem_fibre] using vanishes
    exact (no_pole P above).not_gt ((P.1.one_lt_val_iff hφ).2 pole)
  have dvd : G ∣ H.reverse := by
    have := invertibleOfNonzero (inv_ne_zero hφ)
    rw [← hG.aevalAeval_eq_zero_iff_dvd_of_irreducible, ← inv_inv φ, ← invOf_eq_inv φ⁻¹,
      aevalAeval_eq_eval₂, eval₂_reverse_eq_zero_iff, ← aevalAeval_eq_eval₂, hH.aevalAeval_eq_zero]
  have leading : G.leadingCoeff ∣ H.coeff 0 := by
    rw [← trailingCoeff_eq_coeff_zero (mt (by simp [·]) constant_ne), ← reverse_leadingCoeff]
    exact leadingCoeff_dvd_leadingCoeff dvd
  exact ne_zero_of_dvd_ne_zero constant_ne (eval_dvd leading)

section Minorant

variable (hx : Transcendental ℂ x) (hQ : Q ∈ fibre ℂ x z₀)
include hx hQ

/-- Let `x` have degree `D`, let `φ` have no pole above the set `U`, and let `Q` lie above `z₀ ∈ U`.
There are `N > 0` and a function `h`, holomorphic on `U`, with `|φ(Q)| ^ N ≤ (2 D) ^ N |h(z₀)|`,
such that above each `z ∈ U` lies a place `P` with `|h(z)| ≤ |φ(P)| ^ N`. So `|h| ^ (1 / N)` is a
minorant of the largest value of `|φ|` on the fibres of `x`, and at `z₀` it is at least
`|φ(Q)| / (2 D)`. -/
theorem exists_holomorphic_minorant_on_fibres {U : Set ℂ} (mem : z₀ ∈ U)
    (no_pole : ∀ z ∈ U, ∀ P ∈ fibre ℂ x z, P.1 φ ≤ 1) :
    ∃ N > 0, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
      ‖Q.value φ‖ₑ ^ N ≤ (2 * finrank ℂ⟮x⟯ F) ^ N * ‖h z₀‖ₑ ∧
      ∀ z ∈ U, ∃ P ∈ fibre ℂ x z, ‖h z‖ₑ ≤ ‖P.value φ‖ₑ ^ N := by
  -- Divide the equation `G` of `φ` by its leading coefficient. At `z ∈ U` this gives a monic
  -- polynomial `g z` whose roots are the values of `φ` above `z`.
  have := finiteDimensional_adjoin hx
  obtain ⟨G, hG⟩ := (equivMvPolynomial ℂ).surjective.exists.1 (exists_isIrreducibleEquation hx φ)
  have leading_ne (z) (hz : z ∈ U) := hG.eval_leadingCoeff_ne_zero (no_pole z hz)
  let g (z : ℂ) := G.map (evalRingHom z) * C (G.leadingCoeff.eval z)⁻¹
  have monic {z} (hz : z ∈ U) : (g z).IsMonicOfDegree G.natDegree :=
    (isMonicOfDegree_iff ..).2 ⟨by grw [natDegree_mul_C_le, natDegree_map_le],
      by simp [g, leading_ne z hz]⟩
  have root_iff {z} (hz : z ∈ U) (y) : (g z).IsRoot y ↔ ∃ P ∈ fibre ℂ x z, P ∈ fibre ℂ φ y := by
    simp [g, map_evalRingHom_eval, leading_ne z hz, hG.evalEval_eq_zero_iff]
  -- By Fujiwara's bound a coefficient is large at `z₀`; let `h` be its quotient by `D ^ N`.
  obtain ⟨j, lt, le⟩ : ∃ j < G.natDegree,
      ‖Q.value φ‖ ^ (G.natDegree - j) ≤ 2 ^ (G.natDegree - j) * ‖(g z₀).coeff j‖ :=
    (monic mem).natDegree_eq ▸ (monic mem).monic.exists_norm_pow_le_of_isRoot
      ((root_iff mem _).2 ⟨Q, hQ, Q.mem_fibre_value Q.deg_eq_one (no_pole _ mem Q hQ)⟩)
  set N := G.natDegree - j
  set D := finrank ℂ⟮x⟯ F
  have D_pos : (0 : ℝ) < D := mod_cast finrank_pos
  refine ⟨N, by omega, fun z ↦ (g z).coeff j / D ^ N, ?_, ?_, fun z hz ↦ ?_⟩
  · simp only [g, coeff_mul_C, coeff_map, coe_evalRingHom]
    fun_prop (disch := assumption)
  · simp only [eNorm_eq_nnNorm]
    norm_cast
    simpa [← NNReal.coe_le_coe, mul_pow, mul_assoc, mul_div_cancel₀, D_pos.ne'] using le
  -- By Vieta's formulas the largest root bounds the coefficient at every point, up to `D ^ N`.
  have splits := IsAlgClosed.splits (g z)
  obtain ⟨y, root, largest⟩ :=
    Multiset.exists_max_image (‖·‖) (splits.roots_ne_zero (by rw [(monic hz).natDegree_eq]; omega))
  obtain ⟨P, above, value⟩ := (root_iff hz _).1 (isRoot_of_mem_roots root)
  obtain rfl := fibre.value_eq value
  have degree_le : G.natDegree ≤ D := by
    grw [← degreeOf_one_equivMvPolynomial, ← hG.natDegree_minpoly, minpoly.natDegree_le]
  have vieta : ‖(g z).coeff j‖ ≤ ‖P.value φ‖ ^ N * G.natDegree.choose N := by
    simpa [N, Nat.choose_symm lt.le, (monic hz).natDegree_eq] using
      coeff_le_of_roots_le (f := .id ℂ) j (monic hz).monic (by simpa) (by simpa using largest)
  refine ⟨P, above, ?_⟩
  rw [← eNorm_pow, eNorm_le_iff_norm_le, norm_div, div_le_iff₀ (by simp [D_pos])]
  grw [vieta, Nat.choose_le_pow, degree_le]
  simp

/-- **The sub-mean value inequality above a disc.** Let `Q` lie above `z₀`. If `φ` has no pole above
the disc of radius `ρ` about `z₀`, then `|φ(Q)| ^ r ρ ^ 2` is at most the integral over the disc of
the sum of `|φ| ^ r` over the fibres of `x`. The factor `π` of the area of the disc is given up. -/
theorem eNorm_value_rpow_mul_sq_le {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (no_pole : ∀ z ∈ ball z₀ ρ, ∀ P ∈ fibre ℂ x z, P.1 φ ≤ 1) :
    ‖Q.value φ‖ₑ ^ r * .ofReal ρ ^ 2 ≤
      ∫⁻ z in ball z₀ ρ, ∑' P : fibre ℂ x z, ‖P.1.value φ‖ₑ ^ r := by
  -- Take the minorant `h` of a power `φ ^ k`, so high that `π` absorbs the constant `2 D`.
  have one_lt : 1 < (NNReal.pi : ℝ≥0∞) ^ r⁻¹ :=
    ENNReal.one_lt_rpow (mod_cast one_lt_two.trans_le two_le_pi) (inv_pos.2 hr)
  obtain ⟨k, k_pos, absorbs⟩ : ∃ k > 0, 2 * finrank ℂ⟮x⟯ F ≤ ((NNReal.pi : ℝ≥0∞) ^ r⁻¹) ^ k :=
    ((Filter.eventually_gt_atTop 0).and ((ENNReal.tendsto_pow_atTop_nhds_top_iff.2
      one_lt).eventually_const_le (by finiteness))).exists
  obtain ⟨N, pos, h, hh, large, small⟩ := exists_holomorphic_minorant_on_fibres hx hQ
    (mem_ball_self hρ) fun z hz P above ↦ P.ring.pow_mem (no_pole z hz P above) k
  let s := r / (k * N : ℕ)
  have root (t : ℝ≥0∞) : ((t ^ k) ^ N) ^ s = t ^ r := by
    rw [← pow_mul, ENNReal.pow_rpow_div_natCast (by positivity)]
  -- The constant stands at the centre, where it becomes `π`; on the fibres `h` is a true minorant.
  have centre : ‖Q.value φ‖ₑ ^ r ≤ NNReal.pi * ‖h z₀‖ₑ ^ s := by
    grw [← root, ← eNorm_pow, ← Q.value_pow Q.deg_eq_one (no_pole _ (mem_ball_self hρ) Q hQ), large,
      absorbs, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), root, ENNReal.rpow_inv_rpow hr.ne']
  have around (z) (hz : z ∈ ball z₀ ρ) :
      ‖h z‖ₑ ^ s ≤ ∑' P : fibre ℂ x z, ‖P.1.value φ‖ₑ ^ r := by
    obtain ⟨P, above, le⟩ := small z hz
    grw [le, P.value_pow P.deg_eq_one (no_pole z hz P above), eNorm_pow, root,
      ← le_tsum _ ⟨P, above⟩]
  -- Apply the sub-mean value inequality to `h`; the disc has the area `π ρ ^ 2`.
  calc _ ≤ ‖h z₀‖ₑ ^ s * volume (ball z₀ ρ) := by
        grw [centre, Complex.volume_ball]
        exact le_of_eq (by ring)
    _ ≤ ∫⁻ z in ball z₀ ρ, ‖h z‖ₑ ^ s :=
        SeveralVariables.enorm_rpow_mul_measure_ball_le (by positivity) hh
    _ ≤ _ := setLIntegral_mono' measurableSet_ball around

end Minorant

/-! ### The value of a form at a point of ramification -/

/-- **The mass bounds the value at a point of ramification.** Let `y = (c u) ^ (-q) + ⋯`, with
`q > 0`, have its only pole at `Q`, for a uniformiser `u` at `Q` and a constant `c`. Let `φ` have
the value `a` at `Q`. Where `|y| > 1`, let the form `φ (du)ⁿ` have no pole and `dy` no zero. If the
form has mass `∫ |φ (du)ⁿ| ^ (2 / n)` at most one, then `|a| ≤ |c q|ⁿ`. -/
theorem Place.IsMonic.norm_value_le_of_mass_le_one {u y : F} {a c : ℂ} {q n : ℕ}
    (monic : Q.IsMonic (c • u) q y) (hq : 0 < q) (hn : 0 < n) (value : Q ∈ fibre ℂ φ a)
    (no_pole : ∀ P ≠ Q, 1 < ‖P.value y‖ →
      P.1 φ ≤ .exp (n * P.ordForm (diff ℂ u)) ∧ P.ordForm (diff ℂ y) ≤ 0)
    (mass_le : mass u n φ ≤ 1) : ‖a‖ ≤ ‖c * q‖ ^ n := by
  -- The region `|y| > 1` lies above the unit disc of `x = 1 / y`, which is `(c u) ^ q + ⋯`.
  obtain ⟨x, rfl⟩ : ∃ x, x⁻¹ = y := inv_surjective y
  have scaled_ne : c • u ≠ 0 := Valuation.ne_zero_of_ord_eq_one monic.ord_eq
  have c_ne : c ≠ 0 := left_ne_zero_of_smul scaled_ne
  have hu : Q.ord u = 1 := (Q.ord_smul c_ne u).symm.trans monic.ord_eq
  have du := Q.diff_ne_zero_of_ord_eq_one hu
  have order : Q.ord x = q := by simpa using Q.ord_eq_neg_of_valuation_eq_exp monic.valuation_eq
  have hx : Transcendental ℂ x := Q.transcendental_of_ord_ne_zero (by omega)
  have x_ne := hx.ne_zero
  have zero : Q ∈ fibre ℂ x 0 := by simpa [mem_fibre, Q.valuation_lt_one_iff x_ne, order]
  -- The form is `h (dx)ⁿ`. The function `ψ = h ^ q x ^ ((q - 1) n)` has the value
  -- `(a / (c q)ⁿ) ^ q` at `Q`, as in the case `x = (c u) ^ q`.
  set h := φ * derivation ℂ x u ^ n
  let ψ := h ^ q * x ^ ((q - 1) * n)
  have centre : Q ∈ fibre ℂ ψ ((a / (c * q) ^ n) ^ q) := by
    have ratio : Q ∈ fibre ℂ (c • u * derivation ℂ u x / x)⁻¹ (c * q)⁻¹ := by
      rw [smul_mul_assoc, smul_div_assoc]
      refine inv_mem_fibre (smul_mem_fibre ?_ c) (by simp [c_ne, hq.ne'])
      simpa [order] using Q.mul_derivation_div_mem_fibre hu x
    have chain : (derivation ℂ u x)⁻¹ = derivation ℂ x u := inv_formRatio hx.diff_ne_zero du
    -- Each factor on the right has a value at `Q`.
    have factors :
        ψ = (φ * (c • u * derivation ℂ u x / x)⁻¹ ^ n) ^ q * (x⁻¹ * (c • u) ^ q) ^ n := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 hq
      simp only [ψ, h, ← chain, Nat.add_sub_cancel, inv_div, div_pow,
        mul_pow, inv_pow, ← pow_mul]
      field
    simpa only [← factors, div_eq_mul_inv a, one_pow, mul_one, ← inv_pow] using mul_mem_fibre
      (pow_mem_fibre (mul_mem_fibre value (pow_mem_fibre ratio n)) q)
      (pow_mem_fibre monic.leading n)
  -- Elsewhere above the unit disc it is regular, with `|ψ| ≤ |h| ^ q`.
  have around {z P} (above : P ∈ fibre ℂ x z) (finite : P.1 h ≤ 1) :
      P ∈ fibre ℂ ψ (P.value h ^ q * z ^ ((q - 1) * n)) :=
    mul_mem_fibre (pow_mem_fibre (P.mem_fibre_value P.deg_eq_one finite) _) (pow_mem_fibre above _)
  have regular (z) (near : z ∈ ball 0 1) (P) (above : P ∈ fibre ℂ x z) : P.1 ψ ≤ 1 := by
    obtain rfl | ne := eq_or_ne P Q
    · exact fibre.valuation_le_one centre
    -- Here `y` is regular and large, so `dx = -dy / y²` has no zero.
    have finite : x⁻¹ ∈ P.ring := monic.regular P ne
    have inverse : z * P.value x⁻¹ = 1 := by
      simpa [x_ne] using
        (fibre.value_eq (mul_mem_fibre above (P.mem_fibre_value P.deg_eq_one finite))).symm
    have large : 1 < ‖P.value x⁻¹‖ := by
      simpa [eq_inv_of_mul_eq_one_right inverse, one_lt_inv_iff₀,
        left_ne_zero_of_mul_eq_one inverse] using near
    obtain ⟨form, simple⟩ := no_pole P ne large
    have no_zero : P.ordForm (diff ℂ x) ≤ 0 := by
      linarith [P.ordForm_diff_inv hx.diff_ne_zero, P.valuation_le_one_iff.1 finite, P.1.ord_inv x]
    have slope : P.1 (derivation ℂ x u) ≤ .exp (-P.ordForm (diff ℂ u)) := by
      simpa [derivation_apply, P.valuation_formRatio du hx.diff_ne_zero, -WithZero.exp_sub]
    refine fibre.valuation_le_one (around above ?_)
    grw [map_mul, map_pow, form, slope]
    simp [← WithZero.exp_nsmul, ← WithZero.exp_add]
  -- Apply the sub-mean value inequality to `ψ`.
  let r : ℝ := 2 / n / q
  suffices ‖a / (c * q) ^ n‖ₑ ^ (2 / n : ℝ) ≤ 1 by
    contrapose! this
    refine ENNReal.one_lt_rpow ?_ (by positivity)
    simpa [← ofReal_norm] using (one_lt_div (by simp [c_ne, hq])).2 this
  calc _ = ‖Q.value ψ‖ₑ ^ r := by
        rw [fibre.value_eq centre, eNorm_pow _ q, ENNReal.pow_rpow_div_natCast hq.ne']
    _ ≤ ∫⁻ z in ball 0 1, ∑' P : fibre ℂ x z, ‖P.1.value ψ‖ₑ ^ r := by
        simpa using eNorm_value_rpow_mul_sq_le hx zero one_pos (r := r) (by positivity) regular
    _ ≤ mass x n h := by
        refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral ..)
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (ae_forall_valuation_le_one x h)] with z near finite
        have small : ‖z‖ₑ ≤ 1 := by simpa [← ofReal_norm] using near.out.le
        refine tsum_le_tsum fun ⟨P, above⟩ ↦ ?_
        grw [fibre.value_eq (around above (finite P above)), eNorm_mul, eNorm_pow z, small, one_pow,
          mul_one, eNorm_pow, ENNReal.pow_rpow_div_natCast hq.ne']
    _ = mass u n φ := mass_mul_derivation_pow hx hn
    _ ≤ 1 := mass_le

end Curve

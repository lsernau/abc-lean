import Lib.Abelian.Height.Form
import Lib.Theta.HeightComparison.IsogenyMatrix
import Lib.Theta.HeightComparison.KeyFormula
import Lib.Theta.SmallHeight.MatrixLemma

/-!
# Theta heights bound the Faltings height

This file bounds the Faltings height of an abelian variety `A` in terms of a period matrix `τ` of
size `g` whose torus is isogenous to a power `A^α`. The theta model is that torus, embedded in
projective space by the theta functions of level `M`. It and all its isogenies onto `A^α` are
assumed to be defined over a number field `k` that contains the field of moduli of level `2 M²`.

Let `Q ≠ 0` be an integral combination of degrees of isogenies onto `A^α`, for example one degree,
and let `h` be the height of the theta nulls. For a large level, depending on `n`, the height of a
regular top form on `A` is at most `((2 + 2 / (n + 1)) h + C + log Q / 2) / #α` plus a discriminant
term (`faltingsHeightLE_of_isDefinedOver`). At each absolute value choose tangent directions along
which the derivatives of the theta ratios are quadratic forms with bounded coefficients, and among
the isogenies that occur in `Q` one whose tangent map has the largest determinant. These
determinants are large on average over the places, the first by the key formula. At each place their
product is at most a power of the norm of the top form, up to constants and, at the complex places,
the square root of the degree. The result is used in `New.Abelian.FaltingsHeight.ZarhinHeight`.

Reference: Pazuki, *Theta height and Faltings height*, 2012 (arXiv 0907.1458), Thm 1.1, Cor. 1.3
(Bost–David).
-/

open AbsoluteValue ComplexTorus FunctionField Matrix MeasureTheory NumberField Real Size
open scoped Nat

noncomputable section

open ComplexConjugate in
/-- Let the complex numbers `pᵢ` have algebraic ratios, and let `|pᵢ|² = C dᵢ`, with natural numbers
`dᵢ` of which `Q ≠ 0` is an integral combination. Then `log dⱼ ≤ 2 h(p) + log Q` for each `j` with
`pⱼ ≠ 0`, where `h` is the Weil height. -/
theorem HasRatiosIn.log_le_two_mul_absLogHeight_add {ι : Type} [Fintype ι] {p : ι → ℂ}
    (algebraic : HasRatiosIn (algebraicClosure ℚ ℂ) p) {j} (hp : p j ≠ 0) {c : ι → ℤ}
    {d : ι → ℕ} {C : ℝ} (sq_eq : ∀ i, ‖p i‖ ^ 2 = C * d i) {Q : ℕ} (hQ : Q ≠ 0)
    (sum_eq : ∑ i, c i * d i = Q) : log (d j) ≤ 2 * absLogHeight p + log Q := by
  -- Write `dᵢ = r xᵢ` with coprime integers `xᵢ`. The common divisor `r` divides `Q`.
  obtain ⟨r, x, d_eq, coprime⟩ :
      ∃ (r : ℤ) (x : ι → ℤ), (∀ i, d i = r * x i) ∧ Finset.univ.gcd x = 1 :=
    ⟨_, by simpa using Finset.extract_gcd (d · : ι → ℤ) ⟨j, Finset.mem_univ j⟩⟩
  have dvd : r ∣ Q := sum_eq ▸ Finset.dvd_sum fun i _ ↦ .mul_left ⟨_, d_eq i⟩ _
  -- The products `pᵢ * conj pᵢ = C r xᵢ` are entries of `p ⊗ conj p`, of height `2 h(p)`.
  have conjugate : HasRatiosIn (algebraicClosure ℚ ℂ) fun i ↦ conj (p i) := fun i k ↦ by
    simpa using (map_mem_algebraicClosure_iff (starRingEnd ℂ).toRatAlgHom).2 (algebraic i k)
  have product (i) : p i * conj (p i) = C * r * x i := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, sq_eq, mul_assoc]
    exact_mod_cast congrArg (fun t : ℤ ↦ C * t) (d_eq i)
  have ne : (C * r : ℂ) ≠ 0 := left_ne_zero_of_mul ((product j).symm.trans_ne (by simp [hp]))
  have height : absLogHeight (fun i ↦ (x i : ℂ)) ≤ 2 * absLogHeight p := calc
    _ ≤ absLogHeight (_root_.segreProduct p fun i ↦ conj (p i)) :=
      (algebraic.segreProduct conjugate).absLogHeight_le_of_proportional (f := fun i ↦ (i, i))
        ⟨_, ne, funext product⟩
    _ = 2 * absLogHeight p := by
      rw [absLogHeight_segreProduct algebraic conjugate (Function.ne_iff.2 ⟨j, hp⟩)
        (Function.ne_iff.2 ⟨j, by simp [hp]⟩), absLogHeight_map, two_mul]
  -- So `dⱼ = |r| |xⱼ| ≤ Q exp (2 h(p))`.
  have r_le : |r| ≤ Q := Int.le_of_dvd (by positivity) ((abs_dvd ..).2 dvd)
  have le : (d j : ℝ) ≤ Q * exp (2 * absLogHeight p) := calc
    _ = |r| * |(x j : ℝ)| := by exact_mod_cast by rw [← abs_mul, ← d_eq, Nat.abs_cast]
    _ ≤ _ := by
      grw [abs_le_exp_absLogHeight_of_gcd_eq_one ℂ coprime, height, r_le, Int.cast_natCast]
  have hd : d j ≠ 0 := fun zero ↦ by simpa [zero, hp] using sq_eq j
  grw [le, log_mul (by positivity) (by positivity), log_exp, add_comm]

section Degree

open IsDedekindDomain Module

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [Algebra K ℂ] {A : AbelianVariety K} {m : TopFormModel K A.functionField A.dim}

/-- **Local bounds give a bound for the Faltings height.** Let `m` be a regular top form on an
abelian variety over `K ⊆ ℂ`, with `L²` norm `‖m‖`, and let `e` embed a number field `M ⊇ K` in `ℂ`.
Let `G` be a function of the places of `ℂ` whose average over the places is at most `H`
(`arithmeticPlaces.DegreeLE`). Let `G ≥ log |c|` at the finite places for all `c ∈ M` that make
`c m` regular on the smooth models (`multiplierModule`), and `G ≥ -log ‖m‖` at the complex places.
Then the Faltings height over `M`, computed with `m`, is at most `H`. -/
theorem PlaceSystem.DegreeLE.faltingsHeightLE {G : AbsoluteValue ℂ ℝ → ℝ} {H : ℝ}
    (hG : arithmeticPlaces.DegreeLE G H) (hm : m.Regular) (e : M →ₐ[K] ℂ)
    (finite : ∀ w p, w.IsPadic p → ∀ c ∈ A.multiplierModule m (algebraMap K M), c ≠ 0 →
      log (w (e c)) ≤ G w)
    (infinite : ∀ σ : ℂ ≃+* ℂ,
      -(log (m.archSqNorm (.comp σ (algebraMap K ℂ))).toReal / 2) ≤ G (place (σ : ℂ →+* ℂ))) :
    A.FaltingsHeightLE m (algebraMap K M) H := by
  -- Let `H' > H`. Then `G ≤ log |z|` at the primes and `G ≤ log |z| + H'` at the complex places,
  -- for an algebraic number `z`. Work in the number field `F = M(z)`.
  refine degreeBelow_of_forall_gt fun H' lt ↦ ?_
  let b (χ : K →+* ℂ) := -(log (m.archSqNorm χ).toReal / 2)
  obtain ⟨t, le_b⟩ := (Set.finite_range b).bddBelow
  obtain ⟨z, -, algebraic, G_le⟩ :
      ∃ z ≠ 0, IsAlgebraic ℚ z ∧ ∀ w, w.IsPlace → G w ≤ log (w z) + H' * w.arch :=
    hG.exists_isAlgebraic_le_log_add lt fun σ ↦ (le_b ⟨_, rfl⟩).trans (infinite σ)
  let := e.toAlgebra
  have : IsScalarTower K M ℂ := .of_algebraMap_eq' e.comp_algebraMap.symm
  let F := IntermediateField.adjoin M {z}
  have : FiniteDimensional M F :=
    IntermediateField.adjoin.finiteDimensional algebraic.isIntegral.tower_top
  have : NumberField F := .of_module_finite M F
  let x : F := IntermediateField.AdjoinSimple.gen M z
  -- At each prime of `F` the number `z` divides the multipliers.
  have order (v : HeightOneSpectrum (𝓞 F)) (c) (hc : c ∈ A.multiplierModule m (algebraMap K M))
      (c_ne : c ≠ 0) : (v.ord x : ℝ) ≤ v.ord (algebraMap M F c) := by
    -- Take a place `w` of `ℂ` above `v`.
    obtain ⟨w, hw, below⟩ := (Place.finite v).exists_isPlace ℂ
    have le := calc log ((Place.finite v).abs (algebraMap M F c))
      _ ≤ G w := below.apply _ ▸ finite w _ below.isPadic c hc c_ne
      _ ≤ log ((Place.finite v).abs x) := by simpa [← below.apply, below.arch_eq] using! G_le w hw
    -- Both sides are the same negative multiple of the orders.
    rwa [Place.log_abs_finite, Place.log_abs_finite, neg_le_neg_iff,
      mul_le_mul_iff_left₀ (Place.valueGroupStep_finite_pos v)] at le
  -- Each complex embedding `ψ` of `F` extends to an automorphism of `ℂ`.
  have large (ψ : F →+* ℂ) : b (ψ.comp (algebraMap K F)) ≤ log ‖ψ x‖ + H' := by
    obtain ⟨σ, rfl⟩ := Complex.surjective_comp (algebraMap F ℂ) ψ
    simpa using! (infinite σ).trans (G_le _ (.infinite _))
  -- Average over the embeddings, and use the product formula for `z`.
  refine degreeBelow_of_le_ord (A.multiplierModule_ne_bot _ hm) (by fun_prop) order
    (sub_le_iff_le_add'.2 ?_)
  calc archHeight m = (∑ ψ : F →+* ℂ, b (ψ.comp (algebraMap K F))) / finrank ℚ F := by
        rw [sum_embeddings_comp_div_finrank, Finset.sum_neg_distrib, archHeight]
    _ ≤ (∑ ψ : F →+* ℂ, (log ‖ψ x‖ + H')) / finrank ℚ F := by grw [large]
    _ = normalizedLogAbsNorm x + H' := by
        simp [normalizedLogAbsNorm_eq_expect, Finset.expect_eq_sum_div_card,
          Finset.sum_add_distrib, add_div,
          Embeddings.card, finrank_pos.ne']
    _ = primeAverage (·.ord x) + H' := by rw [primeAverage_ord]

end Degree

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {M n : ℕ} [NeZero M]
  {K α : Type} [Field K] [i : Algebra K ℂ] [Fintype α] {A : AbelianVariety K}

/-- **The tangent maps of isogenies have large determinants on average.** Let the tangent maps `P`
of the isogenies from the torus of `τ` onto the power `A^α` of an abelian variety have determinants
with algebraic ratios. Let `Q ≠ 0` be an integral combination of degrees of such isogenies. Then at
each absolute value `w` there is such an isogeny `ψ w` for which `-log w (det P)`, plus half the
logarithm of the degree at the complex places, has Arakelov degree at most `log Q / 2`. -/
theorem exists_isogenyToPower_degreeLE
    (algebraic : HasRatiosIn (algebraicClosure ℚ ℂ) fun ψ : τ.IsogenyToPower α A i ↦ ψ.P.det)
    {Q : ℕ} (hQ : Q ≠ 0)
    (mem : (Q : ℤ) ∈ Ideal.span (.range fun ψ : τ.IsogenyToPower α A i ↦ (ψ.degree : ℤ))) :
    ∃ ψ : AbsoluteValue ℂ ℝ → τ.IsogenyToPower α A i, arithmeticPlaces.DegreeLE
      (fun w ↦ -log (w (ψ w).P.det) + log (ψ w).degree / 2 * w.arch) (log Q / 2) := by
  -- Write `Q` as a combination of the degrees of isogenies `ψ i`, with the determinants `p i`.
  obtain ⟨c, sum_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 mem
  let ψ (i : c.support) := i.1
  replace sum_eq : ∑ i, c (ψ i) * (ψ i).degree = Q := (c.support.sum_coe_sort _).trans sum_eq
  let p (i) := (ψ i).P.det
  have ratios : HasRatiosIn (algebraicClosure ℚ ℂ) p := fun _ _ ↦ algebraic _ _
  -- The squares of the moduli of the `p i` are proportional to the degrees.
  let C := A.covolume ^ Fintype.card α / τ.imPart.det
  have sq_eq (i) : ‖p i‖ ^ 2 = C * (ψ i).degree := by
    have pos : 0 < τ.imPart.det := τ.posDef_im.det_pos
    rw [div_mul_eq_mul_div, eq_div_iff pos.ne', (ψ i).norm_det, mul_comm]
  -- So the height `h` of the vector of these determinants bounds all degrees. At each `w` take the
  -- largest determinant: minus its logarithm has Arakelov degree at most `-h`.
  let h := absLogHeight p
  have degree_le (i) : log (ψ i).degree ≤ 2 * h + log Q :=
    ratios.log_le_two_mul_absLogHeight_add (ψ i).det_ne_zero sq_eq hQ sum_eq
  have : Nonempty c.support :=
    (Finset.nonempty_of_sum_ne_zero (sum_eq.trans_ne (mod_cast hQ))).nonempty
  choose i largest using fun w : AbsoluteValue ℂ ℝ ↦
    exists_eq_ciSup_of_finite (f := fun i ↦ w (p i))
  have average : arithmeticPlaces.DegreeGE (fun w ↦ log (w (p (i w)))) h := by
    simpa [largest] using (hasDegree_log_iSup ratios).lower
  use fun w ↦ ψ (i w)
  exact (average.add (degreeLE_mul_arch ((2 * h + log Q) / 2))).mono
    (fun w ↦ by grw [degree_le]) (by linarith)

variable [NumberField K] {k : IntermediateField K ℂ} [NumberField k]

/-- Let `4 ∣ M`, and let the isogenies from the torus of `τ` onto `A^α` be defined over the number
field `k`. Let the rows of an invertible matrix `W` be directions along which the Wronskians of the
theta functions are quadratic forms over `k` (`HasBoundedQuadraticDerivs`, at any absolute value
`v`; the bound is not used). Then any two determinants of tangent maps of such isogenies have
their quotient in `k`. -/
theorem hasRatiosIn_det (dvd : 4 ∣ M)
    (defined : ∀ ψ : τ.IsogenyToPower α A i, ψ.IsDefinedOver k M) {v W}
    (quadrics : τ.HasBoundedQuadraticDerivs k M v W) (W_ne : W.det ≠ 0) :
    HasRatiosIn k fun ψ : τ.IsogenyToPower α A i ↦ ψ.P.det := by
  -- The matrices `ν` of the tangent maps on the basis `W` lie over `k`.
  choose ν (ν_eq : ∀ ψ, (algebraMap k ℂ).mapMatrix (ν ψ) = ψ.P * Wᵀ) using
    fun ψ ↦ IsogenyToPower.exists_lift_of_hasBoundedQuadraticDerivs ψ dvd (defined ψ) quadrics
  intro ψ ψ'
  have mem : algebraMap k ℂ ((ν ψ).det / (ν ψ').det) ∈ k := by simp [div_mem]
  simpa only [map_div₀, RingHom.map_det, ν_eq, det_mul, det_transpose,
    mul_div_mul_right _ _ W_ne] using! mem

variable (hτ : τ.HasAlgebraicModuli)
include hτ

local notation "g" => Fintype.card ι

/-- **At a high level the error of the naive local height is small on average.** Let `τ` have
dimension `g` and algebraic moduli, let `4 ∣ M`, and let `h` be the height of the theta nulls of
level `M`. At each place let `E_N` be the largest gap between the canonical local height plus the
constant `logThetaBound` and the naive local
height of level `N` (`localHeightError`). For each `n ∈ ℕ` and `N = 2 ^ (2 g + n + 2)`, the function
`2 g E_N` of the place has Arakelov degree (average) at most `(h + 1) / (n + 1) + 8 g²`. -/
theorem degreeLE_mul_localHeightError (dvd : 4 ∣ M) :
    arithmeticPlaces.DegreeLE (2 * g * τ.localHeightError · (2 ^ (2 * g + n + 2)))
      ((absLogHeight (τ.thetaNull M) + 1) / (n + 1) + 8 * g ^ 2) := by
  -- We have `E_N ≤ r + E_2 / 4 ^ a`. The averages of `r` and `E_2` are at most `g log 4` and
  -- `D = 4 ^ (g + 1) (h' + 1)`, where `h' ≤ h` is the height at the level four.
  let a := 2 * g + n + 1
  have average : arithmeticPlaces.DegreeLE
      (τ.localHeightError · (2 ^ (a + 1))) (g * log 4 + τ.heightDiffBound / 4 ^ a) :=
    (degreeLE_riemannRelationError.add
      ((degreeLE_heightDiffBound hτ).2.div_const (4 ^ a))).mono
      (τ.localHeightError_two_pow_le · a) le_rfl
  have g_le : (2 * g : ℝ) ≤ 4 ^ g := by
    exact_mod_cast ((2 * g).lt_two_pow_self.trans_eq (pow_mul ..)).le
  have n_le : (n + 1 : ℝ) ≤ 4 ^ n := mod_cast Nat.lt_pow_self (by norm_num)
  have nonneg := absLogHeight_nonneg (τ.thetaNull M)
  have error_le : 2 * g * (τ.heightDiffBound / 4 ^ a) ≤
      (absLogHeight (τ.thetaNull M) + 1) / (n + 1) := by
    grw [heightDiffBound, absLogHeight_thetaNull_four_le (hτ.hasRatiosIn M) dvd, g_le, n_le]
    exact le_of_eq (by field [a])
  exact (average.const_mul (2 * g)).trans_le
    (by linear_combination error_le + 2 * g ^ 2 * log_le_self zero_le_four)

variable (large : largeThetaLevel (Fintype.card ι + n) ∣ M)
  (moduli : τ.fieldOfModuli (2 * M ^ 2) ≤ k.restrictScalars ℚ)
include large moduli

/-- **Bases of the tangent space with bounded derivatives and large determinants.** Let
`largeThetaLevel (g + n)` divide `M`, and let the number field `k ⊆ ℂ` contain the field of moduli
of level `2 M²`, hence the ratios of the theta nulls `y`. Then at each absolute value `w` there is
an invertible matrix `W w` along whose rows the Wronskians of the theta functions are quadratic
forms with coefficients in `k` of size at most one at `w`. The average of `-log |det (W w)|_w` over
the places is at most `(2 + 2 / (n + 1)) h(y) + 2 𝒮 (𝒮 (M + 190))`, where `h` is the Weil height and
`𝒮 = ack 5` is Ackermann's function. The constant comes from the bound for the height of the minors
of the Wronskians (`absLogHeight_wronskianMinor_le`). -/
theorem exists_degreeLE_neg_log_det :
    ∃ W : AbsoluteValue ℂ ℝ → Matrix ι ι ℂ,
      (∀ w, (W w).det ≠ 0) ∧ (∀ w, τ.HasBoundedQuadraticDerivs k M w (W w)) ∧
        arithmeticPlaces.DegreeLE (fun w ↦ -log (w (W w).det))
          ((2 + 2 / (n + 1 : ℝ)) * absLogHeight (τ.thetaNull M) + 2 * 𝒮 (𝒮 (M + 190))) := by
  -- In dimension zero the determinant is `1`. Otherwise `k` also contains `exp (π i / M²)`.
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨0, by simp, fun _ ↦ isEmptyElim,
      (degreeLE_log 1).mono (by simp) (by positivity [absLogHeight_nonneg (τ.thetaNull M)])⟩
  have root : thetaRootOfUnity M ∈ k := moduli thetaRootOfUnity_mem_fieldOfModuli
  -- The nulls `y` and the minors `d` of the Wronskians have their ratios in `k`.
  let y := τ.thetaNull M
  let d := τ.wronskianMinor M
  have large_g : largeThetaLevel g ∣ M := (largeThetaLevel_dvd_of_le le_self_add).trans large
  have hy : HasRatiosIn k y := hasRatiosIn_fieldOfModuli.mono moduli
  have hd : HasRatiosIn k d := hasRatiosIn_wronskianMinor (k := k.restrictScalars ℚ) large_g root hy
  -- At each absolute value `det W` is at least `t y ^ (2 g) / d`, for a constant `t`, the largest
  -- null and the largest minor, up to the error `E` of the naive local height of a high level `N`.
  let N := 2 ^ (2 * g + n + 2)
  have dvd : 2 * N ∣ M := by
    rw [← pow_succ']
    exact two_pow_dvd_of_largeThetaLevel_dvd large (by lia)
  let logMinor (w : AbsoluteValue ℂ ℝ) := log (⨆ I, w (d I))
  let E (w : AbsoluteValue ℂ ℝ) := τ.localHeightError w N
  let bound (t : ℂ) (w) := logMinor w - 2 * g * τ.logMaxTheta w M 0 + 2 * g * E w - log (w t)
  choose t W W_ne quadrics (det_le : ∀ w, -log (w (W w).det) ≤ bound t w) using
    τ.exists_hasBoundedQuadraticDerivs (by simp [N, parity_simps]) dvd root hy hd
  -- Average over the places. The largest minor and the largest null give the heights.
  let h := absLogHeight y
  have minors : arithmeticPlaces.DegreeLE logMinor (absLogHeight d) :=
    (hasDegree_log_iSup hd.isIntegral).upper
  have nulls : arithmeticPlaces.DegreeLE (fun w ↦ -(2 * g * τ.logMaxTheta w M 0)) (-(2 * g * h)) :=
    ((hasDegree_logMaxTheta_zero hτ M).const_mul (2 * g)).lower
  have error : arithmeticPlaces.DegreeLE (2 * g * E ·) ((h + 1) / (n + 1) + 8 * g ^ 2) :=
    degreeLE_mul_localHeightError hτ (four_dvd_of_largeThetaLevel_dvd large)
  -- The constant `t` gives zero, by the product formula.
  have total : arithmeticPlaces.DegreeLE (bound t)
      (absLogHeight d - 2 * g * h + ((h + 1) / (n + 1) + 8 * g ^ 2)) :=
    ((minors.add nulls).add error).sub_log t
  refine ⟨W, W_ne, quadrics, total.mono det_le ?_⟩
  -- The key formula and the error of level `N` each add `1 / (n + 1)` to the slope.
  have data_le : g + n ≤ M := le_of_largeThetaLevel_dvd large
  have key : absLogHeight d ≤ (2 * g + 2 + 1 / (n + 1 : ℝ)) * h + 𝒮 (𝒮 (M + 190)) :=
    absLogHeight_wronskianMinor_le large_g (by omega) (hτ.hasRatiosIn M)
  have constant_le : (8 * g ^ 2 + 1 / (n + 1) : ℝ) ≤ 𝒮 (𝒮 (M + 190)) := by
    have g_le : g ≤ 𝒮 M := le_trans (by omega) 𝒮.strictMono.le_apply
    calc (8 * g ^ 2 + 1 / (n + 1) : ℝ)
        ≤ 8 * g ^ 2 + 1 := by grw [div_le_one_of_le₀ (by simp) (by positivity)]
      _ ≤ 𝒮 (M + 190) := by small
      _ ≤ 𝒮 (𝒮 (M + 190)) := Nat.cast_le.2 𝒮.strictMono.le_apply
  linear_combination key + constant_le

local notation "loss" => archimedeanLoss ι M
local notation "denom" => velocityDenominator ι M

omit hτ moduli in
/-- **The constants in the comparison of the two heights.** Let `largeThetaLevel (g + n)` divide
`M`. When a top form is compared with the theta model of level `M`, the factor
`loss = g! (M ^ (2 g) 4 ^ g) ^ g` is lost at the complex places, and the `g`-th power of
`denom = (d ^ N)!` at the primes, where the `N = M ^ (2 g)` theta functions have relations of degree
`d`. Their logarithms add up to at most `𝒮 (𝒮 (M + 190))`, a crude bound chosen to match the
constant in `absLogHeight_wronskianMinor_le`. -/
theorem log_loss_add_log_denom_le : log loss + g * log denom ≤ 𝒮 (𝒮 (M + 190)) := calc
  _ ≤ (loss + g * denom : ℝ) := by
    grw [log_le_self (Nat.cast_nonneg _), log_le_self (Nat.cast_nonneg _)]
  _ ≤ 𝒮 (M + 190) := by
    -- The terms are built from `g ≤ M` by few sums, products, powers and factorials. Each of these
    -- costs at most two steps of `𝒮`.
    have M_le : M ≤ 𝒮 M := 𝒮.strictMono.le_apply
    have g_le : g ≤ 𝒮 M := by linarith [le_of_largeThetaLevel_dvd large]
    simp only [archimedeanLoss, velocityDenominator, Fintype.card_fun, ZMod.card, Fintype.card_sum,
      thetaRelationDegree]
    small [absorbs_id]
  _ ≤ _ := Nat.cast_le.2 𝒮.strictMono.le_apply

/-- **The theta height bounds the Faltings height.** Let `A` be an abelian variety over `K ⊆ ℂ`.
Embed the torus of `τ`, of dimension `g`, in projective space by the theta functions of level `M`.
Here `M` is a multiple of `largeThetaLevel (g + n) = 6 ^ (32 (2 + g + n)²)`, and a larger `n` gives
a better slope. Let the embedded torus and its isogenies onto the power `A^α` be defined over the
compositum `k` of the number fields `K' ⊇ K` and `k₀`, and let `k` contain the field of moduli of
level `2 M²`. Let `h` be the height of the theta nulls of level `M`, and let `Q ≠ 0` be an integral
combination of degrees of isogenies onto `A^α`. Then over `K'` the Faltings height of `A`, computed
as the Arakelov degree of a regular top form (`FaltingsHeightLE`), is at most
`((2 + 2 / (n + 1)) h + 3 C + log Q / 2) / #α + dim A * log |discr k₀|`. The constant
`C = 𝒮 (𝒮 (M + 190))`, a value of Ackermann's function `𝒮 = ack 5`, is the crude one of
`absLogHeight_wronskianMinor_le`. -/
theorem faltingsHeightLE_of_isDefinedOver
    (defined : ∀ ψ : τ.IsogenyToPower α A i, ψ.IsDefinedOver k M) {Q : ℕ} (hQ : Q ≠ 0)
    (mem : (Q : ℤ) ∈ Ideal.span (.range fun ψ : τ.IsogenyToPower α A i ↦ (ψ.degree : ℤ)))
    {K' k₀ : Type} [Field K'] [NumberField K']
    [Field k₀] [NumberField k₀] [Algebra K K'] [Algebra K' k] [IsScalarTower K K' k]
    [Algebra k₀ k] [Nonempty α]
    (generates : IntermediateField.adjoin K' (Set.range (algebraMap k₀ k)) = ⊤)
    {m : TopFormModel K A.functionField A.dim} (hm : m.Regular) :
    A.FaltingsHeightLE m (algebraMap K K')
      (((2 + 2 / (n + 1 : ℝ)) * absLogHeight (τ.thetaNull M) + 3 * 𝒮 (𝒮 (M + 190)) +
        log Q / 2) / Fintype.card α + A.dim * log |(discr k₀ : ℝ)|) := by
  -- At each absolute value take directions `W w` with bounded quadratic derivatives and an isogeny
  -- `ψ w`. Their determinants are large on average, and the form bounds the product at each
  -- place.
  set d := Fintype.card α
  set C : ℝ := ↑(𝒮 (𝒮 (M + 190)))
  set H := (2 + 2 / (n + 1 : ℝ)) * absLogHeight (τ.thetaNull M)
  have four_dvd : 4 ∣ M := four_dvd_of_largeThetaLevel_dvd large
  obtain ⟨W, W_ne, quadrics,
      bases : arithmeticPlaces.DegreeLE (fun w ↦ -log (w (W w).det)) (H + 2 * C)⟩ :=
    exists_degreeLE_neg_log_det hτ large moduli
  obtain ⟨ψ, isogenies : arithmeticPlaces.DegreeLE
      (fun w ↦ -log (w (ψ w).P.det) + log (ψ w).degree / 2 * w.arch) (log Q / 2)⟩ :=
    exists_isogenyToPower_degreeLE
      (hasRatiosIn_det four_dvd defined (quadrics .trivial) (W_ne _)).isIntegral hQ mem
  have P_ne (w) := (ψ w).det_ne_zero
  -- The product of the determinants is the determinant `a w` of the velocities `P Wᵀ`.
  let a (w) := ((ψ w).P * (W w)ᵀ).det
  have a_ne (w) : a w ≠ 0 := by simp [a, P_ne, W_ne]
  have velocities : arithmeticPlaces.DegreeLE
      (fun w ↦ -log (w (a w)) + log (ψ w).degree / 2 * w.arch) (H + 2 * C + log Q / 2) :=
    (isogenies.add bases).mono (fun w ↦ by simp [a, log_mul, P_ne, W_ne, add_right_comm])
      (add_comm ..).le
  -- Let `κ` be the value of the form on the invariant fields. At the primes `t` clears the
  -- denominators: `denom` those of the velocities, `discr k₀` those of the passage to `k`.
  obtain ⟨κ, value⟩ := A.regular_iff_formPairing_const.1 hm
  have κ_ne : κ ≠ 0 := A.ne_zero_of_formPairing_eq value
  have denom_ne : denom ≠ 0 := Nat.factorial_ne_zero _
  let t := algebraMap K ℂ (κ * (discr k₀ * denom) ^ A.dim)
  have t_ne : t ≠ 0 := by simp [t, κ_ne, discr_ne_zero, denom_ne]
  -- Add a constant at the complex places, for the integers in `t ^ d` and the factor `loss` lost
  -- in comparing the form with theta functions. Subtract `d log |t|`, which has degree zero by the
  -- product formula. For the resulting function `G`, the claim bounds the degree of `G / d`.
  let margin : ℝ := log loss + d * A.dim * (log denom + log |(discr k₀ : ℝ)|)
  let G (w : AbsoluteValue ℂ ℝ) :=
    -log (w (a w)) + log (ψ w).degree / 2 * w.arch + margin * w.arch - log (w (t ^ d))
  have degree : arithmeticPlaces.DegreeLE G (H + 2 * C + log Q / 2 + margin) :=
    (velocities.add (degreeLE_mul_arch margin)).sub_log _
  have constants : log loss + d * A.dim * log denom ≤ C := by
    simpa [d, ← (ψ .trivial).dim_eq] using log_loss_add_log_denom_le large
  have d_pos : (0 : ℝ) < d := Nat.cast_pos.2 Fintype.card_pos
  have average : arithmeticPlaces.DegreeLE (G · / d)
      ((H + 3 * C + log Q / 2) / d + A.dim * log |(discr k₀ : ℝ)|) := by
    refine (degree.div_const d).trans_le ?_
    rw [div_add' _ _ _ d_pos.ne', div_le_div_iff_of_pos_right d_pos]
    linear_combination constants
  -- It remains to bound the form by `G / d` at each place.
  refine average.faltingsHeightLE hm (k.val.comp (IsScalarTower.toAlgHom K K' k))
    (fun w p padic x hx x_ne ↦ (le_div_iff₀' d_pos).2 ?finite)
    fun ρ ↦ (le_div_iff₀' d_pos).2 ?infinite
  case finite =>
    -- At a prime `v` of `k` the determinant bounds each multiplier `x`, which is `y` in `ℂ`.
    obtain ⟨v, -, below⟩ := padic.exists_liesOver k
    let y := algebraMap k ℂ (algebraMap K' k x)
    change d * log (w y) ≤ G w
    have det_le : w ((y * t) ^ d * a w) ≤ 1 := (ψ w).apply_multiplier_pow_mul_det_le_one four_dvd
      (defined _) (quadrics w) value generates below hx
    have log_le : d * log (w y) + d * log (w t) + log (w (a w)) ≤ 0 := by
      simpa [log_mul, mul_add, y, x_ne, t_ne, a_ne] using log_nonpos (w.nonneg _) det_le
    have G_eq : G w = -log (w (a w)) - d * log (w t) := by simp [G, below.arch_eq]
    linarith
  case infinite =>
    -- At a complex place the degree of the isogeny and the norm of the form bound the determinant.
    set w := place (ρ : ℂ →+* ℂ)
    set sqNorm := (m.archSqNorm (.comp ρ (algebraMap K ℂ))).toReal
    let s := w (algebraMap K ℂ κ ^ d * a w)
    have det_le : s ^ 2 ≤ loss ^ 2 * (ψ w).degree * sqNorm ^ d :=
      (ψ w).apply_det_sq_le_archSqNorm four_dvd (defined _) (quadrics w) value (σ := ρ)
        (by simp [w])
    have pos : 0 < s ^ 2 := sq_pos_of_ne_zero (by simp [s, κ_ne, a_ne])
    have degree_ne : (ψ w).degree ≠ 0 := (ψ w).finite
    have norm_ne : sqNorm ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨(hm _).1.ne', (hm _).2.ne⟩
    have log_le : 2 * log s ≤ 2 * log loss + log (ψ w).degree + d * log sqNorm := by
      simpa [log_mul, degree_ne, norm_ne, archimedeanLoss, Nat.factorial_ne_zero, NeZero.ne]
        using log_le_log pos det_le
    -- The integers in `t` have their usual size, so the terms in `discr k₀` and `denom` cancel.
    have log_s : log (w (a w)) + d * log (w t) =
        log s + d * A.dim * (log denom + log |(discr k₀ : ℝ)|) := by
      simp [s, t, w, log_mul, κ_ne, a_ne, discr_ne_zero, denom_ne]
      ring
    have G_eq : G w = -log (w (a w)) + log (ψ w).degree / 2 + margin - d * log (w t) := by
      simp [G, w]
    linear_combination log_le / 2 + log_s - G_eq

end SiegelSpace

end

import Lib.PowerSeries.Bounded
import Lib.Valuation.AbsoluteValue.NormedAlgClosed
import Lib.Valuation.Gauss.Norm
import Lib.Valuation.Inertia.FrobeniusLift

/-!
# Ax's lemma

This file proves that a number which a subgroup of inertia translates by `p`-adic integers is close
to an invariant one. Here `ℂ` is identified with `ℂ_p` by a place `v`, and inertia consists of
the isometric automorphisms that fix all residues.

If a subgroup `J` of inertia moves `x` within `x + ℤ_p`, then for each `R > 1` some algebraic number
fixed by `J` is at a distance less than `R` from `x` (`PadicPlace.exists_abs_sub_lt`). It is a
weighted mean of the conjugates `z` of an algebraic number near `x`. The weights are binomial
coefficients of the differences of these conjugates (`exists_abs_weighted_mean_sub_lt`); their
degree comes from Gauss's lemma for the sums of the series `(1 + X) ^ (z - x)` and of their
inverses, which converge on a disc of radius near one. Hence the invariants of inertia have the
absolute values of the powers of `p` (`exists_abs_eq_zpow`), and by norms those of a subgroup of
finite index are discrete (`abs_pow_index_le`). So for such a subgroup the distance `1` is attained
(`exists_abs_sub_le_one`).

This is used to find the fixed field of inertia (`Lib.Padic.Ramification.Witt`), for Tate's theorem,
and for absolute values in the completion of a number field (`abs_le_of_lt_abs_discr`).

Reference: Ax, Zeros of polynomials over local fields, 1970.
-/

open Finset IsLocalRing MulAction PowerSeries
open scoped NNReal

/-- The derivative of `(1 + X) ^ δ` is `δ (1 + X) ^ (δ - 1)`. -/
theorem PowerSeries.derivative_binomialSeries (δ : ℂ) :
    (binomialSeries ℂ δ).derivative = δ • binomialSeries ℂ (δ - 1) := by
  ext k
  simpa [coeff_derivative, mul_comm] using Ring.choose_smul_choose δ k.succ_pos

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {J : Subgroup v.inertia} {x : ℂ} {ρ : ℝ≥0}

/-- The power series `(1 + X) ^ δ`, whose coefficients are the binomial coefficients of `δ`. -/
local notation "onePlusXPow" => PowerSeries.binomialSeries (R := ℂ) ℂ

variable (v) in
/-- Let `ρ > 1`. If `δ` is close enough to `ℤ_p`, then the series `(1 + X) ^ δ` is bounded by one on
the disc of radius `ρ⁻¹`. -/
theorem exists_binomialSeries_mem_boundedSeries (hρ : 1 < ρ) : ∃ ε > 0, ∀ {δ}, ∀ s ∈ v.padicInt,
    v.abs (δ - s) < ε → onePlusXPow δ ∈ v.valuation.boundedSeries ρ := by
  -- For `s` in `ℤ_p` the coefficients lie in `ℤ_p`.
  have integral (s) (hs : s ∈ v.padicInt) : onePlusXPow s ∈ v.valuation.boundedSeries 1 := by
    obtain ⟨s, rfl⟩ := mem_padicInt_iff.1 hs
    intro k
    have natural : v.ofPadic (Ring.choose s k).1 = Ring.choose (v.ofPadic s) k :=
      Ring.map_choose (v.ofPadic.comp PadicInt.Coe.ringHom) s k
    simpa [natural] using! (abs_ofPadic (v := v) _).trans_le (Ring.choose s k).2
  -- For small `η` the series `G = (1 + X) ^ η` solves the slow equation `G' = η (1 + X)⁻¹ G`.
  obtain ⟨e, slow⟩ := v.valuation.exists_subset_boundedSeries_of_ode Fact.out
    v.isPadic_abs.apply_prime_lt_one hρ
  refine ⟨v.abs (p ^ e), v.abs.pos (NeZero.ne _), fun {δ} s hs near ↦ ?_⟩
  set η := δ - s
  have solves : (onePlusXPow η).derivative = η • (onePlusXPow (-1) * onePlusXPow η) := by
    rw [derivative_binomialSeries, ← binomialSeries_add, neg_add_eq_sub]
  let θ : v.valuation.boundedSeries 1 := ⟨_, integral (-1) (by simp)⟩
  -- This is a system with one unknown. Multiply its solution by `(1 + X) ^ s`.
  have small : onePlusXPow η ∈ v.valuation.boundedSeries ρ :=
    slow near.le {onePlusXPow η} (by simp)
      (forall_eq.2 ⟨_, Submodule.mem_span_singleton.2 ⟨θ, rfl⟩, solves⟩) rfl
  simpa [η, ← binomialSeries_add] using
    mul_mem small (Valuation.boundedSeries_mono hρ.le (integral s hs))

variable {c : ℂ} {f g : ℂ⟦X⟧} (lt : ρ < v.valuation c) (hf : f ∈ v.valuation.boundedSeries ρ)
  (f_ne : coeff 0 f ≠ 0)
include lt hf f_ne

/-- Let a series `f` not vanish at zero and be bounded by one on the disc of radius `ρ⁻¹`, and let
`|c| > ρ`. Then `f = a F(c X)` for a series `F` with integral coefficients, among them a unit. -/
theorem exists_eq_smul_rescale : ∃ a ≠ (0 : ℂ), ∃ F : v.ring⟦X⟧,
    F.map (residue _) ≠ 0 ∧ f = a • rescale c (F.map v.ring.subtype) := by
  -- The coefficients `m k` of `f (X / c)` tend to zero. So all but finitely many are at most
  -- `m 0`, and there is a largest one, `a = m j`.
  let w := v.valuation
  let m (k : ℕ) := coeff k f / c ^ k
  have pos : 0 < w (m 0) := by simpa [m, zero_lt_iff] using f_ne
  have decay (k : ℕ) : w (m k) ≤ (ρ / w c) ^ k := by grw [map_div₀, map_pow, hf k, div_pow]
  have null := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one lt.pos).2 lt)
  have small : ∀ᶠ k in .cocompact ℕ, w (m k) ≤ w (m 0) := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact (null.eventually_le_const pos).mono fun k ↦ (decay k).trans
  obtain ⟨j, le⟩ : ∃ j, ∀ k, w (m k) ≤ w (m j) :=
    continuous_of_discreteTopology.exists_forall_ge' 0 small
  have ne : m j ≠ 0 := w.pos_iff.1 (pos.trans_le (le 0))
  -- The series `F = f (X / c) / a` has integral coefficients, and the `j`-th is one.
  have mem (k) : m k / m j ∈ v.ring := (map_div₀ w ..).trans_le (div_le_one_of_le₀ (le k) zero_le)
  let F : v.ring⟦X⟧ := .mk fun k ↦ ⟨m k / m j, mem k⟩
  have one : coeff j F = 1 := Subtype.ext (by simp [F, ne])
  refine ⟨m j, ne, F, fun zero ↦ by simpa [one] using congr(coeff j $zero), ext fun k ↦ ?_⟩
  calc coeff k f = c ^ k * m k := by simp [m, mul_div_cancel₀, w.pos_iff.1 lt.pos]
    _ = m j * (c ^ k * (m k / m j)) := by field_simp
    _ = _ := by simp [F]

/-- Let two series `f` and `g` not vanish at zero and be bounded by one on the disc of radius `ρ⁻¹`,
and let `|c| > ρ > 1`. Then some coefficient of `f g` is not zero, and that of `(1 + X) f' g` is at
most `|c|` times as large. For sums of powers of `1 + X` the quotient of the two coefficients is a
weighted mean of the exponents. -/
theorem exists_abs_coeff_derivative_mul_div_le (hρ : 1 < ρ) (hg : g ∈ v.valuation.boundedSeries ρ)
    (g_ne : coeff 0 g ≠ 0) : ∃ n, coeff n (f * g) ≠ 0 ∧
      v.abs (coeff n ((1 + X) * f.derivative * g) / coeff n (f * g)) ≤ v.abs c := by
  -- Write `f = a F(c X)` and `g = b G(c X)`. By Gauss's lemma some coefficient of `F G` is a unit.
  let Φ := (rescale c).comp (map v.ring.subtype)
  obtain ⟨a, a_ne, F, F_ne, rfl : f = a • Φ F⟩ := exists_eq_smul_rescale lt hf f_ne
  obtain ⟨b, b_ne, G, G_ne, rfl : g = b • Φ G⟩ := exists_eq_smul_rescale lt hg g_ne
  obtain ⟨n, gauss⟩ := exists_coeff_ne_zero_iff_ne_zero.2 (mul_ne_zero F_ne G_ne)
  rw [← map_mul, coeff_map, residue_ne_zero_iff_isUnit] at gauss
  -- Then `(1 + X) f' = c a H(c X)` for the integral series `H = (1 + X / c) F'`.
  have ne : c ≠ 0 := v.valuation.pos_iff.1 lt.pos
  let d : v.ring :=
    ⟨c⁻¹, (map_inv₀ v.valuation c).trans_le (inv_le_one_of_one_le₀ (hρ.trans lt).le)⟩
  let H := (1 + d • X) * F.derivative
  have chain_rule : (Φ F).derivative = c • Φ F.derivative := by
    ext k
    simp [Φ, coeff_derivative]
    ring
  have factor : 1 + X = Φ (1 + d • X) := by
    ext k
    by_cases k = 1 <;> simp [Φ, d, coeff_X, *]
  have derived : (1 + X) * (a • Φ F).derivative = (c * a) • Φ H := by
    simp [H, ← factor, chain_rule, smul_smul, mul_comm]
  -- So the quotient is `c r`, where `r` is the quotient for `H G` and `F G`, which is integral.
  obtain ⟨r, multiple⟩ : coeff n (F * G) ∣ coeff n (H * G) := gauss.dvd
  have product (t : ℂ) (P : v.ring⟦X⟧) :
      coeff n (t • Φ P * b • Φ G) = t * b * c ^ n * (coeff n (P * G)).1 := by
    rw [smul_mul_smul_comm, ← map_mul]
    simp [Φ, mul_assoc, -map_mul]
  have nonzero : (coeff n (F * G)).1 ≠ 0 := by simpa using gauss.ne_zero
  use n
  rw [derived, product, product, multiple]
  refine ⟨by simp [a_ne, b_ne, ne, nonzero], ?_⟩
  calc _ = v.abs (c * r) := congrArg v.abs (by simp [field])
    _ ≤ v.abs c := by grw [map_mul, v.mem_ring_iff.1 r.2, mul_one]

omit lt hf f_ne

variable (v x) in
/-- **A weighted mean near `x`.** Let `R > 1`, and let finitely many numbers `z i` be close enough
to `x + ℤ_p`. For some `n` their mean with the weights `W (i, j) = (z i - z j).choose n` lies within
`R` of `x`. The point is that these weights do not involve `x`. -/
theorem exists_abs_weighted_mean_sub_lt {R : ℝ} (hR : 1 < R) : ∃ ε > 0,
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → ℂ),
    (∀ i, ∃ s ∈ v.padicInt, v.abs (z i - x - s) < ε) → ∃ n,
    let W (q : ι × ι) := Ring.choose (z q.1 - z q.2) n
    v.abs ((∑ q, z q.1 * W q) / ∑ q, W q - x) < R := by
  -- Let `1 < ρ < |c| < R`. Compare a coefficient of `f g` and `(1 + X) f' g`, where `f` and `g` are
  -- the sums of the series `(1 + X) ^ (z i - x)` and of their inverses.
  obtain ⟨c, hc, c_lt⟩ := v.isPadic_abs.isNontrivial.exists_mem_Ioo (by positivity) hR
  obtain ⟨ρ, hρ, lt⟩ := exists_between (show 1 < v.valuation c from hc)
  obtain ⟨ε, pos, bounded⟩ := v.exists_binomialSeries_mem_boundedSeries hρ
  refine ⟨ε, pos, fun z near ↦ ?_⟩
  choose s hs near using near
  let f (u : ℤˣ) := ∑ i, onePlusXPow (u • (z i - x))
  have f_mem (u) : f u ∈ v.valuation.boundedSeries ρ :=
    sum_mem fun i _ ↦ bounded (u • s i) (zsmul_mem (hs i) u)
      (by simpa [Units.smul_def, ← mul_sub] using near i)
  have f_ne (u) : coeff 0 (f u) ≠ 0 := by simp [f]
  obtain ⟨n, weight, mean⟩ := exists_abs_coeff_derivative_mul_div_le lt
    (f_mem 1) (f_ne 1) hρ (f_mem (-1)) (f_ne (-1))
  -- As exponents add, these coefficients are sums of weights.
  use n
  intro W
  have total : coeff n (f 1 * f (-1)) = ∑ q, W q := by
    simp [f, W, sum_mul_sum, ← binomialSeries_add, Fintype.sum_prod_type]
  have euler : (1 + X) * (f 1).derivative = ∑ i, (z i - x) • onePlusXPow (z i - x) := by
    rw [← pow_one (1 + X), ← binomialSeries_nat (R := ℂ)]
    simp [f, mul_sum, derivative_binomialSeries, ← binomialSeries_add]
  have moment : coeff n ((1 + X) * (f 1).derivative * f (-1)) = ∑ q, (z q.1 - x) * W q := by
    rw [euler]
    simp [f, W, sum_mul_sum, ← binomialSeries_add, Fintype.sum_prod_type]
  rw [total] at weight mean
  calc _ = v.abs ((∑ q, (z q.1 - x) * W q) / ∑ q, W q) := by
        simp [div_sub' weight, sub_mul, mul_sum, mul_comm]
    _ ≤ v.abs c := moment ▸ mean
    _ < R := c_lt

/-- **Ax's lemma**, for translations by `p`-adic integers. If a subgroup `J` of inertia moves `x`
within `x + ℤ_p`, then for each `R > 1` some algebraic number fixed by `J` lies within `R` of
`x`. -/
theorem exists_abs_sub_lt (moves : ∀ τ : J, τ • x - x ∈ v.padicInt) {R : ℝ} (hR : 1 < R) :
    ∃ a ∈ algebraicClosure ℚ ℂ, a ∈ FixedPoints.subfield J ℂ ∧ v.abs (a - x) < R := by
  -- An algebraic `y` near `x` has a finite orbit near `x + ℤ_p`.
  obtain ⟨ε, pos, mean⟩ := v.exists_abs_weighted_mean_sub_lt x hR
  obtain ⟨y, hy, close⟩ := v.exists_isIntegral_abs_sub_lt x pos
  have : Fintype (orbit J y) := (hy.isAlgebraic.finite_orbit J).fintype
  have := (nonempty_orbit (M := J) y).to_subtype
  have near (z : orbit J y) : ∃ s ∈ v.padicInt, v.abs (z - x - s) < ε := by
    obtain ⟨_, σ, rfl⟩ := z
    refine ⟨σ • x - x, moves σ, ?_⟩
    simpa [smul_sub, v.abs.map_sub] using! (abs_inertia_smul σ.1 _).trans_lt close
  -- Take a mean of the orbit with weights `(z - z').choose n` that is near `x`. The group permutes
  -- its terms.
  obtain ⟨n, mean_near⟩ := mean Subtype.val near
  refine ⟨_, ?algebraic, fun σ ↦ ?invariant, mean_near⟩
  case algebraic =>
    have mem (z : orbit J y) : z.1 ∈ algebraicClosure ℚ ℂ := by
      obtain ⟨_, σ, rfl⟩ := z
      exact hy.map (MulSemiringAction.toAlgHom ℚ ℂ σ)
    have choose_mem (d : algebraicClosure ℚ ℂ) : Ring.choose d.1 n ∈ algebraicClosure ℚ ℂ :=
      Set.mem_of_eq_of_mem (Ring.map_choose (algebraMap _ ℂ) d n).symm (Ring.choose d n).2
    have weight (q : orbit J y × orbit J y) := choose_mem ⟨_, sub_mem (mem q.1) (mem q.2)⟩
    exact div_mem (sum_mem fun q _ ↦ mul_mem (mem q.1) (weight q)) (sum_mem fun q _ ↦ weight q)
  case invariant =>
    have natural (a : ℂ) : σ • Ring.choose a n = Ring.choose (σ • a) n :=
      Ring.map_choose (MulSemiringAction.toRingHom J ℂ σ) a n
    simp only [smul_div₀', smul_sum]
    congr 1 <;> exact Fintype.sum_equiv (toPerm σ) _ _ (by simp [natural, smul_sub])

/-- A number `a` that is nearer to `x` than `0` is has the absolute value of `x`. -/
theorem abs_eq_of_abs_sub_lt {a : ℂ} (lt : v.abs (a - x) < v.abs x) : v.abs a = v.abs x :=
  congrArg NNReal.toReal (v.valuation.map_eq_of_sub_lt lt)

/-- **The invariants of inertia have discrete absolute values**, the integer powers of `|p|`. -/
theorem exists_abs_eq_zpow (fixed : x ∈ v.inertiaField) (ne : x ≠ 0) :
    ∃ r : ℤ, v.abs x = v.abs p ^ r := by
  wlog large : 1 < v.abs x generalizing x
  · obtain one | small := (not_lt.1 large).eq_or_lt
    · exact ⟨0, one⟩
    · obtain ⟨r, eq⟩ := this (inv_mem fixed) (by simpa) (by simpa [one_lt_inv₀, ne])
      exact ⟨-r, by simp [← eq]⟩
  -- The number `x` has the absolute value of an algebraic invariant `a`, so of a rational `c`.
  obtain ⟨a, ha, invariant, close⟩ :=
    v.exists_abs_sub_lt (J := ⊤) (x := x) (fun τ ↦ by simp [show τ • x = x from fixed τ]) large
  obtain ⟨c, same⟩ := v.exists_valuation_eq_of_mem_inertiaField ha
    (v.mem_ring_inertiaField fun τ ↦ invariant ⟨τ, trivial⟩)
  have size := calc v.abs x
    _ = v.abs a := (abs_eq_of_abs_sub_lt close).symm
    _ = ‖(c : ℚ_[p])‖ := by simp [ring_valuation_eq_iff.1 same, ← v.abs_ofPadic]
  rw [Padic.norm_eq_zpow_neg_valuation fun zero ↦ by simp [zero, ne] at size] at size
  exact ⟨_, by rw [size, v.isPadic_abs.apply_prime, inv_zpow']⟩

section FiniteIndex

variable [J.FiniteIndex] (fixed : x ∈ FixedPoints.subfield J ℂ)
include fixed

/-- If a subgroup of finite index `d` in inertia fixes `x ≠ 0`, then `|x| ^ d` is an integer power
of `|p|`: it is the absolute value of the norm of `x`, which inertia fixes. -/
theorem exists_abs_pow_index_eq_zpow (ne : x ≠ 0) : ∃ r : ℤ, v.abs x ^ J.index = v.abs p ^ r := by
  have := J.fintypeQuotientOfFiniteIndex
  let c := ∏ q : v.inertia ⧸ J, q.out • x
  have invariant : c ∈ v.inertiaField := fun γ ↦
    smul_prod'.trans (Fintype.prod_equiv (toPerm γ) _ _ (smul_out_smul fixed γ))
  have size : v.abs c = v.abs x ^ J.index := by simp [c, abs_inertia_smul, J.index_eq_card]
  rw [← size]
  exact exists_abs_eq_zpow invariant fun zero ↦ by simpa [zero, ne] using size.symm

/-- If a subgroup of finite index `d` in inertia fixes a number `x` with `|x| < 1`, then
`|x| ^ d ≤ |p|`. -/
theorem abs_pow_index_le (lt : v.abs x < 1) : v.abs x ^ J.index ≤ v.abs p := by
  obtain rfl | ne := eq_or_ne x 0
  · simp [J.index_ne_zero_of_finite]
  obtain ⟨r, eq⟩ := exists_abs_pow_index_eq_zpow fixed ne
  have pos := v.abs.pos (NeZero.ne (p : ℂ))
  have small : v.abs x ^ J.index < 1 := pow_lt_one₀ (v.abs.nonneg x) lt J.index_ne_zero_of_finite
  rw [eq, zpow_lt_one_iff_right_of_lt_one₀ pos v.isPadic_abs.apply_prime_lt_one] at small
  simpa [eq] using zpow_le_zpow_right_of_le_one₀ pos v.isPadic_abs.apply_prime_lt_one.le small

end FiniteIndex

/-- **Ax's lemma, sharp form.** If a subgroup of finite index in inertia moves `x` within `x + ℤ_p`,
then `x` lies within `1` of a number that the subgroup fixes. -/
theorem exists_abs_sub_le_one [J.FiniteIndex] (moves : ∀ τ : J, τ • x - x ∈ v.padicInt) :
    ∃ a ∈ FixedPoints.subfield J ℂ, v.abs (a - x) ≤ 1 := by
  -- Let `R ^ e = p` for the index `e`. Some invariant `a` lies within `R` of `x`.
  have ne := J.index_ne_zero_of_finite
  obtain ⟨R, hR, root⟩ : ∃ R : ℝ, 1 < R ∧ R ^ J.index = p :=
    ⟨_, Real.one_lt_rpow (mod_cast (Fact.out : p.Prime).one_lt) (by positivity),
      Real.rpow_inv_natCast_pow p.cast_nonneg ne⟩
  obtain ⟨a, -, ha, near⟩ := exists_abs_sub_lt moves hR
  -- If the distance exceeds `1`, an invariant `b` is nearer. But no invariant `a - b` has an
  -- absolute value between `1` and `R`.
  refine ⟨a, ha, le_of_not_gt fun far ↦ ?_⟩
  obtain ⟨b, -, hb, close⟩ := exists_abs_sub_lt moves far
  have size : v.abs (a - b) = v.abs (a - x) :=
    abs_eq_of_abs_sub_lt (by simpa [v.abs.map_sub x] using close)
  have gap : v.abs (a - b)⁻¹ ^ J.index ≤ v.abs p :=
    abs_pow_index_le (inv_mem (sub_mem ha hb)) (by simpa [size] using inv_lt_one_of_one_lt₀ far)
  rw [map_inv₀, size, inv_pow, v.isPadic_abs.apply_prime, ← root] at gap
  exact gap.not_gt (by gcongr)

/-- A number that is fixed by inertia and has absolute value less than `1` has absolute value at
most `|p|`. -/
theorem abs_le_of_mem_inertiaField (fixed : x ∈ v.inertiaField) (lt : v.abs x < 1) :
    v.abs x ≤ v.abs p := by
  simpa using abs_pow_index_le (J := ⊤) (fixed ·) lt

/-- Inertia moves a number whose absolute value is the square root of `|p|`, like `√p`. -/
theorem notMem_inertiaField_of_abs_sq (sq_eq : v.abs x ^ 2 = v.abs p) : x ∉ v.inertiaField := by
  obtain ⟨lt, lt_one⟩ : v.abs p < v.abs x ∧ v.abs x < 1 := by
    constructor <;>
      nlinarith [v.abs.nonneg x, v.abs.pos (NeZero.ne (p : ℂ)), v.isPadic_abs.apply_prime_lt_one]
  exact fun mem ↦ lt.not_ge (abs_le_of_mem_inertiaField mem lt_one)

variable (v) in
/-- Let `x` lie in the completion of the number field `K` at the place `v`: each isometric
automorphism of `ℂ` over `K` fixes it. If `|x| < |disc K|`, then `|x| ≤ |p|`. For `p` unramified in
`K` this says that no absolute value lies strictly between `|p|` and `1`. -/
theorem abs_le_of_lt_abs_discr (K : IntermediateField ℚ ℂ) [NumberField K]
    (fixed : ∀ ψ ∈ v.decompositionGroup, (∀ a ∈ K, ψ a = a) → ψ x = x)
    (lt : v.abs x < v.abs (NumberField.discr K).natAbs) : v.abs x ≤ v.abs p := by
  by_cases ramified : p ∣ (NumberField.discr K).natAbs
  · grw [lt, IsNonarchimedean.abs_natCast_le_of_dvd Fact.out ramified]
  · -- Inertia fixes `K`, hence `x`, and `|x| < 1`.
    have invariant : x ∈ v.inertiaField := fun τ ↦ fixed τ τ.2.abs_map fun a ha ↦
      v.le_inertiaField_of_not_dvd_discr ramified ha τ
    exact abs_le_of_mem_inertiaField invariant
      (lt.trans_le (v.abs_le_one_of_isIntegral (isIntegral_natCast _)))

end PadicPlace

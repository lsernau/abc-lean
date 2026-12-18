import Lib.Elimination.Integral.Growth

/-!
# Denominators of integral elements

This file turns integrality over `k[t]` into integrality over `ℤ[t]`, with bounds. Let `K / k` be an
extension of fields of characteristic zero, and let `a` and the `t i` lie in `K`. Assume that
they form a *small family* of level `s` without constants (`IsSmallFamily`): they are roots of
nonzero integer polynomials of degree and logarithmic `ℓ¹`-norm at most `σ s` in algebraically
independent parameters, with at most `σ.dim s` elements and at most `σ.dim s` parameters. Here `σ`
and `σ.dim` are fast growing sequences (`GrowthScale`), and *small* means at most `σ (s + c)` with
`c` absolute.

If `a` is integral over `k[t]`, then for a positive integer `N` of small logarithm the multiple
`N a` is integral over `ℤ[t]` and at most `2 ^ e max (1, ‖t‖) ^ d` under every specialization to `ℂ`
(`IsIntegralOfGrowth`), with small `d` and `e`
(`IsSmallFamily.exists_isIntegralOfGrowth_natCast_mul`). Indeed an integral element has a monic
equation of small degree, so an equation of small height whose leading coefficient is an integer;
and a root of a polynomial over `ℤ[t]` obeys such a bound after multiplication by the leading
coefficient. For the same reason at most `σ.dim s` such roots have a small common denominator
(`exists_isIntegralOfGrowth_aeval_mul`). The integer `N` is used for automorphic forms in
`Lib.Automorphic.Degree.ParameterEquation`.
-/

open MvPolynomial Set

namespace Size

variable {K τ : Type} [Field K] [CharZero K] {σ : GrowthScale} {s g : ℕ}

omit [CharZero K] in
/-- **Common denominator.** Let the `a i`, `i ∈ I`, be roots of nonzero polynomials over `ℤ[t]` of
total degree at most `g` and `ℓ¹`-norm at most `2 ^ g`, and let `|I| g ≤ d`. There is an integer
polynomial `h` of degree at most `d` and `ℓ¹`-norm at most `2 ^ d`, with `h(t) ≠ 0`, such that all
`h(t) a i` have growth `(d + 1, d)` over `t`. -/
theorem exists_isIntegralOfGrowth_aeval_mul {κ : Type} {I : Finset κ} {t : τ → K} {a : κ → K}
    {d : ℕ} (small : ∀ i ∈ I, a i ∈ smallPolyRoots g (range t)) (le : I.card * g ≤ d) :
    ∃ h, PolySizeLE d h ∧ aeval t h ≠ 0 ∧
      ∀ i ∈ I, IsIntegralOfGrowth (d + 1) d t (aeval t h * a i) := by
  -- Take the leading coefficient of a common equation `P`.
  obtain ⟨P, P_small, P_ne, root⟩ := exists_forall_isRoot_of_mem_smallPolyRoots small le
  have coeff := polynomial_coeff_mem_smallPolyValues P_small
  obtain ⟨h, h_small, h_eq : aeval t h = P.leadingCoeff⟩ := mem_smallPolyValues_range.1 (coeff _)
  exact ⟨h, h_small, by simpa [h_eq], fun i hi ↦
    h_eq ▸ .leadingCoeff_mul (root i hi) fun j ↦
      IsIntegralOfGrowth.of_mem_smallPolyValues (coeff j)⟩

omit [CharZero K] in
/-- Let `c` be an integer polynomial in `t`, and let `c a` be one in `t` and `a⁻¹`. Let both have
degree and logarithmic height at most `σ s`, for a fast growing sequence `σ`. Then `c a` is integral
over `ℤ[t]`, and at most `(2 max (1, ‖t‖)) ^ σ (s + 6)` under every specialization to `ℂ`
(`IsIntegralOfGrowth`); the offset is crude. Clearing the powers of `a⁻¹` gives an equation of `a`
with leading coefficient `c`. -/
theorem isIntegralOfGrowth_mul_of_mem_insert_inv {t : τ → K} {a c : K}
    (hc : c ∈ smallPolyValues (σ s) (range t))
    (ha : c * a ∈ smallPolyValues (σ s) (insert a⁻¹ (range t))) :
    IsIntegralOfGrowth (σ (s + 6)) (σ (s + 6)) t (c * a) := by
  obtain zero | ne := eq_or_ne (c * a) 0
  · exact zero ▸ .zero
  obtain ⟨c_ne, a_ne⟩ := mul_ne_zero_iff.1 ne
  -- If `c a = R(a⁻¹)`, then `a` is a root of the reverse of `c - X R`, with leading coefficient
  -- `c`.
  obtain ⟨R, small, value⟩ := (image_eval_smallUnivariatePolys a⁻¹).ge ha
  let Q := .C c - .X * R
  have Q_small : Q ∈ smallUnivariatePolys (σ (s + 2)) (range t) := by
    unfold Q
    small
  have root : Q.reverse.IsRoot a := by
    have := invertibleOfNonzero (inv_ne_zero a_ne)
    simpa using (Polynomial.eval₂_reverse_eq_zero_iff (.id K) a⁻¹ Q).2 (by simp [Q, value, field])
  have leading : Q.reverse.leadingCoeff = c := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff_eq_coeff_zero] <;> simp [Q, c_ne]
  have coeff (i) : IsIntegralOfGrowth (σ (s + 2)) (σ (s + 2)) t (Q.reverse.coeff i) := by
    rw [Polynomial.coeff_reverse]
    exact .of_mem_smallPolyValues (polynomial_coeff_mem_smallPolyValues Q_small _)
  rw [← leading]
  exact .mono (IntegrallyDominates.leadingCoeff_mul root coeff) (by small) (by small)

variable {k : Type} [Field k] [CharZero k] [Algebra k K]

/-- Let `a` and the set `Y` form a small family without constants: they are roots of integer
polynomials in parameters that are algebraically independent over `k`. If `a` is integral over
`k[Y]` and `a⁻¹ ∈ Y`, then `a` is integral over `ℚ[Y]`. -/
theorem IsSmallFamily.isIntegral_adjoin_rat {Y : Set K} {a : K}
    (family : IsSmallFamily σ s (∅ : Set k) (insert a Y)) (inverse : a⁻¹ ∈ Y)
    (integral : IsIntegral (Algebra.adjoin k Y) a) : IsIntegral (Algebra.adjoin ℚ Y) a := by
  -- Read the family on a scale that absorbs exponentials. There `a` is a polynomial in `Y` whose
  -- coefficients are small roots, hence algebraic numbers.
  have le : σ s ≤ 𝒮 (σ s) := 𝒮.strictMono.le_apply
  have large := family.of_le (τ := 𝒮) ((σ.dim_le_size s).trans le) le le_rfl le_rfl
  have polynomial :=
    large.mem_smallPolyValues_smallPolyRoots_of_isIntegral absorbs_id inverse integral le_rfl
  refine (mem_integralClosure_iff ..).1 (smallPolyValues_subset_subring ?_ polynomial)
  rintro x (⟨c, hc, rfl⟩ | mem)
  · have algebraic : IsAlgebraic ℚ c :=
      isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic (by simp) hc
    exact algebraic.isIntegral.algebraMap.tower_top
  · exact subset_integralOver (A := ℚ) mem

/-- **An element integral over `k[t]` has a bounded denominator over `ℤ[t]`.** Let `a` and the `t i`
be roots of nonzero integer polynomials of degree at most `σ s` and `ℓ¹`-norm at most `2 ^ σ s` in
parameters independent over `k`, at most `σ.dim s` elements in all (`family`). Let `a` be integral
over `k[t]`, and put `e = σ (s + 90)`. Then for some positive integer `N ≤ 2 ^ e` the multiple `N a`
is integral over `ℤ[t]`, and of absolute value at most `2 ^ e max (1, ‖t‖) ^ e` under every
specialization to `ℂ` (`IsIntegralOfGrowth`). -/
theorem IsSmallFamily.exists_isIntegralOfGrowth_natCast_mul {W : Set K} {a : K} {t : τ → K}
    (family : IsSmallFamily σ s (∅ : Set k) W) (subset : insert a (range t) ⊆ W)
    (integral : IsIntegral (Algebra.adjoin k (range t)) a) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ σ (s + 90) ∧ IsIntegralOfGrowth (σ (s + 90))
      (σ (s + 90)) t (N * a) := by
  -- Add `a⁻¹` to the family and to `t`. Then `a` is integral over `ℚ[Y]` for the larger set `Y`.
  let Y := insert a⁻¹ (range t)
  have members : insert a Y ⊆ W ∪ {a⁻¹} := by grind
  have larger : IsSmallFamily σ (s + 12) (∅ : Set k) (insert a Y) :=
    ((family.mono (s.le_add_right 2) le_rfl le_rfl).union_smallPolyRoots (finite_singleton _)
      (by small) (singleton_subset_iff.2 (by small [subset (mem_insert ..)]))).mono
      le_rfl le_rfl members
  have over_rat : IsIntegral (Algebra.adjoin ℚ Y) a :=
    larger.isIntegral_adjoin_rat (mem_insert ..) <|
      integral.of_adjoin_of_forall_isIntegral fun _ mem ↦ subset_integralOver (.inr mem)
  -- So it is a polynomial in `Y` of small degree over `ℚ`, and a multiple `n a` has small height.
  have rational : IsSmallFamily σ (s + 12) (∅ : Set ℚ) (insert a Y) :=
    have ⟨finite, card, n, u, free, few, root⟩ := larger
    ⟨finite, card, n, u, free.restrictScalars (RingHom.injective _), few, by simpa using root⟩
  obtain ⟨n, pos, n_le, multiple⟩ := rational.exists_mul_mem_smallPolyValues le_self_add
    (rational.mem_smallPolyValues_of_isIntegral (mem_insert ..) over_rat)
  have growth : IsIntegralOfGrowth (σ (s + 90)) (σ (s + 90)) t (n * a) :=
    isIntegralOfGrowth_mul_of_mem_insert_inv
      (natCast_mem_smallPolyValues_of_le_two_pow (by small)) multiple
  exact ⟨n, pos, by small, growth⟩

/-- A denominator `c` may be replaced by a multiple `n ≤ 2 ^ e'`, which adds `e'` to the cost. -/
theorem IsIntegralOfGrowth.natCast_mul_of_dvd {L : Type} [CommRing L] {t : τ → L} {a : L}
    {c n d e e' : ℕ} (h : IsIntegralOfGrowth e d t (c * a)) (dvd : c ∣ n)
    (le : n ≤ 2 ^ e') : IsIntegralOfGrowth (e' + e) d t (n * a) := by
  -- Multiply by the cofactor `n / c`.
  have cofactor_le : n / c ≤ 2 ^ e' := (n.div_le_self c).trans le
  simpa only [zero_add, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel dvd] using
    (IntegrallyDominates.natCast cofactor_le).mul h

end Size

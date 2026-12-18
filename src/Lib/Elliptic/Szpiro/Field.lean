import Definitions.EllipticCurve.Invariants
import Lib.Height.Combination

/-!
# Szpiro's inequality over a number field, from the `abc` inequality

This file deduces Szpiro's inequality for an elliptic curve `W` over a number field `F` from the
`abc` inequality over `F`. Let `N` and `D` be the logarithms of the norms of the tame conductor and
of the minimal discriminant, divided by `[F : ℚ]`; the tame conductor has the exponent `0`, `1` or
`2` for good, multiplicative or additive reduction. The naive height `H` (`naiveHeight`) is `D` plus
the mean of `log⁺ |j|` over the complex embeddings. If `abc` holds with slope `1 + ε`, where
`0 ≤ ε < 1 / 5`, then `H ≤ 6 (1 + ε) N / (1 - 5 ε)` up to a constant (`naiveHeight_le_of_abc`).

The proof applies `abc` to `x = j / 1728`. As `j Δ = c₄ ^ 3` and `(j - 1728) Δ = c₆ ^ 2`, the order
of the minimal discriminant is known modulo `6` if `j ≠ 0, 1728`, and the conductor bounds it in
terms of the poles of `j`. This gives one inequality at each prime, which bounds the radical and the
minimal discriminant together. The bound is used in `New.Corollaries.Szpiro`.

Reference: cf. Oesterlé, Nouvelles approches du « théorème » de Fermat, Sém. Bourbaki 694, 1988; cf.
Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009.
-/

open WeierstrassCurve NumberField IsDedekindDomain Module Function Real

namespace WeierstrassCurve

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
  {W V : WeierstrassCurve F} {x : F}

/-- An equation is integral at the prime `v` if its coefficients are. -/
theorem isIntegral_of_mem (h₁ : V.a₁ ∈ v.valuationRing) (h₂ : V.a₂ ∈ v.valuationRing)
    (h₃ : V.a₃ ∈ v.valuationRing) (h₄ : V.a₄ ∈ v.valuationRing) (h₆ : V.a₆ ∈ v.valuationRing) :
    V.IsIntegral (v.valuation F).integer :=
  ⟨⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩, rfl⟩

/-- If an equation is integral at `v`, so are `c₄` and `Δ`. -/
theorem ord_nonneg_of_isIntegral (h : V.IsIntegral (v.valuation F).integer) :
    0 ≤ v.ord V.c₄ ∧ 0 ≤ v.ord V.Δ := by
  obtain ⟨U, rfl⟩ := h
  rw [baseChange, map_c₄, map_Δ, v.ord_nonneg_iff, v.ord_nonneg_iff]
  exact ⟨U.c₄.2, U.Δ.2⟩

/-- The valuation of the local ring at `v` is equivalent to the `v`-adic valuation. -/
theorem valuation_maximalIdeal_isEquiv :
    ((IsDiscreteValuationRing.maximalIdeal (v.valuation F).integer).valuation F).IsEquiv
      (v.valuation F) :=
  have := (v.valuation F).valuationSubring_isDiscreteValuationRing
  (IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv (v.valuation F).valuationSubring).trans
    (v.valuation F).isEquiv_valuation_valuationSubring.symm

/-- The numbers `x - 1` and `x` have poles of the same order at `v`. -/
theorem posPart_neg_ord_sub_one : (-v.ord (x - 1))⁺ = (-v.ord x)⁺ := by
  obtain integral | pole := le_or_gt (v.valuation F x) 1
  · have sub_integral : v.valuation F (x - 1) ≤ 1 := Valuation.map_sub_le _ integral (by simp)
    rw [← v.ord_nonneg_iff] at integral sub_integral
    simp [integral, sub_integral]
  · have same : v.valuation F (x - 1) = v.valuation F x :=
      Valuation.map_sub_eq_of_lt_left _ (by simpa)
    simp only [HeightOneSpectrum.ord, Valuation.ord, same]

/-! ### Minimal models -/

/-- The exponent of `v` in the minimal discriminant is the order of the discriminant of the minimal
equation at `v`. -/
theorem coe_minimalDiscriminantExponent :
    W.minimalDiscriminantExponent v = v.ord (W.minimal (v.valuation F).integer).Δ :=
  Int.toNat_of_nonneg (ord_nonneg_of_isIntegral inferInstance).2

/-- At each prime there is a minimal model. -/
theorem exists_ord_Δ_eq_minimalDiscriminantExponent (v : HeightOneSpectrum (𝓞 F)) :
    ∃ C : VariableChange F, (C • W).IsIntegral (v.valuation F).integer ∧
      v.ord (C • W).Δ = W.minimalDiscriminantExponent v :=
  ⟨_, inferInstanceAs ((W.minimal (v.valuation F).integer).IsIntegral _),
    coe_minimalDiscriminantExponent.symm⟩

variable [W.IsElliptic]

omit [NumberField F] in
theorem j_eq_div : W.j = W.c₄ ^ 3 / W.Δ := by
  simp [j, div_eq_inv_mul]

/-- A change of variables `(u, r, s, t)` lowers the order of the discriminant by `12 ord u`. -/
theorem ord_Δ_smul (C : VariableChange F) : v.ord (C • W).Δ = v.ord W.Δ - 12 * v.ord (C.u : F) := by
  simp [variableChange_Δ, Valuation.ord_mul, W.isUnit_Δ.ne_zero, neg_add_eq_sub]

/-- The order of the minimal discriminant at `v` is at most the order of the discriminant of any
equation of the curve that is integral at `v`. -/
theorem minimalDiscriminantExponent_le {C : VariableChange F}
    (integral : (C • W).IsIntegral (v.valuation F).integer) :
    W.minimalDiscriminantExponent v ≤ v.ord (C • W).Δ := by
  set O := (v.valuation F).integer
  have minimal : (W.minimal O).IsMinimal O := inferInstance
  obtain ⟨D, hD⟩ : ∃ D : VariableChange F, W.minimal O = D • W := ⟨_, rfl⟩
  rw [coe_minimalDiscriminantExponent, hD]
  rw [hD] at minimal
  have aux_le : valuation_Δ_aux O (C • W) ≤ valuation_Δ_aux O (D • W) := by
    simpa [mul_smul] using minimal.val_Δ_maximal.le (j := C * D⁻¹) (by simpa [mul_smul])
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    valuation_maximalIdeal_isEquiv.le_iff_le] at aux_le
  exact (Valuation.ord_le_ord_iff _ (D • W).isUnit_Δ.ne_zero (C • W).isUnit_Δ.ne_zero).2 aux_le

/-- The exponent of `v` in the tame conductor is zero if `v` does not divide the minimal
discriminant. Otherwise it is one or two, as `c₄` of the minimal equation is a unit or not. -/
theorem tameConductorExponent_eq : W.tameConductorExponent v =
    if W.minimalDiscriminantExponent v = 0 then 0
    else if v.valuation F (W.minimal (v.valuation F).integer).c₄ = 1 then 1 else 2 := by
  set O := (v.valuation F).integer
  have minimal : (W.minimal O).IsMinimal O := inferInstance
  have elliptic : (W.minimal O).IsElliptic := inferInstanceAs (_ • W).IsElliptic
  have good : W.minimalDiscriminantExponent v = 0 ↔ v.valuation F (W.minimal O).Δ = 1 := by
    rw [← Int.natCast_eq_zero, coe_minimalDiscriminantExponent,
      v.ord_eq_zero_iff (W.minimal O).isUnit_Δ.ne_zero]
  have le_one : v.valuation F (W.minimal O).Δ ≤ 1 :=
    v.ord_nonneg_iff.1 (ord_nonneg_of_isIntegral inferInstance).2
  simp +contextual only [tameConductorExponent, hasGoodReduction_iff,
    hasMultiplicativeReduction_iff, good, valuation_maximalIdeal_isEquiv.eq_one_iff_eq_one,
    valuation_maximalIdeal_isEquiv.lt_one_iff_lt_one, le_one.lt_iff_ne, minimal, O]
  simp +contextual

/-- The order of `j = c₄ ^ 3 / Δ`. -/
theorem ord_j (hc₄ : W.c₄ ≠ 0) : v.ord W.j = 3 * v.ord W.c₄ - v.ord W.Δ := by
  simp [j_eq_div, Valuation.ord_div, hc₄, W.isUnit_Δ.ne_zero]

/-- The discriminant is a denominator of `j = c₄ ^ 3 / Δ` at `v` if and only if `c₄` and `Δ` are
integral. -/
theorem posPart_le_ord_Δ_iff :
    (-v.ord W.j)⁺ ≤ v.ord W.Δ ↔ 0 ≤ v.ord W.c₄ ∧ 0 ≤ v.ord W.Δ := by
  obtain hc₄ | hc₄ := eq_or_ne W.c₄ 0
  · simp [j_eq_div, hc₄]
  simp only [ord_j hc₄, posPart_def]
  omega

/-- The curve `W` has a nearly minimal model at `v`, that is, an equation with coefficients integral
at `v` whose discriminant has an order below `e + 12 + 12 ord 12`. Here
`e = max 0 (-ord j)` is the order of the pole of `j` at `v`. -/
theorem exists_isIntegral_ord_Δ_lt (v : HeightOneSpectrum (𝓞 F)) : ∃ C : VariableChange F,
    (C • W).IsIntegral (v.valuation F).integer ∧
      v.ord (C • W).Δ < (-v.ord W.j)⁺ + 12 + 12 * v.ord (12 : F) := by
  -- Divide `Δ` by the largest twelfth power `l ^ 12` that leaves a denominator of `j`. For the new
  -- equation `V` the invariants `c₄` and `Δ` are integral, and hence so is `c₆`.
  obtain ⟨l, hl, ord_l⟩ := v.exists_ord_eq F ((v.ord W.Δ - (-v.ord W.j)⁺) / 12)
  let S : VariableChange F := ⟨.mk0 l hl, 0, 0, 0⟩
  let V := S • W
  let O := v.valuationRing
  have ord_Δ : v.ord V.Δ = v.ord W.Δ - 12 * v.ord l := ord_Δ_smul S
  obtain ⟨c₄_mem, Δ_mem⟩ : V.c₄ ∈ O ∧ V.Δ ∈ O := by
    simp only [O, Valuation.mem_valuationSubring_iff, ← v.ord_nonneg_iff,
      ← posPart_le_ord_Δ_iff, show V.j = W.j from W.variableChange_j S]
    omega
  have c₆_mem : V.c₆ ∈ O := by
    have sq_eq : V.c₆ ^ 2 = V.c₄ ^ 3 - 1728 * V.Δ := by linear_combination V.c_relation
    have sq_mem : V.c₆ ^ 2 ∈ O :=
      sq_eq ▸ sub_mem (pow_mem c₄_mem 3) (mul_mem (ofNat_mem O 1728) Δ_mem)
    simpa [O, pow_le_one_iff] using sq_mem
  -- So `y² = x³ - 432 c₄ x - 3456 c₆` is a model. Its discriminant is `12 ^ 12 Δ`.
  let D : VariableChange F := ⟨.mk0 12⁻¹ (by simp), 0, 0, 0⟩ * V.toShortNF
  have short : D • V = ⟨0, 0, 0, -432 * V.c₄, -3456 * V.c₆⟩ := by
    ext <;> simp [D, toShortNF, toCharNeTwoNF, mul_smul, variableChange_def, c₄, c₆, b₂, b₄, b₆] <;>
      field
  have ord_short : v.ord (D • V).Δ = v.ord V.Δ + 12 * v.ord (12 : F) := by
    simp [ord_Δ_smul, D, toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  rw [← mul_smul] at short ord_short
  refine ⟨D * S, ?_, by omega⟩
  rw [short]
  exact isIntegral_of_mem (zero_mem O) (zero_mem O) (zero_mem O)
    (mul_mem (neg_mem (ofNat_mem O 432)) c₄_mem) (mul_mem (neg_mem (ofNat_mem O 3456)) c₆_mem)

/-- The minimal discriminant has order zero at all but finitely many primes. -/
theorem hasFiniteSupport_minimalDiscriminantExponent :
    HasFiniteSupport fun v => (W.minimalDiscriminantExponent v : ℝ) := by
  -- Where its coefficients are integral and its discriminant is a unit, `W` is a minimal model.
  have mem := HeightOneSpectrum.eventually_mem_valuationRing (K := F)
  have unit : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in .cofinite, v.ord W.Δ = 0 :=
    HeightOneSpectrum.hasFiniteSupport_ord W.Δ
  change ∀ᶠ v in .cofinite, _ = 0
  filter_upwards [mem W.a₁, mem W.a₂, mem W.a₃, mem W.a₄, mem W.a₆, unit]
    with v ha₁ ha₂ ha₃ ha₄ ha₆ ord_Δ
  have integral := isIntegral_of_mem ha₁ ha₂ ha₃ ha₄ ha₆
  simpa [ord_Δ] using W.minimalDiscriminantExponent_le (v := v) (C := 1) (by simpa)

/-- The exponent of the tame conductor is zero at all but finitely many primes. -/
theorem hasFiniteSupport_tameConductorExponent :
    HasFiniteSupport fun v => (W.tameConductorExponent v : ℝ) :=
  W.hasFiniteSupport_minimalDiscriminantExponent.subset fun _ =>
    mt (by simp +contextual [tameConductorExponent_eq])

/-! ### One prime -/

/-- The order of the pole of `j` at `v` is at most the order of the minimal discriminant. -/
theorem posPart_neg_ord_j_le : (-v.ord W.j)⁺ ≤ W.minimalDiscriminantExponent v := by
  obtain ⟨C, model, ord_eq⟩ := W.exists_ord_Δ_eq_minimalDiscriminantExponent v
  rw [← ord_eq, ← W.variableChange_j C, posPart_le_ord_Δ_iff]
  exact ord_nonneg_of_isIntegral model

/-- At a prime of bad reduction the order of the minimal discriminant is less than
`e + 6 f + 12 ord 12`, where `e` is the order of the pole of `j` and `f` the exponent of the tame
conductor. -/
theorem minimalDiscriminantExponent_lt (bad : W.minimalDiscriminantExponent v ≠ 0) :
    W.minimalDiscriminantExponent v <
      (-v.ord W.j)⁺ + 6 * W.tameConductorExponent v + 12 * v.ord (12 : F) := by
  rw [tameConductorExponent_eq, ite_eq_right bad]
  split_ifs with unit
  · -- On the minimal model `c₄` is a unit, so nothing cancels in `j = c₄ ^ 3 / Δ`.
    obtain ⟨C, hC⟩ : ∃ C : VariableChange F, W.minimal (v.valuation F).integer = C • W := ⟨_, rfl⟩
    rw [coe_minimalDiscriminantExponent, hC]
    rw [hC] at unit
    have ne : (C • W).c₄ ≠ 0 := fun zero => by simp [zero] at unit
    have twelve : 0 ≤ v.ord (12 : F) := v.ord_nonneg_iff.2 (ofNat_mem v.valuationRing 12)
    grw [← W.variableChange_j C, ← le_posPart, ord_j ne, (v.ord_eq_zero_iff ne).2 unit]
    omega
  · -- No twelfth power cancels on a nearly minimal model.
    obtain ⟨C, model, ord_lt⟩ := W.exists_isIntegral_ord_Δ_lt v
    grw [minimalDiscriminantExponent_le model]
    omega

/-- Let `x = j / 1728` be neither `0` nor `1`, let `12` be a unit at `v`, and let `d` be the order
of the minimal discriminant. Then `ord x + d` is a multiple of three and `ord (x - 1) + d` is even,
because `1728 x Δ = c₄ ^ 3` and `1728 (x - 1) Δ = c₆ ^ 2`. -/
theorem dvd_ord_add_minimalDiscriminantExponent (hx : W.j = 12 ^ 3 * x) (h₀ : x ≠ 0)
    (h₁ : x - 1 ≠ 0) (unit : v.ord (12 : F) = 0) :
    3 ∣ v.ord x + W.minimalDiscriminantExponent v ∧
      2 ∣ v.ord (x - 1) + W.minimalDiscriminantExponent v := by
  obtain ⟨C, -, ord_Δ⟩ := W.exists_ord_Δ_eq_minimalDiscriminantExponent v
  set V := C • W
  have Δ_ne : V.Δ ≠ 0 := V.isUnit_Δ.ne_zero
  have cube : 12 ^ 3 * x * V.Δ = V.c₄ ^ 3 := by
    rw [← hx, ← W.variableChange_j C, j_eq_div, div_mul_cancel₀ _ Δ_ne]
  have square : 12 ^ 3 * (x - 1) * V.Δ = V.c₆ ^ 2 := by linear_combination cube - V.c_relation
  exact ⟨⟨_, by simpa [Valuation.ord_mul, h₀, Δ_ne, unit, ord_Δ] using congrArg v.ord cube⟩,
    _, by simpa [Valuation.ord_mul, h₁, Δ_ne, unit, ord_Δ] using congrArg v.ord square⟩

/-- Szpiro's inequality from `abc`, the step at one prime. Let `x = j / 1728`, let `ι` be `1` if `x`
or `x - 1` has nonzero order at `v` and `0` otherwise, let `d` be the order of the minimal
discriminant and `f` the exponent of the tame conductor. Then `6 ι + d ≤ m + 6 f + 18 ord 12`, where
`m` counts the pole of `j` once, the zero of `x` twice and the zero of `x - 1` three times. The
last term is an allowance for the primes above `2` and `3`. -/
theorem indicator_add_minimalDiscriminantExponent_le (hx : W.j = 12 ^ 3 * x) :
    6 * (if v.ord x ≠ 0 ∨ v.ord (x - 1) ≠ 0 then 1 else 0) + W.minimalDiscriminantExponent v ≤
      (-v.ord W.j)⁺ + 2 * (v.ord x)⁺ + 3 * (v.ord (x - 1))⁺ + 6 * W.tameConductorExponent v +
        18 * v.ord (12 : F) := by
  -- Always `d ≤ m + 6 f + 12 ord 12`. This is enough if `ι = 0` or if `v` divides `12`.
  set d := W.minimalDiscriminantExponent v
  set f := W.tameConductorExponent v
  set m := (-v.ord W.j)⁺ + 2 * (v.ord x)⁺ + 3 * (v.ord (x - 1))⁺ with m_eq
  have lt_of_bad : d ≠ 0 → d < (-v.ord W.j)⁺ + 6 * f + 12 * v.ord (12 : F) :=
    minimalDiscriminantExponent_lt
  have twelve : 0 ≤ v.ord (12 : F) := v.ord_nonneg_iff.2 (ofNat_mem v.valuationRing 12)
  simp only [posPart_def] at m_eq lt_of_bad
  have le : d ≤ m + 6 * f + 12 * v.ord (12 : F) := by omega
  split_ifs with meets
  case neg => omega
  obtain small | unit := twelve.lt_or_eq'
  · omega
  -- Otherwise `j`, `x` and `x - 1` have the same pole. Then `m > 0`, so `d < m + 6 f` also for good
  -- reduction, and `d ≡ m` modulo `2` and `3`.
  have h₀ : x ≠ 0 := fun h => by simp [h] at meets
  have h₁ : x - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at meets
  have ord_j : v.ord W.j = v.ord x := by simp [hx, Valuation.ord_mul, h₀, unit]
  have same_poles : max (-v.ord (x - 1)) 0 = max (-v.ord x) 0 := posPart_neg_ord_sub_one
  have congruences : 3 ∣ v.ord x + d ∧ 2 ∣ v.ord (x - 1) + d :=
    dvd_ord_add_minimalDiscriminantExponent hx h₀ h₁ unit
  have lt : d < m + 6 * f := by omega
  have dvd : 6 ∣ m - d := by omega
  omega

/-! ### The sum over the primes -/

/-- The logarithm of the norm of a finite product of prime powers, divided by the degree, is the
average of the exponents. -/
theorem _root_.NumberField.log_absNorm_finprod_pow {e : HeightOneSpectrum (𝓞 F) → ℕ}
    (finite : HasFiniteSupport fun v => (e v : ℝ)) :
    0 < (∏ᶠ v, v.asIdeal ^ e v).absNorm ∧
      log (∏ᶠ v, v.asIdeal ^ e v).absNorm / finrank ℚ F = primeAverage fun v => e v := by
  have pos (v : HeightOneSpectrum (𝓞 F)) : 0 < v.asIdeal.absNorm :=
    one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have zero (v) (hv : v ∉ finite.toFinset) : (e v : ℝ) = 0 :=
    by_contra fun ne => hv (finite.mem_toFinset.2 ne)
  rw [finprod_eq_prod_of_mulSupport_subset (s := finite.toFinset) _ fun v ne =>
    by_contra fun hv => by simp [Nat.cast_eq_zero.1 (zero v hv)] at ne, primeAverage_eq_sum zero,
    map_prod]
  simp only [map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [log_prod fun v _ => by positivity [pos v]]
  exact ⟨Finset.prod_pos fun v _ => by positivity [pos v], by simp [HeightOneSpectrum.logNorm]⟩

theorem absNorm_minimalDiscriminant_pos : 0 < W.minimalDiscriminant.absNorm :=
  (log_absNorm_finprod_pow hasFiniteSupport_minimalDiscriminantExponent).1

theorem absNorm_tameConductor_pos : 0 < W.tameConductor.absNorm :=
  (log_absNorm_finprod_pow hasFiniteSupport_tameConductorExponent).1

theorem log_absNorm_minimalDiscriminant : log W.minimalDiscriminant.absNorm / finrank ℚ F =
    primeAverage fun v => W.minimalDiscriminantExponent v :=
  (log_absNorm_finprod_pow hasFiniteSupport_minimalDiscriminantExponent).2

theorem log_absNorm_tameConductor : log W.tameConductor.absNorm / finrank ℚ F =
    primeAverage fun v => W.tameConductorExponent v :=
  (log_absNorm_finprod_pow hasFiniteSupport_tameConductorExponent).2

variable (W) in
/-- The naive height of an elliptic curve over `F`: the logarithm of the norm of the minimal
discriminant plus the sum of `log⁺ |j|` over the complex embeddings, divided by `[F : ℚ]`. Over `ℚ`
it is `log (max |Δ| |c₄ ^ 3|)` for a globally minimal equation. -/
noncomputable def naiveHeight : ℝ :=
  (log W.minimalDiscriminant.absNorm + ∑ σ : F →+* ℂ, log⁺ ‖σ W.j‖) / finrank ℚ F

/-- The naive height and the height of `j` have the same archimedean part. At the primes the first
counts the minimal discriminant and the second the poles of `j`. -/
theorem naiveHeight_sub_absLogHeight₁ : naiveHeight W - absLogHeight₁ W.j =
    primeAverage (fun v => W.minimalDiscriminantExponent v) -
      primeAverage fun v : HeightOneSpectrum (𝓞 F) => ((-v.ord W.j)⁺ : ℤ) := by
  simp only [naiveHeight, absLogHeight₁_eq_embeddings_add_primeAverage,
    ← log_absNorm_minimalDiscriminant]
  ring

/-- The height of `j` is at most the naive height of the curve. -/
theorem absLogHeight₁_j_le : absLogHeight₁ W.j ≤ naiveHeight W := by
  rw [← sub_nonneg, naiveHeight_sub_absLogHeight₁, sub_nonneg]
  exact primeAverage_mono (fun v => mod_cast posPart_neg_ord_j_le)
    (hb := hasFiniteSupport_minimalDiscriminantExponent)

/-- Let `x = j / 1728`, and let `R` be the sum of the logarithms of the norms of the primes at which
`x` or `x - 1` has nonzero order, divided by `[F : ℚ]`. Then the naive height `H` satisfies
`6 R + H ≤ h(j) + 5 h(x) + 6 N + 400`, where `h` is the absolute logarithmic height and `N`
is the logarithm of the norm of the tame conductor, divided by `[F : ℚ]`. The constant is a round
bound for `18 log 12 + 3 log 2`. -/
theorem radical_add_naiveHeight_le (hx : W.j = 12 ^ 3 * x) :
    6 * truncatedCount {v : HeightOneSpectrum (𝓞 F) | v.ord x ≠ 0 ∨ v.ord (x - 1) ≠ 0} +
      naiveHeight W ≤ absLogHeight₁ W.j + 5 * absLogHeight₁ x +
        6 * (log W.tameConductor.absNorm / finrank ℚ F) + 400 := by
  -- Sum the inequality at one prime. The divisor of zeros of a number has normalised degree at most
  -- its height, and `x - 1` has the height of `x` up to a constant.
  set S := {v : HeightOneSpectrum (𝓞 F) | v.ord x ≠ 0 ∨ v.ord (x - 1) ≠ 0}
  let zeros (y : F) := primeAverage fun v : HeightOneSpectrum (𝓞 F) => ((v.ord y)⁺ : ℤ)
  let poles := primeAverage fun v : HeightOneSpectrum (𝓞 F) => ((-v.ord W.j)⁺ : ℤ)
  rw [log_absNorm_tameConductor]
  have summed : 6 * truncatedCount S + primeAverage (fun v => W.minimalDiscriminantExponent v) ≤
      poles + 2 * zeros x + 3 * zeros (x - 1) +
        6 * primeAverage (fun v => W.tameConductorExponent v) + 18 * log 12 := by
    have cond_finite := W.hasFiniteSupport_tameConductorExponent
    have disc_finite := W.hasFiniteSupport_minimalDiscriminantExponent
    have S_finite : HasFiniteSupport (S.indicator fun _ => (1 : ℝ)) :=
      ((HeightOneSpectrum.hasFiniteSupport_ord _).union
        (HeightOneSpectrum.hasFiniteSupport_ord _)).subset Set.support_indicator_subset
    -- Each term is an average over the primes.
    change _ ≤ _ + 18 * log (12 : ℕ)
    simp only [zeros, poles, truncatedCount_eq_primeAverage, ← primeAverage_ord_natCast (K := F),
      ← primeAverage_const_mul]
    repeat rw [← primeAverage_add]
    refine primeAverage_mono fun v => ?_
    classical
    simp only [Set.indicator_apply, S, Set.mem_ofPred_eq, Nat.cast_ofNat]
    exact_mod_cast indicator_add_minimalDiscriminantExponent_le hx
  have zeros_le (y : F) : zeros y ≤ absLogHeight₁ y := primeAverage_posPart_ord_le_absLogHeight₁ y
  have shift : absLogHeight₁ (x - 1) ≤ absLogHeight₁ x + log 2 := by
    simpa using absLogHeight₁_sub_le x 1
  linarith [naiveHeight_sub_absLogHeight₁ (W := W), zeros_le x, zeros_le (x - 1),
    log_le_self (x := 2) (by simp), log_le_self (x := 12) (by simp)]

/-- **Szpiro's inequality** from `abc`. Suppose that every `x ≠ 0, 1` in `F` has height at most
`(1 + ε) logRadical x + C`, where `0 ≤ ε < 1 / 5`, `0 ≤ C`, and `logRadical x` is the normalised
logarithm of the radical of the triple `x + (1 - x) = 1`. Then the naive height of `W` is at most
`6 / (1 - 5 ε) * ((1 + ε) N + C + 10000)`, where `N` is the logarithm of the norm of the tame
conductor, divided by `[F : ℚ]`. The number `10000` is a round bound that absorbs the constant of
`radical_add_naiveHeight_le` and `log 1728`. -/
theorem naiveHeight_le_of_abc {ε C : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1 / 5) (hC : 0 ≤ C)
    (abc : ∀ x : F, x ≠ 0 → x ≠ 1 → absLogHeight₁ x ≤ (1 + ε) * logRadical x + C) :
    naiveHeight W ≤
      6 / (1 - 5 * ε) * ((1 + ε) * (log W.tameConductor.absNorm / finrank ℚ F) + C + 10000) := by
  -- Let `R` be the radical of `x = j / 1728` and `H` the naive height. Use `abc` to eliminate `R`
  -- from `6 R + H ≤ h(j) + 5 h(x) + 6 N + 400`.
  set x := W.j / 12 ^ 3
  set H := naiveHeight W
  set N := log W.tameConductor.absNorm / finrank ℚ F
  have hx : W.j = 12 ^ 3 * x := by ring
  have by_abc : absLogHeight₁ x ≤ (1 + ε) *
      truncatedCount {v : HeightOneSpectrum (𝓞 F) | v.ord x ≠ 0 ∨ v.ord (x - 1) ≠ 0} + C := by
    by_cases! degenerate : x = 0 ∨ x = 1
    · obtain h | h := degenerate <;> simpa [h] using hC
    obtain ⟨hx₀, hx₁⟩ := degenerate
    simpa only [logRadical, ne_eq, HeightOneSpectrum.ord_eq_zero_iff _ hx₀,
      HeightOneSpectrum.ord_eq_zero_iff _ (sub_ne_zero.2 hx₁)] using abc x hx₀ hx₁
  have eliminated : (1 + ε) * H + (1 - 5 * ε) * absLogHeight₁ x ≤
      (1 + ε) * (absLogHeight₁ W.j + 6 * N + 400) + 6 * C := by
    linear_combination 6 * by_abc + (1 + ε) * radical_add_naiveHeight_le hx
  -- Split `1 + ε = (1 - 5 ε) + 6 ε`, and bound `h(j)` by `h(x)` in the first part and by `H` in the
  -- second.
  have j_le : absLogHeight₁ W.j ≤ 3 * 12 + absLogHeight₁ x := by
    grw [hx, absLogHeight₁_mul_le, absLogHeight₁_pow, absLogHeight₁_ofNat, log_le_self (by simp)]
    rfl
  have pos : 0 < 1 - 5 * ε := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' pos]
  linear_combination eliminated + (1 - 5 * ε) * j_le + 6 * ε * W.absLogHeight₁_j_le + 220 * hε'

end WeierstrassCurve

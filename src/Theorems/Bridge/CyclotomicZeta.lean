import New.Zeta.RiemannHypothesis.Main

/-!
# The zeta function of a cyclotomic field

Let `K` be the `N`-th cyclotomic field. For `Re s > 1` the product of the L-series of all Dirichlet
characters modulo `N` is `ζ_K(s)` times a function that is holomorphic without zeros on `Re s > 0`
(`exists_prod_LFunction_eq_dedekindZeta_mul`). Both sides are exponentials of series
`∑ a n / (n ^ s log n)`. At the powers of large primes the coefficients `a n` agree, by the
orthogonality of characters and the decomposition law: for a prime `p ∤ N` of order `f` modulo `N`,
each prime of `K` above `p` has the norm `p ^ f`. The series over the powers of the other primes
converges for `Re s > 0`. With the uniqueness of continuation to `Re s > 0`, `s ≠ 1`, the Riemann
hypothesis for `ζ_K` passes to Dirichlet L-functions (`re_eq_half_of_LFunction_eq_zero`), for
`Theorems.Riemann`.

Reference: Washington, Introduction to Cyclotomic Fields, Theorem 4.3.
-/

open ArithmeticFunction hiding vonMangoldt
open Complex IsDedekindDomain LSeries NumberField

namespace Theorems.Bridge

/-- **Uniqueness of analytic continuation.** Two functions that are holomorphic for `Re s > 0`,
`s ≠ 1` and agree for `Re s > 1` agree for `Re s > 0`, `s ≠ 1`. -/
theorem eqOn_of_eq_of_one_lt_re {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 0 < s.re ∧ s ≠ 1})
    (hg : DifferentiableOn ℂ g {s | 0 < s.re ∧ s ≠ 1}) (eq : ∀ s : ℂ, 1 < s.re → f s = g s) :
    Set.EqOn f g {s | 0 < s.re ∧ s ≠ 1} := by
  have isOpen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := (isOpen_re_gt 0).inter isOpen_ne
  have connected : IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    -- It is the image of the punctured plane under `x + i y ↦ exp x + i y`.
    let φ (w : ℂ) : ℂ := Real.exp w.re + w.im * I
    convert (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected.image φ
      (by fun_prop) using 1
    ext s
    refine ⟨fun ⟨pos, ne⟩ ↦ ⟨Real.log s.re + s.im * I, ?_, ?_⟩, ?_⟩
    · simpa [Complex.ext_iff, pos.ne', show s.re ≠ -1 by linarith] using ne
    · simp [φ, Real.exp_log pos, -ofReal_exp]
    · rintro ⟨w, ne, rfl⟩
      simpa [φ, Complex.ext_iff, Real.exp_pos, -ofReal_exp] using ne
  have near_two : ∀ᶠ s : ℂ in nhds 2, 1 < s.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))
  exact (hf.analyticOnNhd isOpen).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd isOpen)
    connected (by simp) (near_two.mono eq)

/-- The zeros of positive real part of the entire function that continues `(s - 1) ζ_K(s)` lie on
the critical line, as they are zeros of the completed zeta function. -/
theorem re_eq_half_of_entireZeta_eq_zero (K : Type) [Field K] [NumberField K] {s : ℂ}
    (pos : 0 < s.re) (zero : entireZeta K s = 0) : s.re = 1 / 2 :=
  riemannHypothesis K s ((dedekindXi_eq_zero_iff pos).2 zero)

section Cyclotomic

variable (K : Type) [Field K] [NumberField K] (N : ℕ) [NeZero N] [IsCyclotomicExtension {N} ℚ K]

variable {K N} in
/-- Let `p ∤ N` be a prime of order `f` modulo `N`. The prime powers `v ^ j` of norm `p ^ k` are
those with `v` above `p` and `f j = k`. -/
theorem mem_primePowersOfNorm_prime_pow {p k : ℕ} (hp : p.Prime) (not_dvd : ¬p ∣ N) (hk : 0 < k)
    {v : HeightOneSpectrum (𝓞 K)} {j : ℕ+} :
    (v, j) ∈ primePowersOfNorm K (p ^ k) ↔ v.p = p ∧ orderOf (p : ZMod N) * j = k := by
  rw [mem_primePowersOfNorm, ← Ideal.pow_inertiaDeg v.p v.asIdeal, ← pow_mul]
  by_cases above : v.p = p
  · subst above
    simp [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd _ K v.asIdeal not_dvd,
      Nat.pow_right_inj hp.one_lt]
  · refine iff_of_false (fun eq ↦ above ?_) (by simp [above])
    exact (Nat.prime_eq_prime_of_dvd_pow hp v.prime_p (eq ▸ dvd_pow_self p hk.ne')).symm

variable {K N} in
/-- For a prime `p` that divides neither `N` nor the discriminant and for `k > 0`, the von Mangoldt
function of the `N`-th cyclotomic field at `p ^ k` is `φ(N) log p` if `p ^ k ≡ 1` modulo `N`, and
zero otherwise. -/
theorem vonMangoldt_prime_pow {p k : ℕ} (hp : p.Prime) (not_dvd : ¬p ∣ N)
    (unramified : ¬(p : ℤ) ∣ discr K) (hk : 0 < k) :
    vonMangoldt K (p ^ k) = if (p : ZMod N) ^ k = 1 then N.totient * Real.log p else 0 := by
  -- If the order of `p` divides `k`, each prime above `p` occurs once. Otherwise none occurs.
  have mem {v j} := mem_primePowersOfNorm_prime_pow (K := K) hp not_dvd hk (v := v) (j := j)
  simp only [← orderOf_dvd_iff_pow_eq_one]
  split_ifs with dvd
  · obtain ⟨j, rfl⟩ := dvd
    calc _ = ∑ v ∈ primesAbove K {p}, v.logNorm :=
          Finset.sum_nbij Prod.fst (fun x hx ↦ by simp [(mem.1 hx).1])
            (injOn_fst_primePowersOfNorm _)
            (fun v hv ↦ ⟨(v, ⟨j, Nat.pos_of_mul_pos_left hk⟩), mem.2 ⟨by simpa using hv, rfl⟩, rfl⟩)
            fun _ _ ↦ rfl
      _ = _ := by
          -- The numbers `log N v` add up to `log p` times the degree `φ(N)`.
          simp [← sum_normalizedLogNorm_eq_log hp unramified, HeightOneSpectrum.normalizedLogNorm,
            ← Finset.sum_div, IsCyclotomicExtension.Rat.finrank N K, field]
  · exact Finset.sum_eq_zero fun x hx ↦ (dvd ⟨x.2, (mem.1 hx).2.symm⟩).elim

/-- **The zeta function of a cyclotomic field.** Let `K` be the `N`-th cyclotomic field. For
`Re s > 1` the product of `L(s, χ)` over the Dirichlet characters `χ` modulo `N` is `ζ_K(s) E(s)`,
where `E` is holomorphic for `Re s > 0` and has no zeros. -/
theorem exists_prod_LFunction_eq_dedekindZeta_mul :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s | 0 < s.re} ∧ (∀ s, E s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
      ∏ χ : DirichletCharacter ℂ N, χ.LFunction s = dedekindZeta K s * E s := by
  -- Let `c` be the difference of the coefficients of `-L' / L` for the product and for `ζ_K`.
  let b (χ : DirichletCharacter ℂ N) (n : ℕ) := χ n * Λ n
  have bounded (χ) : b χ =O[⊤] ⇑Λ := .of_norm_le fun n ↦ by
    grw [norm_mul, χ.norm_le_one, one_mul, Complex.norm_of_nonneg vonMangoldt_nonneg]
  let c := ∑ χ, b χ - fun n ↦ (vonMangoldt K n : ℂ)
  have hc : c =O[⊤] ⇑Λ := .sub (.sum fun χ _ ↦ bounded χ) (isBigO_vonMangoldt K)
  -- It vanishes except at the powers of the primes below `Q`.
  let Q := N + (discr K).natAbs + 1
  have smooth : Q.smoothNumbers.indicator c = c := Set.indicator_eq_self.2 fun n ne ↦ by
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff n).1 (of_not_not (mt (eq_zero_of_isBigO_vonMangoldt hc) ne))
    refine Nat.mem_smoothNumbers'.2 fun q prime dvd ↦ ?_
    obtain rfl := Nat.prime_eq_prime_of_dvd_pow prime hp dvd
    contrapose! ne
    -- For a large prime both coefficients are `φ(N) log q` or zero, by orthogonality.
    have value : vonMangoldt K (q ^ k) =
        if (q : ZMod N) ^ k = 1 then N.totient * Real.log q else 0 := vonMangoldt_prime_pow hp
      (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (by omega)) (not_dvd_discr_of_lt (by grind)) hk
    simp [c, b, ← Finset.sum_mul, -map_pow, DirichletCharacter.sum_characters_eq, value,
      apply_ite ofReal, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp]
  have abscissa : abscissaOfAbsConv (fun n ↦ c n / Real.log n) ≤ (0 : ℝ) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      .div_log (smooth ▸ summable_indicator_smoothNumbers (s := y) hc hy)
  refine ⟨ofLogDeriv c, .cexp <| (LSeries_differentiableOn _).mono fun s hs ↦
    abscissa.trans_lt (mod_cast hs), fun _ ↦ ofLogDeriv_ne_zero, fun s hs ↦ ?_⟩
  calc _ = ∏ χ, ofLogDeriv (b χ) s := Finset.prod_congr rfl fun χ _ ↦
        (χ.LFunction_eq_LSeries hs).trans (χ.LSeries_eq_exp_LSeries hs).symm
    _ = ofLogDeriv (∑ χ, b χ) s := (ofLogDeriv_sum _ bounded hs).symm
    _ = _ := by
        rw [dedekindZeta_eq_ofLogDeriv_vonMangoldt K hs,
          ← ofLogDeriv_add (isBigO_vonMangoldt K) hc hs, add_sub_cancel]

end Cyclotomic

/-- The zeros `s ≠ 1` of positive real part of a Dirichlet L-function lie on the critical line. -/
theorem re_eq_half_of_LFunction_eq_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (pos : 0 < s.re) (ne_one : s ≠ 1) (zero : χ.LFunction s = 0) : s.re = 1 / 2 := by
  -- For the `N`-th cyclotomic field `K`, the product `L` of all `L(s, ψ)` is `ζ_K(s)` times a
  -- function `E` without zeros.
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  obtain ⟨E, holomorphic, ne, product⟩ := exists_prod_LFunction_eq_dedekindZeta_mul K N
  let L (s : ℂ) := ∏ ψ : DirichletCharacter ℂ N, ψ.LFunction s
  have same : Set.EqOn (fun s ↦ (s - 1) * L s) (entireZeta K * E) {s | 0 < s.re ∧ s ≠ 1} :=
    eqOn_of_eq_of_one_lt_re
      (.mul (by fun_prop) <| .fun_finsetProd fun ψ _ z hz ↦
        (ψ.differentiableAt_LFunction z (.inl hz.2)).differentiableWithinAt)
      ((differentiable_entireZeta K).differentiableOn.mul (holomorphic.mono fun _ ↦ And.left))
      fun s hs ↦ by simp [L, product s hs, entireZeta_eq_sub_one_mul_dedekindZeta K hs, mul_assoc]
  have L_eq : L s = 0 := Finset.prod_eq_zero (by simp) zero
  exact re_eq_half_of_entireZeta_eq_zero K pos (by simpa [L_eq, ne] using same ⟨pos, ne_one⟩)

end Theorems.Bridge

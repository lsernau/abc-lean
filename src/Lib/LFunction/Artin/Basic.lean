import Lib.LFunction.Artin.Frobenius
import Lib.Representation.Character

/-!
# Artin L-functions of class functions

This file defines the Artin L-function `L(s, χ)`, for `re s > 1`, of any complex function `χ` on a
finite group `G` of automorphisms of a number field `L`; in the last section `G` is the Galois group
of `L / K`. The definition prescribes the Dirichlet coefficients of `-L' / L` (`artinVonMangoldt`):
the `n`-th is the mean over `σ` of `χ σ` times the sum of `log N Q` over the primes `Q` such that
`n` is a positive power of the residue characteristic and `σ` acts as `x ↦ x ^ n` modulo `Q`
(`frobeniusVonMangoldt`). Additivity in `χ` and invariance under induction
(`artinLSeries_inducedClassFun`) are then formal, also at the ramified primes. For a class
function the coefficients are Artin's means over inertia cosets of powers of Frobenius
(`artinVonMangoldt_eq_weightedVonMangoldt`). Invariance under inflation
(`artinLSeries_comp_restrictHom`) follows, as inertia maps onto inertia.

The trivial character gives Dedekind's zeta function of `K` (`artinLSeries_one`), and the character
of a representation gives Artin's Euler product (`hasProd_artinLSeries`).
`Lib.LFunction.Artin.Completed` continues with the Gamma factor, and
`Lib.LFunction.Artin.OneSidedBound` with the error terms of the prime number theorem for `χ`.
-/

open IsDedekindDomain LSeries Module Complex
open scoped BigOperators

namespace NumberField

variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [Fintype G] [MulSemiringAction G L]

/-! ### Definition and formal properties -/

/-- The von Mangoldt function of `χ`: the Dirichlet coefficients of `-L' / L` for the Artin
L-function of `χ`. The `n`-th is the mean over `σ` of `χ σ * frobeniusVonMangoldt L σ n`. -/
noncomputable def artinVonMangoldt (χ : G → ℂ) (n : ℕ) : ℂ :=
  𝔼 σ, χ σ * frobeniusVonMangoldt L σ n

/-- The Artin L-function of `χ`, for `re s > 1`: the exponential of `∑ a n / (n ^ s log n)`, where
`a` is `artinVonMangoldt L χ`. For the character of a representation it is Artin's Euler product
(`hasProd_artinLSeries`). -/
noncomputable def artinLSeries (χ : G → ℂ) (s : ℂ) : ℂ := ofLogDeriv (artinVonMangoldt L χ) s

omit [Fintype G] in
theorem isBigO_frobeniusVonMangoldt (σ : G) :
    (fun n => (frobeniusVonMangoldt L σ n : ℂ)) =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  isBigO_vonMangoldt_of_le (frobeniusVonMangoldt_nonneg L σ) (frobeniusVonMangoldt_le L σ)

/-- The coefficients of `-L' / L` are bounded by a multiple of von Mangoldt's function `Λ`. -/
theorem isBigO_artinVonMangoldt (χ : G → ℂ) :
    artinVonMangoldt L χ =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  (Asymptotics.IsBigO.fun_sum fun σ _ => (isBigO_frobeniusVonMangoldt L σ).const_mul_left (χ σ))
    |>.const_mul_left _ |>.congr_left fun _ => (NNRat.smul_def ..).symm

/-- **Artin L-functions are invariant under induction.** A function on a subgroup and the class
function that it induces on `G` have the same L-function, by Frobenius reciprocity for the
coefficients of `-L' / L`. -/
theorem artinLSeries_inducedClassFun (H : Subgroup G) [Fintype H] (φ : H → ℂ) :
    artinLSeries L (H.inducedClassFun φ) = artinLSeries L φ :=
  congrArg ofLogDeriv <| funext fun _ =>
    H.expect_inducedClassFun_mul φ fun σ τ => by rw [frobeniusVonMangoldt_conj]

/-- The L-function of the zero function is `1`. -/
theorem artinLSeries_zero (s : ℂ) : artinLSeries L (0 : G → ℂ) s = 1 := by
  simp [artinLSeries, ofLogDeriv, LSeries, term, artinVonMangoldt]

/-- For `re s > 1` the L-function of a sum is the product of the L-functions. -/
theorem artinLSeries_add (χ ψ : G → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries L (χ + ψ) s = artinLSeries L χ s * artinLSeries L ψ s := by
  have add : artinVonMangoldt L (χ + ψ) = artinVonMangoldt L χ + artinVonMangoldt L ψ :=
    funext fun n => by simp [artinVonMangoldt, add_mul, Finset.expect_add_distrib]
  simp only [artinLSeries, add, ofLogDeriv_add, isBigO_artinVonMangoldt, hs]

/-! ### Euler products -/

variable (K) [IsGaloisGroup G K L]

variable {K L} in
open Classical in
/-- **Artin's form of the coefficients.** Above each prime `v` of `K` choose a prime `P v` of `L`,
with inertia group `I`, and a Frobenius element `φ v` at it. For a class function `χ` the `n`-th
coefficient of `-L' / L` is the sum, over the prime powers `v ^ j` of norm `n`, of `log N v` times
the mean of `χ` over the coset `I (φ v) ^ j`. -/
theorem artinVonMangoldt_eq_weightedVonMangoldt {χ : G → ℂ} (hχ : IsClassFun χ)
    {P : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 L)} (under : ∀ v, (P v).under (𝓞 K) = v)
    {φ : HeightOneSpectrum (𝓞 K) → G} (hφ : ∀ v, ActsAsPow (φ v) (Ideal.absNorm v.asIdeal) (P v)) :
    artinVonMangoldt L χ =
      weightedVonMangoldt fun v j => 𝔼 τ : (P v).asIdeal.inertia G, χ (τ * φ v ^ j) := by
  -- Compare the terms of a prime power `v ^ j` of norm `n`. Each `Q` above `v` gives `e log N Q`
  -- times the mean, and `∑ e log N Q = |G| log N v`.
  ext n
  rw [artinVonMangoldt, Fintype.expect_eq_sum_div_card, div_eq_iff (by simp), mul_comm,
    Fintype.card_eq_nat_card]
  simp only [frobeniusVonMangoldt_eq_sum K L, weightedVonMangoldt, Complex.ofReal_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨v, j, hj⟩ hx => ?_
  have hn : Ideal.absNorm v.asIdeal ^ j = n := mem_primePowersOfNorm.1 hx
  set T := (v.finite_setOf_under_eq L).toFinset
  let I := (P v).asIdeal.inertia G
  let t := 𝔼 τ : I, χ (τ * φ v ^ j)
  have over_group (Q) (hQ : Q ∈ T) :
      ∑ σ with ActsAsPow σ n Q, χ σ = Q.asIdeal.ramificationIdx (𝓞 K) * t := by
    -- Conjugate `Q` to `P v`, where the elements in question form the coset `I (φ v) ^ j`.
    obtain ⟨g, rfl⟩ : ∃ g : G, g • P v = Q :=
      exists_smul_eq_of_under_eq (K := K) ((under v).trans (.symm (by simpa [T] using hQ)))
    have card_eq : Nat.card I = (g • P v).asIdeal.ramificationIdx (𝓞 K) := by
      rw [(P v).card_inertia K G, asIdeal_smul, Ideal.ramificationIdx_smul]
    let e : G ≃ G := (Equiv.mulRight (φ v ^ j)).trans (MulAut.conj g).toEquiv
    have acts_iff (τ : G) : ActsAsPow (e τ) n (g • P v) ↔ τ ∈ I :=
      actsAsPow_conj_iff.trans (hn ▸ ((hφ v).pow j).mul_iff_mem_inertia)
    calc ∑ σ with ActsAsPow σ n (g • P v), χ σ
      _ = ∑ τ with τ ∈ I, χ (τ * φ v ^ j) :=
          (Finset.sum_equiv e (by simp [acts_iff]) fun τ _ => (hχ _ g).symm).symm
      _ = ∑ τ : I, χ (τ * φ v ^ j) := Finset.sum_subtype _ (by simp) _
      _ = _ := by rw [← Fintype.card_mul_expect, Fintype.card_eq_nat_card, card_eq]
  calc ∑ σ, ∑ Q ∈ T with ActsAsPow σ n Q, χ σ * Q.logNorm
    _ = ∑ Q ∈ T, (∑ σ with ActsAsPow σ n Q, χ σ) * Q.logNorm := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm' (by simp [and_comm])
    _ = t * (∑ Q ∈ T, Q.asIdeal.ramificationIdx (𝓞 K) * Q.logNorm : ℝ) := by
      push_cast [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q hQ => by rw [over_group Q hQ, mul_assoc, mul_left_comm]
    _ = Nat.card G * (t * v.logNorm) := by
      push_cast [T, sum_ramificationIdx_mul_logNorm, IsGaloisGroup.card_eq_finrank G K L]
      ring

/-- For the trivial character the coefficients of `-L' / L` are von Mangoldt's function of `K`. -/
theorem artinVonMangoldt_one :
    artinVonMangoldt L (fun _ : G => 1) = fun n => (vonMangoldt K n : ℂ) := by
  classical
  choose P under using under_surjective (K := K) L
  choose φ hφ using fun v => exists_actsAsPow G (under v)
  simpa [weightedVonMangoldt_one] using
    artinVonMangoldt_eq_weightedVonMangoldt (χ := fun _ => 1) (fun _ _ => rfl) under hφ

/-- For `re s > 1` the L-function of the trivial character is Dedekind's zeta function of `K`. -/
theorem artinLSeries_one {s : ℂ} (hs : 1 < s.re) :
    artinLSeries L (fun _ : G => 1) s = dedekindZeta K s := by
  rw [artinLSeries, artinVonMangoldt_one K, dedekindZeta_eq_ofLogDeriv_vonMangoldt K hs]

open IsGaloisGroup in
variable (G) in
/-- **Artin L-functions are invariant under inflation.** Let `E / K` be a Galois subextension of
`L / K` with group `Γ`. A class function on `Γ` and its composite with the restriction from `G` have
the same L-function. -/
theorem artinLSeries_comp_restrictHom (E : Type*) [Field E] [NumberField E] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] {Γ : Type*} [Group Γ] [Fintype Γ] [MulSemiringAction Γ E]
    [IsGaloisGroup Γ K E] {χ : Γ → ℂ} (hχ : IsClassFun χ) :
    artinLSeries L (χ ∘ restrictHom G Γ K E L) = artinLSeries E χ := by
  -- Restriction maps Frobenius elements to Frobenius elements, and inertia onto inertia. So the
  -- means over the cosets of inertia are the same for both fields.
  classical
  refine congrArg ofLogDeriv ?_
  set r := restrictHom G Γ K E L
  choose P under using under_surjective (K := K) L
  choose φ hφ using fun v => exists_actsAsPow G (under v)
  rw [artinVonMangoldt_eq_weightedVonMangoldt (hχ.comp r) under hφ,
    artinVonMangoldt_eq_weightedVonMangoldt hχ (fun v => (P v).under_under.trans (under v))
      fun v => (hφ v).restrictHom K E Γ]
  congr! 3 with v j
  simpa using Subgroup.expect_comp_of_map_eq (map_restrictHom_inertia K L G E Γ (P v))
    (χ <| · * r (φ v) ^ j)

variable {K L}

/-- **Artin's Euler product.** Let `ρ` be a representation of the Galois group of `L / K`. For each
prime `v` of `K` let `Q v` be a prime above `v`, `σ v` a Frobenius element at `Q v`, and `A v` its
action on the subspace fixed by the inertia group of `Q v`. Then for `re s > 1` the L-function of
the character of `ρ` is the product over `v` of the inverses of `det (1 - N v ^ (-s) A v)`. -/
theorem hasProd_artinLSeries {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (Q : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 L))
    (under : ∀ v, (Q v).under (𝓞 K) = v) {σ : HeightOneSpectrum (𝓞 K) → G}
    (hσ : ∀ v, ActsAsPow (σ v) (Ideal.absNorm v.asIdeal) (Q v))
    {A : ∀ v, End ℂ (ρ.fixedSpace ((Q v).asIdeal.inertia G))}
    (hA : ∀ v x, (A v x : V) = ρ (σ v) x) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (LinearMap.det (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) • A v))⁻¹)
      (artinLSeries L ρ.character s) := by
  -- The mean of the character on the coset of `σ v ^ j` is the trace of `A v ^ j`, so the terms of
  -- the logarithmic series that belong to `v` add up to the logarithm of the local factor.
  classical
  have pow_apply (v) (j : ℕ) (x) : ((A v ^ j) x : V) = ρ (σ v ^ j) x := by
    simpa [pow_apply_eq_iterate] using Function.Semiconj.iterate_right (gb := ρ (σ v)) (hA v) j x
  have finite_order (v) : A v ^ Nat.card G = 1 := by
    ext x
    simp [pow_apply]
  let t (v) (j : ℕ) := LinearMap.trace ℂ _ (A v ^ j)
  have trace_eq (v j) : 𝔼 τ : (Q v).asIdeal.inertia G, ρ.character (τ * σ v ^ j) = t v j := by
    simpa [Representation.character] using Representation.expect_trace_mul _ (pow_apply v j)
  have bounded (v j) : ‖t v j‖ ≤ ‖ρ.character‖ := by
    grw [← trace_eq, RCLike.norm_expect_le (K := ℂ), norm_le_pi_norm, Fintype.expect_const]
  have local_factor (v : HeightOneSpectrum (𝓞 K)) :
      (LinearMap.det (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) • A v))⁻¹ =
        exp (∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j) :=
    End.inv_det_one_sub_smul_eq_exp (finite_order v) <|
      norm_natCast_cpow_neg_lt_one (HeightOneSpectrum.one_lt_absNorm v) (one_pos.trans hs)
  simp only [local_factor, artinLSeries, trace_eq,
    artinVonMangoldt_eq_weightedVonMangoldt ρ.char_conj under hσ]
  exact hasProd_ofLogDeriv_weightedVonMangoldt bounded hs

end NumberField


import Lib.ClassField.Reciprocity
import Lib.LFunction.Artin.Completed
import Lib.LFunction.Hecke.Continuation

/-!
# Artin L-functions of even linear characters

This file continues the Artin L-function of an even one-dimensional character to the plane. Here
`L / K` is a Galois extension of number fields with group `G`, and `ψ : G →* ℂˣ` is even, that is,
trivial on all complex conjugations (`IsEvenChar`). The completed L-function of `ψ` is entire
(`IsEvenChar.exists_differentiable_eq_completedArtinLSeries`), and its zeros are zeros of
completed Dedekind zeta functions (`IsEvenChar.mem_meromorphicSubgroup`).

The Artin symbol of `ψ` is the homomorphism on divisors (fractional ideals, written additively) that
sends an unramified prime to the value of `ψ` at its Frobenius elements. By the reciprocity law it
is a ray class character. It has the Euler factors of `ψ`, so Hecke's theorem gives the entire
function. The product of these functions for the powers of `ψ` is a completed Dedekind zeta
function, up to a power of its discriminant, so their zeros are among its zeros; no functional
equation for `L(s, ψ)` is used. The result is used in `Lib.LFunction.Artin.Brauer`.

Reference: Foote, Ginsberg, Murty, Heilbronn characters, 2015, §2 (L4); Artin 1927; Hecke, Über die
L-Funktionen und den Dirichletschen Primzahlsatz für einen beliebigen Zahlkörper, 1917.
-/

open Complex Finset IsDedekindDomain
open scoped BigOperators

namespace NumberField

variable {K : Type} (L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [Fintype G] [MulSemiringAction G L]

open Divisor

variable (K) in
/-- The primes of `K` at which the character `ψ` is ramified: those below a prime of `L` on whose
inertia group `ψ` is not trivial. -/
def ramifiedPrimes (ψ : G →* ℂˣ) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ P : HeightOneSpectrum (𝓞 L), P.under (𝓞 K) = 𝔭 ∧ ¬P.asIdeal.inertia G ≤ ψ.ker}

variable {L} {ψ : G →* ℂˣ}

section Symbol

variable [IsGaloisGroup G K L]

variable (K) in
/-- **Artin's reciprocity law.** Let `S` be the set of primes at which the even character `ψ` is
ramified. Then `ψ` has an Artin symbol outside `S` that is trivial on the divisors of the elements
congruent to one at `S`, modulo some `m ≠ 0` that the primes of `S` divide. -/
theorem IsEvenChar.isReciprocalOutside (even : IsEvenChar L ψ) :
    IsReciprocalOutside L (ramifiedPrimes K L ψ) ψ := by
  -- These primes divide the discriminant.
  let S := ramifiedPrimes K L ψ
  have subset : S ⊆ primesDividing K (discr L).natAbs := by
    rintro _ ⟨P, rfl, ramified⟩
    contrapose ramified with prime_to
    rw [inertia_eq_bot_of_not_dvd_discr K (mt Int.natCast_dvd.1 (by simpa using! prime_to))]
    exact bot_le
  obtain ⟨Φ, symbol, trivial⟩ : ∃ Φ, IsArtinSymbol L S ψ Φ ∧ supportedOn S ≤ Φ.ker :=
    exists_isArtinSymbol fun P off => of_not_not fun ramified => off ⟨P, rfl, ramified⟩
  have ne : (discr L).natAbs ≠ 0 := by simp [discr_ne_zero]
  obtain ⟨m, hm, dvd, law⟩ := exists_ray_le_ker L G ne subset
  have ray_le : ray S m ≤ Φ.ker := law symbol even trivial
  exact ⟨Φ, symbol, m, hm, fun _ mem => (subset mem).trans dvd, ray_le⟩

/-- Let `Φ` be an Artin symbol of `ψ` outside the ramified primes. Then the Artin L-function of
`ψ` is the Hecke L-function of `Φ` without Euler factors at the ramified primes. -/
theorem IsArtinSymbol.artinLSeries_eq {Φ}
    (symbol : IsArtinSymbol L (ramifiedPrimes K L ψ) ψ Φ) :
    artinLSeries L (ψ ·) = heckeLSeries (ramifiedPrimes K L ψ) Φ := by
  -- Above each `𝔭` choose a prime `P 𝔭`, one at which `ψ` is ramified if there is one. Compute the
  -- mean of `ψ` over the coset of inertia `I` of a power of Frobenius.
  classical
  set S := ramifiedPrimes K L ψ
  have above (𝔭) : ∃ P : HeightOneSpectrum (𝓞 L),
      P.under (𝓞 K) = 𝔭 ∧ (P.asIdeal.inertia G ≤ ψ.ker ↔ 𝔭 ∉ S) := by
    grind [under_surjective L 𝔭, ramifiedPrimes]
  choose P under le_iff using above
  choose φ hφ using fun 𝔭 => exists_actsAsPow G (under 𝔭)
  -- It is enough to compare the coefficients of `-L' / L`.
  refine congrArg LSeries.ofLogDeriv ?_
  rw [artinVonMangoldt_eq_weightedVonMangoldt ψ.isClassFun under hφ]
  refine funext fun n => sum_congr rfl fun ⟨𝔭, j, hj⟩ _ => congrArg (· * _) ?_
  -- The mean of `ψ` over `I` is `1` at the unramified primes, where `Φ 𝔭 = ψ (φ 𝔭)`, and `0` at the
  -- others.
  let I := (P 𝔭).asIdeal.inertia G
  have trivial_iff : ψ.comp I.subtype = 1 ↔ 𝔭 ∉ S := by
    simp [← le_iff, I, MonoidHom.ext_iff, IsConcreteLE.le_iff]
  have value (off : 𝔭 ∉ S) : Φ (.single 𝔭 1) = ψ (φ 𝔭) :=
    symbol (j := 1) off ⟨P 𝔭, under 𝔭, by simpa using hφ 𝔭⟩
  calc 𝔼 τ : I, (ψ (τ * φ 𝔭 ^ j) : ℂ)
    _ = (𝔼 τ : I, (ψ.comp I.subtype τ : ℂ)) * ψ (φ 𝔭) ^ j := by simp [expect_mul]
    _ = (if 𝔭 ∉ S then 1 else 0) * ψ (φ 𝔭) ^ j := by
        simp only [MonoidHom.expect_coe_units, trivial_iff]
    _ = _ := by by_cases mem : 𝔭 ∈ S <;> simp [divisorChar_single, mem, value, hj.ne']

end Symbol

variable [FaithfulSMul G L] (even : IsEvenChar L ψ)
include even

/-- The completed L-function of an even character continues to an entire function. -/
theorem IsEvenChar.exists_differentiable_eq_completedArtinLSeries :
    ∃ Ξ, Differentiable ℂ Ξ ∧ ∀ s : ℂ, 1 < s.re → Ξ s = completedArtinLSeries L (ψ ·) s := by
  -- Divide Hecke's entire functions by the power `e` of the discriminant in their Gamma factor.
  let K := FixedPoints.subfield G L
  let e := sqrtDiscrPow K
  obtain rfl | hψ := eq_or_ne ψ 1
  · exact ⟨dedekindXi K / e, by fun_prop (disch := simp [e]),
      fun s hs => (completedArtinLSeries_one K L G hs).symm⟩
  -- By reciprocity the symbol `Φ` is a ray class character. It is not a symbol of `1`.
  have law : IsReciprocalOutside L (ramifiedPrimes K L ψ) ψ := even.isReciprocalOutside K
  have ⟨Φ, symbol, ray⟩ := law
  have nontrivial : ¬ supportedOn (ramifiedPrimes K L ψ)ᶜ ≤ Φ.ker := fun trivial =>
    hψ <| symbol.unique law.finite fun _ _ j off _ => trivial (single_mem_supportedOn off j)
  obtain ⟨Ξ, entire, hecke⟩ := exists_entire_completed_LSeries ray nontrivial
  refine ⟨Ξ / e, by fun_prop (disch := simp [e]), fun s hs => ?_⟩
  calc Ξ s / e s = dedekindGammaFactor K s * artinLSeries L (ψ ·) s / e s := by
        rw [hecke s hs, symbol.artinLSeries_eq]
    _ = _ := by simp [e, even.completedArtinLSeries_eq K, ψ.expect_coe_units, hψ]

/-- An even character lies in `meromorphicSubgroup`: its completed L-function is entire, and its
zeros are zeros of completed Dedekind zeta functions. -/
theorem IsEvenChar.mem_meromorphicSubgroup :
    (fun σ => (ψ σ : ℂ)) ∈ meromorphicSubgroup L G := by
  -- The powers of `ψ` are even and add up to a permutation character. So the product of their
  -- entire functions `Ξ j` is a completed zeta function over a power of its discriminant.
  classical
  let χ (j : ℕ) (σ : G) : ℂ := (ψ ^ (j + 1)) σ
  have powers (j : ℕ) : IsEvenChar L (ψ ^ (j + 1)) := fun w σ fixes => by
    simp [ψ.mem_ker.1 (even w fixes)]
  choose Ξ entire eq using fun j => (powers j).exists_differentiable_eq_completedArtinLSeries
  let I := range ψ.ker.index
  have permutation : ψ.ker.inducedClassFun 1 = ∑ j ∈ I, χ j := by
    simpa only [one_mul] using! (MonoidHom.sum_mul_pow_eq_inducedClassFun 1 ψ).symm
  have zeta (s : ℂ) (hs : 1 < s.re) :
      ∏ j ∈ I, Ξ j s = completedArtinLSeries L (ψ.ker.inducedClassFun 1) s := by
    simp only [permutation, completedArtinLSeries_sum L I χ hs, eq _ s hs, χ]
  have ne : ∀ ρ ∉ dedekindZeros, ∏ j ∈ I, Ξ j ρ ≠ 0 :=
    (mem_meromorphicSubgroup_iff (by fun_prop) zeta).1
      (inducedClassFun_one_mem_meromorphicSubgroup L ψ.ker)
  -- So no factor has any other zero. The factor `Ξ 0` belongs to `ψ`.
  have mem : 0 ∈ I := mem_range.2 ψ.ker.index_ne_zero_of_finite.bot_lt
  exact (mem_meromorphicSubgroup_iff (entire 0) (by simpa [χ] using eq 0)).2
    fun ρ off => prod_ne_zero_iff.1 (ne ρ off) 0 mem

end NumberField

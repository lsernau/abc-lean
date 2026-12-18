import Lib.LFunction.Hecke.GammaFactor
import Lib.LFunction.Hecke.Theta
import Lib.NumberField.Approximation.Strong

/-!
# Analytic continuation of the L-functions of even Hecke characters of finite order

This file proves Hecke's theorem that the L-function (`heckeLSeries`) of a nonprincipal even ray
class character of a number field `K`, multiplied by the Gamma factor of `ζ_K`, is entire
(`exists_entire_completed_LSeries`). Here `S` is a set of primes dividing some `m ≠ 0`, and the
character `χ` of the divisors is trivial on `ray S m`, the principal divisors of the elements that
are congruent to one, meaning units `≡ 1` modulo `m` at the primes of `S` (`IsRayClassChar`). There
are no sign conditions, so `χ` is even at all real places. The result is used in
`Lib.ClassField.ArtinMap` and `Lib.LFunction.Artin.Linear`.

Let `e E` be the effectivity of an Arakelov divisor `E`: the Gaussian at the point `1` of its
lattice, or zero if `1` is not in it (`effectivity`). For `re s > 1` the completed
L-function is the integral of `χ E * e E * covolume ^ s` over
all `E`, with `χ` extended by zero to the divisors not prime to `S` (`divisorChar`). Take `P` of
degree zero and prime to `S` with `χ P ≠ 1`. With `χ (P + E) (e E - e (P + E))` in place of
`χ E * e E` the integral is multiplied by `χ P - 1`. Sum this difference over each Arakelov class
(`thetaDifference`). As `χ` is trivial on the elements congruent to one, the sum is a finite
combination of differences of sums of a Gaussian over cosets of lattices of equal covolume. In
Poisson summation the constant terms, which would give poles, cancel, and so the integral converges
for all `s`.

Reference: Hecke, Über die L-Funktionen und den Dirichletschen Primzahlsatz für einen beliebigen
Zahlkörper, 1917; Lang, Algebraic Number Theory, 1994, XIII-XIV; cf. Foote, Ginsberg, Murty,
Heilbronn characters, 2015, §2 (L4).
-/

open Complex IsDedekindDomain LSeries MeasureTheory Module
open scoped Classical

/-- The kernel of a character of an additive group: the subgroup on which its value is one. -/
def AddChar.ker {A M : Type*} [AddGroup A] [Monoid M] (χ : AddChar A M) : AddSubgroup A :=
  χ.toAddMonoidHom.ker

@[simp] theorem AddChar.mem_ker {A M : Type*} [AddGroup A] [Monoid M] (χ : AddChar A M) {a : A} :
    a ∈ χ.ker ↔ χ a = 1 := .rfl

-- Let `simp` compute with characters of divisors as it does with homomorphisms.
scoped[NumberField.Divisor] attribute [simp] AddChar.map_add_eq_mul AddChar.map_sub_eq_div
  AddChar.map_nsmul_eq_pow AddChar.div_apply'

namespace NumberField

open ArakelovClassGroup Divisor InfinitePlace

variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  (χ : AddChar (Divisor K) ℂˣ) {a b : Divisor K}

/-! ### Ray class characters -/

/-- `χ` is an even ray class character outside `S`: it is trivial on the divisors of the elements
congruent to one at `S`, modulo some `m ≠ 0` that the primes of `S` divide. -/
def IsRayClassChar : Prop := ∃ m ≠ 0, S ⊆ primesDividing K m ∧ ray S m ≤ χ.ker

/-- The character `χ` on the divisors prime to `S`, extended by zero to the other divisors, as one
extends a Dirichlet character by zero. Its values on the effective divisors are the coefficients of
the Hecke L-series. -/
noncomputable def divisorChar (a : Divisor K) : ℂ := if a ∈ supportedOn Sᶜ then χ a else 0

/-- The Hecke L-function of `χ` for `re s > 1`, with no Euler factors at the primes of `S`: the
exponential of `∑ χ(v) ^ j / (j N v ^ (j s))` over the primes `v ∉ S` and `j ≥ 1`. -/
noncomputable abbrev heckeLSeries : ℂ → ℂ :=
  ofLogDeriv (weightedVonMangoldt fun v (j : ℕ) => divisorChar S χ (.single v 1) ^ j)

variable {S χ}

omit [NumberField K] in
theorem divisorChar_single (v : HeightOneSpectrum (𝓞 K)) [Decidable (v ∈ S)] :
    divisorChar S χ (.single v 1) = if v ∈ S then 0 else (χ (.single v 1) : ℂ) := by
  simp [divisorChar, mem_supportedOn, Finsupp.single_apply, @imp_not_comm (_ ∈ S)]

omit [NumberField K] in
/-- The character extended by zero is multiplicative on the effective divisors. -/
theorem divisorChar_add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    divisorChar S χ (a + b) = divisorChar S χ a * divisorChar S χ b := by
  simp [divisorChar, mem_supportedOn, add_eq_zero_iff_of_nonneg (ha _) (hb _), forall_and,
    ← ite_and, and_comm]

omit [NumberField K] in
/-- Adding a divisor `a` prime to `S` multiplies the character extended by zero by `χ a`. -/
theorem divisorChar_add_left (ha : a ∈ supportedOn Sᶜ) (b : Divisor K) :
    divisorChar S χ (a + b) = χ a * divisorChar S χ b := by
  simp [divisorChar, add_mem_cancel_left ha]

variable (S χ) in
/-- The difference of two theta series weighted by `χ`: those of an Arakelov class `D` and of its
translate by an Arakelov divisor `P`. The theta series of `D` is the sum of the Gaussians
`effectivity E` over the members `E` of `D`, each counted once for each root of unity; here the
terms of `E` and of `P + E` both get the weight `χ (P + E)`, extended by zero. Let `χ` be a ray
class character, and let `P` have degree zero and a finite part prime to `S`. Then the two lattices
have the same covolume, so the difference has no constant term in Poisson's formula, and its
integral transform has no poles. -/
noncomputable def thetaDifference (P : ArakelovDivisor K) : ArakelovClassGroup K → ℂ :=
  (ArakelovDivisor.principal K).periodize fun E =>
    divisorChar S χ (P + E).1 * (effectivity E - effectivity (P + E))

variable (hχ : IsRayClassChar S χ)
include hχ

/-- A ray class character, extended by zero, has absolute value at most `1`. -/
theorem norm_divisorChar_le (a : Divisor K) : ‖divisorChar S χ a‖ ≤ 1 := by
  -- The nonzero values are roots of unity, since the ray class group has a finite exponent.
  obtain ⟨m, hm, -, ray_le⟩ := hχ
  by_cases prime_to : a ∈ supportedOn Sᶜ
  · obtain ⟨e, ⟨pos, -⟩, kills⟩ := exists_nsmul_mem_sup_ray (S := S) hm
    have mem : e • a ∈ ray S m := mem_ray_of_mem_sup (kills a) (nsmul_mem prime_to e)
    have root : divisorChar S χ a ^ e = 1 := by
      simpa [divisorChar, prime_to, Units.ext_iff] using ray_le mem
    exact (Complex.norm_eq_one_of_pow_eq_one root (by omega)).le
  · simp [divisorChar, prime_to]

/-! ### Hecke's theorem -/

omit hχ in
/-- **Chinese remainder theorem.** There is a divisor `𝔪` with the following property. For a divisor
`a` prime to `S`, the sections of `a` (the elements with poles bounded by `a`) that are congruent to
one modulo the number `m` at `S` form a coset `z + sections (a - 𝔪)`. -/
theorem chinese_remainder_sections {m : ℕ} (hm : m ≠ 0) :
    ∃ 𝔪 : Divisor K, ∀ a ∈ supportedOn Sᶜ, ∃ z, ∀ x, x - z ∈ sections (a - 𝔪) ↔
      (∀ v ∈ S, v.valuation K (x - 1) ≤ v.valuation K m) ∧ x ∈ sections a := by
  -- Let `𝔪` be the part at `S` of the divisor of `m`. Take `z` near the centres `α v`, which are
  -- one at `S` and zero at the other primes.
  let μ : Kˣ := .mk0 m (mod_cast hm)
  let 𝔪 := (principal K (.ofMul μ)).filter (· ∈ S)
  refine ⟨𝔪, fun a prime_to => ?_⟩
  let α (v) : K := if v ∈ S then 1 else 0
  obtain ⟨z, near⟩ := HeightOneSpectrum.exists_valuation_sub_le (a - 𝔪).hasFiniteSupport (a := α)
    (.of_forall fun v => by by_cases mem : v ∈ S <;> simp [α, mem])
  -- Compare the conditions at each prime `v`, where a disc about zero is a group.
  simp only [mem_sections, ← forall_and]
  refine ⟨z, fun x => forall_congr' fun v => ?_⟩
  let w := v.valuation K
  let disc := w.leAddSubgroup (.exp ((a - 𝔪) v))
  have integral (le : w (x - 1) ≤ w m) : w x ≤ 1 := by
    simpa using w.map_add_le (le.trans (v.valuation_le_one m)) w.map_one.le
  calc x - z ∈ disc ↔ x - z + (z - α v) ∈ disc := (add_mem_cancel_right (near v)).symm
    _ ↔ (v ∈ S → w (x - 1) ≤ w m) ∧ w x ≤ .exp (a v) := by
        by_cases mem : v ∈ S
        · -- The disc has the radius of `m`, and its points `x` are integral.
          simpa [disc, w, α, 𝔪, μ, mem, mem_supportedOn.1 prime_to v, hm,
            ← v.valuation_eq_exp_neg_ord] using integral
        · simp [disc, w, α, 𝔪, mem]

/-- **Hecke's integral formula** for a ray class character. Let `P` have degree zero and a finite
part prime to `S`. For `re s > 1` the product of `thetaDifference` and `covolume ^ s` is integrable,
and its integral is `χ P - 1` times the completed L-function. -/
theorem integral_thetaDifference_mul_exp {P : ArakelovDivisor K} (hP : P.1 ∈ supportedOn Sᶜ)
    (degree_eq : degree (K := K) P = 0) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => thetaDifference S χ P D * exp (s * D.logCovolume)) (haar K) ∧
      ∫ D, thetaDifference S χ P D * exp (s * D.logCovolume) ∂haar K =
        (χ P.1 - 1) * (dedekindGammaFactor K s * heckeLSeries S χ s) := by
  -- The integral of `g` over the Arakelov divisors is the completed L-function.
  let g (E : ArakelovDivisor K) :=
    divisorChar S χ E.1 * effectivity E * exp (s * logCovolume (K := K) E)
  obtain ⟨integrable, eq⟩ : Integrable g (ArakelovDivisor.haar K) ∧
      ∫ E, g E ∂ArakelovDivisor.haar K = dedekindGammaFactor K s * heckeLSeries S χ s :=
    integral_effectivity_mul_exp (one_pos.trans hs) <| hasSum_ofLogDeriv_weightedVonMangoldt
      (norm_divisorChar_le hχ) (by simp [divisorChar]) divisorChar_add hs
  -- The integrand is the periodisation of `χ P * g E - g (P + E)`, so Weil's formula applies.
  have periodic : (fun D => thetaDifference S χ P D * exp (s * D.logCovolume)) =
      (ArakelovDivisor.principal K).periodize fun E => χ P.1 * g E - g (P + E) := by
    refine ((ArakelovDivisor.principal K).periodize_mul _ (exp <| s * logCovolume ·)).symm.trans ?_
    simp [g, divisorChar_add_left hP, logCovolume, degree_eq, sub_mul, mul_sub, mul_assoc]
  have scaled := integrable.const_mul (χ P.1)
  have shifted := integrable.comp_add_left P
  rw [periodic, ← eq]
  convert integral_periodize (by fun_prop) (scaled.sub' shifted) using 2
  rw [integral_sub scaled shifted, integral_const_mul, integral_add_left_eq_self g, sub_one_mul]

/-- **The constant terms cancel.** Let `χ` be a ray class character, and let `P` have degree zero
and a finite part prime to `S`. Then the difference of theta series `thetaDifference` at an Arakelov
class `D` is at most a constant times `dualTheta (M + D) + dualTheta (M' + D)`, for all `D` and two
classes `M` and `M'` that do not depend on `D`. As `dualTheta` is the dual side of Poisson's formula
without its constant term, the inverse covolume does not occur in the bound. -/
theorem exists_isBigO_thetaDifference {P : ArakelovDivisor K} (hP : P.1 ∈ supportedOn Sᶜ)
    (degree_eq : degree (K := K) P = 0) : ∃ M M',
    thetaDifference S χ P =O[⊤] fun D => dualTheta (M + D) + dualTheta (M' + D) := by
  -- For `E` prime to `S` the sections `x ≡ 1` form a coset of the lattice `M + E`, where `-M` is
  -- the part of `m` at `S`. By Poisson summation the sum of the Gaussian `g E` over it is close to
  -- the inverse `V E` of the covolume.
  have ⟨m, hm, subset, ray_le⟩ := hχ
  obtain ⟨𝔪, cosets⟩ := chinese_remainder_sections (S := S) hm
  let M : ArakelovDivisor K := (-𝔪, 0)
  let V (D) := Real.exp (-logCovolume (K := K) (M + D))
  let g (E : ArakelovDivisor K) (x : K) :=
    if (∀ v ∈ S, v.valuation K (x - 1) ≤ v.valuation K m) ∧ x ∈ sections E.1 then
      minkowskiGaussian E.2 x else 0
  have poisson (E : ArakelovDivisor K) (prime_to : E.1 ∈ supportedOn Sᶜ) :
      ∃ T : ℝ, HasSum (g E) T ∧ |T - V E| ≤ dualTheta (K := K) (M + E) := by
    obtain ⟨z, mem_iff⟩ := cosets E.1 prime_to
    simpa only [M, Prod.fst_add, Prod.snd_add, zero_add, neg_add_eq_sub, mem_iff] using!
      poisson_summation_gaussian_coset_le (M + E) z
  -- The units at `S`, the `x` with `p x ∈ B`, form finitely many classes modulo `m`, so it suffices
  -- to bound one orbit.
  let p := ArakelovDivisor.principal K
  let B := (supportedOn Sᶜ).comap (AddMonoidHom.fst (Divisor K) (InfinitePlace K → ℝ))
  have finite : (congruentOne S m).relIndex (B.comap p) ≠ 0 := by
    rw [show B.comap p = (Sᶜ.unit K).toAddSubgroup from comap_principal_supportedOn]
    exact Nat.one_le_iff_ne_zero.1 (relIndex_congruentOne_unit_mem_Icc hm).1
  refine ⟨M, M + P, p.isBigO_periodize finite (fun E off => ?_) fun E prime_to => ?_⟩
  · -- The weight vanishes unless `E` is prime to `S`.
    exact mul_eq_zero_of_left (ite_eq_right (mt (add_mem_cancel_left hP).1 off)) _
  -- For `E` prime to `S`, the sum over the orbit of the `x ≡ 1` is the weight times `T - T'`, where
  -- `T` and `T'` are the sums over the cosets for `E` and `P + E`. We prove this, and then bound
  -- it.
  obtain ⟨T, left, close⟩ := poisson E prime_to
  obtain ⟨T', right, close'⟩ := poisson (P + E) (add_mem hP prime_to)
  refine ⟨divisorChar S χ (P + E).1 * (T - T' : ℝ), ?_, ?_⟩
  · -- The terms of the origin cancel, and the weight is constant on the orbit.
    have nonzero : HasSum (fun x => if x ∈ congruentOne S m then
        effectivity (p x + E) - effectivity (p x + (P + E)) else 0) (T - T') := by
      simpa [g, p, effectivity_principal_add, ← mem_congruentOne subset, ite_and, ite_sub_ite]
        using (left.sub right).units
    refine ((hasSum_ofReal.2 nonzero).mul_left _).congr_fun fun x => ?_
    by_cases near : x ∈ congruentOne S m
    · have mem : (p x).1 ∈ ray S m := ⟨x, near, rfl⟩
      simp [near, add_left_comm P, divisorChar_add_left (ray_le_supportedOn mem),
        χ.mem_ker.1 (ray_le mem)]
    · simp [near]
  · -- The two lattices have the same covolume, so the constant terms cancel.
    have same : V (P + E) = V E := by simp [V, logCovolume, degree_eq]
    calc _ ≤ |T - T'| := by
          grw [norm_mul, norm_divisorChar_le hχ, one_mul, norm_real, Real.norm_eq_abs]
      _ = |T - V E - (T' - V (P + E))| := by simp [same]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add close (by simpa [add_assoc] using close'))

/-- **Hecke's theorem.** Let `χ` be an even ray class character that is nontrivial on the divisors
prime to `S`. Then the product of its L-function and the Gamma factor of `ζ_K` continues from
`re s > 1` to an entire function. -/
theorem exists_entire_completed_LSeries (nontrivial : ¬ supportedOn Sᶜ ≤ χ.ker) :
    ∃ Ξ, Differentiable ℂ Ξ ∧
      ∀ s : ℂ, 1 < s.re → Ξ s = dedekindGammaFactor K s * heckeLSeries S χ s := by
  -- Take `P` of degree zero with `χ P ≠ 1`. For `re s > 1` the integral of `ψ * covolume ^ s` is a
  -- nonzero multiple of the completed series.
  obtain ⟨a, ha, ne : χ a ≠ 1⟩ := IsConcreteLE.not_le_iff_exists.1 nontrivial
  obtain ⟨P, rfl, degree_eq⟩ := exists_degree_mk_eq a 0
  let ψ := thetaDifference S χ P
  have right (s : ℂ) (hs : 1 < s.re) := integral_thetaDifference_mul_exp hχ ha degree_eq hs
  -- For `re s < 0` it converges like the integral of the theta series of the dual lattices.
  have left (s : ℂ) (hs : 1 < s.re) :
      Integrable (fun D => ψ D * exp ((1 - s) * D.logCovolume)) (haar K) := by
    obtain ⟨M, M', cancel : ψ =O[⊤] fun D => dualTheta (M + D) + dualTheta (M' + D)⟩ :=
      exists_isBigO_thetaDifference hχ ha degree_eq
    have measurable : AEStronglyMeasurable ψ (haar K) :=
      aestronglyMeasurable_of_mul_exp measurable_logCovolume (right s hs).1
    -- Multiply the bound by the power of the covolume; the new bound is a sum of two dual
    -- integrands.
    refine ((isBigO_ofReal_right.2 cancel).mul (Asymptotics.isBigO_refl ..)).integrable
      (by fun_prop) ?_
    simpa [add_mul] using!
      (integrable_dualTheta_mul_exp M hs).add (integrable_dualTheta_mul_exp M' hs)
  replace ne : (χ P.1 : ℂ) - 1 ≠ 0 := by simpa [sub_eq_zero] using ne
  refine ⟨fun s => (∫ D, ψ D * exp (s * D.logCovolume) ∂haar K) / (χ P.1 - 1),
    .div_const ?entire _, fun s hs => ?formula⟩
  case entire =>
    exact differentiable_integral_mul_exp measurable_logCovolume (fun s hs => (right s hs).1) left
  case formula => simp only [ψ, (right s hs).2, mul_div_cancel_left₀ _ ne]

end NumberField

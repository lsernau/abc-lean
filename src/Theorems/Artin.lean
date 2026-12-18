import Lib.LFunction.Artin.EulerFactor
import New.Zeta.Artin.Dedekind
import New.Zeta.Artin.Holomorphy

/-!
# The conjectures of Artin, Dedekind and Brauer

The L-function of a nontrivial irreducible complex representation of `Gal(L/K)`, for `L / K` a
Galois extension of number fields, is entire, and all Artin L-functions satisfy the Riemann
hypothesis. For number fields `k ⊆ K` the quotient `ζ_K / ζ_k` is entire, and for any two number
fields `K` and `M` so is `ζ_{KM} ζ_{K ∩ M} / (ζ_K ζ_M)`. The functions are given for `Re s > 1`
by Euler products or Dirichlet series, and the statements say that they extend to entire functions.
The Euler factors are defined in `Definitions.NumberField.ArtinLFunction`; the proofs are in
`New.Zeta.Artin.Holomorphy` and `New.Zeta.Artin.Dedekind`.
-/

open IsDedekindDomain Module NumberField

namespace Theorems

/-- **Artin's conjecture on L-functions** (1923). Let `ρ` be a nontrivial irreducible complex
representation of `Gal(L/K)`, and `P v z = det (1 - z Frob_v)` its Euler factor at the prime `v` of
`K`, taken on the vectors fixed by inertia. For `Re s > 1` the Euler product
`∏ (P v (N v ^ (-s)))⁻¹` converges, and it extends to an entire function. Here `N v` is the
absolute norm, and `ρ ≠ 1` says that some `ρ g` is not the identity. -/
theorem artin_holomorphy {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) [ρ.IsIrreducible] (nontrivial : ρ ≠ 1)
    {P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ} (euler : ∀ v, ρ.IsArtinEulerFactor v (P v)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v ↦ (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) := by
  -- The invariants are a subrepresentation other than `V`, so they are zero.
  let U : Subrepresentation ρ := ⟨ρ.invariants, fun g x hx ↦ by rwa [hx g]⟩
  have no_invariants : ρ.invariants = ⊥ := by
    refine congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top U).resolve_right fun eq ↦ ?_)
    have eq_top : ρ.invariants = ⊤ := congrArg Subrepresentation.toSubmodule eq
    exact nontrivial (MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ eq_top.ge trivial g)
  obtain ⟨f, entire, -, eq⟩ := exists_differentiable_eq_pow_mul_artinLSeries ρ
  rw [no_invariants, finrank_bot] at eq
  refine ⟨f, entire, fun s hs ↦ ?_⟩
  simpa [eq s hs] using ρ.hasProd_artinLSeries_of_isArtinEulerFactor euler hs

/-- **Artin's conjecture with the Riemann hypothesis.** Let `ρ` be any complex representation of
`Gal(L/K)` of finite dimension, `r` the dimension of its invariants, and `L(s, ρ)` the Euler
product of `artin_holomorphy`. Then `(s - 1) ^ r L(s, ρ)` extends to an entire function `f` whose
zeros with positive real part have real part `1 / 2`. In particular `f 1 ≠ 0`, so the pole at
`s = 1` has order exactly `r`. Nothing is claimed on zeros with `Re s ≤ 0` or on the functional
equation. -/
theorem artin_holomorphy_riemannHypothesis {K L V : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    {P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ} (euler : ∀ v, ρ.IsArtinEulerFactor v (P v)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v ↦ (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ finrank ℂ ρ.invariants)) ∧
      ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2 := by
  obtain ⟨f, entire, critical, eq⟩ := exists_differentiable_eq_pow_mul_artinLSeries ρ
  refine ⟨f, entire, fun s hs ↦ ?_, critical⟩
  rw [eq s hs, mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.sub_one_ne_zero_of_one_lt_re hs))]
  exact ρ.hasProd_artinLSeries_of_isArtinEulerFactor euler hs

/-- Every representation has an Euler factor at every prime, so the two theorems above apply. -/
theorem exists_isArtinEulerFactor {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ P : ℂ → ℂ, ρ.IsArtinEulerFactor v P :=
  ρ.exists_isArtinEulerFactor v

/-- **Dedekind's conjecture.** For an extension `K / k` of number fields, not assumed Galois, the
quotient `ζ_K / ζ_k` extends to an entire function. For Galois extensions this is the theorem of
Aramata (1933) and Brauer (1947). The denominator has no zero with `Re s > 1`. -/
theorem dedekind_conjecture (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = dedekindZeta K s / dedekindZeta k s := by
  obtain ⟨g, entire, eq⟩ := exists_differentiable_mul_dedekindZeta_eq k K
  exact ⟨g, entire, fun s hs ↦ eq_div_of_mul_eq (dedekindZeta_ne_zero k hs) (eq s hs)⟩

/-- **Brauer's problem.** For number fields `K` and `M` inside a common field such as `ℂ`, the
quotient `ζ_{KM} ζ_{K ∩ M} / (ζ_K ζ_M)` extends to an entire function. Brauer (1973) proved this
when `K` and `M` are normal over `K ∩ M`. The compositum `K ⊔ M` and the intersection `K ⊓ M` are
always number fields, so the last two hypotheses always hold. The denominator has no zero with
`Re s > 1`. -/
theorem brauer_conjecture {Ω : Type} [Field Ω] [CharZero Ω] (K M : IntermediateField ℚ Ω)
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s /
        (dedekindZeta K s * dedekindZeta M s) := by
  obtain ⟨g, entire, eq⟩ := exists_differentiable_mul_dedekindZeta_eq_sup_mul_inf K M
  refine ⟨g, entire, fun s hs ↦ eq_div_of_mul_eq ?_ (eq s hs)⟩
  exact mul_ne_zero (dedekindZeta_ne_zero K hs) (dedekindZeta_ne_zero M hs)

end Theorems

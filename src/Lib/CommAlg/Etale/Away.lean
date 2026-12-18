import Lib.CommAlg.Complete.Lifting
import Lib.CommAlg.Affine.JacobianCriterion
import Lib.CommAlg.Etale.Coordinates
import Lib.Polynomial.Derivative.Jacobian
import Lib.CommAlg.IntegralExtension.Basic
import Lib.CommAlg.Smooth.Normal
import Lib.CommAlg.Etale.UnramifiedNormal
import Lib.Derivation.Generators
import Lib.Valuation.IntegralClosure.HeightOne

/-!
# Étale coordinates on a domain

This file treats étale coordinates `t i` on a `W`-algebra `A` (`Algebra.IsEtaleCoordinates`). If
they are finite in number and `W` is unramified over `ℤ`, the `d t i` generate `Ω[S⁄ℤ]` for each
unramified `A`-algebra `S` (`IsEtaleCoordinates.span_eq_top`). A prime element `π` of `W` divides
each function that vanishes at all points above the generic point of the fibre `π = 0` of the affine
space over `W` (`IsEtaleCoordinates.dvd`). On a finitely generated domain `A` over a normal
Noetherian domain `W`, such coordinates are recognised by the Jacobian criterion
(`Algebra.isEtaleCoordinates_of_forall_isMaximal`). The main use is for the charts of the integral
models in `Lib.Hermitian.IntegralModel`. The file opens by showing that rings of fractions are
formally étale.

Reference: Stacks Project, tag 0GSC (Lemma 15.107.2), for the Jacobian criterion over a normal base.
-/

open MvPolynomial

/-- A ring that consists of fractions `a / w` over a subring `A` is the localisation of `A` at the
elements that become units. -/
theorem IsLocalization.of_fractions {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (injective : Function.Injective (algebraMap A R))
    (fraction : ∀ f, ∃ a w, IsUnit (algebraMap A R w) ∧ f * algebraMap A R w = algebraMap A R a) :
    IsLocalization ((IsUnit.submonoid R).comap (algebraMap A R)) R where
  map_units w := w.2
  surj f := have ⟨a, w, unit, eq⟩ := fraction f
    ⟨(a, ⟨w, unit⟩), eq⟩
  exists_of_eq eq := ⟨1, congrArg _ (injective eq)⟩

/-- So it is formally étale over the subring. -/
theorem RingHom.FormallyEtale.of_fractions {A R : Type} [CommRing A] [CommRing R] {φ : A →+* R}
    (injective : Function.Injective φ) (fraction : ∀ f, ∃ a w, IsUnit (φ w) ∧ f * φ w = φ a) :
    φ.FormallyEtale :=
  letI := φ.toAlgebra
  have := IsLocalization.of_fractions injective fraction
  RingHom.formallyEtale_algebraMap.2 (.of_isLocalization ((IsUnit.submonoid R).comap φ))

namespace Algebra

open KaehlerDifferential

variable {W A ι : Type} [CommRing W] [CommRing A] [Algebra W A] {t : ι → A}

/-- Let finitely many `t i` be étale coordinates on `A` over a ring `W` that is formally unramified
over `ℤ`. If `g : A → S` is formally unramified, the `d g(t i)` span `Ω[S⁄ℤ]` over `S`. -/
theorem IsEtaleCoordinates.span_eq_top [Fintype ι] [FormallyUnramified ℤ W]
    (etale : IsEtaleCoordinates W t) {S : Type} [CommRing S] {g : A →+* S}
    (unramified : g.FormallyUnramified) :
    Submodule.span S (.range fun i ↦ D ℤ S (g (t i))) = ⊤ := by
  -- The span `N` contains the differentials of polynomials, and `S` is unramified over these.
  let R := MvPolynomial ι W
  let φ : R →+* S := g.comp (aeval t).toRingHom
  have : φ.FormallyUnramified := etale.formallyUnramified.comp unramified
  algebraize [φ]
  let N := Submodule.span S (.range fun i ↦ D ℤ S (g (t i)))
  have polynomials (P : R) : D ℤ S (g (aeval t P)) ∈ N := by
    rw [Derivation.map_map_aeval]
    exact sum_mem fun i _ ↦ N.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  exact eq_top_of_forall_D_mem <|
    (D ℤ S).map_mem_of_formallyUnramified R (.id S) (fun _ _ ↦ N.smul_mem _) polynomials

/-- Let `S` be étale over `R`, and let `P` be a prime of `R`. An element that lies in all primes of
`S` over `P` lies in `P S`. -/
theorem Etale.mem_map_of_forall_under_eq {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Etale R S] (P : Ideal R) [P.IsPrime] {a : S}
    (mem : ∀ 𝔭 : Ideal S, 𝔭.IsPrime → 𝔭.under R = P → a ∈ 𝔭) : a ∈ P.map (algebraMap R S) := by
  -- The element lies in all primes of the fibre `κ(P) ⊗ S`, which is reduced.
  have := FormallyUnramified.isReduced_of_field P.ResidueField (P.Fiber S)
  have zero : (1 ⊗ₜ a : P.Fiber S) = 0 := IsReduced.eq_zero _ <| nilpotent_iff_mem_prime.2
    fun Q _ ↦ mem (Q.comap TensorProduct.includeRight) inferInstance (Ideal.over_def _ P).symm
  -- By flatness `(R / P) ⊗ S`, which is `S / P S`, embeds in the fibre.
  replace zero : (1 : R ⧸ P) ⊗ₜ[R] a = 0 := Module.Flat.rTensor_preserves_injective_linearMap
    (IsScalarTower.toAlgHom R _ P.ResidueField).toLinearMap (IsFractionRing.injective ..) (by simpa)
  exact (Ideal.smul_top_eq_map P).le ((LinearMap.ker_tensorProductMk S).le zero)

/-- **Divisibility on an étale chart is tested at generic points of the fibre.** Let the `t i` be
étale coordinates on `A` over `W`, and let `π` be a prime element of `W`. It divides `a` if `a` lies
in each prime of `A` that contains a polynomial in the `t i` just if `π` divides it. -/
theorem IsEtaleCoordinates.dvd (etale : IsEtaleCoordinates W t) {π : W} (prime : Prime π) {a : A}
    (mem : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → (∀ P : MvPolynomial ι W, aeval t P ∈ 𝔭 ↔ C π ∣ P) → a ∈ 𝔭) :
    algebraMap W A π ∣ a := by
  -- The ring is étale over the polynomial ring `R`, in which `π` is prime.
  let R := MvPolynomial ι W
  algebraize [(aeval (R := W) t).toRingHom]
  have : Etale R A := etale
  have prime' : Prime (C π : R) := (prime_C_iff ι).2 prime
  have := (Ideal.span_singleton_prime prime'.ne_zero).2 prime'
  have dvd : a ∈ (Ideal.span {C π}).map (algebraMap R A) :=
    Etale.mem_map_of_forall_under_eq _ fun 𝔭 prime under ↦ mem 𝔭 prime
      fun P ↦ by rw [← Ideal.mem_span_singleton, ← under]; rfl
  simpa [Ideal.map_span, Ideal.mem_span_singleton, RingHom.algebraMap_toAlgebra] using dvd

/-- **The Jacobian criterion**, one direction, with tangent vectors. Let `A` be a domain of finite
type over a normal Noetherian domain `W`, and let finitely many `t i` be algebraically independent
over `W`. Suppose that at each closed point zero is the only tangent vector that vanishes on all the
`t i`. Then the `t i` are étale coordinates. -/
theorem isEtaleCoordinates_of_forall_isMaximal [IsDomain W] [IsIntegrallyClosed W]
    [IsNoetherianRing W] [IsDomain A] [FiniteType W A] [Finite ι] (free : AlgebraicIndependent W t)
    (eq_zero : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal] (δ : Derivation W A (A ⧸ 𝔪)),
      (∀ i, δ (t i) = 0) → δ = 0) :
    IsEtaleCoordinates W t := by
  -- The ring `A` is unramified over the normal ring of the polynomials in the coordinates.
  obtain ⟨etale, -⟩ :=
    formallyEtale_and_isIntegrallyClosed (span_range_D_eq_top_of_forall_isMaximal eq_zero) free
  algebraize [(aeval (R := W) t).toRingHom]
  exact ⟨etale, FinitePresentation.of_finiteType.1 (.of_restrictScalars_finiteType W _ A)⟩

end Algebra

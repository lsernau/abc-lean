import Lib.CommAlg.Smooth.Local
import Lib.Valuation.IntegralClosure.HeightOne

/-!
# Smooth algebras over a normal domain are normal

This file proves that normality (being integrally closed in the field of fractions) passes from a
domain to the domains that are smooth over it.

A local ring that is formally smooth and essentially of finite type over a normal subring
is a normal domain (`Algebra.FormallySmooth.isDomain_and_isIntegrallyClosed`): it is unramified
over a polynomial subring, and that subring is normal. As normality is local, a smooth domain is
normal (`IsIntegrallyClosed.of_formallySmooth`). Over a residue field this shows that the fibre of a
smooth local ring over a maximal ideal, if not empty, is integral
(`Ideal.isPrime_map_of_formallySmooth`). This is used wherever the local rings of a smooth variety
or model must be integral or normal, for example in `Lib.Abelian.Semistable.Fibre` and
`Lib.Abelian.Variety.BasePointFree`.

Reference: Stacks Project Authors, The Stacks project, tag 033C (Lemma 10.163.9).
-/

/-- A local ring that is formally smooth and essentially of finite type over a normal subring,
for example over a field, is a normal domain. -/
theorem Algebra.FormallySmooth.isDomain_and_isIntegrallyClosed (R B : Type*) [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] [CommRing B] [IsLocalRing B] [Algebra R B]
    [FaithfulSMul R B] [EssFiniteType R B] [FormallySmooth R B] :
    IsDomain B ∧ IsIntegrallyClosed B := by
  -- It is unramified over the polynomial ring `P` in its coordinates, a normal subring.
  obtain ⟨τ, _, T, independent, span⟩ :=
    exists_algebraicIndependent_span_eq_top (KaehlerDifferential.span_range_derivation R B)
  let P := MvPolynomial τ R
  algebraize [(MvPolynomial.aeval (R := R) T).toRingHom]
  have : EssFiniteType P B := .of_comp R P B
  have : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective _ _).2 independent
  have : FormallyUnramified P B := KaehlerDifferential.formallyUnramified_of_span_eq_top span P
    fun i ↦ ⟨.X i, MvPolynomial.aeval_X T i⟩
  obtain ⟨domain, -, normal⟩ :=
    FormallyUnramified.isDomain_and_formallyEtale_and_isIntegrallyClosed P B
  exact ⟨domain, normal⟩

/-- **Smooth over normal is normal**: a domain that is formally smooth and essentially of finite
type over a normal subring is normal. -/
theorem IsIntegrallyClosed.of_formallySmooth (R B : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B]
    [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B] : IsIntegrallyClosed B :=
  .of_localization_maximal fun P _ _ ↦
    have : FaithfulSMul R (Localization.AtPrime P) := .trans R B _
    (Algebra.FormallySmooth.isDomain_and_isIntegrallyClosed R (Localization.AtPrime P)).2

/-- **The closed fibre of a smooth local ring is integral.** Let the local ring `B` be formally
smooth and essentially of finite type over `R`. If a maximal ideal of `R` generates a proper ideal
of `B`, then that ideal is prime. -/
theorem Ideal.isPrime_map_of_formallySmooth (R B : Type*) [CommRing R] [CommRing B] [IsLocalRing B]
    [Algebra R B] [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B] (𝔪 : Ideal R)
    [𝔪.IsMaximal] (ne_top : 𝔪.map (algebraMap R B) ≠ ⊤) : (𝔪.map (algebraMap R B)).IsPrime := by
  -- The fibre `F` is a smooth local ring over a field, so it is a domain.
  let F := B ⧸ 𝔪.map (algebraMap R B)
  let _ := Ideal.Quotient.field 𝔪
  have : Nontrivial F := Ideal.Quotient.nontrivial_iff.2 ne_top
  have : IsLocalRing F := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : Algebra.FormallySmooth (R ⧸ 𝔪) F :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B 𝔪).symm
  exact (Ideal.Quotient.isDomain_iff_prime _).1
    (Algebra.FormallySmooth.isDomain_and_isIntegrallyClosed (R ⧸ 𝔪) F).1

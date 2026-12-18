import Lib.Padic.Place.Decomposition
import Lib.NumberField.Discriminant.Bounds
import Lib.NumberField.Discriminant.Index
import Lib.NumberField.Galois.Inertia

/-!
# Inertia and Frobenius elements in the automorphism group of `ℂ`

This file relates ramification in number fields to automorphisms of `ℂ`. Throughout, `v` is a
`p`-adic place of `ℂ`, that is, a field isomorphism `ℂ ≃ ℂ_p`, and `|·|` is its absolute value
`v.abs`. An automorphism of `ℂ` that raises residues to the power `p ^ f` (`IsFrobeniusPow f`) is an
inertia element if `f = 0` and a Frobenius element if `f = 1`.

Inertia fixes a number field whose discriminant is prime to `p`
(`le_inertiaField_of_not_dvd_discr`). Conversely, the elements of a number field fixed by inertia
have the values of numbers of the base (`exists_valuation_eq_of_mem_inertiaField`), so the field is
unramified at the prime below `v` (`ramificationIdx_eq_one_of_inertia_fixed`). These facts serve
for torsion fields and Kummer theory.

Reference: Serre, Local Fields, 1979, III §6; Serre, Quelques applications du théorème de densité de
Chebotarev, 1981, §1.
-/

namespace PadicPlace

open NumberField IsDedekindDomain

variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)

/-! ### Inertia and ramification -/

/-- The inertia group of `v` is that of its valuation ring in `Aut(ℂ)`: the automorphisms that act
trivially on the residue field. Its elements are the Frobenius elements of exponent `0`. -/
noncomputable def inertia : Subgroup (ℂ ≃+* ℂ) :=
  (v.ring.inertia _).copy {τ | v.IsFrobeniusPow 0 τ} <|
    Set.ext fun _ ↦ ValuationSubring.isFrobenius_one_iff

/-- The inertia field of the place: the complex numbers that its inertia group fixes. Classically, a
number field lies in it if and only if it is unramified at the prime below the place. This file
proves "only if", and "if" for fields unramified at all primes above `p`. -/
noncomputable abbrev inertiaField : IntermediateField ℚ ℂ := FixedPoints.intermediateField v.inertia

/-- A number field `k ⊆ ℂ` whose discriminant is not divisible by `p` lies in the inertia field. -/
theorem le_inertiaField_of_not_dvd_discr {k : IntermediateField ℚ ℂ} [NumberField k]
    (not_dvd : ¬ p ∣ (discr k).natAbs) : k ≤ v.inertiaField := by
  -- By the index bound an element `φ` of inertia has index zero on the embeddings of `k`, so it
  -- fixes each of them.
  classical
  intro a ha ⟨φ, inertial⟩
  have fixes : (AlgEquiv.arrowCongr .refl φ.toRatAlgEquiv : Equiv.Perm (k →ₐ[ℚ] ℂ)) = 1 :=
    Equiv.Perm.sum_cycleType_sub_one_eq_zero.1 <| by_contra fun ne ↦ not_dvd <|
      (dvd_pow_self p ne).trans
        (pow_sum_cycleType_sub_one_dvd_discr v.valuation_natCast_lt_one inertial.mem_inertia)
  exact congr($fixes k.val ⟨a, ha⟩)

section Unramified

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ]
    [IsScalarTower K L ℂ] [NumberField K]

omit [NumberField K] in
/-- The inertia field of `v` lies in the inertia field over `K` of its valuation ring. -/
theorem mem_ring_inertiaField {y : ℂ} (fixed : y ∈ v.inertiaField) : y ∈ v.ring.inertiaField K :=
  fun σ ↦ fixed ⟨σ.1.toRingEquiv, ValuationSubring.isFrobenius_one_iff.2 σ.2⟩

/-- An algebraic number in the inertia field at `v` over the number field `K` has the same valuation
as some element of `K`. -/
theorem exists_valuation_eq_of_mem_inertiaField {y : ℂ} (integral : IsIntegral K y)
    (fixed : y ∈ v.ring.inertiaField K) :
    ∃ c, v.ring.valuation y = v.ring.valuation (algebraMap K ℂ c) := by
  -- This is known in the algebraic closure `Ω` of `K`, whose inertia elements extend to `ℂ`.
  let Ω := algebraicClosure K ℂ
  let O := v.ring.comap (algebraMap Ω ℂ)
  lift y to Ω using integral
  have mem : y ∈ O.inertiaField K := fun ⟨σ, hσ⟩ ↦ by
    have congruent (x : Ω) (mem : x ∈ O) : v.abs (σ x - x) < 1 :=
      ring_valuation_lt_one_iff.1 ((v.ring.valuation_comap_lt_one_iff _).1 (hσ x mem))
    obtain ⟨τ, inertial, eq⟩ :=
      v.exists_isFrobeniusPow_apply_eq (f := 0) Ω.val (Ω.val.comp σ.toAlgHom)
        (by simpa using! congruent)
    exact Subtype.ext ((eq y).symm.trans (fixed ⟨τ, inertial.mem_inertia⟩))
  obtain ⟨c, same⟩ :=
    O.exists_valuation_eq_of_mem_inertiaField (AlgEquiv.isLocallyConstant_smul K) mem
  exact ⟨c, (v.ring.isEquiv_valuation_comap _).eq_iff.1 same.symm⟩

variable [NumberField L]

/-- If `L` lies in the inertia field at `v` over `K`, the prime of `L` below `v` is unramified
over `K`. -/
theorem ramificationIdx_eq_one_of_inertia_fixed {Q : HeightOneSpectrum (𝓞 L)}
    (below : v.abs.LiesOver (Place.finite Q).abs)
    (fixes : ∀ x : L, algebraMap L ℂ x ∈ v.ring.inertiaField K) :
    Q.asIdeal.ramificationIdx (𝓞 K) = 1 :=
  Q.ramificationIdx_eq_one_of_valuation_eq below.comap_valuationSubring fun x ↦
    v.exists_valuation_eq_of_mem_inertiaField (IsIntegral.of_finite K x).algebraMap (fixes x)

end Unramified

variable {v} in
theorem abs_inertia_smul (τ : v.inertia) (z : ℂ) : v.abs (τ • z) = v.abs z := τ.2.abs_map z

end PadicPlace

import Lib.CommAlg.Etale.Coordinates
import Lib.CommAlg.Etale.UnramifiedNormal
import Lib.CommAlg.IntegralExtension.FreeAction
import Lib.NumberField.Galois.Complex
import Lib.Padic.Place.Integers
import Lib.Padic.Ramification.Ax
import Lib.Polynomial.Derivative.Jacobian
import Lib.Valuation.Polynomial.Symmetric

/-!
# The integers of a subfield of `ℂ_p`

Here `ℂ` is identified with `ℂ_p` by a place `v`, and `E` is a field in `ℂ` with its valuation ring
`v.integers E`. If inertia fixes `E`, then `p` generates the maximal ideal, and for a number field
the ring is formally étale over `ℤ`. The integers of the fixed field of inertia are described in
`Lib.Padic.Ramification.Witt`. If `E` lies in `ℚ_p`, a map from its integers to a `p`-adic ring is
unique. The integers of a number field are the base of the models in `New.Period.IntegralModel`.

Reference: Serre, Local Fields, 1979.
-/

open IsLocalRing Polynomial NumberField

noncomputable section

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p) (E : Type) [Field E] [Algebra E ℂ]

/-- The valuation ring of the place `v` in a field `E ⊆ ℂ`. -/
def integers : ValuationSubring E := v.ring.comap (algebraMap E ℂ)

/-- The integers of `E` lie in the valuation ring, so they map to its residue field too. -/
instance : Algebra (v.integers E) v.ring :=
  ((algebraMap (v.integers E) ℂ).codRestrict v.ring (·.2)).toAlgebra

/-- The residue field is algebraic over `𝔽_p`, so it is integral over each ring that maps to it. -/
instance {R : Type} [CommRing R] [Algebra R v.Residue] : Algebra.IsIntegral R v.Residue where
  isIntegral a := by
    obtain ⟨f, pos, fixed⟩ := v.exists_pow_eq_self a
    have one_lt : 1 < p ^ f := Nat.one_lt_pow pos.ne' (Fact.out : p.Prime).one_lt
    exact ⟨X ^ p ^ f - X, monic_X_pow_sub (degree_X_le.trans_lt (mod_cast one_lt)), by simp [fixed]⟩

/-- If `E` is a number field, its valuation ring at the place is a discrete valuation ring: it is
the local ring of the prime of `E` below `v`. -/
instance [NumberField E] : IsDiscreteValuationRing (v.integers E) := by
  obtain ⟨Q, -, below⟩ := v.isPadic_abs.exists_liesOver E
  rw [show v.integers E = _ from below.comap_valuationSubring]
  infer_instance

variable {v E} {a b : v.integers E}

theorem integers.injective : Function.Injective (algebraMap (v.integers E) ℂ) :=
  (algebraMap E ℂ).injective.comp Subtype.val_injective

/-- In the integers of `E`, `a` divides `b` if and only if `|b| ≤ |a|`. -/
theorem integers.dvd_iff : a ∣ b ↔ v.abs (algebraMap _ ℂ b) ≤ v.abs (algebraMap _ ℂ a) :=
  (v.integers E).dvd_iff_valuation_le.trans
    ((v.ring.isEquiv_valuation_comap ..).trans ring_valuation_le_iff)

/-- The numbers prime to `p` are units in every ring over the integers of `E`. -/
theorem integers.isUnit_natCast {R : Type} [CommRing R] (f : v.integers E →+* R)
    (d : ℕ) (prime : ¬p ∣ d) : IsUnit (d : R) := by
  have unit : IsUnit (d : v.integers E) := by
    simp [isUnit_iff_dvd_one, dvd_iff, v.isPadic_abs.apply_natCast_eq_one_iff.2 prime]
  simpa using unit.map f

/-! ### Unramified fields

The place is unramified in `E` if inertia fixes `E`. -/

namespace integers

variable {E : IntermediateField ℚ ℂ} (unramified : E ≤ v.inertiaField) {a : v.integers E}
include unramified

/-- An integer of an unramified field is divisible by `p` if and only if its residue vanishes. -/
theorem algebraMap_eq_zero_iff : algebraMap _ v.Residue a = 0 ↔ ↑p ∣ a := by
  rw [dvd_iff, map_natCast]
  exact residue_eq_zero_iff_abs_lt_one.trans
    ⟨abs_le_of_mem_inertiaField (unramified (a : E).2),
      (·.trans_lt v.isPadic_abs.apply_prime_lt_one)⟩

/-- The number `p` is prime in the integers of an unramified field. -/
theorem prime : Prime (p : v.integers E) :=
  -- It generates the kernel of the map to the residue field.
  have ker : RingHom.ker (algebraMap _ v.Residue) = .span {(p : v.integers E)} :=
    Ideal.ext fun _ ↦ (algebraMap_eq_zero_iff unramified).trans Ideal.mem_span_singleton.symm
  (Ideal.span_singleton_prime (NeZero.ne _)).1 (ker ▸ RingHom.ker_isPrime _)

/-- **The integers of an unramified number field are formally étale over `ℤ`.** So a map from them
lifts in exactly one way along a surjection whose source is complete for the kernel. -/
theorem formallyEtale [NumberField E] : Algebra.FormallyEtale ℤ (v.integers E) := by
  -- The prime `Q` below the place is unramified.
  obtain ⟨Q, -, below⟩ := v.isPadic_abs.exists_liesOver E
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal := Ideal.ramificationIdx_eq_one_iff.1
    (v.ramificationIdx_eq_one_of_inertia_fixed below fun a ↦
      v.mem_ring_inertiaField (unramified a.2))
  -- The ring of integers is finite and flat, so its localisation at `Q` is étale.
  have : Algebra.FinitePresentation (𝓞 ℚ) (𝓞 E) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (R := 𝓞 ℚ) Q.asIdeal
  have : Algebra.FormallyEtale ℤ (𝓞 ℚ) := .of_equiv Rat.ringOfIntegersEquiv.symm.toIntAlgEquiv
  have := Algebra.FormallyEtale.comp ℤ (𝓞 ℚ) (Localization.AtPrime Q.asIdeal)
  -- This localisation is the valuation ring of the place.
  have ring_eq : Q.valuationSubringAtPrime E = v.integers E :=
    Q.valuationSubringAtPrime_eq_valuationSubring.trans below.comap_valuationSubring.symm
  exact ring_eq ▸ .of_equiv (.restrictScalars ℤ
    (IsLocalization.algEquiv Q.asIdeal.primeCompl (Localization.AtPrime Q.asIdeal) _))

end integers

/-! ### Fields in `ℚ_p` -/

variable (padic : ∀ a : E, algebraMap E ℂ a ∈ v.ofPadic.range)
include padic

/-- If `E` lies in `ℚ_p`, its integers are congruent to natural numbers modulo `p`. -/
theorem integers.exists_dvd_sub (a : v.integers E) : ∃ c : ℕ, ↑p ∣ a - c := by
  obtain ⟨z, eq : v.ofPadic z = algebraMap _ ℂ a⟩ := mem_padicInt_iff.1 ⟨a.2, padic a⟩
  -- The natural numbers are dense in `ℤ_p`.
  obtain ⟨c, close : dist z c < v.abs p⟩ :=
    PadicInt.denseRange_natCast.exists_dist_lt z (v.abs.pos (NeZero.ne (p : ℂ)))
  rw [dist_eq_norm, PadicInt.norm_def, ← v.abs_ofPadic] at close
  exact ⟨c, dvd_iff.2 (by simpa [eq] using close.le)⟩

/-- So they have at most one map to a ring in which only zero is divisible by all powers of `p`. -/
theorem integers.ringHom_ext {A : Type} [CommRing A] [IsHausdorff (.span {(p : A)}) A]
    (f g : v.integers E →+* A) : f = g :=
  RingHom.ext_of_natCast_dvd_sub fun a ↦
    have ⟨c, close⟩ := exists_dvd_sub padic a
    ⟨c, by simp, close⟩

end PadicPlace

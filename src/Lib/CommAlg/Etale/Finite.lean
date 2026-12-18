import Lib.CommAlg.Etale.Away
import Lib.CommAlg.Smooth.Normal

/-!
# Generic finiteness and étaleness

This file shows that in characteristic zero a generically finite map to affine space becomes a
finite étale cover after a hypersurface is removed from the base. Let `A` be a domain of finite type
over a field `k`, with a transcendence basis `z`. Then `A[1/Δ]` is finite and étale over `k[z][1/Δ]`
for some `Δ ≠ 0` in `k[z]` (`IsTranscendenceBasis.exists_finiteEtaleAway`); we say that it is finite
étale off `Δ` (`Algebra.FiniteEtaleAway`). Indeed the extension of fraction fields is separable and
the étale locus is open, and one common denominator makes the generators of `A` integral. This is
used to study complex varieties as covers.
-/

open MvPolynomial

universe u

variable {R B : Type*} {A : Type u} [CommRing R] [CommRing A] [CommRing B]

/-- The coordinates `z` make `B` a finite étale algebra over `k[z][1/Δ]`. Geometrically, `Spec B` is
a finite étale cover of the open set `Δ ≠ 0` of affine space. -/
structure Algebra.FiniteEtaleAway {k σ : Type*} [CommRing k] [Algebra k B] (z : σ → B)
    (Δ : MvPolynomial σ k) : Prop where
  /-- `B` is étale over `k[z]`. -/
  etale : IsEtaleCoordinates k z
  /-- `Δ` is invertible in `B`, so `B` is an algebra over `k[z][1/Δ]`. -/
  isUnit : IsUnit (aeval z Δ)
  /-- Every element becomes integral over `k[z]` when multiplied by a power of `Δ`. So `B` is
  integral over `k[z][1/Δ]`, and finite because it is of finite type. -/
  exists_isIntegralElem (b : B) :
    ∃ n : ℕ, (aeval (R := k) z).toRingHom.IsIntegralElem (aeval z Δ ^ n * b)

/-- An algebraic extension of domains of characteristic zero is formally étale at the generic
point, because the extension of the fields of fractions is separable. -/
theorem Algebra.isEtaleAt_bot [IsDomain R] [CharZero R] [IsDomain A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsAlgebraic R A] : IsEtaleAt R (⊥ : Ideal A) := by
  let K := FractionRing R
  let L := FractionRing A
  let := FractionRing.liftAlgebra R L
  have : FormallyEtale R K := .of_isLocalization (nonZeroDivisors R)
  have : FormallyEtale K L := .of_isSeparable K L
  change FormallyEtale R (Localization (⊥ : Ideal A).primeCompl)
  rw [Ideal.primeCompl_bot]
  exact .comp R K L

/-- If `A` is algebraic and of finite type over a domain `R`, then the powers of one `y ≠ 0` in `R`
make all elements of `A` integral. -/
theorem Algebra.IsAlgebraic.exists_isIntegral_pow_smul [IsDomain R] [Algebra R A] [FiniteType R A]
    [Algebra.IsAlgebraic R A] : ∃ y ≠ (0 : R), ∀ a : A, ∃ m : ℕ, IsIntegral R (y ^ m • a) := by
  -- Take a common denominator `y` of the generators.
  obtain ⟨S, generates⟩ := FiniteType.out (R := R) (A := A)
  obtain ⟨y, ne, integral⟩ := exists_integral_multiples R S
  refine ⟨y, ne, fun a ↦ ?_⟩
  -- The element `a` is a polynomial in the generators, so all high powers of `y` make it integral.
  obtain ⟨m, cleared⟩ : ∃ m : ℕ, ∀ n ≥ m, y ^ n • a ∈ integralClosure R A :=
    pow_smul_mem_of_smul_subset_of_mem_adjoin y S _ (Set.smul_set_subset_iff.2 integral)
      (generates.ge mem_top) (algebraMap_mem _ y)
  exact ⟨m, cleared m le_rfl⟩

open Algebra in
/-- **Generic finiteness and étaleness.** Let `A` be a domain of finite type over a field `k` of
characteristic zero, `z` a transcendence basis, and `g ≠ 0` an element of `A`. There is a polynomial
`Δ` such that `Δ(z)` is a nonzero multiple of `g` and `A[1/Δ(z)]` is finite and étale over
`k[z][1/Δ]`. -/
theorem IsTranscendenceBasis.exists_finiteEtaleAway {k σ : Type*} [Field k] [CharZero k] [Finite σ]
    [IsDomain A] [Algebra k A] [FiniteType k A] {z : σ → A} (hz : IsTranscendenceBasis k z)
    {g : A} (hg : g ≠ 0) : ∃ Δ : MvPolynomial σ k, aeval z Δ ≠ 0 ∧ g ∣ aeval z Δ ∧
      ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
        [IsLocalization.Away (aeval z Δ) B], FiniteEtaleAway (fun i ↦ algebraMap A B (z i)) Δ := by
  -- The ring `A` is algebraic and of finite presentation over `R = k[z]`.
  let R := MvPolynomial σ k
  algebraize [(aeval (R := k) z).toRingHom]
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hz.1
  have : FinitePresentation R A :=
    FinitePresentation.of_finiteType.1 (.of_restrictScalars_finiteType k R A)
  have algebraic : Algebra.IsAlgebraic R A :=
    (isAlgebraic_ringHom_iff_of_comp_eq hz.1.aevalEquiv (RingEquiv.refl A) rfl).1 hz.isAlgebraic
  -- Let `A` be étale off `δ = 0`, let the powers of `y` make its elements integral, and let `r` be
  -- a multiple of `g δ` in `R`. Take `Δ = r y`.
  have := isEtaleAt_bot (R := R) (A := A)
  obtain ⟨δ, δ_ne : δ ≠ 0, etale⟩ := exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal A)
  obtain ⟨y, y_ne, integral⟩ := algebraic.exists_isIntegral_pow_smul
  obtain ⟨r, r_ne, dvd_r⟩ : ∃ r ≠ (0 : R), g * δ ∣ aeval z r :=
    (algebraic.1 (g * δ)).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hg δ_ne))
  let c := aeval z (r * y)
  have dvd : g * δ ∣ c := dvd_r.trans (map_dvd _ (dvd_mul_right r y))
  refine ⟨r * y, (map_ne_zero_iff _ hz.1).2 (mul_ne_zero r_ne y_ne), dvd_of_mul_right_dvd dvd,
    fun B _ _ _ _ _ ↦ ?_⟩
  algebraize [(aeval (R := k) fun i ↦ algebraMap A B (z i)).toRingHom]
  have value (P : R) : algebraMap R B P = algebraMap A B (aeval z P) := aeval_algebraMap_apply B z P
  have : IsScalarTower R A B := .of_algebraMap_eq value
  have unit : IsUnit (algebraMap R B (r * y)) := value _ ▸ IsLocalization.Away.algebraMap_isUnit c
  refine ⟨RingHom.etale_algebraMap.2 ?_, unit, fun b ↦ ?_⟩
  · -- The set `c ≠ 0` lies in the set `δ ≠ 0`.
    have : Etale R (Localization.Away c) := by
      rw [← basicOpen_subset_etaleLocus_iff_etale] at etale ⊢
      exact fun p hp ↦ etale (mt (p.asIdeal.mem_of_dvd (dvd_of_mul_left_dvd dvd)) hp)
    exact .of_equiv
      ((IsLocalization.algEquiv (.powers c) (Localization.Away c) B).restrictScalars R)
  · -- Write `b = a / c ^ n`, and let `y ^ m a` be integral.
    obtain ⟨n, a, eq⟩ := IsLocalization.Away.surj c b
    obtain ⟨m, cleared⟩ := integral a
    have product : algebraMap R B (r * y) ^ (m + n) * b = algebraMap A B (r ^ m • y ^ m • a) := by
      rw [pow_add, mul_assoc, mul_comm _ b, value, eq, ← value]
      simp [mul_pow, mul_assoc, smul_def, ← IsScalarTower.algebraMap_apply]
    exact ⟨m + n, product.symm.subst (motive := IsIntegral R) (cleared.smul _).algebraMap⟩

import Lib.Abelian.Form.TopDegree
import Lib.Complex.Variety.EtaleModelExistence
import Lib.Height.Absolute
import Lib.NumberField.Place.ValuationRing
import Lib.Valuation.Gauss.ValuationRing
import Lib.Valuation.ZariskiRiemann.UniformBounds
import Lib.Valuation.Inertia.Field
import Lib.PowerSeries.Etale
import Lib.Pluricanonical.Basic

/-!
# Smooth places of a function field

This file studies the valuation rings at which top forms on an abelian variety are tested for
integrality. Let `K` be a function field of transcendence degree `g` over a number field `L`, whose
elements are called *constants*. A *smooth place* (`IsSmoothPlace`) is a valuation ring of `K` that
is essentially smooth over `𝓞 L`, such as the local ring of a smooth model at the generic point of a
component of a fibre. *Coordinates* (`IsLocalCoordinates`) on a subring `B`, essentially of finite
type and with fraction field `K`, are a transcendence basis `T` in `B` such that the `dT i` generate
the differentials of `B`. A *Gauss family* consists of integral elements with algebraically
independent residues.

* Purity: a form `φ dT` regular at all smooth places is regular on `B`, as otherwise `φ` has a pole
  at a localisation of `B` that is a smooth place
  (`IsLocalCoordinates.regularOn_of_forall_isSmoothPlace`).
* At a smooth place above a prime of `L` a uniformiser stays prime, so every function is a constant
  times a unit (`exists_eq_smul_unit_of_isSmoothPlace`) and has the value of a constant.
* Conversely, let a valuation above a prime take only values of constants, and let its ring be
  essentially of finite type. Lifting a separating transcendence basis of the residue field gives
  coordinates that are a Gauss family (`exists_isLocalCoordinates_and_isGaussFamily`). So a place
  above a prime is smooth if and only if it has only values of constants and a Gauss family of size
  `g` (`isSmoothPlace_iff`).

These facts are used in `Lib.Abelian.Reduction.Multipliers` and
`Lib.Abelian.Form.GenericIntegrality`.
-/

open IntermediateField IsDedekindDomain IsLocalRing NumberField
open scoped NNReal Polynomial

noncomputable section

namespace FunctionField

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {v : Valuation K ℝ≥0}
  {T x : Fin g → K} {B : Subalgebra (𝓞 L) K} {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-! ### Coordinates and purity -/

/-- If `T` are coordinates on `B`, then the top form `φ dT₁ ∧ ⋯ ∧ dT_g` is regular on `B` if and
only if `φ` lies in `B`. -/
theorem IsLocalCoordinates.regularOn_iff [NumberField L] (h : IsLocalCoordinates B T) {φ : K} :
    RegularOn L (B : Set K) (φ • topWedge L T) ↔ φ ∈ B := by
  -- The coefficient `φ` is the value of the form on the vector fields `∂/∂Tᵢ`.
  have basis : IsTranscendenceBasis L _ := h.isTranscendenceBasis
  refine ⟨fun regular ↦ ?_, (regularOn_smul_topWedge · h.mem)⟩
  simpa [formPairing_topWedge, basis.jacobian_self] using
    RegularOn.formPairing_mem regular subset_rfl fun j _ ↦ h.partials_mem j

/-- A smooth place has `g` coordinates, where `g` is the size of a transcendence basis `x` of
`K / L`. -/
theorem exists_isLocalCoordinates [NumberField L] (hx : IsTranscendenceBasis L x)
    (hB : IsSmoothPlace L B) :
    ∃ T : Fin g → K, IsLocalCoordinates B T := by
  -- As a valuation ring, `B` is local with fraction field `K`.
  obtain ⟨total, _ : Algebra.EssFiniteType (𝓞 L) B, _ : Algebra.FormallySmooth (𝓞 L) B⟩ := hB
  let O := ValuationSubring.ofSubring B.toSubring total
  have : IsLocalRing B := inferInstanceAs (IsLocalRing O)
  have : IsFractionRing B K := inferInstanceAs (IsFractionRing O K)
  exact exists_isLocalCoordinates_of_formallySmooth B hx.trdeg_eq_fintypeCard

/-- Conversely, a valuation ring with coordinates is a smooth place. -/
theorem IsLocalCoordinates.isSmoothPlace [NumberField L] (chart : IsLocalCoordinates B T)
    {W : ValuationSubring K} (hW : (B : Set K) = W) : IsSmoothPlace L B :=
  ⟨fun a ↦ (W.mem_or_inv_mem a).imp (hW.ge ·) (hW.ge ·), chart.essFiniteType, chart.formallySmooth⟩

/-- **Purity.** A top form that is regular at every smooth place is regular on each ring `B` with
étale coordinates. -/
theorem IsLocalCoordinates.regularOn_of_forall_isSmoothPlace [NumberField L]
    (chart : IsLocalCoordinates B x) {ω : ⋀[K]^g Ω[K⁄L]}
    (hω : ∀ O : Subalgebra (𝓞 L) K, IsSmoothPlace L O → RegularOn L (O : Set K) ω) :
    RegularOn L (B : Set K) ω := by
  -- Write `ω = φ dx`. A localisation of `B` that is a valuation ring is a smooth place, so it
  -- contains `φ`.
  obtain ⟨φ, rfl⟩ := chart.isTranscendenceBasis.exists_smul_topWedge_eq ω
  refine chart.regularOn_iff.2
    (chart.mem_of_forall_isDiscreteValuationRing fun W hW _ ↦ hW.subset ?_)
  exact (chart.localAt W).regularOn_iff.1 (hω _ ((chart.localAt W).isSmoothPlace hW))

/-! ### The values at a smooth place -/

variable (L) in
/-- The valuation ring of `v`, as a subalgebra of `K` over the ring of integers of `L`. -/
def integerSubalgebra (v : Valuation K Γ) : Subalgebra (𝓞 L) K where
  toSubsemiring := v.integer.toSubsemiring
  algebraMap_mem' c := v.le_one_of_isIntegral (RingOfIntegers.isIntegral c).algebraMap

instance (v : Valuation K Γ) : Algebra (𝓞 L) v.valuationSubring :=
  (integerSubalgebra L v).algebra

instance (v : Valuation K Γ) :
    IsScalarTower (𝓞 L) (v.comap (algebraMap L K)).valuationSubring v.valuationSubring :=
  .of_algebraMap_eq' rfl

/-- Let `v` lie above the prime `w` of the number field `L`. Then the ring of integral constants is
the localisation of the ring of integers at `w`. -/
theorem _root_.ValuationSubring.LiesOver.isLocalization_atPrime [NumberField L] {v : Valuation K Γ}
    {w : HeightOneSpectrum (𝓞 L)} (above : v.valuationSubring.LiesOver w.valuationRing) :
    IsLocalization.AtPrime (v.comap (algebraMap L K)).valuationSubring w.asIdeal := by
  -- Both rings consist of the elements of `L` that are integral at `w`.
  let u := v.comap (algebraMap L K)
  have ring_eq : integerSubalgebra L u =
      Localization.subalgebra.ofField L _ w.asIdeal.primeCompl_le_nonZeroDivisors :=
    Subalgebra.ext fun c ↦
      SetLike.ext_iff.1 (above.trans w.valuationSubringAtPrime_eq_valuationSubring.symm) c
  have : IsLocalization w.asIdeal.primeCompl (integerSubalgebra L u) := ring_eq ▸ inferInstance
  exact this

section Place

variable [NumberField L] {v : Valuation K Γ} {w : HeightOneSpectrum (𝓞 L)}
  (above : v.valuationSubring.LiesOver w.valuationRing)
  (hv : IsSmoothPlace L (integerSubalgebra L v))
include above hv

/-- Let `v` lie above the prime `w` of `L` and be a smooth place, that is, let its valuation ring be
essentially smooth over `𝓞 L` (`hv`). Then every function is a constant times a unit of `v`. -/
theorem exists_eq_smul_unit_of_isSmoothPlace (x : K) : ∃ (c : L) (e : K), v e = 1 ∧ x = c • e := by
  -- The integral constants form a discrete valuation ring `R`, the localisation of `𝓞 L` at
  -- `w`, and the ring `O` of `v` is smooth over it. Let `π` be a uniformiser.
  let R := (v.comap (algebraMap L K)).valuationSubring
  let O := v.valuationSubring
  obtain ⟨-, _ : Algebra.EssFiniteType (𝓞 L) O, _ : Algebra.FormallySmooth (𝓞 L) O⟩ := hv
  have := above.isLocalization_atPrime
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ w.ne_bot R
  have : Algebra.EssFiniteType R O := .of_comp (𝓞 L) R O
  have : Algebra.FormallySmooth R O := .localization_base w.asIdeal.primeCompl
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  -- It stays prime in `O`, as the closed fibre is integral. So `O` is discrete with the same
  -- uniformiser.
  have ne : algebraMap R O π ≠ 0 :=
    (map_ne_zero_iff _ (Valuation.HasExtension.algebraMap_injective (vA := v))).2 hπ.ne_zero
  have prime : Prime (algebraMap R O π) := by
    simpa [hπ.maximalIdeal_eq, Ideal.map_span, Ideal.span_singleton_prime ne] using
      (maximalIdeal R).isPrime_map_of_formallySmooth R O (map_maximalIdeal_lt_top _).ne
  have := Algebra.EssFiniteType.isNoetherianRing (𝓞 L) O
  have : IsDiscreteValuationRing O := ⟨(Submodule.ne_bot_iff _).2 ⟨_, prime.not_isUnit, ne⟩⟩
  obtain rfl | ne := eq_or_ne x 0
  · exact ⟨0, 1, by simp⟩
  obtain ⟨n, e, rfl⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible prime.irreducible ne
  refine ⟨π ^ n, e, (Valuation.valuationSubring.integers v).valuation_unit e, ?_⟩
  rw [Algebra.smul_def, map_zpow₀, mul_comm]
  rfl

/-- A smooth place above a prime of `L` has only the values of constants. -/
theorem exists_valuation_eq_of_isSmoothPlace (x : K) : ∃ c : L, v x = v (algebraMap L K c) := by
  obtain ⟨c, e, unit, rfl⟩ := exists_eq_smul_unit_of_isSmoothPlace above hv x
  exact ⟨c, by simp [Algebra.smul_def, unit]⟩

/-- At a smooth place `v` above a prime of `L`, the form `dy₁ / b₁ ∧ ⋯ ∧ dy_g / b_g` is regular if
`v yᵢ ≤ v bᵢ` for all `i`. In particular `dy₁ / y₁ ∧ ⋯ ∧ dy_g / y_g` is regular. -/
theorem regularOn_inv_smul_topWedge {y b : Fin g → K} (le : ∀ i, v (y i) ≤ v (b i)) :
    RegularOn L (v.valuationSubring : Set K) ((∏ i, (b i)⁻¹) • topWedge L y) := by
  -- Write `y = c e` with a constant `c` and a unit `e`. Then `dy / b = (c / b) de`.
  choose c e unit eq using fun i ↦ exists_eq_smul_unit_of_isSmoothPlace above hv (y i)
  have same : (∏ i, (b i)⁻¹) • topWedge L y = (∏ i, c i • (b i)⁻¹) • topWedge L e := by
    simp only [topWedge, ← AlternatingMap.map_smul_univ]
    simp [eq, smul_comm _ (c _)]
  have integral (i) : v (c i • (b i)⁻¹) ≤ 1 := by
    simpa [eq, Algebra.smul_def, unit, div_eq_mul_inv] using div_le_one_of_le₀ (le i) zero_le
  exact same ▸ regularOn_smul_topWedge (prod_mem fun i _ ↦ integral i) (by simp [unit])

end Place

/-- A smooth place that does not contain all of `L` is the valuation ring of a real-valued valuation
of `K` above a prime of `L`. -/
theorem exists_valuation_of_isSmoothPlace [NumberField L] {O : Subalgebra (𝓞 L) K}
    (hO : IsSmoothPlace L O) {c : L} (hc : algebraMap L K c ∉ O) :
    ∃ (w : HeightOneSpectrum (𝓞 L)) (v : Valuation K ℝ≥0),
      v.valuationSubring.LiesOver w.valuationRing ∧ O = integerSubalgebra L v := by
  -- The intersection with `L` is not all of `L`, so it is the ring of a prime `w`.
  let V := ValuationSubring.ofSubring O.toSubring hO.1
  obtain ⟨w, hw : V.LiesOver w.valuationRing⟩ := V.exists_comap_eq_valuationRing hc
  have above : V.valuation.valuationSubring.LiesOver w.valuationRing := by
    rwa [V.valuationSubring_valuation]
  -- All values are values of constants, so the real valuation of `w` extends.
  have ring_eq : integerSubalgebra L V.valuation = O := Subalgebra.ext V.valuation_le_one_iff
  have values (x) : ∃ n : ℕ, 0 < n ∧ ∃ a, V.valuation x ^ n = V.valuation (algebraMap L K a) :=
    ⟨1, one_pos, by simpa using exists_valuation_eq_of_isSmoothPlace above (ring_eq ▸ hO :) x⟩
  obtain ⟨v, -, ring⟩ := exists_valuation_comap_eq_and_valuationSubring_eq w.realValuation V values
    (hw.trans w.valuationSubring_realValuation.symm)
  exact ⟨w, v, ring ▸ hw, Subalgebra.ext fun a ↦ SetLike.ext_iff.1 ring.symm a⟩

/-! ### The criterion for smoothness -/

section Criterion

variable [NumberField L]

/-- Let the transcendence basis `T` be a Gauss family for `v` (integral, with algebraically
independent residues). If an `𝓞 L`-subalgebra `B` contains `T`, is
integrally closed in `K` and is dominated by the valuation ring of `v`, then it is that ring. -/
theorem _root_.Valuation.IsGaussFamily.eq_integerSubalgebra (gauss : v.IsGaussFamily L T)
    (basis : IsTranscendenceBasis L T) [IsIntegrallyClosedIn B K]
    (dominates : Dominates v.valuationSubring B) (mem : ∀ i, T i ∈ B) :
    B = integerSubalgebra L v := by
  -- The ring contains the integral constants, since they are algebraic over `ℤ`.
  have := Algebra.charZero_of_charZero L K
  have constants (c : L) (hc : algebraMap L K c ∈ v.valuationSubring) : algebraMap L K c ∈ B :=
    dominates.mem_of_isAlgebraic (intCast_mem B) hc 
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic c)).algebraMap
  -- So it contains the Gauss ring of `L(T)`, and by normality all of the valuation ring.
  exact SetLike.coe_injective <| dominates.coe_eq_of_isGaussFamily constants mem
    (gauss.of_isEquiv v.isEquiv_valuation_valuationSubring) basis.isAlgebraic_field.isAlgebraic

/-- Let `K / L` be finitely generated. If some transcendence basis
is a Gauss family (integral, with algebraically independent residues), then the valuation ring of
`v` is essentially of finite type over `𝓞 L`. -/
theorem _root_.Valuation.IsGaussFamily.essFiniteType [Algebra.EssFiniteType L K]
    (gauss : v.IsGaussFamily L T)
    (basis : IsTranscendenceBasis L T) : Algebra.EssFiniteType (𝓞 L) (integerSubalgebra L v) := by
  -- It is a local ring of the normalisation `N` of the polynomial ring `P = 𝓞[T]`.
  let P := Algebra.adjoin (𝓞 L) (Set.range T)
  have : IsIntegrallyClosed P :=
    .of_equiv (basis.1.restrictScalars (IsFractionRing.injective (𝓞 L) L)).aevalEquiv.toRingEquiv
  have := basis.finiteDimensional_adjoin
  let N := integralOver (𝓞 L) (Set.range T)
  have : Algebra.FiniteType (𝓞 L) N := Algebra.finiteType_integralClosure_adjoin L
  have le : (N : Set K) ⊆ v.valuationSubring := v.valuationSubring.integralOver_subset
    (integerSubalgebra L v).algebraMap_mem (Set.range_subset_iff.2 gauss.le_one)
  have ring_eq : localAt N v.valuationSubring = integerSubalgebra L v :=
    gauss.eq_integerSubalgebra basis (dominates_localAt le)
      fun i ↦ le_localAt _ _ (subset_integralOver ⟨i, rfl⟩)
  exact ring_eq ▸ inferInstance

/-- **Criterion for smoothness.** Let `v` lie above the prime `w` of `L`. If its valuation ring
is essentially of finite type over `𝓞 L` and every value of `v` is the value of a constant, then
this ring has étale coordinates that are a Gauss family, that is, have algebraically independent
residues. -/
theorem exists_isLocalCoordinates_and_isGaussFamily {w : HeightOneSpectrum (𝓞 L)}
    (above : v.valuationSubring.LiesOver w.valuationRing)
    [Algebra.EssFiniteType (𝓞 L) (integerSubalgebra L v)]
    (values : ∀ x, ∃ c : L, v x = v (algebraMap L K c)) (dim : Algebra.trdeg L K = g) :
    ∃ T : Fin g → K, IsLocalCoordinates (integerSubalgebra L v) T ∧ v.IsGaussFamily L T := by
  -- The residue field `κ` is finitely generated over the finite field `k` of the residues of
  -- constants. Lift a separating transcendence basis `s` to a family `T`.
  let R := (v.comap (algebraMap L K)).valuationSubring
  let O := v.valuationSubring
  let k := ResidueField R
  let κ := ResidueField O
  have := above.isLocalization_atPrime
  have : Finite k := .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal R).toEquiv
  have : Algebra.FormallyUnramified (𝓞 L) R := .of_isLocalization w.asIdeal.primeCompl
  have : Algebra.EssFiniteType (𝓞 L) O := ‹_›
  have : Algebra.EssFiniteType k κ := RingHom.essFiniteType_algebraMap.1
    (RingHom.essFiniteType_algebraMap.2 (.of_comp (𝓞 L) R O)).residueFieldMap
  obtain ⟨s, basis, separable⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k κ
  choose T hT using fun i : s ↦ residue_surjective (R := O) i
  have gauss : v.IsGaussFamily L (T ·) :=
    (v.isGaussFamily_iff_algIndependent_residue rfl rfl T).2 (funext hT ▸ basis.1 :)
  -- The maximal ideal is generated by constants.
  have unramified : maximalIdeal O = (maximalIdeal R).map (algebraMap R O) := by
    refine le_antisymm (fun x hx ↦ ?_) (map_maximalIdeal_le _)
    obtain ⟨c, hc⟩ := values x
    lift c to R using hc.ge.trans x.2
    have divides : algebraMap R O c ∣ x := (Valuation.valuationSubring.integers v).dvd_of_le hc.le
    refine Ideal.mem_of_dvd _ divides (Ideal.mem_map_of_mem _ ?_)
    exact (Valuation.mem_maximalIdeal_iff ..).2
      (hc.ge.trans_lt ((Valuation.mem_maximalIdeal_iff ..).1 hx))
  -- A tangent vector `δ` vanishes on the localisation `R` of `𝓞 L`, so descends to `δ'` on `κ / k`.
  have eq_zero (δ : Derivation (𝓞 L) O κ) (kills : ∀ i, δ (T i) = 0) : δ = 0 := by
    have on_R : ∀ c, δ (algebraMap R O c) = 0 := Derivation.congr_fun <|
      Algebra.FormallyUnramified.derivation_eq_zero (𝓞 L) (δ.compAlgebraMap R).map_algebraMap
    obtain ⟨δ', eq : ∀ a, δ' (residue O a) = δ a⟩ := δ.exists_descend (T := κ) residue_surjective
      (ker_residue.trans unramified) (Set.forall_mem_image.2 fun c _ ↦ on_R c)
    have on_k : ∀ a : k, δ' (algebraMap k κ a) = 0 :=
      residue_surjective.forall.2 fun c ↦ (eq _).trans (on_R c)
    have on_basis (i) (hi : i ∈ s) : δ' i = 0 := by simpa [← eq, hT] using kills ⟨i, hi⟩
    exact Derivation.ext fun a ↦ (eq a).symm.trans <|
      (δ'.extendScalars k on_k).apply_eq_zero_of_isSeparable on_basis (separable.isSeparable' _)
  -- By Nakayama's lemma the `dT` generate the differentials, so the `T i` are coordinates.
  have : IsLocalHom (algebraMap O κ) := inferInstanceAs (IsLocalHom (residue O))
  have : IsFractionRing (integerSubalgebra L v) K := inferInstanceAs (IsFractionRing O K)
  have span := KaehlerDifferential.span_range_D_eq_top_of_separates_tangents eq_zero
  have chart : IsLocalCoordinates (integerSubalgebra L v) (T ·) :=
    ⟨gauss.algebraicIndependent.restrictScalars (IsFractionRing.injective ..), gauss.le_one, span⟩
  obtain ⟨e, reindexed⟩ := chart.exists_equiv (k := L) (σ := Fin g) (by simpa)
  exact ⟨_, reindexed, gauss.comp e.injective⟩

/-- **Smooth places above a prime.** Let `K / L` be finitely generated of transcendence degree `g`,
and let `v` lie above the prime `w` of `L`. Then `v` is a smooth place, that is, its valuation ring
is formally smooth and essentially of finite type over `𝓞 L`, if and only if every value of `v` is
the value of a constant and there are `g` integral elements with algebraically independent
residues. -/
theorem isSmoothPlace_iff [Algebra.EssFiniteType L K] {w : HeightOneSpectrum (𝓞 L)}
    (above : v.valuationSubring.LiesOver w.valuationRing) (dim : Algebra.trdeg L K = g) :
    IsSmoothPlace L (integerSubalgebra L v) ↔
      (∀ x, ∃ c : L, v x = v (algebraMap L K c)) ∧ ∃ T : Fin g → K, v.IsGaussFamily L T := by
  refine ⟨fun hv ↦ ?_, fun ⟨values, T, gauss⟩ ↦ ?_⟩
  · -- All values are values of constants, so the criterion gives the Gauss family.
    have values (x) : ∃ c : L, v x = v (algebraMap L K c) :=
      exists_valuation_eq_of_isSmoothPlace above hv x
    obtain ⟨-, _ : Algebra.EssFiniteType (𝓞 L) _, -⟩ := hv
    obtain ⟨T, -, gauss⟩ := exists_isLocalCoordinates_and_isGaussFamily above values dim
    exact ⟨values, T, gauss⟩
  · -- The ring of `v` is essentially of finite type. By the criterion it has coordinates.
    have := gauss.essFiniteType
      (gauss.algebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [dim]))
    obtain ⟨_, chart, -⟩ := exists_isLocalCoordinates_and_isGaussFamily above values dim
    exact chart.isSmoothPlace (W := v.valuationSubring) rfl

end Criterion

end FunctionField

end

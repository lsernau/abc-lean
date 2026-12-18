import Lib.Abelian.Form.Regular
import Lib.Abelian.Form.GenericIntegrality
import Lib.PowerSeries.Bounded
import Lib.Valuation.Gauss.Norm

/-!
# Regularity of invariant forms at smooth valuations

This file shows that the integrality of an invariant top form on an abelian variety, at a prime, can
be tested at one suitable valuation of the function field, such as that of a component of the
special fibre of a semistable model. `Lib.Abelian.Semistable.Multipliers` uses this.

Let `A` be an abelian variety over a number field `K`, and `η` a valuation of its function field
above a prime of `K`, with `dim A` algebraically independent residues. Let `η` have *uniform
denominators*: each vector field has a nonzero constant multiple that preserves the rings of all the
valuations `η ∘ [n]^*`. Let `v` be a valuation of an extension of the function field, above the same
prime of `K`, that is *smooth*: its ring has `dim A` étale coordinates over the integers of a
number field `M ⊇ K`. Then an invariant top form that is regular at `η` is regular at `v`
(`HasUniformDenominators.regularOn_of_isLocalCoordinates`).

The proof takes two generic points of `A` that induce `v` and `η`. It extends a coordinate
derivative at `v` to a derivation `δ` along which both have the same *logarithmic derivative*
(derivative, translated to the origin). The *flow* of `δ` is the Taylor series `exp (X δ)`. At the
second point times a high power of the residue characteristic `p` it is bounded on a disc of radius
near one. So `δ` is integral on the ring of `η`, by Seidenberg's argument, and the chain rule
carries regularity from `η` to `v`.

Reference: cf. Seidenberg, *Derivations and integral closure*, 1966, for the device `e^{tD}`.
-/

open Filter FunctionField IsDedekindDomain NumberField PowerSeries
open scoped NNReal Nat nonZeroDivisors

variable {K F Ω : Type} [Field K] [Field F] [Field Ω] [Algebra K Ω] {W : Valuation Ω ℝ≥0}
  {δ : Derivation K Ω Ω} {ρ : ℝ≥0}

local notation "Φ" => δ.taylorSeries (AlgHom.id K Ω)

/-! ### The flow of a derivation -/

/-- If `δ (δ s) = 0`, then the Taylor series of `s` is `s + (δ s) X`. -/
theorem Derivation.taylorSeries_eq_C_add [CharZero Ω] {s : Ω} (zero : δ (δ s) = 0) :
    Φ s = C s + C (δ s) * X := by
  ext (_ | _ | m)
  all_goals simp [δ.coeff_taylorSeries, zero, Function.iterate_fixed]

/-- The flow of a coordinate derivative is integral. Let `T` be étale coordinates of the valuation
ring that `W` induces on `F` through `y : F → Ω`, and let `δ` extend `∂/∂Tₖ`. If `W (y f) ≤ 1`, then
all Taylor coefficients `δ ^ m (y f) / m!` have value at most one. -/
theorem FunctionField.IsLocalCoordinates.taylorSeries_mem_boundedSeries_one [CharZero Ω] {M : Type}
    [Field M] [NumberField M]
    [Algebra M F] {y : F →+* Ω} {g : ℕ} {T : Fin g → F}
    (chart : IsLocalCoordinates (integerSubalgebra M (W.comap y)) T) {k}
    (extension : ∀ f, δ (y f) = y (partials M T k f)) {f : F}
    (hf : W (y f) ≤ 1) : Φ (y f) ∈ W.boundedSeries 1 := by
  -- The ring `O` has the coordinates `T`, and `e` is its flow, which starts at an integral point.
  have hT : IsTranscendenceBasis M T := chart.isTranscendenceBasis
  let O := integerSubalgebra M (W.comap y)
  let e : O →+* Ω⟦X⟧ := ((Φ).toRingHom.comp y).comp O.val.toRingHom
  have origin (s) : constantCoeff (e s) ∈ W.integer := by simpa [e, -SetLike.coe_mem] using! s.2
  -- If `∂ s / ∂ Tₖ` is a natural number `n`, the flow of `s` is the integral series `s + n X`.
  have linear (s : O) (n : ℕ) (slope : partials M T k s = n) :
      PowerSeries.map W.integer.subtype (C ⟨y s, s.2⟩ + n • X) = e s := by
    simp [δ.taylorSeries_eq_C_add, extension, slope, e]
  -- This covers constants (`n = 0`) and coordinates (`n = 0, 1`), so the flow is integral on `O`.
  have integral : ∀ s, e s ∈ MvPowerSeries.withCoeffsIn W.integer Unit :=
    MvPowerSeries.mem_withCoeffsIn_of_span_eq_top chart.span_eq_top origin
      (fun c ↦ ⟨_, linear _ 0 (by simp [IsScalarTower.algebraMap_apply (𝓞 M) M F])⟩)
      fun l ↦ ⟨_, linear _ (if k = l then 1 else 0) (by simp [hT.1.partials_apply])⟩
  exact fun m ↦ (MvPowerSeries.mem_withCoeffsIn.1 (integral ⟨f, hf⟩) _).trans_eq (one_pow m).symm

namespace AbelianVariety

variable {A : AbelianVariety K} {a : A.functionField →ₐ[K] Ω}

/-- The function field is algebraic over the image of each of its endomorphisms, since the image has
the same transcendence degree. -/
instance (i : A.functionField →ₐ[K] A.functionField) :
    Algebra.IsAlgebraic i.fieldRange A.functionField := by
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis_of_trdeg_eq A.trdeg_functionField
  have basis := isTranscendenceBasis_of_algebraicIndependent (hS.1.map' i.injective)
  exact ⟨basis.isAlgebraic_apply (.id K _) i.range fun _ ↦ ⟨_, rfl⟩⟩

variable [Algebra K F]

/-- **A generic point with the logarithmic derivative of a point over `F` is defined over `F` and
the constants** (after Kolchin). Let the generic point `a ∈ A(Ω)` have, along the derivation `δ`,
the same logarithmic derivative (`logDeriv`) as a point `P` over the subfield `F`. Then `a` has its
values in every subfield `E` that contains `F` and the kernel of `δ`. -/
theorem apply_mem_of_logDeriv_eq {y : F →ₐ[K] Ω} {E : Subfield Ω} (mem : ∀ f, y f ∈ E)
    (constants : ∀ s, δ s = 0 → s ∈ E) {P}
    (same : A.logDeriv δ (A.pointOfEmbedding a) = A.logDeriv δ (A.mapPoints y P)) (f) :
      a f ∈ E := by
  -- The difference `R = a - P` is at rest, so its values are constants and it is defined over `E`.
  let E' := E.toIntermediateField fun s ↦ constants _ (δ.map_algebraMap s)
  let R := A.pointOfEmbedding a - A.mapPoints y P
  have rest : A.logDeriv δ R = 0 := by simp [R, same]
  have R_mem : R ∈ (A.mapPoints E'.val).range := A.mem_range_mapPoints E'.val fun U hU inside s ↦
    have zero : δ (pointValue R U s) = 0 := by simpa using (A.logDeriv_eq_iff hU inside).1 rest s
    ⟨⟨_, constants _ zero⟩, rfl⟩
  have P_mem : A.mapPoints y P ∈ (A.mapPoints E'.val).range :=
    ⟨A.mapPoints (y.codRestrict E'.toSubalgebra mem) P, A.mapPoints_mapPoints ..⟩
  -- So `a = R + P` is a point `Q` over `E`, and there each function is a section `s`.
  obtain ⟨Q, image⟩ := sub_add_cancel (A.pointOfEmbedding a) _ ▸ add_mem R_mem P_mem
  obtain ⟨V, -, _, s, rfl⟩ := A.exists_germToFunctionField_eq f
  have generic := pointMem_pointOfEmbedding (U := V) a
  rw [← image, pointMem_pointsMap_iff_of_isLocalHom] at generic
  rw [← pointValue_pointOfEmbedding, ← image, pointValue_mapPoints generic]
  exact SetLike.coe_mem _

/-! ### Uniform denominators -/

variable [CharZero K]

variable (A) in
/-- The valuation ring `O` of the function field has uniform denominators: each derivation `D` of
that field has a multiple `d • D`, with `d ≠ 0` in `K`, that maps each of the valuation rings
`([n]^*)⁻¹ O`, `n ≠ 0`, to itself. This holds if these are finitely many smooth rings, as for the
special fibre at a prime of good reduction, where all of them are `O`. -/
def HasUniformDenominators (O : ValuationSubring A.functionField) : Prop :=
  ∀ D : Derivation K A.functionField A.functionField, ∃ d : K, d ≠ 0 ∧
    ∀ (n : ℕ) (hn : n ≠ 0) f, A.nsmulPullback hn f ∈ O → A.nsmulPullback hn (d • D f) ∈ O

namespace HasUniformDenominators

section Arc

/- In this section `p` is a prime number with `W p < 1`, the valuation induced by `a` has uniform
denominators, the elements of `F` of value at most one have integral Taylor series, and the
logarithmic derivative of `a` along `δ` is a vector `μ` with entries in `F`. -/

variable [CharZero Ω] (h : A.HasUniformDenominators (W.comap a.toRingHom).valuationSubring)
  {p : ℕ} (prime : p.Prime) (lt : W p < 1)
  {y : F →ₐ[K] Ω}
  (integral : ∀ f, W (y f) ≤ 1 → δ.taylorSeries (.id K Ω) (y f) ∈ W.boundedSeries 1)
  {μ : Fin A.dim → F} (arc : A.logDeriv δ (A.pointOfEmbedding a) = y ∘ μ)
include h prime lt integral arc

/-- For `1 < ρ` there is an endomorphism `i` of the function field such that the Taylor series of
`a (i f)` is bounded by one on the disc of radius `ρ⁻¹` whenever `W (a (i f)) ≤ 1`; that is, its
`m`-th coefficient has value at most `ρ ^ m`. The proof takes for `i` the pull-back along
multiplication by a high power of `p`. -/
theorem exists_taylorSeries_mem_boundedSeries (hρ : 1 < ρ) :
    ∃ i : A.functionField →ₐ[K] A.functionField,
    ∀ f, W (a (i f)) ≤ 1 → Φ (a (i f)) ∈ W.boundedSeries ρ := by
  -- Let the fields `d V` be integral at all multiples, and let `ν = p ^ k μ / d` be integral.
  choose d d_ne preserves using fun l ↦ h (A.invariantVectorField l)
  obtain ⟨k, ν_le⟩ : ∃ k : ℕ, ∀ l, W (y (p ^ k * (d l)⁻¹ • μ l)) ≤ 1 :=
    (eventually_all.2 fun l ↦ (W.comap y.toRingHom).eventually_pow_mul_le_one (by simpa) _).exists
  let ν (l) := p ^ k * (d l)⁻¹ • μ l
  -- Choose `e` for the radius. For `i = [p ^ (e + k)]` the point `a ∘ i` moves along the `d V` with
  -- the logarithmic derivative `p ^ e ν`.
  obtain ⟨e, bounded⟩ := W.exists_subset_boundedSeries_of_ode prime lt hρ
  have n_ne := pow_ne_zero (e + k) prime.ne_zero
  let i := A.nsmulPullback n_ne
  have multiple : A.logDeriv δ (A.pointOfEmbedding (a.comp i)) = p ^ (e + k) • (y ∘ μ) := by
    rw [pointOfEmbedding_comp_nsmulPullback, map_nsmul, arc]
  have derivative (f) : δ (a (i f)) = p ^ e • ∑ l,
    y (ν l) * a (i (d l • A.invariantVectorField l f)) :=
    calc _ = ∑ l, p ^ (e + k) • y (μ l) * a (i (A.invariantVectorField l f)) :=
          A.logDeriv_pointOfEmbedding_eq_iff.1 multiple f
      _ = _ := by simp [ν, Finset.mul_sum, pow_add, mul_assoc, d_ne]
  -- So the flows of the integral functions solve a linear system divisible by `p ^ e`.
  let S := (fun f ↦ Φ (a (i f))) '' {f | W (a (i f)) ≤ 1}
  have flow (f) : (Φ (a (i f))).derivative =
      (p ^ e : Ω) • ∑ l, Φ (y (ν l)) * Φ (a (i (d l • A.invariantVectorField l f))) := by
    simp [δ.derivative_taylorSeries, derivative, smul_eq_C_mul]
  refine ⟨i, fun f hf ↦ bounded le_rfl S (by simp [S]) ?_ ⟨f, hf, rfl⟩⟩
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨_, sum_mem fun l _ ↦ ?_, flow f⟩
  exact Submodule.smul_mem _ (⟨_, integral _ (ν_le l)⟩ : W.boundedSeries 1)
    (Submodule.subset_span ⟨_, preserves l _ n_ne f hf, rfl⟩)

/-- **The derivation preserves integrality at `a`.** Let `a` embed the function field and `y` a
field `F` in `Ω`, and let `W p < 1`. Let the valuation `W ∘ a` have uniform denominators
(`HasUniformDenominators`), and let all `δ ^ m (y f) / m!` have value at most one if `y f` has.
Suppose that `a` and a point `P` over `F` have the same logarithmic derivative `μ` along
`δ`, with entries in `F`. Then `W (a t) ≤ 1` implies `W (δ (a t)) ≤ 1`. -/
theorem valuation_derivation_le_one {P} (at_P : A.logDeriv δ (A.mapPoints y P) = y ∘ μ) {t}
    (ht : W (a t) ≤ 1) : W (δ (a t)) ≤ 1 := by
  -- Let `B` be the ring of the elements whose flow is bounded on the disc of radius `ρ⁻¹ < 1`. The
  -- values at `a` are quotients of such elements.
  refine le_of_forall_gt_imp_ge_of_dense fun ρ hρ ↦ ?_
  let B := (W.boundedSeries ρ).comap (Φ).toRingHom
  have kernel {s} (zero : δ s = 0) (le : W s ≤ 1) : s ∈ B :=
    by simpa [B, δ.taylorSeries_eq_C_add, zero] using W.C_mem_boundedSeries le
  have smooth (f) (le : W (y f) ≤ 1) : y f ∈ B :=
    W.boundedSeries_mono hρ.le (integral f le)
  -- One of `s` and `s⁻¹` is integral, so it suffices that they lie in `B` when they are integral.
  let E := Subfield.closure (B : Set Ω)
  have quotient {s} (mem : W s ≤ 1 → s ∈ B) (mem' : W s⁻¹ ≤ 1 → s⁻¹ ∈ B) : s ∈ E := by
    obtain le | le := W.valuationSubring.mem_or_inv_mem s
    · exact Subfield.subset_closure (mem le)
    · exact inv_mem_iff.1 (Subfield.subset_closure (mem' le))
  have values (f) : y f ∈ E := quotient (smooth f) (map_inv₀ y f ▸ smooth f⁻¹)
  have constants (s) (zero : δ s = 0) : s ∈ E :=
    quotient (kernel zero) (kernel (by simp [δ.leibniz_inv, zero]))
  have meromorphic : ∀ s, a s ∈ E :=
    A.apply_mem_of_logDeriv_eq values constants (arc.trans at_P.symm)
  -- Let `O` be the ring of `W ∘ a`, and `R` its trace on the image of a multiplication `i`. Then
  -- `a` restricts to `ψ : R → B`, so `δ` is at most `ρ` on the integral closure of `R`.
  obtain ⟨i, slow : ∀ f, W (a (i f)) ≤ 1 → a (i f) ∈ B⟩ :=
    h.exists_taylorSeries_mem_boundedSeries prime lt integral arc hρ
  let O := (W.comap a.toRingHom).valuationSubring
  let R := O.comap (algebraMap i.fieldRange _)
  let ψ : R →+* B := (a.toRingHom.comp (algebraMap R _)).codRestrict B
    fun ⟨⟨_, f, rfl⟩, (le : W (a (i f)) ≤ 1)⟩ ↦ slow f le
  have linear {s} (hs : IsIntegral R s) : W (δ (a s)) ≤ ρ :=
    have image : IsIntegral B (a s) := hs.map_of_comp_eq ψ a.toRingHom rfl
    have almost : IsAlmostIntegral B (a s) := image.isAlmostIntegral_of_mem_closure (meromorphic s)
    δ.valuation_apply_le_of_isAlmostIntegral Subtype.prop almost
  -- The ring `O` is a localisation of the integral closure: some unit `r` of `O` and `r t` are
  -- integral over `R`. Apply the quotient rule `r δ t = δ (r t) - t δ r`.
  obtain ⟨r, hr, unit, hrt⟩ : ∃ r, IsIntegral R r ∧ O.valuation r = 1 ∧ IsIntegral R (r * t) :=
    (O.coe_localAt_integralClosure (O := R) rfl).ge ht
  replace unit : W (a r) = 1 :=
    (W.comap a.toRingHom).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.2 unit
  calc W (δ (a t)) = W (δ (a (r * t)) - a t * δ (a r)) := by simp [unit]
    _ ≤ ρ := W.map_sub_le (linear hrt) (by grw [map_mul, ht, linear hr, one_mul])

end Arc

variable {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra M F] [IsScalarTower K M F]
  {S : Fin A.dim → A.functionField} {T : Fin A.dim → F} {j : A.functionField →ₐ[K] F}

variable (j) in
/-- **Regularity passes from a valuation with uniform denominators to all smooth valuations.** Let
`η` be a valuation of the function field at whose images under all `[n]` the vector fields have
poles of bounded order (`HasUniformDenominators`), and at which `dim A` functions `S` have
algebraically independent residues (`IsGaussFamily`). Let `j` embed the function field in a field
`F` over a number field `M`. Let the valuation `v` of `F` lie above a prime `w` of `M`, and `η`
above the prime of `K` below `w`. Let `v` be smooth: its ring has étale coordinates `T` over `𝓞 M`
(`IsLocalCoordinates`). If the invariant form `ψ dx₁ ∧ ⋯ ∧ dx_g` is regular at `η`, then its image
under `j` is regular at `v`. -/
theorem regularOn_of_isLocalCoordinates [NumberField K] {η : Valuation A.functionField ℝ≥0}
    (h : A.HasUniformDenominators η.valuationSubring) (gauss : η.IsGaussFamily K S)
    {ψ : A.functionField} {x κ}
    (invariant : formPairing A.invariantVectorField (ψ • topWedge K x) = algebraMap K _ κ)
    (regular : RegularOn K η.valuationSubring (ψ • topWedge K x))
    {w : HeightOneSpectrum (𝓞 M)}
    (below : η.valuationSubring.LiesOver (w.under (𝓞 K)).valuationRing)
    {v : Valuation F ℝ≥0} (above : v.valuationSubring.LiesOver w.valuationRing)
    (chart : IsLocalCoordinates (integerSubalgebra M v) T) :
    RegularOn M v.valuationSubring (j ψ • topWedge M (j ∘ x)) := by
  -- We bound the value of the form on the fields `D` dual to `T`. Let `μ` be the logarithmic
  -- derivative of `j`.
  have hT : IsTranscendenceBasis M T := chart.isTranscendenceBasis
  let D := partials M T
  rw [hT.topWedge_eq_smul, smul_smul]
  refine regularOn_smul_topWedge (?_ : v (j ψ * jacobian D (j ∘ x)) ≤ 1) chart.mem
  let μ := Matrix.of fun k ↦ A.logDeriv ((D k).restrictScalars K) (A.pointOfEmbedding j)
  -- Over an extension `Ω` of `F` take a point `a` that induces the ring of `η` and is generic over
  -- `F`. It exists because `η` and `v` have the same valuation ring in `K`.
  obtain ⟨Ω, _, _, _, W, X, rfl, generic : W.IsGaussFamily F X, -⟩ :=
    exists_isAlgClosed_isGaussFamily v (Fin A.dim)
  algebraize [(algebraMap F Ω).comp (algebraMap K F)]
  obtain ⟨a, rfl : a ∘ S = X, ring_eq⟩ := gauss.exists_algHom_comp_eq_and_comap_eq
    (isTranscendenceBasis_of_algebraicIndependent gauss.algebraicIndependent)
    (generic.restrictScalars K) (SetLike.ext_iff.1 (below.trans above.under.symm))
  rw [← ring_eq] at h regular
  -- Extend `D k` to a field `δ k` along which `a` has the logarithmic derivative of `j`. It is
  -- integral at `a`.
  have : CharZero Ω := Algebra.charZero_of_charZero K Ω
  let y := IsScalarTower.toAlgHom K F Ω
  have extend (k) : ∃ δ : Derivation K Ω Ω, (∀ f, δ (y f) = y (D k f)) ∧
      A.logDeriv δ (A.pointOfEmbedding a) = y ∘ μ k :=
    A.exists_derivation_extension_logDeriv_eq generic.algebraicIndependent
      ((D k).restrictScalars K) _
  choose δ extension arc using extend
  have preserves (k t) : W (a t) ≤ 1 → W (δ k (a t)) ≤ 1 :=
    h.valuation_derivation_le_one w.prime_p
      (by simpa using above.map_p_lt_one)
      (fun _ ↦ chart.taylorSeries_mem_boundedSeries_one (extension k)) (arc k)
      (A.logDeriv_mapPoints y (RingHom.toSemilinearMap _) (extension k) _)
  -- By the chain rule the form has the same value at `j` and at `a`.
  have at_j : j ψ * jacobian D (j ∘ x) = algebraMap K F κ * μ.det :=
    A.mul_jacobian_eq_mul_det (δ := fun k ↦ (D k).restrictScalars K) (fun _ ↦ rfl) invariant
  have at_a : a ψ * jacobian δ (a ∘ x) = algebraMap K Ω κ * (y.mapMatrix μ).det :=
    A.mul_jacobian_eq_mul_det arc invariant
  have value : y (j ψ * jacobian D (j ∘ x)) = a ψ * jacobian δ (a ∘ x) := by
    rw [at_j, at_a, map_mul, y.commutes, y.map_det]
  -- At `a` the form is regular.
  exact (congrArg W value).trans_le (RegularOn.valuation_mul_jacobian_le_one regular preserves)

end AbelianVariety.HasUniformDenominators

import Definitions.Variety.LogGeneralType
import Lib.Pluricanonical.Logarithmic

/-!
# Pluricanonical forms as tensors and as functions

This file translates general type and logarithmic general type, as `Definitions.Variety.GeneralType`
and `Definitions.Variety.LogGeneralType` define them, into bigness of `K + Δ` as the library uses
it. Let `K / k` be a function field of dimension `n` in characteristic zero, with a transcendence
basis `z`, and let the boundary `Δ` be a set of valuation rings. An `m`-canonical form is an element
of the `m`-th tensor power of `⋀ⁿ Ω[K⁄k]` (`PluriForm`). The library represents it by the function
`f` for which it equals `f (dz)^m`.

A tensor that is regular at a prime divisor is there a combination of products of sections of `K`,
so general type implies that `K` is big (`IsGeneralType.isOfLogGeneralType`). A tensor is
logarithmic at a prime divisor if and only if it is a section of `m (K + Δ)` there, so logarithmic
general type means that `K + Δ` is big (`isLogGeneralType_iff`). For the empty boundary the two
notions agree (`isLogGeneralType_empty_iff`).
-/

namespace FunctionField

open MvPolynomial

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n m : ℕ}
  {z : Fin n → K}

/-! ### The coefficient of a tensor -/

/-- The `m`-canonical forms are a line over `K` with basis `(dz)^m`. In this basis the coefficient
of `du₁ ⊗ ⋯ ⊗ duₘ`, for `n`-tuples `uₑ`, is the product of the Jacobians `∂uₑ/∂z`. -/
theorem _root_.IsTranscendenceBasis.exists_linearEquiv_pluriForm (hz : IsTranscendenceBasis k z)
    (m : ℕ) : ∃ coeff : PluriForm k K n m ≃ₗ[K] K, ∀ u : Fin m → Fin n → K,
      coeff (PiTensorProduct.tprod K fun e ↦ topWedge k (u e)) =
        ∏ e, jacobian (partials k z) (u e) := by
  -- The coefficient of an `n`-form is its value on the fields `∂/∂zᵢ`.
  let line : ⋀[K]^n Ω[K⁄k] ≃ₗ[K] K :=
    .ofBijective _ (hz.formPairing_bijective (hz.jacobian_self.trans_ne one_ne_zero))
  have value (u : Fin n → K) : line (topWedge k u) = jacobian (partials k z) u :=
    formPairing_topWedge ..
  exact ⟨(PiTensorProduct.congr fun _ ↦ line).trans
    (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv, by simp [value]⟩

/-! ### Bigness -/

/-- If `K` is of general type, then the canonical divisor is big, and so is its sum with any
boundary `Δ`. -/
theorem IsGeneralType.isOfLogGeneralType (h : IsGeneralType k K) {Δ : Set (ValuationSubring K)} :
    IsOfLogGeneralType k K Δ := by
  obtain ⟨fg, n, m, z, ω, hz, ne_zero, regular⟩ := h
  obtain ⟨coeff, values⟩ := hz.exists_linearEquiv_pluriForm m
  -- The coefficient of a regular form is a combination of products of Jacobians of elements of `O`.
  have mem {O : ValuationSubring K} {η : PluriForm k K n m} (hη : IsRegularOn O η) :
      coeff η ∈ formsAt k Δ O z m := by
    obtain ⟨t, c, w, hc, hw, form_eq⟩ := hη
    have value : coeff η = ∑ a, c a * ∏ e, jacobian (partials k z) (w a e) := by
      rw [form_eq, ← coeff.coe_toLinearMap, map_sum]
      simp [values]
    exact value ▸ sum_mul_prod_mem_formsAt hc fun a e ↦ by
      simpa using mul_jacobian_pow_mem_formsAt (m := 1) hz O.one_mem (hw a e)
  refine ⟨m, .of_mul_mem fg hz (g := coeff ω) (by simpa) hz ?_⟩
  rintro _ (rfl | ⟨i, rfl⟩) O hO
  · simpa using mem (regular O hO).1
  · simpa [mul_comm] using mem ((regular O hO).2 i)

/-! ### Logarithmic forms -/

variable {Δ : Set (ValuationSubring K)} {O : ValuationSubring K} {ω : PluriForm k K n m}

omit [CharZero k] in
/-- Off the boundary a logarithmic form is regular. -/
theorem IsLogarithmicAt.isRegularOn (h : IsLogarithmicAt Δ O ω) (off : O ∉ Δ) :
    IsRegularOn O ω := by
  obtain ⟨t, c, u, hc, hu, form_eq⟩ := h
  have units (a e i) : O.valuation (u a e i) = 1 := (hu a e i).2 off
  refine ⟨t, _, u, fun a ↦ O.mem_of_valuation_le_one _ ?_,
    fun a e i ↦ O.mem_of_valuation_le_one _ (units a e i).le, form_eq⟩
  simpa [units] using hc a

omit [CharZero k] in
/-- Logarithmic general type for the empty boundary implies general type. -/
theorem IsLogGeneralType.isGeneralType (h : IsLogGeneralType k K ∅) : IsGeneralType k K :=
  have ⟨fg, n, m, z, ω, hz, ne, logarithmic⟩ := h
  ⟨fg, n, m, z, ω, hz, ne, fun O hO ↦
    (logarithmic O hO).imp (·.isRegularOn id) (forall_imp fun _ ↦ (·.isRegularOn id))⟩

/-- Let `coeff` take an `m`-canonical form `f (dz)^m` to `f`. At a prime divisor, a form is
logarithmic along `Δ` if and only if its coefficient is a section of `m (K + Δ)`. -/
theorem isLogarithmicAt_iff_mem_formsAt (fg : Algebra.EssFiniteType k K)
    (hz : IsTranscendenceBasis k z) (hO : IsDivisorial k O) {coeff : PluriForm k K n m ≃ₗ[K] K}
    (values : ∀ u : Fin m → Fin n → K, coeff (PiTensorProduct.tprod K fun e ↦ topWedge k (u e)) =
      ∏ e, jacobian (partials k z) (u e)) :
    IsLogarithmicAt Δ O ω ↔ coeff ω ∈ formsAt k Δ O z m := by
  -- The coefficient of `∑ c dlog u₁ ⊗ ⋯ ⊗ dlog uₘ` is made of logarithmic Jacobians.
  have value {t} (c : Fin t → K) (u : Fin t → Fin m → Fin n → K) :
      coeff (∑ a, (c a / ∏ e, ∏ i, u a e i) • PiTensorProduct.tprod K fun e ↦ topWedge k (u a e)) =
        ∑ a, c a * ∏ e, logJacobian (partials k z) (u a e) := by
    rw [← coeff.coe_toLinearMap, map_sum]
    simp [values, logJacobian_eq_jacobian_div_prod, div_mul_eq_mul_div, mul_div_assoc]
  constructor
  · rintro ⟨t, c, u, hc, hu, rfl⟩
    exact value c u ▸ sum_mul_prod_mem_formsAt hc fun a e ↦
      logJacobian_mem_formsAt hz fun off i ↦ (hu a e i).2 off
  · -- A section is a regular multiple of a single `(dlog u)^m`.
    intro mem
    obtain ⟨u, ne, regular, units⟩ : IsLogFormAt (partials k z) Δ O m (coeff ω) :=
      ((isLogFormAt_tfae fg hz hO).out 1 2).2 mem
    have u_ne (i) : u i ≠ 0 := fun zero ↦ ne <| by
      rw [logJacobian_eq_jacobian_div_prod, Finset.prod_eq_zero (Finset.mem_univ i) zero, div_zero]
    refine ⟨1, fun _ ↦ _, fun _ _ ↦ u, fun _ ↦ regular, fun _ _ i ↦ ⟨u_ne i, (units · i)⟩,
      coeff.injective ?_⟩
    rw [value]
    simp [ne]

/-- A pair is of logarithmic general type, as defined by tensors, if and only if `K + Δ` is big. -/
theorem isLogGeneralType_iff : IsLogGeneralType k K Δ ↔ IsOfLogGeneralType k K Δ := by
  constructor
  · rintro ⟨fg, n, m, z, ω, hz, ne, logarithmic⟩
    obtain ⟨coeff, values⟩ := hz.exists_linearEquiv_pluriForm m
    refine ⟨m, .of_mul_mem fg hz (coeff.map_ne_zero_iff.2 ne) hz fun a ha O hO ↦ ?_⟩
    have forms := logarithmic O hO
    simp only [isLogarithmicAt_iff_mem_formsAt fg hz hO values, map_smul, smul_eq_mul] at forms
    obtain rfl | ⟨i, rfl⟩ := ha
    · simpa using forms.1
    · simpa [mul_comm] using forms.2 i
  · rintro ⟨m, big⟩
    obtain ⟨n, z, f, hz, ne, mem⟩ := big.exists_mul_mem_self
    obtain ⟨coeff, values⟩ := hz.exists_linearEquiv_pluriForm m
    refine ⟨big.fg, n, m, z, coeff.symm f, hz, coeff.symm.map_ne_zero_iff.2 ne, fun O hO ↦ ?_⟩
    simp only [isLogarithmicAt_iff_mem_formsAt big.fg hz hO values, map_smul, smul_eq_mul,
      LinearEquiv.apply_symm_apply]
    exact ⟨by simpa using mem 1 (.inl rfl) O hO,
      fun i ↦ by simpa [mul_comm] using mem _ (.inr ⟨i, rfl⟩) O hO⟩

/-- For the empty boundary, logarithmic general type is general type. -/
theorem isLogGeneralType_empty_iff : IsLogGeneralType k K ∅ ↔ IsGeneralType k K :=
  ⟨(·.isGeneralType), fun h ↦ isLogGeneralType_iff.2 h.isOfLogGeneralType⟩

end FunctionField

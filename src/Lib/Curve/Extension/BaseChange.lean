import Lib.Pluricanonical.Curve

/-!
# Constant field extensions: places and differentials

This file shows that the genus of a curve in characteristic zero does not change when the field of
constants is extended. Let `K/k` be a function field of one variable and `E = K·k'` the fraction
field of `k' ⊗ K`, where `k'/k` need not be algebraic. If `k` is the fraction field of `R`, the
`R`-algebra homomorphisms from an `R`-subalgebra of `K` to `k'` come from places of `E`
(`exists_place_of_algHom`), and `d/dt` extends to `E` (`derivation_map`).

In characteristic zero a basis of the regular pluricanonical forms of `K` remains one in `E`
(`isPluricanonicalBasis`), so the genus is unchanged (`genus_eq`). That it spans is a case
of base change for forms in any dimension (`FunctionField.pluriforms_le_span_image`). The
results are used for the base change of curves and their models, and to pass to an algebraically
closed field of constants.

Reference: Stichtenoth, Algebraic Function Fields and Codes, 1993 (constant field extensions).
-/

open FunctionField
open scoped TensorProduct

noncomputable section

namespace Curve

variable {k K k' E : Type} [Field k] [Field K] [Field k'] [Field E] [Algebra k K] [Algebra k k']
  [Algebra k' E] {j : K →+* E}

namespace IsConstantExtension

/-- The constants of `K` are regular at every place of `E`. -/
theorem isOver_comap (h : IsConstantExtension k K k' E j) (Q : Place k' E) :
    (Q.ring.comap j).IsOver k :=
  fun a ↦ by simp [h.commutes, Q.algebraMap_mem_ring]

section Algebra

variable [Algebra K E] (h : IsConstantExtension k K k' E)
include h

/-- Let `k` be the fraction field of `R`. Let `j` embed the `R`-algebra `A` in `K`. Every
homomorphism `χ : A → k'` is evaluation at some place `Q` of `E`: each `f ∈ A` has the value `χ f`
at `Q`. -/
theorem exists_place_of_algHom [IsFunctionField k' E] {R : Type*} [CommRing R] [Algebra R k]
    [IsFractionRing R k] [Algebra R K] [Algebra R k'] [IsScalarTower R k K]
    [IsScalarTower R k k'] {A : Type} [CommRing A] [Algebra R A] {j : A →ₐ[R] K}
    (hj : Function.Injective j) (χ : A →ₐ[R] k') :
    ∃ Q : Place k' E, ∀ f, Q ∈ fibre k' (algebraMap K E (j f)) (χ f) := by
  -- As `k'` is flat over `R`, the ring `k' ⊗ A` embeds in `E`. Apply Chevalley's theorem to it.
  algebraize [(algebraMap k' E).comp (algebraMap R k')]
  have : IsScalarTower R K E := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R k K, h.commutes, ← IsScalarTower.algebraMap_apply R]
    rfl
  have := (Module.flat_iff_of_isLocalization k (nonZeroDivisors R) k').1 inferInstance
  obtain ⟨Q, close⟩ := Place.chevalley_exists_mem_fibre _ (AlgHom.liftEquiv R k' A k' χ)
    ((h.ker_liftEquiv k' hj).trans_le bot_le)
  exact ⟨Q, fun f ↦ by simpa using close (1 ⊗ₜ f)⟩

/-- For differentials `ω` and `θ ≠ 0` of `K`, the ratio `ω / θ` is the same whether it is formed in
`K` or in `E`. -/
theorem formRatio_map [IsFunctionField k K] [IsFunctionField k' E] [Algebra k E]
    [IsScalarTower k k' E] [IsScalarTower k K E] {θ : Ω[K⁄k]} (hθ : θ ≠ 0) (ω : Ω[K⁄k]) :
    formRatio (KaehlerDifferential.map k k' K E ω) (KaehlerDifferential.map k k' K E θ) =
      algebraMap K E (formRatio ω θ) := by
  have map_eq (ω) : KaehlerDifferential.map k k' K E ω =
      algebraMap K E (formRatio ω θ) • KaehlerDifferential.map k k' K E θ := by
    rw [algebraMap_smul, ← map_smul, formRatio_smul_cancel hθ]
  -- As `K` generates `E`, some `dt` is not zero in `E`. So the image of `θ` is not zero.
  obtain ⟨t, ht⟩ := exists_diff_ne_zero_of_adjoin_eq_top h.adjoin_eq_top
  rw [diff, ← KaehlerDifferential.map_D k k' K E, map_eq] at ht
  rw [map_eq ω, formRatio_smul_self (right_ne_zero_of_smul ht)]

end Algebra

/-! ### Derivations -/

variable [IsFunctionField k K] [IsFunctionField k' E] (h : IsConstantExtension k K k' E j)
include h

/-- For `t ∈ K` with `dt ≠ 0`, the derivation `d/dt` of `E` extends that of `K`. -/
theorem derivation_map {t : K} (ht : diff k t ≠ 0) (f : K) :
    derivation k' (j t) (j f) = j (derivation k t f) := by
  -- Make `E` an algebra over `K` by `j`, and compare the ratios `df / dt`.
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra K E, algebraMap K E = j := ⟨j.toAlgebra, rfl⟩
  obtain ⟨_, _, _⟩ := h.exists_isScalarTower
  simp only [derivation_apply, ← h.formRatio_map ht, KaehlerDifferential.map_D]

/-! ### Regular forms -/

variable [CharZero k] {t : K} {n : ℕ}

/-- **Regular forms pull back.** In characteristic zero, let `t ∈ K` be nonconstant, and let the
ring of the place `Q` of `E` contain that of the place `P` of `K`. If the form `φ (dt)ⁿ` is regular
at `P`, then it is regular at `Q`. -/
theorem valuation_map_le (ht : Transcendental k t) {P : Place k K} {Q : Place k' E}
    (le : P.ring ≤ Q.ring.comap j) {φ : K}
    (hφ : P.1 φ ≤ .exp (n * P.ordForm (diff k t))) :
    Q.1 (j φ) ≤ .exp (n * Q.ordForm (diff k' (j t))) := by
  -- The ring of `Q` contains a uniformiser `u` at `P` and the coefficient `φ (dt/du)ⁿ`. Change the
  -- generator from `du` to `dw`, for the uniformiser `w` at `Q`.
  have := Algebra.charZero_of_charZero k k'
  let u := P.uniformizer
  have hu : Transcendental k u := P.transcendental_uniformizer
  have coeff : j φ * derivation k' (j u) (j t) ^ n ∈ Q.ring := by
    simpa [h.derivation_map hu.diff_ne_zero] using!
      le ((P.valuation_le_iff_mul_zpow_mem ht.diff_ne_zero).1 hφ)
  have change : derivation k' Q.uniformizer (j u) ∈ Q.ring :=
    Q.valuation_derivation_le_one Q.ord_uniformizer (le P.uniformizer_mem_ring)
  rw [Q.valuation_le_iff_mul_zpow_mem (h.transcendental ht).diff_ne_zero, zpow_natCast]
  exact mul_formRatio_pow_mem_of_mem (h.transcendental hu).diff_ne_zero coeff change

/-- In characteristic zero, a regular form `φ (dt)ⁿ` of `K`, `t` nonconstant, is regular in `E`. For
curves this needs no local uniformization, unlike `FunctionField.map_mem_formsAt`. -/
theorem map_mem_pluricanonical (ht : Transcendental k t) {φ : K}
    (hφ : φ ∈ pluricanonical k t n) : j φ ∈ pluricanonical k' (j t) n :=
  have := Algebra.charZero_of_charZero k k'
  mem_pluricanonical_iff.2 fun Q ↦
    have ⟨P, le⟩ := exists_place_ring_le_valuationSubring _ (h.isOver_comap Q)
    h.valuation_map_le ht le (mem_pluricanonical_iff.1 hφ P)

omit [IsFunctionField k' E]

/-- In characteristic zero, let `t ∈ K` be nonconstant. A basis over `k` of the regular
`n`-canonical forms `φ (dt)ⁿ` of `K` remains a basis over `k'` of those of `E`. -/
theorem isPluricanonicalBasis (ht : Transcendental k t) {σ : Type*} {e : σ → K}
    (basis : IsPluricanonicalBasis k t n e) : IsPluricanonicalBasis k' (j t) n (j ∘ e) := by
  have := Algebra.charZero_of_charZero k k'
  have := h.isFunctionField
  refine ⟨h.linearIndependent basis.linearIndependent, le_antisymm ?_ ?_⟩
  · exact Submodule.span_le.2 <| Set.range_subset_iff.2 fun i ↦
      h.map_mem_pluricanonical ht (basis.mem i)
  -- The forms span. This holds in any dimension, for forms regular at all prime divisors.
  show pluricanonical k' (j t) n ≤ .span k' (Set.range (j ∘ e))
  algebraize [(algebraMap k' E).comp (algebraMap k k')]
  let ι : K →ₐ[k] E := ⟨j, h.commutes⟩
  have base : IsFieldBaseChange k' ι :=
    .of_trdeg_le h.adjoin_eq_top (by simp [IsFunctionField.trdeg_eq])
  rw [pluricanonical_eq_pluriforms (h.transcendental ht).diff_ne_zero, Set.range_comp,
    show ⇑j = ι from rfl, ← Submodule.span_image_span, basis.span_eq,
    pluricanonical_eq_pluriforms ht.diff_ne_zero]
  exact pluriforms_le_span_image inferInstance
    (ht.isTranscendenceBasis _ (IsFunctionField.trdeg_eq k K)) base

/-- **Invariance of the genus**: in characteristic zero the constant field extension `E/k'` has the
same genus as `K/k`. -/
theorem genus_eq : genus k' E = genus k K := by
  -- A basis of the regular differentials `φ dt` remains one.
  have := Algebra.charZero_of_charZero k k'
  have := h.isFunctionField
  obtain ⟨t, ht, -⟩ := ‹IsFunctionField k K›.exists_isSeparating
  obtain ⟨r, e, basis⟩ := exists_isPluricanonicalBasis k t 1
  rw [← finrank_pluricanonical_one (h.transcendental ht).diff_ne_zero,
    ← finrank_pluricanonical_one ht.diff_ne_zero, (h.isPluricanonicalBasis ht basis).finrank_eq,
    basis.finrank_eq]

end IsConstantExtension

end Curve

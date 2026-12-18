import Lib.Projective.Canonical.Uniqueness
import New.Faltings.Shafarevich.GeneralType.Count

/-!
# An analogue of Shafarevich's conjecture for embedded varieties of general type

This is the main file of the folder; its theorems apply the log tensor bound. Let `K` be a number
field, `S` a finite set of primes and `cond S = 1 + ∑_{v ∈ S} log N v + log |D_K|`. Take smooth,
geometrically integral `X ⊂ ℙ^(N-1)` over `K` of general type and dimension `n`, cut out by forms of
degree `d` (`IsSmoothVariety`), with smooth reduction at each `v ∉ S` after a linear change of
coordinates (`HasSmoothReduction`). Put `E = ack (3 N + 10) (N + d + 2)` and `κ = (2 [K:ℚ]) ^ E`.
Each `X` is birational over `K` to a hypersurface of degree at most `E` with coefficients of height
at most `κ * cond S` relative to `K` (`exists_hypersurfaceModel_logHeight₁_le`), and there are at
most `exp (κ * cond S)` birational classes (`exists_finset_birational_card_le_exp_ack`). The same
number bounds the isomorphism classes of canonically polarised `X` and of minimal surfaces, for
which birational means isomorphic.

A logarithmic tensor on the moduli bounds their height, Galois descent turns this into an equation
over `K` (`SmallModel`), and Northcott's theorem counts (`Count`). This file takes the row
`ack (3 N + 9)` of Ackermann's function for the scale `σ` of those files.
-/

open MvPolynomial NumberField IsDedekindDomain Module ProjectiveIdeal GrowthScale FunctionField

namespace Shafarevich

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))} {N n d : ℕ}

/-- **The height of a variety of general type with good reduction.** The function field `R` has
`n + 1` generators `t` whose relations are the multiples of one polynomial `χ ≠ 0` over `K`, of
degree at most `E = ack (3 N + 10) (N + d + 2)` and with coefficients of height, relative to `K`, at
most `(2 [K:ℚ]) ^ E * cond S`. -/
theorem exists_hypersurfaceModel_logHeight₁_le {I : Ideal (MvPolynomial (Fin N) K)}
    (hI : IsSmoothVariety n d I) (general : IsOfGeneralType I)
    (good : ∀ v ∉ S, HasSmoothReduction n I v) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R) (t : Fin (n + 1) → R)
      (χ : MvPolynomial (Fin (n + 1)) K), IsGenericZero I x ∧
      IntermediateField.adjoin K (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ (∀ P, aeval t P = 0 ↔ χ ∣ P) ∧
      χ.totalDegree ≤ ack (3 * N + 10) (N + d + 2) ∧ ∀ α, Height.logHeight₁ (χ.coeff α) ≤
        (2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) * cond S := by
  obtain ⟨R, _, _, x, hx, t, χ, model⟩ :=
    exists_isBoundedHypersurfaceModel hI general good (absorbs_ackermann (by omega))
  exact ⟨R, _, _, x, t, χ, hx, model.adjoin_eq_top, model.ne_zero, model.aeval_eq_zero_iff,
    model.totalDegree_le.trans (Growth.ack_ack_add_le_ack_succ (by omega)), fun α ↦
      (logHeight₁_le_of_mem_lowNumbersOfLevel (model.coeff_mem α)).trans
        (two_mul_pow_mul_cond_mono (Growth.ack_ack_add_le_ack_succ (b := 7) (by omega)))⟩

variable (S) in
/-- **The number of varieties of general type with good reduction.** Let the property `P` imply
general type. The smooth varieties with `P` and good reduction outside `S` lie in at most
`exp ((2 [K:ℚ]) ^ ack (3 N + 10) (N + d + 2) * cond S)` birational classes, each represented by a
smooth variety with `P`. -/
theorem exists_finset_birational_card_le_exp_ack {P : Ideal (MvPolynomial (Fin N) K) → Prop}
    (general : ∀ I, IsSmoothVariety n d I → P I → IsOfGeneralType I) :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      T.card ≤ Real.exp ((2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) * cond S) ∧
        ∀ I, IsSmoothVariety n d I → P I → (∀ v ∉ S, HasSmoothReduction n I v) →
          ∃ J ∈ T, IsSmoothVariety n d J ∧ P J ∧ Birational I J := by
  obtain ⟨T, card_le, mem⟩ :=
    exists_finset_birational_card_le_exp_cond (absorbs_ackermann (by omega)) S general
  exact ⟨T, card_le.trans (Real.exp_le_exp.2
    (two_mul_pow_mul_cond_mono (Growth.ack_ack_add_le_ack_succ (by omega)))), mem⟩

variable (S N n d) in
/-- **The number of canonically polarised varieties with good reduction.** They lie in at most
`exp ((2 [K:ℚ]) ^ ack (3 N + 10) (N + d + 2) * cond S)` isomorphism classes. -/
theorem exists_finset_isomorphic_card_le_exp_ack :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      T.card ≤ Real.exp ((2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) * cond S) ∧
        ∀ I, IsSmoothVariety n d I → IsCanonicallyPolarised n I →
          (∀ v ∉ S, HasSmoothReduction n I v) →
            ∃ J ∈ T, IsSmoothVariety n d J ∧ Isomorphic I J := by
  obtain ⟨T, card_le, mem⟩ := exists_finset_birational_card_le_exp_ack S
    (P := IsCanonicallyPolarised (N := N) n) (d := d)
    fun _ ↦ isOfGeneralType_of_isCanonicallyPolarised
  refine ⟨T, card_le, fun I hI polarised good ↦ ?_⟩
  obtain ⟨J, mem, hJ, polarised', birational⟩ := mem I hI polarised good
  exact ⟨J, mem, hJ, isomorphic_of_isCanonicallyPolarised hI hJ polarised polarised' birational⟩

variable (S N d) in
/-- **The number of minimal surfaces of general type with good reduction.** They lie in at most
`exp ((2 [K:ℚ]) ^ ack (3 N + 10) (N + d + 2) * cond S)` isomorphism classes. -/
theorem exists_finset_surface_card_le_exp_ack :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      T.card ≤ Real.exp ((2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) * cond S) ∧
        ∀ I, IsSmoothVariety 2 d I → IsOfGeneralType I → HasSemiampleCanonicalClass 2 I →
          (∀ v ∉ S, HasSmoothReduction 2 I v) →
            ∃ J ∈ T, IsSmoothVariety 2 d J ∧ Isomorphic I J := by
  obtain ⟨T, card_le, mem⟩ := exists_finset_birational_card_le_exp_ack S
    (P := fun I ↦ IsOfGeneralType (N := N) I ∧ HasSemiampleCanonicalClass 2 I) (n := 2) (d := d)
    fun _ _ ↦ And.left
  refine ⟨T, card_le, fun I hI general minimal good ↦ ?_⟩
  obtain ⟨J, mem, hJ, ⟨-, minimal'⟩, birational⟩ := mem I hI ⟨general, minimal⟩ good
  exact ⟨J, mem, hJ, isomorphic_of_hasSemiampleCanonicalClass hI hJ minimal minimal' birational⟩

end Shafarevich

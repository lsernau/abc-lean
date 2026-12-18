import Definitions.Curve.Pluriform
import Lib.Curve.Scheme.BaseChange
import Lib.Mass.Defs

/-!
# Masses as integrals over the complex points of a scheme

This file translates the mass `∫ |ω|^(2/n)` of an `n`-fold differential from the language of schemes
to that of function fields. Let `C` be a smooth proper geometrically integral curve over a field `E`
embedded in `ℂ`, and let `C'` be its base change to `ℂ`. The complex points of `C` above the
embedding are the rational points of `C'`, so they correspond to the places of its function field
(`exists_place_equiv_complexPoint`). Hence the integral of `|s (dt)ⁿ|^(2/n)` over the complex points
is the mass `Curve.mass` of `s (dt)ⁿ` on `C'` (`IsBaseChange.mass_eq`).

The theorems on curves use integrals over complex points; `Lib.Mass.WedgeNorm` and
`New.Curves.SharpMordell.Pair.Sections` convert them to masses with these results.
-/

open CategoryTheory AlgebraicGeometry MeasureTheory
open AlgebraicGeometry.Scheme (HasValue)
open scoped ENNReal

namespace SmoothCurve

open Curve

variable {E : Type} [Field E] [Algebra E ℂ] {C : SmoothCurve E}

namespace IsBaseChange

variable {C' : SmoothCurve ℂ} {π : C'.X ⟶ C.X} (h : IsBaseChange π)

/-- The places of the complex curve `C'` correspond bijectively to the complex points of `C` above
the embedding of `E`. A function on `C` is regular with value `z` at a point if and only if its
pull-back is so at the corresponding place. -/
theorem exists_place_equiv_complexPoint : ∃ e : Place ℂ C'.field ≃ {p // C.IsPointOver ℂ p},
    ∀ Q f z, HasValue (e Q).1 f z ↔ Q ∈ fibre ℂ (h.fieldMap f) z := by
  -- Both correspond to the rational points of `C'`, the latter by the universal property of the
  -- fibre product.
  let place := Equiv.ofBijective _ ⟨Point.place_injective (C := C'), place_surjective⟩
  let project : C'.Point ≃ {p // C.IsPointOver ℂ p} :=
    (Equiv.Set.univ _).symm.trans h.bijOn_comp.equiv
  have values (y : C'.Point) (f z) :
      HasValue (y.1 ≫ π) f z ↔ y.place ∈ fibre ℂ (h.fieldMap f) z := by
    rw [value_iff_mem_localRing_and_evalAt_eq, Place.mem_fibre_iff, ← y.mem_localRing_centre,
      h.fieldMap_mem_localRing_iff]
    exact and_congr_right fun regular ↦ by rw [h.value_fieldMap y regular]
  exact ⟨place.symm.trans project, place.surjective.forall.2 (by simpa using! values)⟩

/-- For functions `s j`, `t` on `C` and complex numbers `c j`, integrate over `T ∈ ℂ` the sum of
`|∑ c j * s j (p)|^(2/n)` over the complex points `p` at which `t(p) = T` and all `s j` are regular.
The result is the mass of the form `(∑ c j • s j) (dt)ⁿ` on the base change `C'` of `C` to `ℂ`. -/
theorem lintegral_tsum_eq_mass_sum {ι : Type} [Fintype ι] (n : ℕ) (s : ι → C.field) (t : C.field)
    (c : ι → ℂ) :
    ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (ι → ℂ) // C.IsPointOver ℂ q.1 ∧
        HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / n : ℝ) =
      Curve.mass (h.fieldMap t) n (∑ j, c j • h.fieldMap (s j)) := by
  -- For almost all `T` every `s j` is regular on the fibre; then the two sums have the same terms.
  obtain ⟨e, values⟩ := h.exists_place_equiv_complexPoint
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun j ↦
    ae_forall_valuation_le_one (h.fieldMap t) (h.fieldMap (s j))] with T regular
  let point (Q : fibre ℂ (h.fieldMap t) T) : {q : (Spec (.of ℂ) ⟶ C.X) × (ι → ℂ) //
      C.IsPointOver ℂ q.1 ∧ HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)} :=
    ⟨(e Q, fun j ↦ Q.1.value (h.fieldMap (s j))), (e Q).2, (values ..).2 Q.2,
      fun j ↦ (values ..).2 (Q.1.mem_fibre_value Q.1.deg_eq_one (regular j Q Q.2))⟩
  have bijective : point.Bijective := by
    refine ⟨fun Q Q' eq ↦ ?_, ?_⟩
    · simp_all [point, Subtype.val_inj]
    · rintro ⟨⟨p, z⟩, hp, hT, hz⟩
      obtain ⟨Q, hQ⟩ := e.surjective ⟨p, hp⟩
      obtain rfl : (e Q).1 = p := congrArg Subtype.val hQ
      exact ⟨⟨Q, (values ..).1 hT⟩, by simp [point, fibre.value_eq ((values ..).1 (hz _))]⟩
  exact ((Equiv.ofBijective point bijective).tsum_eq _).symm.trans
    (tsum_congr fun Q ↦ by simp [point])

/-- The mass `C.mass`, the integral over `T ∈ ℂ` of the sum of
`|s(p)|^(2/n)` over the complex points `p` with `t(p) = T`, is the mass of the form `s (dt)ⁿ` on
`C'`. -/
theorem mass_eq (n : ℕ) (s t : C.field) :
    C.mass (algebraMap E ℂ) n s t = Curve.mass (h.fieldMap t) n (h.fieldMap s) := by
  -- Read the value of `s` as a family `Unit → ℂ`: this is a linear combination with a single term.
  calc _ = ∫⁻ T, ∑' q : {q : _ × (Unit → ℂ) // C.IsPointOver ℂ q.1 ∧ HasValue q.1 t T ∧
        ∀ j, HasValue q.1 s (q.2 j)}, ‖q.1.2 ()‖ₑ ^ (2 / n : ℝ) := by
        exact lintegral_congr fun T ↦ (Equiv.tsum_eq
          (.subtypeEquiv (.prodCongr (.refl _) (.funUnique Unit ℂ))
            fun _ ↦ and_congr_right' (and_congr_right' Unique.forall_iff)) _).symm
    _ = _ := by simpa using h.lintegral_tsum_eq_mass_sum n (fun _ : Unit ↦ s) t 1

end IsBaseChange

end SmoothCurve

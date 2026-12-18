import Lib.Mass.Scheme
import Lib.Mass.Value
import Lib.NodalModel.Sections

/-!
# The integrals of the Bogomolov–Miyaoka–Yau statement are masses

This file rewrites the archimedean terms of the Arakelov degree `NodalModel.detDegree`
through masses `∫ |ω|^(2/m)` of `m`-fold differentials.
Let `C` be a smooth curve over a field `E` embedded in `ℂ`, let `F` be the function field of its
base change to `ℂ`, and let `s j (dt)^m` be `n` forms on `C`. The definition integrates `|ω|^(2/m)`
over the complex points of `C` (`integral`), with Lebesgue measure scaled by a normalising constant
`a`; this is `a` times the mass on `F` (`integral_eq_mul_mass`). The wedge norm of a family of forms
is the infimum of `∏ (2 mass)^(m/2)` over the families obtained from it by a matrix of determinant
one. The norm `NodalModel.wedgeNorm`, built from `integral`, is proportional to `a^(n m / 2)`
(`toReal_wedgeNorm_eq_pow_mul`), and for `a = 2` and a basis of the regular forms it is this number
(`toReal_wedgeNorm_eq`). So it is positive and finite, and a change of basis `g` multiplies it by
`|det g|` (`toReal_wedgeNorm_eq_mul`). It is the same at two complex conjugate embeddings
(`wedgeNorm_conjugate`), so it depends only on the infinite place.

This is used in `New.Curves.CanonicalClass.NumberField.DetDegree` to compute the arithmetic degree
of the determinant of the pluricanonical sections.
-/

open Curve CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme (HasValue)
open NumberField.ComplexEmbedding (conjugate)
open SmoothCurve (IsBaseChange)
open NodalModel
open scoped NNReal ENNReal

namespace Curve

variable {E : Type} [Field E] {C : SmoothCurve E} {a : ℝ≥0} {m n : ℕ} {s : Fin n → C.field}
  {t : C.field}

/-- Complex conjugation maps the points of `C` above `σ` injectively to those above the conjugate
embedding, and it preserves Lebesgue measure. So the integral of `|ω|^(2/m)` at `σ`, for
`ω = (∑ star (c j) • s j) (dt)^m`, is at most that at the conjugate embedding for the `c j`. -/
theorem integral_star_le_conjugate (σ : E →+* ℂ) (c : Fin n → ℂ) :
    integral C a σ m s t (star c) ≤ integral C a (conjugate σ) m s t c := by
  -- The conjugate `bar ≫ p` of a point `p` lies above the conjugate embedding. It has the conjugate
  -- values, and so gives the same integrand.
  let bar := Spec.map (starRingAut (R := ℂ)).toCommRingCatIso.hom
  have above {p} (h : p ≫ C.hom = Spec.map (CommRingCat.ofHom σ)) :
      (bar ≫ p) ≫ C.hom = Spec.map (CommRingCat.ofHom (conjugate σ)) :=
    (congrArg (bar ≫ ·) h).trans (Spec.map_comp ..).symm
  have value {p f z} (h : HasValue p f z) : HasValue (X := C.X) (bar ≫ p) f (star z) :=
    value_specMap_comp (starRingEnd ℂ) h
  have integrand (z : Fin n → ℂ) : ‖∑ j, star c j * z j‖ₑ = ‖∑ j, c j * star z j‖ₑ := by
    rw [← RCLike.eNorm_conj]
    simp
  -- Replace the value `T` of `t` by its conjugate in the second integral.
  refine (MeasureTheory.lintegral_mono fun T ↦ ?_).trans_eq
    ((Complex.conjLIE.measurePreserving.smul_measure a).lintegral_comp_emb
      Complex.conjLIE.toHomeomorph.measurableEmbedding _)
  -- Conjugation injects the fibre of `t` above `T` into that above the conjugate of `T`.
  refine CompleteLattice.summable.tsum_le_tsum_of_inj
    (fun ⟨(p, z), hp, hT, hz⟩ ↦ ⟨(bar ≫ p, star z), above hp, value hT, fun j ↦ value (hz j)⟩)
    (fun q q' ↦ ?injective) (by simp) (fun q ↦ by rw [integrand]) CompleteLattice.summable
  case injective => simp [Subtype.ext_iff, Prod.ext_iff, cancel_epi]

/-- The norm of a wedge of forms on `C` is the same at two complex conjugate embeddings. -/
theorem wedgeNorm_conjugate (σ : E →+* ℂ) :
    wedgeNorm C a (conjugate σ) m s t = wedgeNorm C a σ m s t := by
  -- Conjugate the matrices of determinant one. By symmetry one inequality suffices.
  have le (σ : E →+* ℂ) : wedgeNorm C a σ m s t ≤ wedgeNorm C a (conjugate σ) m s t := by
    refine le_iInf₂ fun γ det ↦ iInf₂_le_of_le ((starRingEnd ℂ).mapMatrix γ) ?_ ?_
    · rw [← RingHom.map_det, det, map_one]
    · gcongr with k
      exact integral_star_le_conjugate σ (γ k)
  exact le_antisymm (by simpa using le (conjugate σ)) (le σ)

/-- Multiplying the measure by `c > 0` multiplies the wedge norm of `n` forms by `(c^(m/2))ⁿ`. -/
theorem toReal_wedgeNorm_eq_pow_mul {c : ℝ≥0} (hc : 0 < c) (σ : E →+* ℂ) :
    (wedgeNorm C (c * a) σ m s t).toReal =
      (c ^ (m / 2 : ℝ)) ^ n * (wedgeNorm C a σ m s t).toReal := by
  -- Each integral gains the factor `c`, and a positive finite constant comes out of the infimum.
  have factor (x) : integral C (c * a) σ m s t x ^ (m / 2 : ℝ) =
      c ^ (m / 2 : ℝ) * integral C a σ m s t x ^ (m / 2 : ℝ) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    simp only [integral, MeasureTheory.lintegral_smul_measure, mul_smul]
    rfl
  have scale : wedgeNorm C (c * a) σ m s t = (c ^ (m / 2 : ℝ)) ^ n * wedgeNorm C a σ m s t := by
    simp [wedgeNorm, factor, Finset.prod_mul_distrib, ENNReal.mul_iInf_of_ne, hc.ne']
  simp [scale, ← ENNReal.toReal_rpow]

/-- The quantity `integral` of the Bogomolov–Miyaoka–Yau statement, the integral of `|ω|^(2/m)` for
`ω = (∑ c j • s j) (dt)^m` and `a` times Lebesgue measure, is `a` times the mass of `ω` on the base
change of `C` to `ℂ`. -/
theorem integral_eq_mul_mass [Algebra E ℂ] {C' : SmoothCurve ℂ}
    {π : C'.X ⟶ C.X} (base : IsBaseChange π) (c : Fin n → ℂ) :
    integral C a (algebraMap E ℂ) m s t c =
      a * mass (base.fieldMap t) m (∑ j, c j • base.fieldMap (s j)) := by
  rw [integral, MeasureTheory.lintegral_smul_measure, ← base.lintegral_tsum_eq_mass_sum]
  rfl

/-- For coefficients `c j` in the ground field `E`, the integral of `|ω|^(2/m)` over the complex
points, for `ω = (∑ c j • s j) (dt)^m` and `a` times Lebesgue measure, is `a` times `C.mass`, the
same integral for the single function `∑ c j • s j` and Lebesgue measure. -/
theorem integral_map (σ : E →+* ℂ) (c : Fin n → E) :
    integral C a σ m s t (fun j ↦ σ (c j)) = a * C.mass σ m (∑ j, c j • s j) t := by
  -- Both sides are `a` times the mass of one form on the base change of `C` along `σ`.
  let := σ.toAlgebra
  obtain ⟨C', π, base⟩ := C.exists_isBaseChange ℂ
  have form_eq : base.fieldMap (∑ j, c j • s j) =
      ∑ j, algebraMap E ℂ (c j) • base.fieldMap (s j) := by
    simp only [Algebra.smul_def, map_sum, map_mul, ← base.fieldMap_algebraMap]
  rw [← σ.algebraMap_toAlgebra, integral_eq_mul_mass base, ← form_eq, ← base.mass_eq]

variable [CharZero E]

/-- Let the `s j (dt)^m` be a basis of the regular forms. The integral of `|ω|^(2/m)` over the
complex points, for `a > 0` times Lebesgue measure, is positive and finite for every nontrivial
complex combination `ω` of them. -/
theorem integral_pos_and_lt_top (ha : 0 < a) (ht : Transcendental E t) (hm : 0 < m)
    (basis : IsPluricanonicalBasis E t m s) (σ : E →+* ℂ) {c : Fin n → ℂ} (hc : c ≠ 0) :
    0 < integral C a σ m s t c ∧ integral C a σ m s t c < ⊤ := by
  -- On the complex curve `ω` is a nonzero regular form.
  let := σ.toAlgebra
  obtain ⟨C', π, base⟩ := C.exists_isBaseChange ℂ
  have h : IsConstantExtension E C.field ℂ C'.field base.fieldMap := base.isConstantExtension
  replace basis := h.isPluricanonicalBasis ht basis
  rw [← σ.algebraMap_toAlgebra, integral_eq_mul_mass base]
  set ω := ∑ j, c j • base.fieldMap (s j)
  have regular : ω ∈ pluricanonical ℂ _ m := Submodule.sum_smul_mem _ c fun j _ ↦ basis.mem j
  have ne : ω ≠ 0 := mt (funext <| Fintype.linearIndependent_iff.1 basis.linearIndependent c ·) hc
  exact ⟨ENNReal.mul_pos (by positivity) (mass_pos (h.transcendental ht) hm regular ne).ne',
    ENNReal.mul_lt_top ENNReal.coe_lt_top
      (mass_lt_top_of_mem_pluricanonical (h.transcendental ht) hm regular)⟩

variable (ht : Transcendental E t) (hm : 0 < m) (basis : IsPluricanonicalBasis E t m s)
include ht hm basis

/-- Two definitions of the norm of `ω₁ ∧ ⋯ ∧ ωₙ` agree, for a basis `ωⱼ = s j (dt)^m` of the regular
forms. Each is the infimum of `∏ ν (ω'ⱼ)` over the families `ω'` obtained from `ω` by a complex
matrix of determinant one, where `ν (ω) = (∫ |ω|^(2/m))^(m/2)`. On the left is
`NodalModel.wedgeNorm`, which integrates over the complex points of `C` for twice
Lebesgue measure. On the right `ν` is `massQuasinorm` on the base change of `C` to `ℂ`. -/
theorem toReal_wedgeNorm_eq [Algebra E ℂ] {C' : SmoothCurve ℂ}
    {π : C'.X ⟶ C.X} (base : IsBaseChange π) :
    (wedgeNorm C 2 (algebraMap E ℂ) m s t).toReal =
      NormedLattice.wedgeNorm ℂ (massQuasinorm (base.fieldMap t) m) (base.fieldMap ∘ s) := by
  -- As the integrals are finite, the infimum may be taken in the real numbers.
  have finite (γ : Matrix.SpecialLinearGroup (Fin n) ℂ) :
      ∏ k, integral C 2 (algebraMap E ℂ) m s t (γ.1 k) ^ (m / 2 : ℝ) ≠ ⊤ :=
    ENNReal.prod_ne_top fun k _ ↦ ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (integral_pos_and_lt_top two_pos ht hm basis _ (γ.row_ne_zero k)).2.ne
  rw [wedgeNorm, iInf_subtype']
  refine (ENNReal.toReal_iInf finite).trans ?_
  -- Each integral is twice a mass.
  simp [NormedLattice.wedgeNorm, integral_eq_mul_mass base, ← ENNReal.toReal_rpow, massQuasinorm]

/-- For `a > 0` the wedge norm of a basis `s j (dt)^m` of the regular forms is positive and
finite. -/
theorem toReal_wedgeNorm_pos (ha : 0 < a) (σ : E →+* ℂ) : 0 < (wedgeNorm C a σ m s t).toReal := by
  -- Scale the measure to `a = 2`. Then it is the volume of a basis for the mass quasinorm.
  let := σ.toAlgebra
  obtain ⟨C', π, base⟩ := C.exists_isBaseChange ℂ
  have h : IsConstantExtension E C.field ℂ C'.field base.fieldMap := base.isConstantExtension
  rw [← div_mul_cancel₀ a two_ne_zero, toReal_wedgeNorm_eq_pow_mul (half_pos ha),
    ← σ.algebraMap_toAlgebra, toReal_wedgeNorm_eq ht hm basis base]
  positivity [wedgeNorm_massQuasinorm_pos (h.transcendental ht) hm
    (h.isPluricanonicalBasis ht basis)]

open scoped Matrix.Module in
/-- **Change of basis.** Let `s i (dt)^m = ∑ j, g i j • e j (dx)^m` for two bases of the regular
forms. The wedge norm of the first is `|det g|` times that of the second. -/
theorem toReal_wedgeNorm_eq_mul {x : C.field} {e : Fin n → C.field} (hx : Transcendental E x)
    (he : IsPluricanonicalBasis E x m e) {g : Matrix (Fin n) (Fin n) E} (ne : g.det ≠ 0)
    (eq : (s · * derivation E x t ^ m) = g • e) (ha : 0 < a) (σ : E →+* ℂ) :
    (wedgeNorm C a σ m s t).toReal = ‖σ g.det‖ * (wedgeNorm C a σ m e x).toReal := by
  -- Both sides scale alike with the measure, so take `a = 2`.
  suffices two : (wedgeNorm C 2 σ m s t).toReal = ‖σ g.det‖ * (wedgeNorm C 2 σ m e x).toReal by
    rw [← div_mul_cancel₀ a two_ne_zero, toReal_wedgeNorm_eq_pow_mul (half_pos ha),
      toReal_wedgeNorm_eq_pow_mul (half_pos ha), two, mul_left_comm]
  let := σ.toAlgebra
  obtain ⟨C', π, base⟩ := C.exists_isBaseChange ℂ
  let ι := base.fieldMap
  have h : IsConstantExtension E C.field ℂ C'.field ι := base.isConstantExtension
  -- On the complex curve a form has the same mass in the two parameters.
  have same (φ : C'.field) :
      massQuasinorm (ι t) m φ = massQuasinorm (ι x) m (φ * ι (derivation E x t) ^ m) := by
    rw [massQuasinorm, ← mass_mul_derivation_pow (h.transcendental hx) hm,
      h.derivation_map hx.diff_ne_zero, massQuasinorm]
  -- So the matrix `g` relates the two families, and multiplies the wedge norm by `|det g|`.
  rw [← σ.algebraMap_toAlgebra, toReal_wedgeNorm_eq ht hm basis base,
    toReal_wedgeNorm_eq hx hm he base]
  calc
    _ = NormedLattice.wedgeNorm ℂ (massQuasinorm (ι x) m) (ι ∘ (s · * derivation E x t ^ m)) := by
        simp [NormedLattice.wedgeNorm, ι, same, Finset.sum_mul]
    _ = _ := NormedLattice.wedgeNorm_comp (v := NormedField.toAbsoluteValue ℂ) h.apply_smul
        (massQuasinorm_smul · hm) ne eq

end Curve

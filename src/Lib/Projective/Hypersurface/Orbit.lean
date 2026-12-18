import Lib.LinearAlgebra.BaseChange.Basic
import Lib.Polynomial.Derivative.Coefficients
import Lib.Projective.Hypersurface.Basic

/-!
# The tangent space of the orbit of a form

This file describes the tangent space of the orbit of a form under linear substitutions `F ↦ F ∘ g`.
Here `F` is a homogeneous polynomial of degree `d` in `n` variables over a ring `A`. A matrix `Z`
acts infinitesimally by `Z · F = ∑ Zᵢⱼ xⱼ ∂ᵢ F = ∑ (Z x)ᵢ ∂ᵢ F`, and the tangent space
(`Form.orbitTangent`) consists of these forms; it is the part of degree `d` of the Jacobian ideal of
`F`.

Over an extension field no new generators appear (`orbitTangent_eq_piBaseChange`), so one integral
matrix projects along the tangent space at all embeddings (`exists_integral_projection`). If a
derivation `D` of `A` and matrices `Z`, `Z'` satisfy `D g + g Z' = Z g`, the chain rule says that
`D (F ∘ g) + Z' · (F ∘ g) = (D F + Z · F) ∘ g` (`derivation_comp_pullback`). For invertible `g` each
`Z` has such a `Z'`. So the Kodaira–Spencer class of a family of hypersurfaces, which is `D F`
modulo the tangent space, does not depend on the coordinates. This is used for the moduli of a form
and for the Hodge metric.
-/

namespace MvPolynomial.Form

open Matrix

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] {n d : ℕ}
  {F : Form A n d}

variable (F) in
/-- The infinitesimal action of matrices on a form: the derivative `∑ Zᵢⱼ xⱼ ∂ᵢ F` of `F` along the
linear vector field `x ↦ Z x`, as a linear function of `Z`. -/
noncomputable def infinitesimalAction : Matrix (Fin n) (Fin n) A →ₗ[A] Form A n d :=
  ∑ i, ∑ j, (entryLinearMap A A i j).smulRight (ofPoly d (X j * pderiv i F.poly))

variable (F) in
/-- The tangent space at `F` of its orbit under linear substitutions. It is spanned by the forms
`xⱼ ∂ᵢ F`, so it is the part of degree `d` of the Jacobian ideal of `F`. In characteristic `p` it
can be smaller than the tangent space of the orbit as a variety: it is zero for `F = xᵖ`. -/
noncomputable abbrev orbitTangent : Submodule A (Form A n d) := F.infinitesimalAction.range

/-- The infinitesimal action commutes with a change of rings `φ`. -/
theorem comp_infinitesimalAction (φ : A →+* B) (Z : Matrix (Fin n) (Fin n) A) :
    φ ∘ F.infinitesimalAction Z = infinitesimalAction (φ ∘ F) (Z.map φ) := by
  ext α
  simp [infinitesimalAction, ← map_poly, pderiv_map, ofPoly, ← coeff_map]

/-- The tangent space of the orbit over an extension `B` of the field `K` of coefficients is spanned
by the tangent space over `K`. -/
theorem orbitTangent_eq_piBaseChange {K : Type} [Field K] [Algebra K B] (F : Form K n d) :
    orbitTangent (algebraMap K B ∘ F) = F.orbitTangent.piBaseChange B := by
  -- The matrix units span all matrices, so both sides are spanned by their images.
  simp only [orbitTangent, LinearMap.range_eq_map]
  rw [← (stdBasis B _ _).span_eq, ← (stdBasis K _ _).span_eq, Submodule.map_span,
    Submodule.map_span, Submodule.piBaseChange_span]
  simp only [← Set.range_comp']
  -- A matrix unit is defined over `K`, so its image over `B` comes from its image over `K`.
  congr! 3 with ⟨i, j⟩
  simp [comp_infinitesimalAction, stdBasis_eq_single]

/-- Let `F` be a form over a field `K` with a valuation ring `O`. Some matrix `Q` with entries in
`O` is a projection along the tangent space of the orbit of `F`, under every embedding `φ` of
`K`. -/
theorem exists_integral_projection {K : Type} [Field K] (F : Form K n d) (O : ValuationSubring K) :
    ∃ Q : Matrix (Exponent n d) (Exponent n d) K, (∀ α β, Q α β ∈ O) ∧ ∀ φ : K →+* B,
      (∀ v, v - Q.map φ *ᵥ v ∈ orbitTangent (φ ∘ F)) ∧
        ∀ v ∈ orbitTangent (φ ∘ F), Q.map φ *ᵥ v = 0 := by
  obtain ⟨Q, mem, congruent, kills⟩ := O.exists_integral_projection_along F.orbitTangent
  refine ⟨Q, mem, fun φ ↦ ?_⟩
  -- The matrices `1 - Q` and `Q` map all vectors to the tangent space, and the tangent space to
  -- zero. Such inclusions pass to the base change.
  let := φ.toAlgebra
  rw [show orbitTangent (φ ∘ F) = _ from F.orbitTangent_eq_piBaseChange]
  refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
  · have mem : (1 - Q).map φ *ᵥ v ∈ F.orbitTangent.piBaseChange B :=
      Submodule.map_mulVec_mem_piBaseChange (V := ⊤) (by simpa [sub_mulVec]) (by simp)
    simpa [Matrix.map_sub, sub_mulVec] using mem
  · simpa using! Submodule.map_mulVec_mem_piBaseChange (W := ⊥) kills hv

/-- The infinitesimal action of `Z` on `F` is the polynomial `∑ (Z x)ᵢ ∂ᵢ F`. -/
theorem poly_infinitesimalAction (Z : Matrix (Fin n) (Fin n) A) :
    (F.infinitesimalAction Z).poly = ∑ i, Z.toMvPolynomial i * pderiv i F.poly := by
  have homogeneous (i j) : (X j * pderiv i F.poly).IsHomogeneous d := by
    obtain _ | d := d
    · -- A form of degree zero is constant.
      rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 F.isHomogeneous_poly.totalDegree_le)]
      simp [isHomogeneous_zero]
    · simpa [add_comm] using (isHomogeneous_X A j).mul F.isHomogeneous_poly.pderiv
  simp [infinitesimalAction, poly_ofPoly (homogeneous _ _), Matrix.toMvPolynomial, Finset.sum_mul,
    ← C_mul_X_eq_monomial, smul_eq_C_mul, mul_assoc]

/-- **Chain rule.** Let a derivation `D` and matrices `Z`, `Z'` satisfy `D g + g Z' = Z g`. Then
`D (F ∘ g) + Z' · (F ∘ g) = (D F + Z · F) ∘ g`, where `Z · F` is the infinitesimal action. -/
theorem derivation_comp_pullback {D : Derivation k A A} {Z Z' g : Matrix (Fin n) (Fin n) A}
    (moves : g.map D + g * Z' = Z * g) :
    D ∘ F.pullback g + (F.pullback g).infinitesimalAction Z' =
      pullback g (D ∘ F + F.infinitesimalAction Z) := by
  -- Let the derivation `δ` act on coefficients by `D` and on the variables by `Z'`.
  let δ := D.onCoeffs + (mkDerivation A Z'.toMvPolynomial).restrictScalars k
  have chain (x) (G : Form A n d) :
      δ (aeval x G.poly) = aeval x (poly (D ∘ G)) + derivAlong x (δ ∘ x) G.poly := by
    have on_coeff : poly (D ∘ G) = D.onCoeffs G.poly := by simp [poly_apply]
    simpa [on_coeff] using δ.apply_aeval_eq_sum_add_derivAlong (fun _ : Unit ↦ D) 1
      (by simp [δ, smul_eq_C_mul]) x G.poly
  -- It maps the linear forms `g x` to `Z g x`.
  have on_entries : δ ∘ g.toMvPolynomial = (Z * g).toMvPolynomial := by
    ext i : 1
    rw [← moves, toMvPolynomial_add, Pi.add_apply, toMvPolynomial_mul]
    simp [δ, Matrix.toMvPolynomial, ← C_mul_X_eq_monomial, mul_comm]
  -- Both sides are the derivative of the polynomial `F (g x)`.
  apply poly_injective
  calc _ = δ (aeval X (F.pullback g).poly) := by
        rw [chain]
        simp [δ, poly_infinitesimalAction, derivAlong_apply]
    _ = _ := by
      rw [aeval_X_left_apply, poly_pullback, chain, on_entries]
      simp [poly_pullback, poly_infinitesimalAction, toMvPolynomial_mul, derivAlong_apply]

/-- **The Kodaira–Spencer class does not depend on the coordinates**: if `D F` is congruent to `ξ`
modulo the tangent space of the orbit, then `D (F ∘ g)` is congruent to `ξ ∘ g`. -/
theorem derivation_comp_pullback_sub_mem {D : Derivation k A A} {ξ : Form A n d}
    (congruent : D ∘ F - ξ ∈ F.orbitTangent) (g : GL (Fin n) A) :
    D ∘ F.pullback g - ξ.pullback g ∈ (F.pullback g).orbitTangent := by
  -- If `ξ = D F + Z · F`, solve `D g + g Z' = Z g` for `Z'`.
  obtain ⟨Z, eq⟩ := neg_mem congruent
  obtain rfl : ξ = D ∘ F + F.infinitesimalAction Z := by simp [eq]
  rw [← derivation_comp_pullback (Z' := g⁻¹.val * (Z * g.val - g.val.map D)) (by simp)]
  simp

end MvPolynomial.Form

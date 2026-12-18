import Lib.CommAlg.Affine.JacobianCriterion
import Lib.LinearAlgebra.Determinant.Block
import Lib.LinearAlgebra.Determinant.Bounds
import Lib.NumberField.Place.Average

/-!
# The Wronskian of several derivations

This file relates the Wronskian of homogeneous coordinates to the Jacobian determinant of the
corresponding affine coordinates. Let `D₁, …, Dₙ` be derivations of a commutative algebra.
The *first jet* of an element `r` regarded as homogeneous of degree `d` is `(d r, D₁ r, …, Dₙ r)`.
The *Wronskian* of `f₀, …, fₙ` of degrees `d₀, …, dₙ` is the determinant of their first jets. The
degrees are one unless they are given.

By column operations, a change of the derivations multiplies the Wronskian by its Jacobian
determinant (`wronskian_comp`), and multiplying each `fᵢ` by `u ^ dᵢ` multiplies it by `u ^ ∑ dᵢ`
(`wronskian_pow_mul`). So in a field and in degree one, if `f₀ ≠ 0`, it is `f₀ ^ (n + 1)` times the
Jacobian determinant of the quotients `fᵢ / f₀` (`jacobian`, `wronskian_eq_pow_mul_det`). This is
applied to Wronskians of automorphic forms in `Lib.Automorphic.Meromorphic.Modular`.
-/

open Function Matrix

namespace Derivation

variable {R S A B K : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S] [CommRing B]
  [Algebra S B] [Field K] [Algebra R K] {n e : ℕ} (D : Fin n → Derivation R A A)
  {f : Fin (n + 1) → A} {d : Fin (n + 1) → ℕ} {r : A}

/-- The first jet `(e r, D₁ r, …, Dₙ r)` of an element `r` regarded as homogeneous of degree `e`.
The first entry is the derivative along Euler's vector field. -/
def firstJet (e : ℕ) : A →ₗ[R] Fin (n + 1) → A where
  toFun r := Fin.cons (e * r) (D · r)
  map_add' _ _ := funext <| Fin.cases (by simp [mul_add]) (by simp)
  map_smul' _ _ := funext <| Fin.cases (by simp) (by simp)

@[simp] theorem firstJet_zero : firstJet D e r 0 = e * r := rfl

@[simp] theorem firstJet_succ (q : Fin n) : firstJet D e r q.succ = D q r := rfl

/-- The Wronskian along `n` derivations of `n + 1` elements `fᵢ` of degrees `dᵢ`, by default one:
the determinant of their first jets. For `n = 1` it is the Rankin–Cohen bracket
`d₀ f₀ D f₁ - d₁ f₁ D f₀`. -/
def wronskian (f : Fin (n + 1) → A) (d : Fin (n + 1) → ℕ := 1) : A :=
  (of fun i ↦ firstJet D (d i) (f i)).det

/-- A Wronskian in which `r`, of degree `e`, takes the place of `fⱼ` is the `j`-th numerator in
Cramer's rule for writing the first jet of `r` in those of the `fᵢ`. So it is linear in the jet of
`r`. -/
theorem wronskian_update (j) : wronskian D (update f j r) (update d j e) =
    (of fun i ↦ firstJet D (d i) (f i))ᵀ.cramer (firstJet D e r) j := by
  rw [cramer_transpose_apply]
  exact congrArg det (funext <| apply_update₂ (fun _ e r ↦ firstJet D e r) d f j e r)

variable {D} in
/-- **Cramer's rule.** If the first jet of `r` is a combination of those of the `fᵢ`, then putting
`r` in the place of `fⱼ` multiplies the Wronskian by the `j`-th coefficient. -/
theorem wronskian_update_of_firstJet_eq_sum {c : Fin (n + 1) → A}
    (jet : firstJet D e r = ∑ i, c i • firstJet D (d i) (f i)) (j) :
    wronskian D (update f j r) (update d j e) = wronskian D f d * c j := by
  rw [wronskian_update, cramer_transpose_apply, jet, mul_comm]
  exact det_updateRow_sum ..

variable {D} in
/-- If `r` lies in `I ^ (m + 1)`, a Wronskian with `r` in one place lies in `I ^ m`, as the first
jet of `r` does. -/
theorem wronskian_update_mem_pow {I : Ideal A} {m : ℕ} (hr : r ∈ I ^ (m + 1)) (j) :
    wronskian D (update f j r) (update d j e) ∈ I ^ m := by
  have jet : ∀ q, firstJet D e r q ∈ I ^ m :=
    Fin.cases (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right m.le_succ hr))
      fun q ↦ (D q).apply_mem_pow I m hr
  rw [wronskian_update, cramer_eq_adjugate_mulVec, mulVec, dotProduct]
  exact sum_mem fun q _ ↦ Ideal.mul_mem_left _ _ (jet q)

variable {D} in
/-- A subring that contains the `fᵢ` and their derivatives contains their Wronskian. -/
theorem wronskian_mem {σ : Type*} [SetLike σ A] [SubringClass σ A] {O : σ} (mem : ∀ i, f i ∈ O)
    (apply_mem : ∀ q i, D q (f i) ∈ O) : wronskian D f d ∈ O :=
  det_mem_of_forall_mem fun i ↦ Fin.cases (mul_mem (natCast_mem O _) (mem i)) (apply_mem · i)

variable {D} in
/-- **The chain rule for Wronskians.** Let a homomorphism `φ` take the derivatives of the `fᵢ` to
those of the `φ fᵢ`, up to a Jacobian matrix `J`. Then the Wronskian of the `φ fᵢ` is the image of
that of the `fᵢ`, times `det J`. -/
theorem wronskian_comp (φ : A →+* B) {D' : Fin n → Derivation S B B} (J : Matrix (Fin n) (Fin n) B)
    (chain : ∀ q i, D' q (φ (f i)) = ∑ p, φ (D p (f i)) * J p q) :
    wronskian D' (φ ∘ f) d = φ (wronskian D f d) * J.det := by
  -- The first column of the matrix stays, and the others are recombined by `J`.
  have columns (i) : φ ∘ (D · (f i)) ᵥ* J = (D' · (φ (f i))) :=
    funext fun q ↦ (chain q i).symm
  have map (i) : φ ∘ firstJet D (d i) (f i) = Fin.cons (d i * φ (f i)) (φ ∘ (D · (f i))) := by
    simp [firstJet, Fin.comp_cons]
  simpa [columns, ← map, wronskian, φ.map_det] using!
    det_of_cons_smul_add_vecMul (fun i ↦ d i * φ (f i)) (fun i ↦ φ ∘ (D · (f i))) 1 0 J

variable {D} in
/-- A homomorphism that intertwines the derivations on the `fᵢ` preserves their Wronskian. -/
theorem map_wronskian {F : Type*} [FunLike F A B] [RingHomClass F A B] {φ : F}
    {D' : Fin n → Derivation S B B} (map : ∀ q i, D' q (φ (f i)) = φ (D q (f i))) :
    φ (wronskian D f d) = wronskian D' (φ ∘ f) d := by
  simpa using (wronskian_comp (D := D) (φ : A →+* B) 1 (by simp [map, Matrix.one_apply])).symm

/-- **The Wronskian is homogeneous.** Multiplying each `fᵢ` of degree `dᵢ` by `u ^ dᵢ`, where `u`
need not be a constant, multiplies the Wronskian by `u ^ ∑ dᵢ`. -/
theorem wronskian_pow_mul (u : A) (f : Fin (n + 1) → A) (d : Fin (n + 1) → ℕ) :
    wronskian D (fun i ↦ u ^ d i * f i) d = u ^ (∑ i, d i) * wronskian D f d := by
  -- By the Leibniz rule the `i`-th row is multiplied by `u ^ dᵢ`, up to a term `xᵢ D u`, where
  -- `xᵢ u` is its first entry. A column operation removes this term.
  let x (i) := d i * u ^ (d i - 1) * f i
  let M (i) := u ^ d i • (D · (f i))
  have leibniz (i) :
      firstJet D (d i) (u ^ d i * f i) = Fin.cons (x i * u) (x i • (D · u) + M i) := by
    ext q
    cases q using Fin.cases <;> cases h : d i <;> simp [x, M, h, leibniz_pow] <;> ring
  have scaled (i) : u ^ d i • firstJet D (d i) (f i) = Fin.cons (x i * u) (M i) := by
    ext q
    cases q using Fin.cases <;> cases h : d i <;> simp [x, M, h]
    ring
  have column (b) : (of fun i ↦ Fin.cons (x i * u) (x i • b + M i)).det =
      (of fun i ↦ Fin.cons (x i) (M i)).det * u := by
    simpa using det_of_cons_smul_add_vecMul x M u b 1
  have removed : wronskian D (fun i ↦ u ^ d i * f i) d =
      (of fun i ↦ u ^ d i • firstJet D (d i) (f i)).det := by
    simpa [wronskian, leibniz, scaled] using (column (D · u)).trans (column 0).symm
  rw [removed, ← Finset.prod_pow_eq_pow_sum]
  exact det_mul_column ..

/-- In degree one, multiplying all `n + 1` elements by `u` multiplies the Wronskian by
`u ^ (n + 1)`. -/
theorem wronskian_mul (u : A) (f : Fin (n + 1) → A) :
    wronskian D (fun i ↦ u * f i) = u ^ (n + 1) * wronskian D f := by
  simpa using wronskian_pow_mul D u f 1

/-- The Wronskian of `1, f₁, …, fₙ` is the Jacobian determinant of `f₁, …, fₙ`. -/
theorem wronskian_eq_det (one : f 0 = 1) : wronskian D f = (jacobian D (f ·.succ)).det := by
  rw [wronskian, det_succ_row_zero]
  simp [jacobian, Fin.sum_univ_succ, one, submatrix]

/-- In a field, if `f₀ ≠ 0`, the Wronskian of `f₀, …, fₙ` is `f₀ ^ (n + 1)` times the Jacobian
determinant of the quotients `fᵢ / f₀`. -/
theorem wronskian_eq_pow_mul_det (D : Fin n → Derivation R K K) {f : Fin (n + 1) → K}
    (ne : f 0 ≠ 0) :
    wronskian D f = f 0 ^ (n + 1) * (jacobian D (f ·.succ / f 0)).det := by
  rw [← wronskian_eq_det D (f := (f · / f 0)) (div_self ne), ← wronskian_mul]
  simp only [mul_div_cancel₀ _ ne]

end Derivation

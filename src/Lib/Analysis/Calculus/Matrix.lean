import Lib.LinearAlgebra.PositiveForm.Determinant

/-!
# Calculus of matrix functions

This file gives the rules for differentiating matrix-valued functions. Here `M` and `N` are maps
from a normed space `E` to matrices, both over `ℝ` or both over `ℂ`, analytic at a point `z`, and
derivatives are taken at `z` in a direction `w`. Matrices carry the operator norm for the maximum
norm on vectors.

Products, Kronecker products, transposes and determinants are analytic, and so is `M⁻¹` if `M z` is
invertible. The main formulas are `d(M N) = dM N + M dN` (`fderiv_matrix_mul`), a case of the
product rule for a bilinear map, and `d(M⁻¹) = -M⁻¹ dM M⁻¹` (`fderiv_matrix_inv`). The file is used
for Hodge metrics, the Cayley transform of a Hermitian domain, holomorphic frames, and the
holomorphy of the period matrix. The determinant of a derivative is that of the partial derivatives
(`DifferentiableAt.det_fderiv_eq`).
-/

open scoped Matrix.Norms.Operator Kronecker

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {z : E}

/-! ### Linear and bilinear maps -/

namespace LinearMap

variable {F G W : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W] {f : E → F} {g : E → G}

theorem analyticAt_comp (L : F →ₗ[𝕜] W) (hf : AnalyticAt 𝕜 f z) :
    AnalyticAt 𝕜 (fun y => L (f y)) z :=
  (L.toContinuousLinearMap.analyticAt _).comp hf

/-- A linear map on a finite-dimensional space commutes with the directional derivatives of an
analytic function. -/
theorem fderiv_comp_apply (L : F →ₗ[𝕜] W) (hf : AnalyticAt 𝕜 f z) (w : E) :
    fderiv 𝕜 (fun y => L (f y)) z w = L (fderiv 𝕜 f z w) :=
  congr($((L.toContinuousLinearMap.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt).fderiv) w)

theorem analyticAt_comp₂ (B : F →ₗ[𝕜] G →ₗ[𝕜] W) (hf : AnalyticAt 𝕜 f z) (hg : AnalyticAt 𝕜 g z) :
    AnalyticAt 𝕜 (fun y => B (f y) (g y)) z :=
  (B.toContinuousBilinearMap.analyticAt_bilinear _).comp₂ hf hg

/-- The product rule for a bilinear map on finite-dimensional spaces and analytic functions. -/
theorem fderiv_comp₂_apply (B : F →ₗ[𝕜] G →ₗ[𝕜] W) (hf : AnalyticAt 𝕜 f z)
    (hg : AnalyticAt 𝕜 g z) (w : E) :
    fderiv 𝕜 (fun y => B (f y) (g y)) z w = B (fderiv 𝕜 f z w) (g z) + B (f z) (fderiv 𝕜 g z w) :=
  congr($(B.toContinuousBilinearMap.fderiv_of_bilinear hf.differentiableAt
    hg.differentiableAt) w).trans (add_comm _ _)

end LinearMap

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}

/-- The derivative of an analytic function in a fixed direction is analytic. -/
@[fun_prop]
theorem AnalyticAt.fderiv_apply [CompleteSpace F] (hf : AnalyticAt 𝕜 f z) (w : E) :
    AnalyticAt 𝕜 (fun y => _root_.fderiv 𝕜 f y w) z :=
  ((ContinuousLinearMap.apply 𝕜 F w).analyticAt _).comp hf.fderiv

end

/-! ### Sums, products and transposes -/

open Matrix

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  {M : E → Matrix ι κ 𝕜} {N : E → Matrix κ μ 𝕜}

/-- A matrix function is analytic for the operator norm if and only if it is analytic for the
maximum norm of the entries. -/
theorem analyticAt_matrix_iff_pi : AnalyticAt 𝕜 M z ↔ AnalyticAt 𝕜 (fun y i j => M y i j) z :=
  ⟨fun h => (ofLinearEquiv 𝕜).symm.analyticAt_comp h,
    fun h => (ofLinearEquiv 𝕜).analyticAt_comp h⟩

/-- A matrix function is analytic if and only if all its entries are. -/
theorem analyticAt_matrix_iff : AnalyticAt 𝕜 M z ↔ ∀ i j, AnalyticAt 𝕜 (fun y => M y i j) z :=
  analyticAt_matrix_iff_pi.trans <|
    analyticAt_pi_iff.trans (forall_congr' fun _ => analyticAt_pi_iff)

theorem fderiv_matrix_add {N : E → Matrix ι κ 𝕜} (hM : AnalyticAt 𝕜 M z) (hN : AnalyticAt 𝕜 N z)
    (w : E) : fderiv 𝕜 (fun y => M y + N y) z w = fderiv 𝕜 M z w + fderiv 𝕜 N z w :=
  congr($(fderiv_fun_add hM.differentiableAt hN.differentiableAt) w)

@[fun_prop]
theorem AnalyticAt.matrix_mul (hM : AnalyticAt 𝕜 M z) (hN : AnalyticAt 𝕜 N z) :
    AnalyticAt 𝕜 (fun y => M y * N y) z :=
  (mulLinearMap 𝕜).analyticAt_comp₂ hM hN

/-- The product rule for matrices: `d(M N) = dM N + M dN`. -/
theorem fderiv_matrix_mul (hM : AnalyticAt 𝕜 M z) (hN : AnalyticAt 𝕜 N z) (w : E) :
    fderiv 𝕜 (fun y => M y * N y) z w = fderiv 𝕜 M z w * N z + M z * fderiv 𝕜 N z w :=
  (mulLinearMap 𝕜).fderiv_comp₂_apply hM hN w

@[fun_prop]
protected theorem AnalyticAt.mulVec {v : E → κ → 𝕜} (hM : AnalyticAt 𝕜 M z)
    (hv : AnalyticAt 𝕜 v z) :
    AnalyticAt 𝕜 (fun y => M y *ᵥ v y) z :=
  (mulVecBilin 𝕜 𝕜).analyticAt_comp₂ hM hv

@[fun_prop]
theorem AnalyticAt.matrix_kronecker {N : E → Matrix μ ν 𝕜} (hM : AnalyticAt 𝕜 M z)
    (hN : AnalyticAt 𝕜 N z) : AnalyticAt 𝕜 (fun y => M y ⊗ₖ N y) z :=
  (kroneckerBilinear (R := 𝕜)).analyticAt_comp₂ hM hN

/-- The product rule for the Kronecker product: `d(M ⊗ N) = dM ⊗ N + M ⊗ dN`. -/
theorem fderiv_kronecker {N : E → Matrix μ ν 𝕜} (hM : AnalyticAt 𝕜 M z) (hN : AnalyticAt 𝕜 N z)
    (w : E) :
    fderiv 𝕜 (fun y => M y ⊗ₖ N y) z w = fderiv 𝕜 M z w ⊗ₖ N z + M z ⊗ₖ fderiv 𝕜 N z w :=
  (kroneckerBilinear (R := 𝕜)).fderiv_comp₂_apply hM hN w

@[fun_prop]
theorem AnalyticAt.matrix_transpose (hM : AnalyticAt 𝕜 M z) : AnalyticAt 𝕜 (fun y => (M y)ᵀ) z :=
  (transposeLinearEquiv ι κ 𝕜 𝕜).analyticAt_comp hM

theorem fderiv_transpose (hM : AnalyticAt 𝕜 M z) (w : E) :
    fderiv 𝕜 (fun y => (M y)ᵀ) z w = (fderiv 𝕜 M z w)ᵀ :=
  (transposeLinearEquiv ι κ 𝕜 𝕜).fderiv_comp_apply hM w

/-! ### The determinant and the inverse -/

variable {M : E → Matrix ι ι 𝕜} [DecidableEq ι]

/-- The determinant of a matrix with analytic entries is analytic. -/
theorem Matrix.analyticAt_det (hM : ∀ i j, AnalyticAt 𝕜 (fun y => M y i j) z) :
    AnalyticAt 𝕜 (fun y => (M y).det) z := by
  simp only [det_apply']
  fun_prop

/-- **The Jacobian determinant as a value.** Let `φ` evaluate the members of an algebra `B` at a
point. If the partial derivatives of `f` at `z` are the values of the entries of a matrix `J` over
`B`, then the determinant of the derivative of `f` is the value of `det J`. -/
theorem DifferentiableAt.det_fderiv_eq {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    [Algebra k 𝕜] {f : (ι → 𝕜) → ι → 𝕜} {z} (hf : DifferentiableAt 𝕜 f z) (φ : B →ₐ[k] 𝕜)
    {J : Matrix ι ι B} (entry : ∀ i j, fderiv 𝕜 (f · i) z (Pi.single j 1) = φ (J i j)) :
    (fderiv 𝕜 f z).det = φ J.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', φ.map_det]
  exact congrArg det (ext (by simp [← entry, fderiv_apply hf]))

section

variable {X K : Type*} [TopologicalSpace X] [NormedField K] {A : X → Matrix ι ι K}

/-- A matrix function that is continuous and invertible at `x` is invertible near `x`, and its
inverse is continuous at `x`. -/
theorem ContinuousAt.matrix_inv {x} (hA : ContinuousAt A x) (ne : (A x).det ≠ 0) :
    (∀ᶠ y in nhds x, (A y).det ≠ 0) ∧ ContinuousAt (A ·)⁻¹ x :=
  ⟨(continuous_id.matrix_det.continuousAt.comp hA).eventually_ne ne,
    (continuousAt_matrix_inv _ (by simpa using continuousAt_inv₀ ne)).comp hA⟩

theorem Continuous.matrix_inv (hA : Continuous A) (det_ne : ∀ x, (A x).det ≠ 0) :
    Continuous fun x => (A x)⁻¹ :=
  continuous_iff_continuousAt.2 fun x => (hA.continuousAt.matrix_inv (det_ne x)).2

end

/-- The inverse of an analytic matrix function is analytic at a point where the matrix is
invertible. -/
theorem AnalyticAt.matrix_inv (hM : AnalyticAt 𝕜 M z) (unit : IsUnit (M z)) :
    AnalyticAt 𝕜 (fun y => (M y)⁻¹) z := by
  simp only [nonsing_inv_eq_ringInverse]
  exact AnalyticAt.comp (f := M) (analyticAt_inverse unit.unit) hM

/-- At a point where `M` is invertible, `d(M⁻¹) = -M⁻¹ dM M⁻¹`. -/
theorem fderiv_matrix_inv (hM : AnalyticAt 𝕜 M z) (unit : IsUnit (M z)) (w : E) :
    fderiv 𝕜 (fun y => (M y)⁻¹) z w = -((M z)⁻¹ * fderiv 𝕜 M z w * (M z)⁻¹) := by
  have deriv := (hasFDerivAt_ringInverse unit.unit).comp z hM.differentiableAt.hasFDerivAt
  simp only [nonsing_inv_eq_ringInverse, Ring.inverse_of_isUnit unit]
  exact congr($deriv.fderiv w)

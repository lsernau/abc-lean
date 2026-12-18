import Lib.Hermitian.SpecialPoint.SplittingField
import Lib.GeometryOfNumbers.Kronecker

/-!
# Norms of cocharacters are rotations

This file identifies the norm of a cocharacter of a compact rational torus with a rotation about a
point of a hermitian symmetric domain, and shows that its powers can approximate all the rotations
that the conjugates of the cocharacter generate.
Let `D` be a Lie algebra on `ℤⁿ` with such a domain (`HermitianDatum`), and `𝔷` a commutative
rational subalgebra that commutes with the point `x` of the domain (`IsTorusAt`). Let `F` be a
number field and `h ∈ 𝔷 ⊗ F` the derivative of a cocharacter `u ↦ u ^ h`: `ad h` is diagonalisable
with integer eigenvalues. The norm at `u ∈ Fˣ` is the rational automorphism
`∏_φ φ(u ^ h)`, over the complex embeddings `φ` of `F` (`torusNorm`).

The `φ(h)` are imaginary and commute, so for real angles `θ φ` the vector `b = ∑ θ φ • i φ(h)` is
real (`rotationAxis`), and `exp (ad b)` is a rotation about `x`. If the `θ φ` are arguments of the
conjugates of `u`, this rotation is the norm (`map_torusNorm_eq_innerAut`), because the eigenvalues
of the norm have absolute value one. So the norm preserves the domain and fixes `x`
(`torusNorm_fixes`). If the conjugates of `u` are multiplicatively independent, then each `ad φ(h)`
is a polynomial in the norm (`ad_mem_adjoin_torusNorm`), and by Kronecker's theorem every such
rotation is a limit of powers of the norm (`innerAut_mem_closure_torusNorm_pow`).
`Lib.Lie.Automorphism.Centralizer` uses this to construct rational automorphisms that fix `x`.
-/

open Matrix Complex NumberField.ComplexEmbedding

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {𝔷 : Submodule ℚ (Fin n → ℚ)} {x : Fin n → ℝ} {F : Type}
  [Field F] [NumberField F] {h : Fin n → F} {u : Fˣ} {θ : (F →+* ℂ) → ℝ}

variable (h) in
/-- The real part of `∑ θ φ • i φ(h)`, summed over the complex embeddings `φ` of `F`, as a linear
function of the angles `θ φ`. If `h` is a cocharacter of a torus that fixes a point of the domain,
this sum is already real, and it is the infinitesimal generator of a rotation about the point. -/
noncomputable def rotationAxis : ((F →+* ℂ) → ℝ) →ₗ[ℝ] Fin n → ℝ :=
  Fintype.linearCombination ℝ fun φ ↦ -(im ∘ φ ∘ h)

namespace IsTorusAt

variable (torus : D.IsTorusAt 𝔷 x) (hh : h ∈ D.cocharacters (𝔷.piBaseChange F))
include torus hh

/-- Complex conjugate embeddings send the cocharacter `h` to opposite vectors, as these vectors are
imaginary. -/
theorem conjugate_comp (φ : F →+* ℂ) : conjugate φ ∘ h = -(φ ∘ h) :=
  torus.star_eq_neg ((comp_mem_cocharacters_iff φ).2 hh)

/-- The sum `∑ θ φ • i φ(h)` is real, so it equals `rotationAxis h θ`. -/
theorem ofReal_comp_rotationAxis (θ) : ofReal ∘ rotationAxis h θ = ∑ φ, (θ φ * I) • φ ∘ h := by
  have imaginary (φ : F →+* ℂ) (j) : (φ (h j)).re = 0 := by
    simpa [self_eq_neg] using congr(re ($(torus.conjugate_comp hh φ) j))
  ext j
  simp [rotationAxis, Fintype.linearCombination_apply, Complex.ext_iff, imaginary]

/-- The vector `∑ θ φ • i φ(h)` commutes with `x`, as it lies in the real span of the torus. -/
theorem lie_rotationAxis (θ) : ⁅x, rotationAxis h θ⁆ = 0 := by
  have complex : ofReal ∘ rotationAxis h θ ∈ 𝔷.complexSpan := by
    rw [torus.ofReal_comp_rotationAxis hh]
    exact Submodule.sum_smul_mem _ _ fun φ _ ↦
      (Submodule.ringHom_comp_mem_piBaseChange_iff φ).2 hh.1
  exact lie_eq_zero_of_le_stabilizer torus.le_stabilizer
    ((Submodule.ringHom_comp_mem_piBaseChange_iff ofRealHom).1 complex)

section Eigenbasis

variable {P : GL (Fin n) ℂ} {w : Fin n → (F →+* ℂ) → ℤ}
  (diagonal : ∀ φ : F →+* ℂ, D.ad ℂ (φ ∘ h) = conjDiagonal P (w · φ))
include diagonal

/-- On the `j`-th vector of the common eigenbasis, the adjoint action of `∑ θ φ • i φ(h)` has the
eigenvalue `i ∑ θ φ * w j φ`. -/
theorem ad_rotationAxis (θ) :
    D.ad ℂ (ofReal ∘ rotationAxis h θ) = conjDiagonal P (∑ φ, θ φ * I * w · φ) := by
  rw [torus.ofReal_comp_rotationAxis hh, D.ad_sum_smul_eq_conjDiagonal diagonal]

/-- On the `j`-th vector of the common eigenbasis, the rotation `exp (ad b)` with
`b = ∑ θ φ • i φ(h)` has the eigenvalue `∏ exp (i θ φ) ^ w j φ`. -/
theorem map_innerAut_rotationAxis (θ) : (D.innerAut ℝ (rotationAxis h θ)).map ofReal =
    conjDiagonal P fun j ↦ ∏ φ, exp (θ φ * I) ^ w j φ := by
  -- An eigenvector of `ad b` is one of its exponential.
  refine (D.map_innerAut _).trans (eq_conjDiagonal fun j ↦ ?_)
  have value : ∏ φ, exp (θ φ * I) ^ w j φ = exp (∑ φ, θ φ * I * w j φ) := by
    simp [exp_sum, ← exp_int_mul, mul_comm (w j _ : ℂ)]
  rw [value, LieLattice.innerAut, torus.ad_rotationAxis hh diagonal, exp_eq_exp_ℂ,
    exp_mulVec_eq_smul (conjDiagonal_mulVec_col ..)]

/-- Let `w j φ` be the eigenvalue of `ad φ(h)` on the `j`-th vector of the common eigenbasis. Then
`∏_φ φ(u) ^ w j φ`, the eigenvalue of `torusNorm h u` on this vector, has absolute value one,
because complex conjugate embeddings have opposite exponents. -/
theorem norm_prod_zpow_eq_one (u : Fˣ) (j) : ‖∏ φ : F →+* ℂ, φ u ^ w j φ‖ = 1 := by
  have odd (φ) : w j (conjugate φ) = -w j φ := by
    have eq := diagonal (conjugate φ)
    rw [torus.conjugate_comp hh, map_neg, diagonal, ← map_neg] at eq
    simpa [← Int.cast_neg] using (congrFun (conjDiagonal_injective P eq) j).symm
  -- The factors of two conjugate embeddings cancel, and a real embedding has the exponent zero.
  have real (φ) (eq : conjugate φ = φ) : w j φ = 0 := by grind
  rw [norm_prod]
  exact Finset.prod_ninvolution conjugate (by simp [odd, zpow_ne_zero])
    (fun φ ↦ mt fun eq ↦ by simp [real φ eq]) (by simp) (involutive_conjugate F)

end Eigenbasis

/-- **The norm is a rotation about `x`.** Let `h` be a cocharacter of the torus that fixes `x`, let
`θ φ` be arguments of the conjugates `φ u` of `u ∈ Fˣ`, and let `u ^ h` act as `u ^ k` on the
`k`-eigenspace of `ad h`. Then the product `∏_φ φ(u ^ h)` over the complex embeddings (`torusNorm`)
equals `exp (ad b)`, where `b = ∑ θ φ • i φ(h)` commutes with `x` (`lie_rotationAxis`). -/
theorem map_torusNorm_eq_innerAut (polar : ∀ φ : F →+* ℂ, ‖φ u‖ * exp (θ φ * I) = φ u) :
    (D.torusNorm h u).1.map (↑) = D.innerAut ℝ (rotationAxis h θ) := by
  obtain ⟨P, w, -, diagonal⟩ :=
    D.exists_forall_ad_eq_conjDiagonal (torus.lie_comp_comp hh.1) hh.2.comp
  refine map_injective ofReal_injective ?_
  calc _ = conjDiagonal P fun j ↦ ∏ φ, φ u ^ w j φ :=
        torus.torusNorm_eq_conjDiagonal hh u diagonal
    _ = conjDiagonal P fun j ↦ ‖∏ φ, φ u ^ w j φ‖ * ∏ φ, exp (θ φ * I) ^ w j φ := by
        simp [← Finset.prod_mul_distrib, ← mul_zpow, polar]
    _ = _ := by simp [torus.map_innerAut_rotationAxis hh diagonal,
        torus.norm_prod_zpow_eq_one hh diagonal]

/-- The norm fixes `x` and is an automorphism of the domain, as it is a rotation about `x`. -/
theorem torusNorm_fixes (u : Fˣ) : D.torusNorm h u • x = x ∧ D.torusNorm h u ∈ D.rationalGroup := by
  -- It is `exp (ad b)`, for the arguments of the conjugates of `u`, and `b` commutes with `x`.
  let b := rotationAxis h fun φ ↦ arg (φ u)
  have rotation : (D.torusNorm h u).1.map (↑) = D.innerAut ℝ b :=
    torus.map_torusNorm_eq_innerAut hh fun φ ↦ norm_mul_exp_arg_mul_I _
  have commute : ⁅b, x⁆ = 0 := lie_eq_zero_comm.1 (torus.lie_rotationAxis hh _)
  exact ⟨congr($rotation *ᵥ x).trans (D.innerAut_mulVec_of_commute commute),
    rotation.symm.subst (isRealAut_innerAut b)⟩

/-- Let the conjugates of `u` be multiplicatively independent. For each complex embedding `ψ`, the
matrix `ad ψ(h)` is a polynomial in the product `∏_φ φ(u ^ h)` (`torusNorm`), where `u ^ h` acts as
`u ^ k` on the `k`-eigenspace of `ad h`. So what commutes with the product commutes with `h`. -/
theorem ad_mem_adjoin_torusNorm (independent : ∀ k : (F →+* ℂ) → ℤ, ∏ φ, φ u ^ k φ = 1 → k = 0)
    (ψ : F →+* ℂ) :
    D.ad ℂ (ψ ∘ h) ∈ Algebra.adjoin ℂ {(D.torusNorm h u).1.map ((↑) : ℚ → ℂ)} := by
  obtain ⟨P, w, -, diagonal⟩ :=
    D.exists_forall_ad_eq_conjDiagonal (torus.lie_comp_comp hh.1) hh.2.comp
  rw [diagonal, torus.torusNorm_eq_conjDiagonal hh u diagonal]
  -- Equal eigenvalues of the norm have the quotient one, so the same exponents.
  refine conjDiagonal_mem_adjoin P fun i j (eq : ∏ φ, _ ^ w i φ = ∏ φ, _ ^ w j φ) ↦ ?_
  have quotient : ∏ φ, φ u.1 ^ (w i - w j) φ = 1 := by
    simp [zpow_sub₀, eq, Finset.prod_eq_zero_iff, zpow_ne_zero]
  have exponents : w i = w j := sub_eq_zero.1 (independent _ quotient)
  rw [exponents]

/-- **Powers of the norm approximate the rotations.** Let the conjugates of `u` be multiplicatively
independent. For all angles `θ φ`, the rotation `exp (ad b)` with `b = ∑ θ φ • i φ(h)` lies in the
closure of the set of powers of the norm `∏_φ φ(u ^ h)`. -/
theorem innerAut_mem_closure_torusNorm_pow
    (independent : ∀ k : (F →+* ℂ) → ℤ, ∏ φ, φ u ^ k φ = 1 → k = 0) (θ) :
    D.innerAut ℝ (rotationAxis h θ) ∈
      closure (Set.range fun m : ℕ ↦ (D.torusNorm h u).1.map ((↑) : ℚ → ℝ) ^ m) := by
  -- The eigenvalues of the norm and of the rotation are the same monomials `M`, in the `φ u` and in
  -- the `exp (i θ φ)`.
  obtain ⟨P, w, -, diagonal⟩ :=
    D.exists_forall_ad_eq_conjDiagonal (torus.lie_comp_comp hh.1) hh.2.comp
  let M (z : (F →+* ℂ) → ℂ) (j) := ∏ φ, z φ ^ w j φ
  have regroup {z} (ne : ∀ φ, z φ ≠ 0) (k : Fin n → ℤ) :
      ∏ j, M z j ^ k j = ∏ φ, z φ ^ ∑ j, w j φ * k j := by
    induction (.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      simp only [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (ne _), Finset.prod_mul_distrib, ih,
        _root_.zpow_mul, Finset.prod_zpow, M]
  -- A relation among the first is trivial, so it holds for the second. Apply Kronecker's theorem.
  have limit : M (fun φ ↦ exp (θ φ * I)) ∈ closure (.range fun m : ℕ ↦ M (· u) ^ m) := by
    refine mem_closure_range_pow (torus.norm_prod_zpow_eq_one hh diagonal u) (by simp [M])
      fun k one ↦ ?_
    have zero := independent _ ((regroup (by simp) k).symm.trans one)
    simp [regroup, congrFun zero]
  -- The real matrices embed in the complex ones, where `conjDiagonal P` is continuous.
  rw [isometry_ofReal.isEmbedding.matrix_map.closure_eq_preimage_closure_image, Set.mem_preimage,
    torus.map_innerAut_rotationAxis hh diagonal, ← Set.range_comp]
  refine map_mem_closure (conjDiagonal P).toLinearMap.continuous_of_finiteDimensional limit
    (Set.forall_mem_range.2 fun m ↦ ⟨m, ?_⟩)
  rw [map_pow, ← torus.torusNorm_eq_conjDiagonal hh u diagonal]
  exact map_pow ofRealHom.mapMatrix _ m

/-- Let the eigenvalues of `ad h` be among `-1, 0, 1`. Then `∑ θ φ • i φ(h)` has Hodge norm at
most `n [F : ℚ] max |θ φ|` at `x`; this is the norm given by the Killing form and the
Cartan involution at `x`. -/
theorem hodgeNormSq_rotationAxis_le (graded : D.IsBoundedGrading 1 h) :
    D.hodgeNormSq x (rotationAxis h θ) ≤ (n * Module.finrank ℚ F * ‖θ‖) ^ 2 := by
  -- The vector `b` commutes with `x`, so its squared norm is `-tr (ad b)²`. The eigenvalues `d j`
  -- of `ad b` are `i` times sums of the angles with signs `w j φ`.
  obtain ⟨P, w, w_le, diagonal⟩ :=
    D.exists_forall_ad_eq_conjDiagonal (torus.lie_comp_comp hh.1) graded.comp
  have unit (j φ) : ‖(w j φ : ℂ)‖ ≤ 1 := mod_cast abs_le.2 (w_le j φ)
  set b := rotationAxis h θ
  let d (j) := ∑ φ, θ φ * I * w j φ
  have commute : ⁅x, b⁆ = 0 := torus.lie_rotationAxis hh θ
  have square : ofRealHom (b ⬝ᵥ D.killing ℝ *ᵥ b) = ∑ j, d j ^ 2 :=
    (D.map_dotProduct_killing_mulVec ..).trans
      (D.killing_self_of_ad_eq (torus.ad_rotationAxis hh diagonal θ))
  calc D.hodgeNormSq x b ≤ ‖∑ j, d j ^ 2‖ := by
        simp [D.hodgeNormSq_eq_two_mul_sub, ← square, commute, neg_le_abs]
    _ ≤ (∑ j, ‖d j‖) ^ 2 := by
        grw [norm_sum_le, norm_pow_le, Finset.sum_sq_le_sq_sum_of_nonneg (by simp)]
    _ ≤ (∑ j, ∑ φ, ‖θ φ‖ * ‖(w j φ : ℂ)‖) ^ 2 := by
        grw [norm_sum_le]
        simp
    _ ≤ (∑ _ : Fin n, ∑ _ : F →+* ℂ, ‖θ‖ * 1) ^ 2 := by grw [unit, norm_le_pi_norm θ]
    _ = _ := by simp [NumberField.Embeddings.card, mul_assoc]

end IsTorusAt

end HermitianDatum

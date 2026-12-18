import Lib.Hermitian.BoundedDomain.Automorphy
import Lib.Lie.Semisimple.Derivation

/-!
# The dual basis of a Harish-Chandra chart

This file supplies the linear algebra for computing coordinates in a chart of a hermitian symmetric
domain. At the base point the complexified Lie algebra is `𝔭⁺ ⊕ 𝔨 ⊕ 𝔭⁻`. A chart `c` is the
Harish-Chandra embedding of the domain in `𝔭⁻`, written in a basis of `𝔭⁻`. Bases are stored as the
columns of matrices, and `D.killing ℂ` is the matrix of the Killing form.

The Killing form is a perfect pairing of `𝔭⁺` with `𝔭⁻`, so the basis of the chart has a dual basis
in `𝔭⁺` (`Chart.dualBasis`). Of this only the duality is stated as a theorem
(`Chart.transpose_dualBasis_mul_killing_mul_basis`).

Let `w_q` be the basis and `z_q` the coordinates of a point `y`. The vector `ν = -i y₀ + ∑ z_q w_q`
(`Chart.grading`) grades the Lie algebra in the degrees `-1`, `0`, `1`. The `w_q` span the part of
degree `-1`, the tangent space. The part of degree `1` is `𝔭⁺_y`, the cotangent space; its basis
`e_p` dual to the `w_q` (`Chart.plusBasis`) stands for the `dz_p`. All this is polynomial in `z`, so
it is proved for elements `z_q` of any complex algebra, such as the coordinate functions, and can be
differentiated (`Chart.comp_sub_lie_mem_tangent`). `Holomorphic.Slash` and `Automorphic.Jet` use
this.
-/

open Matrix Complex Cocharacter

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

namespace Chart

variable (c : D.Chart)

/-- The matrix whose columns are the basis of `𝔭⁺` that is dual, for the Killing form, to the basis
of `𝔭⁻` of the chart. They are defined by duality: the Killing products of a vector with them are
the coordinates of its projection onto `𝔭⁻`. -/
def dualBasis :
    Matrix (Fin n) (Fin D.dim) ℂ := (c.exists_leftInverse_basis.choose * (D.killing ℂ)⁻¹)ᵀ

/-- The dual basis is dual to the basis of the chart. -/
theorem transpose_dualBasis_mul_killing_mul_basis :
    c.dualBasisᵀ * D.killing ℂ * c.basis = 1 := by
  have := (D.isKilling.isUnit_killing ℂ).invertible
  rw [dualBasis, transpose_transpose, inv_mul_cancel_right_of_invertible]
  exact c.exists_leftInverse_basis.choose_spec.1

end Chart

/-! ### The Lie algebra over a ring of functions -/

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The Killing form. -/
local notation "B(" a ", " b ")" => a ⬝ᵥ LieLattice.killing (toLieLattice D) _ *ᵥ b
local notation "φ" => algebraMap ℂ R

/-- The Hodge cocharacter `-i y₀` of the base point is a short grading of `𝔤 ⊗ R`. -/
theorem isShort_base : IsShort (φ ∘ hodgeCocharacter D.base) := fun a ↦ by
  simpa [pow_three, ← mulVec_mulVec, D.map_ad] using
    congr($(D.ad_hodgeCocharacter_pow_three D.base_mem).map φ *ᵥ a)

/-- The product rule for the bracket. -/
theorem _root_.Derivation.comp_lie (δ : Derivation ℂ R R) (a b : Fin n → R) :
    δ ∘ ⁅a, b⁆ = ⁅δ ∘ a, b⁆ + ⁅a, δ ∘ b⁆ := by
  simp only [← D.ad_mulVec, δ.comp_mulVec, D.map_derivation_ad]

namespace Chart

variable (c : D.Chart) (z : Fin D.dim → R) {y : Fin n → ℝ}

/-- The vector `ν = -i y₀ + ∑ z_q w_q`, for the basis `w_q` of the chart and elements `z_q` of a
complex algebra. If the `z_q` are the coordinates of a point `y`, it is the grading whose parts of
degree `-1` and `1` are `𝔭⁻` at the base point `y₀` and `𝔭⁺_y`. -/
def grading : Fin n → R := φ ∘ hodgeCocharacter D.base + c.basis.map φ *ᵥ z

/-- The matrix whose columns `e_p` are the parts of degree `1`, for `ν = grading z`, of the vectors
of the dual basis. If the `z_q` are the coordinates of `y`, it is the basis of `𝔭⁺_y` that
corresponds under the Killing form to the differentials `dz_p`. -/
def plusBasis : Matrix (Fin n) (Fin D.dim) R :=
  D.hodgeProj (-c.grading z) * c.dualBasis.map φ

local notation "ν" => grading c z
local notation "E" => plusBasis c z
local notation "W" => Matrix.map (basis c) φ

/-- The basis `e_p` is polynomial in `z`, so it commutes with homomorphisms of algebras. -/
theorem map_plusBasis (f : R →ₐ[ℂ] S) : (E).map f = c.plusBasis (f ∘ z) := by
  have grading : f ∘ (-ν) = -c.grading (f ∘ z) := funext (by simp [grading, mulVec, dotProduct])
  have constant : (c.dualBasis.map φ).map f = c.dualBasis.map (algebraMap ℂ S) := by
    ext
    simp
  rw [plusBasis, plusBasis, Matrix.map_mul, D.map_hodgeProj, grading, constant]

/-- The entries of the `e_p` are polynomials in the `z_q`. -/
theorem plusBasis_mem {z} {A : Subalgebra ℂ R} (mem : ∀ q, z q ∈ A) (a p) :
    c.plusBasis z a p ∈ A := by
  let z' (q) : A := ⟨z q, mem q⟩
  rw [show z = A.val ∘ z' from rfl, ← map_plusBasis, map_apply]
  exact (c.plusBasis z' a p).2

/-- At the coordinates of `y`, the part of degree `1` is `𝔭⁺_y`. -/
theorem tangent_neg_grading_coord (hy : y ∈ D.domain) :
    tangent (-c.grading (c.coord y)) = D.pPlus y := by
  rw [← tangent_neg_add_harishChandraCoord hy base_mem_domain,
    ← c.basis_mulVec_harishChandraCoord hy]
  rfl

/-- The basis `w_q` of the chart (the columns of `W`) spans the tangent part, of degree `-1`, of the
grading `-i y₀` at the base point. -/
theorem mem_tangent_base_iff {v} :
    v ∈ tangent (φ ∘ hodgeCocharacter D.base) ↔ ∃ a, W *ᵥ a = v := by
  -- Over `ℂ` the span of the `w_q` is the kernel of `ad (-i y₀) + 1`. Spans and kernels commute
  -- with the extension of scalars to `R`.
  have span : c.basis.mulVecLin.range = (D.ad ℂ (hodgeCocharacter D.base) + 1).mulVecLin.ker :=
    c.range_basis.trans (Submodule.ext (by simp [mem_tangent_iff, add_eq_zero_iff_eq_neg]))
  have extended : (W).mulVecLin.range =
      ((D.ad ℂ (hodgeCocharacter D.base) + 1).map φ).mulVecLin.ker := by
    rw [← Submodule.piBaseChange_range, span, Submodule.piBaseChange_ker]
  simpa [mem_tangent_iff, Matrix.map_add, D.map_ad, add_eq_zero_iff_eq_neg] using
    congr(v ∈ $extended).symm

/-- The vector `ν` is a short grading, as it differs from `-i y₀` by a vector of degree `-1`. -/
theorem isShort_grading : IsShort ν :=
  isShort_base.add_of_mem_tangent (c.mem_tangent_base_iff.2 ⟨z, rfl⟩)

/-- The basis `w_q` of the chart also spans the part of degree `-1` for `ν`. -/
theorem mem_tangent_grading_iff {v} : v ∈ tangent ν ↔ ∃ a, W *ᵥ a = v := by
  rw [grading, isShort_base.tangent_add (c.mem_tangent_base_iff.2 ⟨z, rfl⟩), c.mem_tangent_base_iff]

theorem basis_mulVec_mem_tangent (a) : W *ᵥ a ∈ tangent ν :=
  (c.mem_tangent_grading_iff z).2 ⟨a, rfl⟩

theorem plusBasis_mulVec_mem_tangent (a) : E *ᵥ a ∈ tangent (-ν) := by
  rw [plusBasis, ← mulVec_mulVec, D.hodgeProj_mulVec]
  exact (c.isShort_grading z).neg.tangentProj_mem_tangent _

/-- At the coordinates of `y`, the basis of `𝔭⁺_y` that is dual to the chart (`plusBasis`) is the
standard frame `E_y` times a matrix that does not depend on `y`. -/
theorem plusBasis_coord (hy : y ∈ D.domain) :
    c.plusBasis (c.coord y) = D.hodgeFrame y * (D.coframe * c.dualBasis) := by
  -- A matrix with columns in `𝔭⁺_y` is `E_y` times its coframe, so only the coframe of `plusBasis`
  -- has to be found. The map `ad ν` is `-1` on `𝔭⁻`, so it does not change the coframe.
  have scalar (Z) (mem : Z ∈ D.pMinus D.base) : ⁅c.grading (c.coord y), Z⁆ = (-1 : ℂ) • Z := by
    rwa [neg_one_smul, ← Cocharacter.mem_tangent_iff, c.mem_tangent_grading_iff,
      ← c.mem_tangent_base_iff]
  have fixed : D.coframe * D.ad ℂ (c.grading (c.coord y)) = D.coframe := by
    simpa using coframe_mul_ad scalar
  -- Neither does the projection onto degree `1`, which is `((ad ν)² + ad ν) / 2`.
  have projection : D.coframe * D.hodgeProj (-c.grading (c.coord y)) = D.coframe := by
    simp [LieLattice.hodgeProj, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_sub,
      fixed, ← two_smul ℂ, smul_smul]
  have columns (v) : c.plusBasis (c.coord y) *ᵥ v ∈ D.pPlus y :=
    c.tangent_neg_grading_coord hy ▸ c.plusBasis_mulVec_mem_tangent _ v
  calc _ = D.hodgeFrame y * (D.coframe * c.plusBasis (c.coord y)) :=
        ((hodgeFrame_mul_eq_iff hy).2 columns).symm
    _ = _ := by simp [plusBasis, ← Matrix.mul_assoc D.coframe, projection]

/-- The covectors `e_p` (the columns of `E = plusBasis z`) are the coordinate forms `dz_p`: the
Killing products `B(e_p, v)` are the coordinates of the part of degree `-1` of `v`, for the grading
`ν` at `z`, in the basis `w_q` of the chart (the columns of `W`). -/
theorem transpose_plusBasis_mulVec {v a} (eq : tangentProj ν v = W *ᵥ a) :
    Eᵀ *ᵥ D.killing R *ᵥ v = a := by
  -- Move the projection in `E` to the other side.
  calc _ = (c.dualBasis.map φ)ᵀ *ᵥ ((D.hodgeProj (-ν))ᵀ * D.killing R) *ᵥ v := by
        simp [plusBasis, Matrix.mul_assoc]
    _ = (c.dualBasisᵀ * D.killing ℂ * c.basis).map φ *ᵥ a := by
        rw [D.transpose_hodgeProj_neg_mul_killing, ← mulVec_mulVec, D.hodgeProj_mulVec, eq]
        simp [D.map_killing, transpose_map, Matrix.mul_assoc]
    _ = a := by simp [c.transpose_dualBasis_mul_killing_mul_basis]

/-- The `e_p` are dual to the `w_q`. -/
theorem transpose_plusBasis_mul_killing_mul_basis : Eᵀ * D.killing R * W = 1 :=
  ext_iff_mulVec.2 fun a ↦ by
    simpa [← mulVec_mulVec] using
      c.transpose_plusBasis_mulVec z (tangentProj_of_mem_tangent (c.basis_mulVec_mem_tangent z a))

/-- The same duality from the other side: the Killing products with the `w_q` are the coordinates
in the basis `e_p`. -/
theorem transpose_basis_mul_killing_mul_plusBasis : (c.basisᵀ * D.killing ℂ).map φ * E = 1 := by
  simpa [D.isSymm_killing.eq, Matrix.mul_assoc, transpose_map, D.map_killing] using
    congr($(c.transpose_plusBasis_mul_killing_mul_basis z)ᵀ)

/-- The part of degree `-1` of `v` is `∑ B(e_q, v) w_q`. -/
theorem hodgeProj_grading : D.hodgeProj ν = W * Eᵀ * D.killing R := ext_iff_mulVec.2 fun v ↦ by
  -- It is some combination of the `w_q`, and the `e_q` read off the coefficients.
  obtain ⟨a, eq : W *ᵥ a = tangentProj ν v⟩ :=
    (c.mem_tangent_grading_iff z).1 ((c.isShort_grading z).tangentProj_mem_tangent v)
  have coefficients : Eᵀ *ᵥ D.killing R *ᵥ v = a := c.transpose_plusBasis_mulVec z eq.symm
  rw [← mulVec_mulVec, ← mulVec_mulVec, coefficients, eq, D.hodgeProj_mulVec]

/-- The part of degree `1` of `v` is `∑ B(w_q, v) e_q`. -/
theorem hodgeProj_neg_grading [Algebra ℚ R] : D.hodgeProj (-ν) = E * Wᵀ * D.killing R := by
  -- Both sides are adjoint to the projection onto the degree `-1`.
  have adjoint := calc (D.hodgeProj (-ν))ᵀ * D.killing R
    _ = D.killing R * D.hodgeProj ν := D.transpose_hodgeProj_neg_mul_killing _
    _ = (E * Wᵀ * D.killing R)ᵀ * D.killing R := by
      simp [hodgeProj_grading, D.isSymm_killing.eq, Matrix.mul_assoc]
  exact transpose_injective ((D.isKilling.isUnit_killing R).mul_right_cancel adjoint)

/-- The coordinates are read off the `e_p`: `B(e_p, i y₀) = z_p`, as `i y₀ = ∑ z_q w_q - ν`. -/
theorem transpose_plusBasis_mulVec_base :
    Eᵀ *ᵥ D.killing R *ᵥ (-φ ∘ hodgeCocharacter D.base) = z := by
  refine c.transpose_plusBasis_mulVec z ?_
  rw [show -φ ∘ hodgeCocharacter D.base = W *ᵥ z - ν by simp [grading], map_sub,
    tangentProj_of_mem_tangent (c.basis_mulVec_mem_tangent z z)]
  simp [tangentProj_apply]

/-- The part of degree `1` is isotropic for the Killing form, as it is abelian. -/
theorem dotProduct_killing_eq_zero {a b} (ha : a ∈ tangent (-ν)) (hb : b ∈ tangent (-ν)) :
    B(a, b) = 0 := calc
  B(a, b) = B(ν, ⁅a, b⁆) := by rw [← D.killing_assoc, Cocharacter.mem_tangent_neg_iff.1 ha]
  _ = 0 := by simp [(c.isShort_grading z).neg.lie_eq_zero_of_mem_tangent ha hb]

variable (δ : Derivation ℂ R R)

theorem derivation_comp_grading : δ ∘ ν = W *ᵥ (δ ∘ z) :=
  funext (by simp [grading, mulVec, dotProduct])

/-- **Griffiths transversality.** Let `a` have degree `1` for the grading `ν` (`[ν, a] = a`), and
let `δ` be a derivation, applied to each coordinate. Then `δ a - [δ ν, a]` has degree `1`. Here
`δ ν` has degree `-1`, so modulo degree `1` the derivative `δ a` is the vector `[δ ν, a]` of
degree `0`. -/
theorem comp_sub_lie_mem_tangent {a} (mem : a ∈ tangent (-ν)) :
    δ ∘ a - ⁅δ ∘ ν, a⁆ ∈ tangent (-ν) := by
  -- Differentiate `[ν, a] = a`.
  rw [Cocharacter.mem_tangent_neg_iff] at mem ⊢
  have derivative : ⁅ν, δ ∘ a⁆ = δ ∘ a - ⁅δ ∘ ν, a⁆ := by
    rw [eq_sub_iff_add_eq', ← δ.comp_lie, mem]
  have zero : ⁅ν, ⁅δ ∘ ν, a⁆⁆ = 0 := by
    rw [derivation_comp_grading, lie_lie_of_mem_tangent (c.basis_mulVec_mem_tangent ..), mem,
      sub_self]
  rw [lie_sub, zero, sub_zero, derivative]

/-- If `a` and `b` have the degree `1`, then `a` is orthogonal, under the Killing form, to the
derivative of `b` along any derivation `δ`. -/
theorem dotProduct_killing_comp_eq_zero {a b} (ha : a ∈ tangent (-ν)) (hb : b ∈ tangent (-ν)) :
    B(a, (δ ∘ b)) = 0 := calc
  B(a, (δ ∘ b)) = B(a, (δ ∘ b - ⁅δ ∘ ν, b⁆)) + B(δ ∘ ν, ⁅b, a⁆) := by
    simp [mulVec_sub, ← D.killing_assoc, D.killing_comm _ a]
  _ = 0 := by
    rw [c.dotProduct_killing_eq_zero z ha (c.comp_sub_lie_mem_tangent z δ hb),
      (c.isShort_grading z).neg.lie_eq_zero_of_mem_tangent hb ha]
    simp

end Chart

end HermitianDatum

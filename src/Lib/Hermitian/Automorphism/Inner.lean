import Lib.Hermitian.Bracket
import Lib.LinearAlgebra.Nilpotent.MatrixExponential

/-!
# Inner automorphisms

This file defines the automorphisms of a Lie algebra `𝔤` over `ℤ` after a change of scalars, and
develops the calculus of the matrices `innerAut 𝕜 Z = exp (ad Z)`, for `Z ∈ 𝔤 ⊗ 𝕜`, where `𝕜` is
`ℝ` or `ℂ`. They are automorphisms (`isAutomorphism_innerAut`) and depend analytically on `Z`; their
values on vectors are computed from the exponential series. The Cartan involution of a hermitian
symmetric space is one of them (`Lib.Hermitian.PeriodPoint`).

Reference: Helgason, Differential Geometry, Lie Groups, and Symmetric Spaces, 2001 edition,
Chapter II, §5.
-/

open Matrix

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n)

/-- The inner automorphism `exp (ad Z)` of the real or the complex Lie algebra, as a matrix. -/
def innerAut (𝕜 : Type) [RCLike 𝕜] (Z : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  NormedSpace.exp (L.ad 𝕜 Z)

/-- The matrix `g` is an automorphism of the Lie algebra over the ring `R`: it is invertible and
preserves the bracket. -/
structure IsAutomorphism {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop where
  isUnit : IsUnit g
  isHom : L.IsHom L g

theorem isAutomorphism_one {R : Type} [CommRing R] :
    L.IsAutomorphism (1 : Matrix (Fin n) (Fin n) R) where
  isUnit := isUnit_one
  isHom v := by simp

namespace IsAutomorphism

variable {L} {R S : Type} [CommRing R] [CommRing S] {g g' : Matrix (Fin n) (Fin n) R}
  (hg : L.IsAutomorphism g)
include hg

theorem mul_inv_cancel : g * g⁻¹ = 1 := mul_nonsing_inv g (g.isUnit_iff_isUnit_det.1 hg.isUnit)

theorem inv_mul_cancel : g⁻¹ * g = 1 := nonsing_inv_mul g (g.isUnit_iff_isUnit_det.1 hg.isUnit)

theorem mul (hg' : L.IsAutomorphism g') : L.IsAutomorphism (g * g') :=
  ⟨hg.isUnit.mul hg'.isUnit, hg.isHom.mul hg'.isHom⟩

theorem map (f : R →+* S) : L.IsAutomorphism (g.map f) :=
  ⟨hg.isUnit.map f.mapMatrix, hg.isHom.map f⟩

end IsAutomorphism

variable {L} {𝕜 : Type} [RCLike 𝕜] {Z Z' v : Fin n → 𝕜}

/-! ### Algebraic properties -/

theorem innerAut_zero : L.innerAut 𝕜 0 = 1 := by
  simp [innerAut]

/-- If `[Z, Z'] = 0`, then `exp (ad (Z + Z')) = exp (ad Z) exp (ad Z')`. -/
theorem innerAut_add_of_commute (h : ⁅Z, Z'⁆ = 0) :
    L.innerAut 𝕜 (Z + Z') = L.innerAut 𝕜 Z * L.innerAut 𝕜 Z' := by
  rw [innerAut, map_add]
  exact Matrix.exp_add_of_commute _ _ (L.commute_ad_of_lie_eq_zero h)

theorem innerAut_mul_neg (Z : Fin n → 𝕜) : L.innerAut 𝕜 Z * L.innerAut 𝕜 (-Z) = 1 := by
  rw [← innerAut_add_of_commute (by simp [lie_self]), add_neg_cancel, innerAut_zero]

theorem innerAut_neg_mul (Z : Fin n → 𝕜) : L.innerAut 𝕜 (-Z) * L.innerAut 𝕜 Z = 1 :=
  mul_eq_one_comm.1 (innerAut_mul_neg Z)

/-- **`exp (ad Z)` is an automorphism** of the Lie algebra. -/
theorem isAutomorphism_innerAut (Z : Fin n → 𝕜) : L.IsAutomorphism (L.innerAut 𝕜 Z) where
  isUnit := Matrix.isUnit_exp _
  -- By the Jacobi identity, `ad` takes `ad Z` to the commutator with `ad Z`.
  isHom := exp_mul_map_eq_map_exp_mulVec_mul (L.ad 𝕜) (L.ad_lie Z)

/-- A homomorphism `α` of Lie algebras satisfies `α exp (ad Z) = exp (ad (α Z)) α`. -/
theorem IsHom.mul_innerAut {n' : ℕ} {L' : LieLattice n'} {α : Matrix (Fin n') (Fin n) 𝕜}
    (hα : L.IsHom L' α) (Z : Fin n → 𝕜) : α * L.innerAut 𝕜 Z = L'.innerAut 𝕜 (α *ᵥ Z) * α :=
  mul_exp_eq_exp_mul (hα Z)

theorem IsHom.mulVec_innerAut_mulVec {n' : ℕ} {L' : LieLattice n'} {α : Matrix (Fin n') (Fin n) 𝕜}
    (hα : L.IsHom L' α) (Z y : Fin n → 𝕜) :
    α *ᵥ L.innerAut 𝕜 Z *ᵥ y = L'.innerAut 𝕜 (α *ᵥ Z) *ᵥ α *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, hα.mul_innerAut]

open scoped Matrix.Norms.Operator in
/-- The complexification of the real matrix `exp (ad Z)` is the exponential of the complexification
of `ad Z`. -/
theorem map_innerAut (Z : Fin n → ℝ) :
    (L.innerAut ℝ Z).map Complex.ofReal = L.innerAut ℂ (Complex.ofReal ∘ Z) :=
  (NormedSpace.map_exp Complex.ofRealHom.mapMatrix
    (continuous_id.matrix_map Complex.continuous_ofReal) (L.ad ℝ Z)).trans
    (congrArg _ (L.map_ad ..))

/-! ### Analyticity -/

section Analytic

open scoped Matrix.Norms.Operator

theorem analyticAt_ad (Z : Fin n → 𝕜) : AnalyticAt 𝕜 (L.ad 𝕜) Z :=
  (L.ad 𝕜).toContinuousLinearMap.analyticAt Z

theorem analyticAt_innerAut (Z : Fin n → 𝕜) : AnalyticAt 𝕜 (L.innerAut 𝕜) Z :=
  (NormedSpace.exp_analytic _).comp (analyticAt_ad Z)

@[fun_prop]
theorem continuous_innerAut : Continuous (L.innerAut 𝕜) :=
  continuous_iff_continuousAt.2 fun Z => (analyticAt_innerAut Z).continuousAt

end Analytic

/-! ### Values on vectors -/

/-- If `(ad Z)² v = 0`, then `exp (ad Z) v = v + [Z, v]`. -/
theorem innerAut_mulVec_of_lie_lie_eq_zero (square : ⁅Z, ⁅Z, v⁆⁆ = 0) :
    L.innerAut 𝕜 Z *ᵥ v = v + ⁅Z, v⁆ := by
  -- The terms of degree at least `2` of the exponential series lie in the zero subspace.
  have tail : L.ad 𝕜 Z ^ 2 *ᵥ v ∈ (⊥ : Submodule 𝕜 _) := by simpa [sq, ← mulVec_mulVec] using square
  simpa [Finset.sum_range_succ, sub_eq_zero] using!
    exp_mulVec_sub_sum_mem (isUnit_exp (L.ad 𝕜 Z)) (by simp) tail

/-- `exp (ad Z)` fixes every vector that commutes with `Z`. -/
theorem innerAut_mulVec_of_commute (commute : ⁅Z, v⁆ = 0) : L.innerAut 𝕜 Z *ᵥ v = v := by
  simp [innerAut_mulVec_of_lie_lie_eq_zero, commute]

/-- Over `ℝ`, `exp (ad Z)` multiplies an eigenvector of `ad Z` for `a` by `exp a`. -/
theorem innerAut_mulVec_of_lie_eq_smul {Z v : Fin n → ℝ} {a : ℝ} (eigen : ⁅Z, v⁆ = a • v) :
    L.innerAut ℝ Z *ᵥ v = a.exp • v :=
  Real.exp_eq_exp_ℝ ▸ exp_mulVec_eq_smul eigen

theorem innerAut_eq_of_ad_cube_eq_zero (h : L.ad 𝕜 Z ^ 3 = 0) :
    L.innerAut 𝕜 Z = 1 + L.ad 𝕜 Z + (2⁻¹ : 𝕜) • L.ad 𝕜 Z ^ 2 := by
  simp [innerAut, NormedSpace.exp_eq_sum_of_pow_eq_zero 𝕜 h, Finset.sum_range_succ]

/-- `exp (ad Z)` fixes `v` modulo an `ad Z`-stable subspace that contains `[Z, v]`. -/
theorem innerAut_mulVec_sub_mem {U : Submodule 𝕜 (Fin n → 𝕜)} (hU : ∀ w ∈ U, ⁅Z, w⁆ ∈ U)
    (hv : ⁅Z, v⁆ ∈ U) : L.innerAut 𝕜 Z *ᵥ v - v ∈ U :=
  exp_mulVec_sub_self_mem_of_mulVec_mem (isUnit_exp (L.ad 𝕜 Z)) hU hv

end LieLattice

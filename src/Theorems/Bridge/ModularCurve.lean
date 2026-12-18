import Theorems.Bridge.DatumIso
import Theorems.Bridge.SiegelModuli

/-!
# The modular curve as a pure Shimura datum

This file writes the Siegel datum of genus one in the basis `H, E, F` of `𝔰𝔩₂(ℤ)` (`modularDatum`),
so that the coordinates `x` stand for the matrix `(x₀ x₁; x₂ -x₀)`. The point `τ = u + i v` of the
upper half-plane corresponds to `(u -|τ|²; 1 -u) / (2 v)` (`coe_modularHomeomorph`), and the special
points are the imaginary quadratic numbers (`special_orbit_iff_quadratic`).
-/

open Matrix Siegel
open scoped MatrixGroups UpperHalfPlane

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Theorems.Bridge

variable {R : Type} [CommRing R]

/-! ### The Lie lattice `𝔰𝔩₂(ℤ)` -/

/-- The Lie lattice `𝔰𝔩₂(ℤ)` in the basis `H, E, F`, with `[H, E] = 2 E`, `[H, F] = -2 F` and
`[E, F] = H`. -/
@[instance_reducible]
def slTwo : LieLattice 3 where
  c := ![!![0, 0, 0; 0, 2, 0; 0, 0, -2], !![0, 0, 1; -2, 0, 0; 0, 0, 0],
    !![0, -1, 0; 0, 0, 0; 2, 0, 0]]
  alt := by decide
  jac := by decide

theorem slTwo_ad_mulVec (x y : Fin 3 → R) : slTwo.ad R x *ᵥ y =
    ![x 1 * y 2 - x 2 * y 1, 2 * (x 0 * y 1 - x 1 * y 0), 2 * (x 2 * y 0 - x 0 * y 2)] := by
  ext k
  simp only [mulVec, dotProduct, LieLattice.ad_apply, Fin.sum_univ_three]
  fin_cases k <;> simp [slTwo] <;> ring

/-- A matrix of `𝔰𝔭` in genus one has trace zero. -/
theorem toMatrix_inr_inr (x : Fin (spDim Unit) → R) (i j : Unit) :
    toMatrix x (.inr i) (.inr j) = -toMatrix x (.inl ()) (.inl ()) := by
  simpa [J, Matrix.mul_apply, eq_comm] using
    congrFun₂ (mem_sp_iff.1 (toMatrix_mem_sp x)) (.inl ()) (.inr ())

variable (R) in
/-- The coordinates in the basis `H, E, F` of the matrix `-(toMatrix x)ᵀ`. -/
def slTwoEquiv : (Fin (spDim Unit) → R) ≃ₗ[R] (Fin 3 → R) where
  toFun x := -![toMatrix x (.inl ()) (.inl ()), toMatrix x (.inr ()) (.inl ()),
    toMatrix x (.inl ()) (.inr ())]
  invFun x := ofMatrix <| fromBlocks (diagonal fun _ ↦ -x 0) (diagonal fun _ ↦ -x 2)
    (diagonal fun _ ↦ -x 1) (diagonal fun _ ↦ x 0)
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp
  left_inv x := by
    refine (congrArg ofMatrix ?_).trans (ofMatrix_toMatrix x)
    ext (i | i) (j | j) <;> simp [toMatrix_inr_inr]
  right_inv x := by
    dsimp only
    rw [toMatrix_ofMatrix]
    · ext k
      fin_cases k <;> simp
    · rw [mem_sp_iff]
      ext (i | i) (j | j) <;> simp [J, Matrix.mul_apply]

/-- The matrix of the change of coordinates from the library's `𝔰𝔭(ℤ)` to `slTwo`. -/
def slTwoMatrix : Matrix (Fin 3) (Fin (spDim Unit)) ℤ := (slTwoEquiv ℤ).toLinearMap.toMatrix'

theorem slTwoMatrix_mulVec (x : Fin (spDim Unit) → R) :
    slTwoMatrix.map (↑) *ᵥ x = slTwoEquiv R x := by
  have cast : slTwoMatrix.map (↑) = (slTwoEquiv R).toLinearMap.toMatrix' :=
    LinearMap.map_toMatrix' (Int.castRingHom R) fun y ↦ by
      ext k
      fin_cases k <;> simp [slTwoEquiv, ← toMatrix_map, -Int.coe_castRingHom]
  rw [cast, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]

theorem isHom_slTwoMatrix : (lieLattice Unit).IsHom slTwo slTwoMatrix := fun x ↦
  ext_iff_mulVec.2 fun y ↦ by
    simp only [← mulVec_mulVec, slTwoMatrix, LinearMap.toMatrix'_mulVec, slTwo_ad_mulVec]
    ext k
    fin_cases k <;>
      simp [slTwoEquiv, toMatrix_lie, Ring.lie_def, Matrix.mul_apply, toMatrix_inr_inr] <;> ring

/-- The inverse of `slTwoMatrix`. -/
def slTwoMatrixInv : Matrix (Fin (spDim Unit)) (Fin 3) ℤ :=
  (slTwoEquiv ℤ).symm.toLinearMap.toMatrix'

/-! ### The datum -/

/-- The datum of the modular curve. -/
@[instance_reducible]
def modularDatum : HermitianDatum 3 where
  toLieLattice := slTwo
  base := slTwoMatrix.map (↑) *ᵥ (datum Unit).base
  base_mem := mulVec_mem_periodPoints (Q := slTwoMatrixInv) (by simp [Sym2.card]) isHom_slTwoMatrix
    (by simp [slTwoMatrix, slTwoMatrixInv, ← LinearMap.toMatrix'_comp]) (datum Unit).base_mem

/-- The Siegel datum of genus one is isomorphic to the datum of the modular curve. -/
def slTwoIso : DatumIso (datum Unit) modularDatum where
  hom := slTwoMatrix
  inv := slTwoMatrixInv
  hom_mul_inv := by simp [slTwoMatrix, slTwoMatrixInv, ← LinearMap.toMatrix'_comp]
  inv_mul_hom := by simp [slTwoMatrix, slTwoMatrixInv, ← LinearMap.toMatrix'_comp]
  isHom := isHom_slTwoMatrix
  map_base := rfl

/-- The upper half-plane is the domain of `modularDatum`. -/
def modularHomeomorph : ℍ ≃ₜ modularDatum.domain :=
  (upperHalfPlaneHomeomorph.trans (periodHomeomorph Unit)).trans slTwoIso.homeomorph

/-- The point of `τ = u + i v` is the matrix `(u -|τ|²; 1 -u) / (2 v)`. -/
theorem coe_modularHomeomorph (τ : ℍ) :
    (modularHomeomorph τ).1 = (2 * τ.im)⁻¹ • ![τ.re, -(τ.re ^ 2 + τ.im ^ 2), 1] := by
  refine (slTwoMatrix_mulVec (periodPoint (upperHalfPlaneHomeomorph τ))).trans ?_
  ext k
  fin_cases k <;>
    simp [slTwoEquiv, toMatrix_periodPoint, complexStructure_upperHalfPlaneHomeomorph] <;> ring

/-- The adjoint action of `SL(2, ℤ)` on `𝔰𝔩₂(ℤ)`. -/
def modularAction : SL(2, ℤ) →* GL (Fin 3) ℤ :=
  slTwoIso.conj.comp ((adjointAction Unit).comp toSymplectic)

/-- The adjoint action is the action by Möbius maps. -/
theorem modularAction_modularHomeomorph (γ : SL(2, ℤ)) (τ : ℍ) :
    modularAction γ • (modularHomeomorph τ).1 = modularHomeomorph (γ • τ) := by
  have action := adjointAction_periodHomeomorph (toSymplectic γ) (upperHalfPlaneHomeomorph τ)
  rw [toSymplectic_smul] at action
  exact (slTwoIso.conj_smul _ _).trans (congrArg slTwoIso.real action)

theorem isArithmetic_range_modularAction : modularDatum.IsArithmetic modularAction.range := by
  simpa [modularAction, MonoidHom.range_comp, MonoidHom.range_eq_top.2 toSymplectic_surjective,
    ← MonoidHom.range_eq_map] using
      slTwoIso.isArithmetic_map (isArithmetic_range_adjointAction Unit)

/-! ### The special points -/

/-- The point of `τ` lies in the real span of a commutative rational subalgebra if and only if `τ`
is an imaginary quadratic number. -/
theorem exists_commutative_iff_quadratic (τ : ℍ) :
    (∃ U : Submodule ℚ (Fin 3 → ℚ), (∀ x ∈ U, ∀ y ∈ U, slTwo.ad ℚ x *ᵥ y = 0) ∧
      (modularHomeomorph τ).1 ∈ U.realSpan) ↔ ∃ b c : ℚ, (τ : ℂ) ^ 2 + b * τ + c = 0 := by
  have quadratic (b c : ℚ) :
      (τ : ℂ) ^ 2 + b * τ + c = 0 ↔ b = -2 * τ.re ∧ c = τ.re ^ 2 + τ.im ^ 2 := by
    -- Compare real and imaginary parts.
    simp [Complex.ext_iff, sq]
    grind [τ.im_ne_zero]
  simp only [quadratic, coe_modularHomeomorph,
    Submodule.smul_mem_iff _ (by positivity : (2 * τ.im)⁻¹ ≠ 0)]
  constructor
  · -- A nonzero element `w` of `U` commutes with the point, so it is a multiple of it.
    rintro ⟨U, commutative, mem⟩
    obtain ⟨w, hw, ne⟩ : ∃ w ∈ U, w ≠ 0 := U.ne_bot_iff.1 <| by
      rintro rfl
      simp at mem
    have commute := (HermitianDatum.mem_stabilizer_iff (D := modularDatum)).1
      (le_stabilizer (D := modularDatum) commutative mem hw)
    replace commute := (slTwo_ad_mulVec _ _).symm.trans commute
    have first := congrFun commute 0
    have last := congrFun commute 2
    simp at first last
    have w₀ : (w 0 : ℝ) = τ.re * w 2 := by linarith
    have w₁ : (w 1 : ℝ) = -((τ.re ^ 2 + τ.im ^ 2) * w 2) := by linarith
    have w₂ : w 2 ≠ 0 := fun zero ↦ ne <| funext fun k ↦ by fin_cases k <;> simp_all
    exact ⟨-2 * (w 0 / w 2), -w 1 / w 2, by simp [w₀, w₂], by simp [w₁, w₂]⟩
  · -- The point is a real multiple of a rational vector.
    rintro ⟨b, c, hb, hc⟩
    refine ⟨ℚ ∙ ![-b / 2, -c, 1], ?_,
      Submodule.subset_span ⟨_, Submodule.mem_span_singleton_self _, ?_⟩⟩
    · let := slTwo
      simp [Submodule.mem_span_singleton, -Matrix.smul_cons]
    · ext k
      fin_cases k <;> simp [hb, hc]

/-- The orbit of `τ` under `SL(2, ℤ)` is special if and only if `τ` is an imaginary quadratic
number. -/
theorem special_orbit_iff_quadratic (τ : ℍ) :
    modularDatum.IsSpecial modularAction.range
      (Set.range fun γ : SL(2, ℤ) ↦ (modularHomeomorph (γ • τ)).1) ↔
      ∃ b c : ℚ, (τ : ℂ) ^ 2 + b * τ + c = 0 := by
  have orbit : (Set.range fun γ : SL(2, ℤ) ↦ (modularHomeomorph (γ • τ)).1) =
      modularAction.range.translates {(modularHomeomorph τ).1} := by
    ext y
    simp only [Subgroup.translates, Set.mem_range, Set.mem_ofPred_eq, MonoidHom.mem_range,
      exists_exists_eq_and, Set.mem_singleton_iff, exists_eq_left, modularAction_modularHomeomorph,
      eq_comm (a := y)]
  rw [orbit,
    special_orbit_iff modularDatum isArithmetic_range_modularAction.le (modularHomeomorph τ).2]
  exact exists_commutative_iff_quadratic τ

end Theorems.Bridge

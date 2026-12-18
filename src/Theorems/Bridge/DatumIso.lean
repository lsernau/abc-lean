import Theorems.Bridge.PureShimura
import Lib.Hermitian.SymmetricSpace.Geodesic

/-!
# Change of coordinates in a pure Shimura datum

A datum (`HermitianDatum`) is written in a basis of its Lie lattice. This file shows that a change
of the basis (`DatumIso`) preserves the period points, the domain, the dimension and the arithmetic
groups. It serves to write a datum in explicit coordinates.
-/

open Matrix

noncomputable section

namespace Theorems.Bridge

variable {n m : ℕ}

/-- An isomorphism of Lie lattices takes period points to period points. -/
theorem mulVec_mem_periodPoints {L : LieLattice n} {L' : LieLattice m} (eq : n = m)
    {P : Matrix (Fin m) (Fin n) ℤ} {Q : Matrix (Fin n) (Fin m) ℤ} (hom : L.IsHom L' P)
    (inverse : P * Q = 1) {y : Fin n → ℝ} (hy : y ∈ L.periodPoints) :
    P.map (↑) *ᵥ y ∈ L'.periodPoints := by
  subst eq
  exact (hom.map (Int.castRingHom ℝ)).mulVec_mem_periodPoints hy
    ((IsUnit.of_mul_eq_one Q inverse).map (Int.castRingHom ℝ).mapMatrix)

/-- An isomorphism of data: an isomorphism of their Lie lattices that preserves the base point. -/
structure DatumIso (D : HermitianDatum n) (D' : HermitianDatum m) where
  /-- The matrix of the isomorphism. -/
  hom : Matrix (Fin m) (Fin n) ℤ
  /-- The matrix of its inverse. -/
  inv : Matrix (Fin n) (Fin m) ℤ
  hom_mul_inv : hom * inv = 1
  inv_mul_hom : inv * hom = 1
  isHom : D.IsHom D'.toLieLattice hom
  map_base : hom.map (↑) *ᵥ D.base = D'.base

namespace DatumIso

variable {D : HermitianDatum n} {D' : HermitianDatum m} (f : DatumIso D D')

/-- The isomorphism on the real Lie algebras. -/
def real (y : Fin n → ℝ) : Fin m → ℝ := f.hom.map (↑) *ᵥ y

/-- The inverse isomorphism. -/
def symm : DatumIso D' D where
  hom := f.inv
  inv := f.hom
  hom_mul_inv := f.inv_mul_hom
  inv_mul_hom := f.hom_mul_inv
  isHom x := by
    simpa [Matrix.mul_assoc, f.hom_mul_inv, ← Matrix.mul_assoc f.inv f.hom, f.inv_mul_hom] using
      congr(f.inv * $(f.isHom (f.inv *ᵥ x)) * f.inv).symm
  map_base := by simp [← f.map_base, ← Matrix.map_mul_intCast, f.inv_mul_hom]

@[simp] theorem symm_symm : f.symm.symm = f := rfl

@[simp] theorem symm_real_real (y : Fin n → ℝ) : f.symm.real (f.real y) = y := by
  simp [real, symm, ← Matrix.map_mul_intCast, f.inv_mul_hom]

theorem mapsTo_domain : Set.MapsTo f.real D.domain D'.domain :=
  ((f.isHom.map (Int.castRingHom ℝ)).isMorphism HermitianDatum.base_mem_domain
    (Set.mem_of_eq_of_mem f.map_base HermitianDatum.base_mem_domain)).mapsTo

theorem image_domain : f.real '' D.domain = D'.domain :=
  f.mapsTo_domain.image_subset.antisymm fun y hy ↦
    ⟨_, f.symm.mapsTo_domain hy, f.symm.symm_real_real y⟩

/-- The homeomorphism between the domains. -/
def homeomorph : D.domain ≃ₜ D'.domain where
  toFun := f.mapsTo_domain.restrict
  invFun := f.symm.mapsTo_domain.restrict
  left_inv y := Subtype.ext (f.symm_real_real y)
  right_inv y := Subtype.ext (f.symm.symm_real_real y)
  continuous_toFun := .restrict _ (continuous_const.matrix_mulVec continuous_id)
  continuous_invFun := .restrict _ (continuous_const.matrix_mulVec continuous_id)

include f in
theorem dim_le : D'.dim ≤ D.dim := by
  have conj : D'.ad ℝ D'.base =
      f.hom.map ((↑) : ℤ → ℝ) * D.ad ℝ D.base * f.inv.map ((↑) : ℤ → ℝ) := by
    have hom : D.IsHom D'.toLieLattice (f.hom.map ((↑) : ℤ → ℝ)) := f.isHom.map (Int.castRingHom ℝ)
    simp [hom D.base, f.map_base, Matrix.mul_assoc, ← Matrix.map_mul_intCast, f.hom_mul_inv]
  refine Nat.div_le_div_right ?_
  rw [conj]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

include f in
theorem dim_eq : D'.dim = D.dim := f.dim_le.antisymm f.symm.dim_le

/-- Conjugation by the isomorphism. -/
def conj : GL (Fin n) ℤ →* GL (Fin m) ℤ := Units.map
  { toFun γ := f.hom * γ * f.inv
    map_one' := by simp [f.hom_mul_inv]
    map_mul' γ δ := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc f.inv f.hom, f.inv_mul_hom] }

theorem coe_conj (γ : GL (Fin n) ℤ) : (f.conj γ).1 = f.hom * γ.1 * f.inv := rfl

theorem conj_symm_conj (γ : GL (Fin m) ℤ) : f.conj (f.symm.conj γ) = γ := by
  ext : 1
  simp [coe_conj, symm, Matrix.mul_assoc, ← Matrix.mul_assoc f.hom f.inv, f.hom_mul_inv]

theorem conj_smul (γ : GL (Fin n) ℤ) (y : Fin n → ℝ) : f.conj γ • f.real y = f.real (γ • y) := by
  simp [int_smul_def, real, coe_conj, ← Matrix.map_mul_intCast, Matrix.mul_assoc, f.inv_mul_hom]

theorem conj_mem_aut {γ : GL (Fin n) ℤ} (mem : γ ∈ D.aut) : f.conj γ ∈ D'.aut := by
  refine ⟨(f.isHom.mul mem.1).mul f.symm.isHom, ?_⟩
  calc (f.conj γ • ·) '' D'.domain = f.real '' ((γ • ·) '' D.domain) := by
        simp only [← f.image_domain, Set.image_image, conj_smul]
    _ = D'.domain := (congrArg _ mem.2).trans f.image_domain

theorem map_conj_aut : D.aut.map f.conj = D'.aut :=
  (Subgroup.map_le_iff_le_comap.2 fun _ ↦ f.conj_mem_aut).antisymm fun γ hγ ↦
    ⟨_, f.symm.conj_mem_aut hγ, f.conj_symm_conj γ⟩

/-- The conjugate of an arithmetic group is arithmetic. -/
theorem isArithmetic_map {Γ : Subgroup (GL (Fin n) ℤ)} (arithmetic : D.IsArithmetic Γ) :
    D'.IsArithmetic (Γ.map f.conj) := by
  have injective : Function.Injective f.conj :=
    Function.LeftInverse.injective f.symm.conj_symm_conj
  refine ⟨(Subgroup.map_mono arithmetic.le).trans f.map_conj_aut.le, ⟨?_⟩⟩
  rw [← f.map_conj_aut, Subgroup.relIndex_map_map_of_injective _ _ injective]
  exact arithmetic.isFiniteRelIndex.relIndex_ne_zero

end DatumIso

end Theorems.Bridge

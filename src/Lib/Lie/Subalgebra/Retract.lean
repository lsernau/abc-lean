import Lib.Lie.Subalgebra.Simple

/-!
# Semisimple subalgebras in a basis

This file describes a semisimple subalgebra of a Lie algebra by two matrices. Let `L` be a Lie
lattice (a Lie algebra structure on `ℤⁿ`), `K` a field, and `U ⊆ Kⁿ` a *semisimple subalgebra*: one
that is spanned by its brackets and on which the Killing form of `L` is nondegenerate. A basis of
`U` with integer structure constants gives a Lie lattice `L'` on `ℤᵐ`. The two matrices are the
inclusion `φ : Kᵐ → Kⁿ` and the projection `π : Kⁿ → Kᵐ` onto `U`, orthogonal for the Killing form
(`IsRetract`).

Main result (`IsRetract.mulVec_lie`): `π [x, z] = [π x, π z]` for `x` in the normaliser of `U` and
any `z`. The idea is that such an `x` differs from its projection by an element of the centraliser
of `U`. So if `U` is an ideal, it is a direct factor (`IsRetract.isDirectFactor`).
`Lib.Lie.Root.Frame` writes Chevalley bases of subalgebras in this form, and
`Lib.Hermitian.Datum.Subdatum` the Lie algebras of Shimura subdata.
-/

open Matrix Submodule

namespace LieLattice

variable {n m : ℕ} {L : LieLattice n} {L' : LieLattice m} {K : Type} [Field K]
  {U : Submodule K (Fin n → K)} {π : Matrix (Fin m) (Fin n) K} {φ : Matrix (Fin n) (Fin m) K}

/-- The Lie lattice `L'`, extended to `K`, is identified with the semisimple subalgebra `U` of `L`
by the matrix `φ`. The matrix `π` is the projection onto `U`, orthogonal for the Killing form, in
the coordinates of `L'`; as `π φ = 1`, the space `U` is a linear retract of `Kⁿ`. An example is a
simple factor of a semisimple Lie algebra, with its inclusion and projection. -/
structure IsRetract (L : LieLattice n) (U : Submodule K (Fin n → K)) (L' : LieLattice m)
    (π : Matrix (Fin m) (Fin n) K) (φ : Matrix (Fin n) (Fin m) K) :
    Prop extends L.IsSemisimpleSubalgebra U where
  /-- The inclusion is a homomorphism of Lie algebras. -/
  isHom : L'.IsHom L φ
  /-- The projection is a left inverse of the inclusion. -/
  mul_eq_one : π * φ = 1
  /-- The map `φ π` is the orthogonal projection onto `U`. -/
  mul_eq_proj : φ * π = L.proj U

namespace IsRetract

/-- If `L'`, `π`, `φ` describe a semisimple subalgebra `U` over `ℚ`, they also describe the span of
`U` over any field of characteristic zero. -/
theorem map {U : Submodule ℚ (Fin n → ℚ)} {π φ} (h : L.IsRetract U L' π φ) (K : Type) [Field K]
    [CharZero K] : L.IsRetract (U.piBaseChange K) L' (π.map (↑)) (φ.map (↑)) where
  toIsSemisimpleSubalgebra := h.piBaseChange
  isHom := h.isHom.map (Rat.castHom K)
  mul_eq_one := by simp [← map_mul_ratCast, h.mul_eq_one]
  mul_eq_proj := by rw [← map_mul_ratCast, h.mul_eq_proj, ← map_proj]; rfl

variable (h : L.IsRetract U L' π φ) {x : Fin n → K}
include h

/-- The projection is a left inverse of the inclusion: `π (φ z) = z`. -/
theorem mulVec_mulVec_eq (z : Fin m → K) : π *ᵥ φ *ᵥ z = z := by
  rw [mulVec_mulVec, h.mul_eq_one, one_mulVec]

/-- The orthogonal projection of `x` onto `U` is `φ (π x)`. -/
theorem proj_mulVec (x : Fin n → K) : L.proj U *ᵥ x = φ *ᵥ π *ᵥ x := by
  rw [mulVec_mulVec, h.mul_eq_proj]

/-- The inclusion `φ` has its values in `U`. -/
theorem mulVec_mem (z : Fin m → K) : φ *ᵥ z ∈ U := by
  simpa only [h.proj_mulVec, h.mulVec_mulVec_eq] using
    (orthogonalProj_mem _ : L.proj U *ᵥ φ *ᵥ z ∈ U)

/-- The image of the inclusion is `U`. -/
theorem range_eq : φ.mulVecLin.range = U :=
  le_antisymm (Set.forall_mem_range.2 h.mulVec_mem) fun x hx ↦
    ⟨π *ᵥ x, (h.proj_mulVec x).symm.trans (h.nondegenerate.orthogonalProj_eq_self_iff.2 hx)⟩

/-- The projection vanishes on the centraliser of `U`. -/
theorem mulVec_eq_zero (central : x ∈ U.centralizer) : π *ᵥ x = 0 := by
  rw [← h.mulVec_mulVec_eq (π *ᵥ x), ← h.proj_mulVec, h.proj_eq_zero central, mulVec_zero]

/-- An element `x` of the normaliser of `U` acts on `U` as its projection does:
`[x, φ z] = φ [π x, z]`. -/
theorem lie_mulVec (hx : x ∈ U.normalizer) (z : Fin m → K) : ⁅x, φ *ᵥ z⁆ = φ *ᵥ ⁅π *ᵥ x, z⁆ := by
  rw [lie_eq_of_sub_mem_centralizer (h.sub_proj_mem_centralizer hx) (h.mulVec_mem z),
    h.proj_mulVec, h.isHom.mulVec_lie]

/-- For `x` in the normaliser of `U` and any `z`, the projection satisfies
`π [x, z] = [π x, π z]`. -/
theorem mulVec_lie (hx : x ∈ U.normalizer) (z : Fin n → K) : π *ᵥ ⁅x, z⁆ = ⁅π *ᵥ x, π *ᵥ z⁆ := by
  -- Apply `π` to `p [x, z] = [p x, p z]`, where `p = φ π`.
  simpa only [h.proj_mulVec, ← h.isHom.mulVec_lie, h.mulVec_mulVec_eq] using
    congrArg π.mulVec (h.proj_mulVec_lie hx z)

/-- If `U` is an ideal, then `L'` is a direct factor of `L`, with the projection `π` and the
inclusion `φ`. -/
theorem isDirectFactor (ideal : U.IsIdeal) : L.IsDirectFactor L' π φ where
  isHom := isHom_iff_mulVec.2 fun x ↦ h.mulVec_lie (ideal.mem_normalizer x)
  mul_eq_one := h.mul_eq_one
  mem_centroid := h.mul_eq_proj ▸ proj_mem_centroid ideal

end IsRetract

end LieLattice

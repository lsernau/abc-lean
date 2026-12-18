import Lib.Hermitian.SymmetricSpace.Geodesic
import Lib.Lie.Lattice.BaseChange

/-!
# Rational automorphisms of a hermitian domain

This file treats the rational automorphisms of a hermitian symmetric domain, which give the Hecke
correspondences on its arithmetic quotients. The datum `D` is a Lie algebra structure on `ℤⁿ` with a
domain in `ℝⁿ`. A rational automorphism is an invertible rational matrix that is an automorphism of
the Lie algebra and maps the domain into itself.

These matrices form a group, `rationalGroup`. One with integer entries that is congruent to the
identity modulo `N` lies in the principal congruence subgroup of level `N`
(`IsRealAut.exists_mem_congruenceSubgroup`): it preserves the Killing form, so its inverse is
integral too. A rational automorphism that fixes a point fixes its Mumford–Tate algebra
(`map_mulVec_eq_self_of_ratAct_eq`). The files on commensurators, adelic level structures and cusps
use these facts.
-/

open Matrix Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {α : GL (Fin n) ℚ}

variable (D) in
/-- The group of the *rational automorphisms*: the automorphisms of the rational Lie algebra that
preserve the domain, as a subgroup of `GL_n(ℚ)`. -/
def rationalGroup : Subgroup (GL (Fin n) ℚ) where
  carrier := {α | D.IsRealAut (α.1.map (↑))}
  mul_mem' hα hβ := by simpa [map_mul_ratCast] using hα.mul hβ
  one_mem' := by simpa using isRealAut_one
  inv_mem' hα := by simpa [← Rat.coe_castHom, map_nonsing_inv] using hα.inv

/-- A rational automorphism of the domain is an automorphism of the Lie algebra over `ℚ`. -/
theorem rationalGroup_le_autGroup : D.rationalGroup ≤ D.autGroup ℚ := fun _ hα ↦
  .of_map (f := Rat.castHom ℝ) hα.isHom Rat.cast_injective

/-- An element of `GL_n(ℤ)` is a rational automorphism if and only if it lies in `D.aut`. -/
theorem toRat_mem_rationalGroup_iff {γ : GL (Fin n) ℤ} : γ.toRat ∈ D.rationalGroup ↔ γ ∈ D.aut := by
  simp [rationalGroup, mem_aut_iff, Function.comp_def]

/-- A rational automorphism maps points of the domain to points of the domain. -/
theorem ratAct_mem_domain (hα : α ∈ D.rationalGroup) {y} (hy : y ∈ D.domain) : α • y ∈ D.domain :=
  hα.mapsTo hy

/-- Let `U` be a rational subalgebra normalised by `y`, and `β` a rational automorphism of the datum
with `β y - y ∈ U_ℝ`. Then `β - 1` maps the Mumford–Tate algebra of `y` into `U`. -/
theorem IsNormalisedSubalgebra.mumfordTateAlgebra_le_comap_sub_one {U y}
    (hU : D.IsNormalisedSubalgebra U y) {β} (hβ : β ∈ D.rationalGroup)
    (moves : β • y - y ∈ U.realSpan) : D.mumfordTateAlgebra y ≤ U.comap (β.1 - 1).mulVecLin := by
  -- The `a` in the normaliser of `U` with `β a - a ∈ U` form a subalgebra `P` with `y ∈ P_ℝ`, as
  -- `β [a, b] - [a, b] = [β a, β b - b] - [b, β a - a]`.
  let P := U.normalizer ⊓ U.comap (β.1 - 1).mulVecLin
  have mem_iff {a} : a ∈ P ↔ a ∈ U.normalizer ∧ β.1 *ᵥ a - a ∈ U := by simp [P]
  have subalgebra : P.IsSubalgebra := fun a ha b hb ↦ by
    rw [mem_iff] at ha hb ⊢
    have image : β.1 *ᵥ a ∈ U.normalizer := by simpa using add_mem (hU.le_normalizer ha.2) ha.1
    refine ⟨isSubalgebra_normalizer a ha.1 b hb.1, ?_⟩
    simpa [(rationalGroup_le_autGroup hβ).mulVec_lie, ← lie_skew b] using
      sub_mem (image _ hb.2) (hb.1 _ ha.2)
  have mem : y ∈ P.realSpan := piBaseChange_inf.ge ⟨hU.mem_realSpan_normalizer,
    mem_piBaseChange_comap_iff.2 (by simpa [Matrix.map_sub, sub_mulVec] using! moves)⟩
  exact (mumfordTateAlgebra_le subalgebra mem).trans inf_le_right

/-- A vector over `K` is fixed by a rational matrix `A` if and only if it lies in the `K`-span of
the rational fixed vectors. -/
theorem _root_.Matrix.mem_piBaseChange_ker_sub_one_iff {K : Type} [Field K] [CharZero K]
    {A : Matrix (Fin n) (Fin n) ℚ} {a : Fin n → K} :
    a ∈ (A - 1).mulVecLin.ker.piBaseChange K ↔ A.map (↑) *ᵥ a = a := by
  rw [Submodule.piBaseChange_ker]
  simpa [Matrix.map_sub, sub_mulVec] using! sub_eq_zero (b := a)

/-- A rational automorphism that fixes a point `y` of the domain fixes each vector of the
Mumford–Tate algebra of `y`, over any field `K` of characteristic zero. -/
theorem map_mulVec_eq_self_of_ratAct_eq (hα : α ∈ D.rationalGroup) {y} (hy : y ∈ D.domain)
    (fixes : α • y = y) {K : Type} [Field K] [CharZero K] {x : Fin n → K}
    (hx : x ∈ (D.mumfordTateAlgebra y).piBaseChange K) : α.1.map (↑) *ᵥ x = x :=
  have le : D.mumfordTateAlgebra y ≤ (α.1 - 1).mulVecLin.ker :=
    (isNormalisedSubalgebra_bot hy).mumfordTateAlgebra_le_comap_sub_one hα (by simp [fixes])
  mem_piBaseChange_ker_sub_one_iff.1 (piBaseChange_mono le hx)

/-- A real automorphism of the form `1 + N B`, with `B` an integer matrix, belongs to the principal
congruence subgroup of level `N`. The point is that its inverse is integral, because it preserves
the Killing form. -/
theorem IsRealAut.exists_mem_congruenceSubgroup {N : ℕ} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : D.IsRealAut g) {B : Matrix (Fin n) (Fin n) ℤ} (eq : g = 1 + (N : ℝ) • B.map (↑)) :
    ∃ γ ∈ D.congruenceSubgroup N, g = γ.1.1.map (↑) := by
  -- It comes from the integer matrix `1 + N B`, which is an automorphism over `ℤ`, so a unit.
  obtain rfl : g = (1 + N • B).map (↑) := eq.trans (map_one_add_nsmul N B).symm
  have aut : D.IsAutomorphism (1 + N • B) :=
    .of_map D.isKilling (Int.castRingHom ℝ).injective_int hg.toIsAutomorphism
  exact ⟨⟨aut.isUnit.unit, mem_aut_iff.2 hg⟩, map_zmod_eq_one_iff.2 ⟨B, rfl⟩, rfl⟩

end HermitianDatum

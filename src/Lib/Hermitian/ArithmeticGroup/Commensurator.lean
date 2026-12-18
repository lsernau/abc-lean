import Lib.Hermitian.Adele.Denominator
import Lib.Hermitian.ArithmeticGroup.Reduction

/-!
# Conjugates of congruence subgroups by rational automorphisms

This file studies the group `conjInto α Λ = G(ℤ) ∩ α⁻¹ Λ α`, on which Hecke correspondences are
built. Here `α` is an automorphism of the rational Lie algebra of `D` that preserves the hermitian
symmetric domain, `G(ℤ) = D.aut` is the group of the integral ones, and `Λ` is a subgroup of `G(ℤ)`.

If `q α` and `q α⁻¹` are integral, then `α` conjugates the principal congruence subgroup of level
`N q²` into that of level `N` (`IsHecke.congruenceSubgroup_le_conjInto`), as it does so over the
finite adeles. This is used for Hecke translates of forms and of points.

Reference: Witte Morris, Introduction to arithmetic groups, 2015, Def. 4.2.5, Rem. 5.2.5.
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {α : GL (Fin n) ℚ} {Λ : Subgroup D.aut}

variable (α Λ) in
open GeneralLinearGroup in
/-- The group `G(ℤ) ∩ α⁻¹ Λ α` of the integral automorphisms that `α` conjugates into `Λ`. It is
the stabiliser in `G(ℤ)` of the coset `Λ α`. -/
noncomputable def conjInto : Subgroup D.aut :=
  have ι := toRat.comp D.aut.subtype
  (Λ.map ι).comap ((MulAut.conj α).toMonoidHom.comp ι)

theorem mem_conjInto {δ} : δ ∈ conjInto α Λ ↔ ∃ γ ∈ Λ, γ.1.toRat * α = α * δ.1.toRat := by
  simp [conjInto, eq_mul_inv_iff_mul_eq]

/-- An integral automorphism conjugates a normal subgroup into itself. -/
theorem le_conjInto_toRat [Λ.Normal] (γ : D.aut) : Λ ≤ conjInto γ.1.toRat Λ :=
  fun δ hδ => mem_conjInto.2 ⟨_, Subgroup.Normal.conj_mem δ hδ γ, by simp⟩

/-- If `α` is a rational automorphism of the domain with `q α` and `q α⁻¹` integral, then `α`
conjugates the principal congruence subgroup of level `N q²` into that of level `N`. -/
theorem IsHecke.congruenceSubgroup_le_conjInto {q : ℕ} (hecke : D.IsHecke q α) (N : ℕ) :
    D.congruenceSubgroup (N * q ^ 2) ≤ conjInto α (D.congruenceSubgroup N) := by
  -- As an adelic matrix `α δ α⁻¹` has level `N`. It is rational, so lies in the congruence
  -- subgroup.
  intro δ hδ
  let g : D.rationalGroup := ⟨α, hecke.mem⟩
  rw [mul_comm] at hδ
  have level : D.toAdelicClosure (g * autToRational δ * g⁻¹) ∈ D.adelicClosure.level N := by
    simpa only [map_mul, map_inv] using! hecke.hasDenominator.conj_mem_congruenceSubgroup_of_sq_mul
      (toRat_toAdelic_mem_congruenceSubgroup_iff.2 hδ) hecke.pos
  obtain ⟨γ, hγ, eq⟩ := exists_autToRational_eq level
  exact ⟨γ, hγ, congr($eq.1)⟩

end HermitianDatum

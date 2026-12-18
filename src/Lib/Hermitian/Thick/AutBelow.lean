import Lib.Group.Transversal
import Lib.Hermitian.Datum.Faithful
import Lib.Hermitian.ArithmeticGroup.Commensurator
import Lib.Hermitian.Automorphism.RealApproximation

/-!
# Rational automorphisms of bounded denominator

This file proves a quantitative form of the commensurability of an arithmetic group with its
conjugates by rational automorphisms of a hermitian symmetric domain. The Lie algebra is `ℤⁿ`, and
`D.aut` is the group of its automorphisms that preserve the domain. Bounds are taken from a scale
`τ`, where a step in `s` allows raising `τ s` to the power `τ.dim s`; "small" means at most
`τ (s + c)` for a stated numeral `c`.

Let `n ≤ τ.dim s`, and let `Λ` be an arithmetic group of small index. The rational automorphisms `α`
of small denominator `N` (`autDenLE`) lie in few cosets of `Λ` (`exists_cosetReps_card_le`), because
the residue of `N α` modulo `N²` determines the coset `D.aut · α`. So the stabiliser
`D.aut ∩ α⁻¹ Λ α` of the coset `Λ α` has small index, and so has `Λ ∩ α⁻¹ Λ α`
(`index_inf_conjInto_mem_Icc`). The results bound the number of Hecke translates of a form
(`Lib.Automorphic.HeckeTranslate`) and the index of their level (`New.Shimura.SmallForms`).

Reference: Borel, Introduction aux groupes arithmétiques, 1969, 7.13; Milne, Shimura varieties and
moduli, 2011, §3.
-/

open Matrix

namespace HermitianDatum

variable {n s : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {α : GL (Fin n) ℚ}

/-! ### Cosets of arithmetic groups -/

variable {Λ : Subgroup D.aut} [Λ.FiniteIndex] {N : ℕ}

variable (Λ) in
/-- The rational automorphisms `α` with `N α` and `N α⁻¹` integral lie in at most
`[D.aut : Λ] N ^ (2 n²)` cosets `Λ β`. -/
theorem exists_cosetReps_isHecke (pos : 0 < N) :
    ∃ W : Finset (GL (Fin n) ℚ), (∀ β ∈ W, D.IsHecke N β) ∧ W.card ≤ Λ.index * (N ^ 2) ^ n ^ 2 ∧
      ∀ α, D.IsHecke N α → ∃ γ ∈ Λ, γ.1.toRat * α ∈ W := by
  -- Colour `α` by the residue of `N α` modulo `N²`. If `α` and `β` have the same colour, then
  -- `γ = β α⁻¹` and its inverse are integral at every prime, so `γ` lies in `D.aut`.
  obtain ⟨color, integral⟩ := FiniteAdele.exists_coset_coloring_of_hasDenominator pos one_pos
    fun α : {α // D.IsHecke N α} ↦ α.2.hasDenominator
  have orbit (α β) (same : color β = color α) : ∃ γ : D.aut, γ.1.toRat * α.1 = β.1 := by
    have level : (β.1 * α.1⁻¹).toAdelic ∈ FiniteAdele.congruenceSubgroup _ 1 := by
      simpa using! integral β α same
    obtain ⟨γ, eq : γ.toRat = β.1 * α.1⁻¹⟩ := FiniteAdele.exists_map_intCast_eq level
    exact ⟨⟨γ, toRat_mem_rationalGroup_iff.1 (eq ▸ (β.2.mul α.2.inv).mem)⟩, by simp [eq]⟩
  -- So a colour lies in one orbit of `D.aut` for left multiplication, which consists of at most
  -- `[D.aut : Λ]` orbits of `Λ`. Let `W` hold one member of each.
  let := MulAction.compHom (GL (Fin n) ℚ) (GeneralLinearGroup.toRat.comp D.aut.subtype)
  obtain ⟨W, -, card_le : W.card ≤ Fintype.card (Fin _) * Λ.index, represents⟩ :=
    Λ.exists_finset_smul_eq ⟨Λ.index_pos, le_rfl⟩ (A := .univ) Subtype.val (T := .univ) (by simp)
      fun α _ β _ ↦ orbit α β
  refine ⟨W.map (.subtype _), by simp +contextual, by simpa [mul_comm] using card_le, fun α hα ↦ ?_⟩
  obtain ⟨β, hβ, -, γ, hγ, eq : γ.1.toRat * α = β⟩ := represents ⟨α, hα⟩ trivial
  exact ⟨γ, hγ, eq ▸ Finset.mem_map_of_mem _ hβ⟩

/-- **Cosets of automorphisms of bounded denominator.** Let `n ≤ τ.dim s`, and let `Λ` have index at
most `τ s`. The rational automorphisms of denominator at most `τ s` lie in at most `τ (s + 5)`
cosets `Λ β`, with representatives `β` of denominator at most `τ s`. -/
theorem exists_cosetReps_card_le (hΛ : Λ.index ≤ τ s) (dim_le : n ≤ τ.dim s) :
    ∃ W : Finset (GL (Fin n) ℚ), ↑W ⊆ D.autDenLE (τ s) ∧ W.card ≤ τ (s + 5) ∧
      ∀ α ∈ D.autDenLE (τ s), ∃ γ ∈ Λ, γ.1.toRat * α ∈ W := by
  -- Take the representatives `W N` for all denominators `N`.
  choose! W hecke card_W cosets using fun N (pos : 0 < N) ↦ exists_cosetReps_isHecke Λ pos
  have le (N) (hN : N ∈ Finset.Ioc 0 (τ s)) : (W N).card ≤ τ (s + 4) := by
    obtain ⟨pos, le⟩ := Finset.mem_Ioc.1 hN
    grw [card_W N pos, sq n, pow_mul]
    small
  refine ⟨(Finset.Ioc 0 (τ s)).biUnion W, ?_, ?_, fun α ⟨_, N, hN, hα⟩ ↦ ?_⟩
  · simpa using! fun N pos le β hβ ↦ (hecke N pos β hβ).mem_autDenLE le
  · grw [Finset.card_biUnion_le_card_mul _ _ _ le, Nat.card_Ioc, tsub_zero]
    small
  · exact (cosets N hα.pos α hα).imp fun _ ↦ .imp_right fun mem ↦
      Finset.mem_biUnion.2 ⟨N, Finset.mem_Ioc.2 ⟨hα.pos, hN⟩, mem⟩

/-! ### Commensurability -/

/-- **Commensurability, with a bound.** Let `n ≤ τ.dim s` on the growth scale `τ`. If `Λ` has index
at most `τ s` in the group of integral automorphisms, and the
rational automorphism `α` has denominator at most `τ s`, then `Λ ∩ α⁻¹ Λ α` has finite index, at
most `τ (s + 6)`. -/
theorem index_inf_conjInto_mem_Icc (hΛ : Λ.index ≤ τ s) (dim_le : n ≤ τ.dim s)
    (hα : α ∈ D.autDenLE (τ s)) : (Λ ⊓ conjInto α Λ).index ∈ Set.Icc 1 (τ (s + 6)) := by
  -- The group `D.aut ∩ α⁻¹ Λ α` is the stabiliser of the coset `Λ α`, and there are few cosets
  -- `Λ α δ⁻¹`.
  obtain ⟨W, -, card_W, cosets⟩ := exists_cosetReps_card_le hΛ dim_le
  have represented (δ : D.aut) : ∃ γ ∈ Λ, γ.1.toRat * (α * δ.1.toRat⁻¹) ∈ W := cosets _ <| by
    simpa using mul_mem_autDenLE hα (inv_mem_autDenLE (toRat_mem_autDenLE δ one_pos))
  choose γ hγ mem using represented
  have index : (conjInto α Λ).index ∈ Set.Icc 1 (τ (s + 5)) := by
    refine Subgroup.index_mem_Icc_of_mem_finset card_W mem fun a b same ↦ ?_
    have conj : ((γ b)⁻¹ * γ a).1.toRat * α = α * (b⁻¹ * a).1.toRat := by
      simpa [mul_assoc] using congr((γ b).1.toRat⁻¹ * $same * a.1.toRat)
    exact mem_conjInto.2 ⟨_, mul_mem (inv_mem (hγ b)) (hγ a), conj⟩
  exact Set.Icc_subset_Icc_right (by small) (Subgroup.index_inf_mem_Icc ⟨Λ.index_pos, hΛ⟩ index)

end HermitianDatum

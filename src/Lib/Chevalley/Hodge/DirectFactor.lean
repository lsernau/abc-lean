import Lib.Chevalley.Hodge.Projection
import Lib.Chevalley.Group.CocharacterConjugacy

/-!
# Restricting automorphisms to the noncompact part of a minuscule Chevalley lattice

This file compares the automorphisms of a semisimple Lie algebra with those of its noncompact part.
Let `K` be a field of characteristic zero and `H` a *minuscule Chevalley lattice*: a split
semisimple Lie algebra over `ℤ` with a Chevalley basis, graded in degrees `-1`, `0`, `1` by a
minuscule cocharacter `μ`. The *compact factors* of `H ⊗ K` are the simple factors on which `μ`
vanishes (`compactPart`). Let `H'` be a minuscule Chevalley lattice with cocharacter `μ'` and no
compact factors. Suppose that `H' ⊗ K` is a direct factor of `H ⊗ K`, with projection `E` and
inclusion `S`, and `S μ' = μ` (`IsHodgeProjection`). Then `g ↦ E g S` is a homomorphism
(`IsHodgeProjection.restrict`) from the automorphisms of `H ⊗ K` that preserve the conjugacy class
of `μ` (`conjClassStabilizer`) onto the same group for `H'`: each element lifts by the identity on
the compact factors (`exists_restrict_eq`). The idea is that such a `g` preserves the sum of the
compact factors, which is the kernel of `E`, and hence its orthogonal complement, the image of `S`.
With `K = ℚ_p` this is used in `New.Period.Display.HodgePart`, `New.Period.Crystalline.Gauss` and
`New.Period.GaloisImage.HodgeTate.AtPrime` to pass from the adjoint group to its noncompact part.
-/

open Matrix ChevalleyLattice MinusculeChevalleyLattice

noncomputable section

variable {n m d : ℕ} {H : MinusculeChevalleyLattice n d}
    {H' : MinusculeChevalleyLattice m d} {K : Type} [Field K]
  [CharZero K]

namespace MinusculeChevalleyLattice

/-- An automorphism that preserves the conjugacy class of `μ` maps the sum of the compact factors
(the simple factors on which `μ` vanishes) into itself. -/
theorem mulVec_mem_compactPart {g x} (hg : g ∈ H.conjClassStabilizer K)
    (hx : x ∈ H.compactPart K H.μ) : g.1 *ᵥ x ∈ H.compactPart K H.μ := by
  -- Write `g = u a`. Products `u` of exponentials preserve every ideal, and `a` fixes `μ`.
  obtain ⟨u, hu, a, ha, rfl⟩ :=
    exists_elementaryGroup_mul_levi_eq H.isLargeCharacteristic_of_charZero hg
  rw [Units.val_mul, ← mulVec_mulVec]
  refine H.mulVec_mem_of_mem_elementaryGroup (isIdeal_compactPart _).normalizes hu _ ?_
  -- It remains to show `ad (a x) ad (a μ) = 0`. Its product with `a` is `a ad x ad μ = 0`.
  rw [mem_compactPart_iff_ad_mul, ← (mem_levi_iff.1 ha).2, ← a.mul_left_eq_zero]
  simp only [mul_assoc, ← ha.1 _]
  rw [← mul_assoc, ← ha.1, mul_assoc, mem_compactPart_iff_ad_mul.1 hx, mul_zero]

variable (H K) in
/-- The group of the invertible matrices that fix each vector of the compact factors, the simple
factors on which `μ` vanishes. They need not preserve the bracket. It is used to say that an
automorphism is trivial on the compact factors. -/
abbrev fixingCompact : Subgroup (GL (Fin n) K) := fixingSubgroup _ (H.compactPart K H.μ).carrier

/-- The values of the cocharacter `-μ` fix each vector of the compact factors. -/
theorem cocharacter_mem_fixingCompact {t} : H.cocharacter (-H.μ) t ∈ H.fixingCompact K := fun x ↦ by
  -- The diagonal matrix multiplies the `i`-th coordinate by `t` to the power of minus the degree,
  -- and the compact factors lie in degree zero.
  ext i
  obtain zero | zero : H.degree H.μ i = 0 ∨ x.1 i = 0 :=
    or_iff_not_imp_left.2 (compactPart_le_weightSpace_degree_zero x.2 i)
  all_goals simp [Units.smul_def, val_cocharacter, mulVec_diagonal, zero]

/-- The automorphisms that preserve the conjugacy class of `μ` normalise the group of the matrices
that fix each vector of the compact factors. -/
theorem conj_mem_fixingCompact g (hg : g ∈ H.conjClassStabilizer K) a (ha : a ∈ H.fixingCompact K) :
    g * a * g⁻¹ ∈ H.fixingCompact K := fun x ↦ by
  simpa only [mul_smul, smul_eq_iff_eq_inv_smul g] using!
    ha ⟨_, mulVec_mem_compactPart (inv_mem hg) x.2⟩

end MinusculeChevalleyLattice

namespace LieLattice.IsHodgeProjection

variable {E : Matrix (Fin m) (Fin n) K} {S : Matrix (Fin n) (Fin m) K}
  (h : H.IsHodgeProjection H' (H.coweight _ H.μ) E S) (noncompact : H'.compactPart K H'.μ = ⊥)
include h noncompact

/-- If `H'` has no compact factors, then the kernel of the projection `E` onto `H'` is the sum of
the compact factors of `H`. -/
theorem mulVec_eq_zero_iff {x} : E *ᵥ x = 0 ↔ x ∈ H.compactPart K H.μ := by
  -- The product `ad x ad μ` is that of `E x` in the factor, extended by zero.
  have factor : H.ad K x * H.ad K (H.coweight K H.μ) =
      S * (H'.ad K (E *ᵥ x) * H'.ad K (H'.coweight K H'.μ)) * E := by
    rw [← h.mulVec_coweight, h.ad_inclusion]
    simp only [← Matrix.mul_assoc, h.ad_mul]
  rw [← Submodule.mem_bot K, ← noncompact, mem_compactPart_iff_ad_mul, mem_compactPart_iff_ad_mul,
    factor]
  refine ⟨fun zero ↦ by simp [zero], fun zero ↦ ?_⟩
  simpa [Matrix.mul_assoc, h.mul_eq_one, ← Matrix.mul_assoc E S] using congr(E * $zero * S)

/-- The image of the projector `1 - S E` lies in the sum of the compact factors of `H`. -/
theorem one_sub_mulVec_mem (x) : (1 - S * E) *ᵥ x ∈ H.compactPart K H.μ :=
  (h.mulVec_eq_zero_iff noncompact).1 (by simp [Matrix.mul_sub, ← Matrix.mul_assoc, h.mul_eq_one])

/-- An invertible matrix that fixes each vector of the compact factors of `H` fixes each vector in
the image of the projector `1 - S E`. -/
theorem mul_one_sub {a} (ha : a ∈ H.fixingCompact K) : a.1 * (1 - S * E) = 1 - S * E :=
  ext_iff_mulVec.2 fun x ↦ (mulVec_mulVec ..).symm.trans (ha ⟨_, h.one_sub_mulVec_mem noncompact x⟩)

variable (g : H.conjClassStabilizer K)

/-- An automorphism `g` of `H` that preserves the conjugacy class of `μ` preserves the kernel of
`E`, which is the image of `1 - S E`. So `E` intertwines `g` and `E g S`. -/
theorem mul_mul_mul_eq : E * g.1.1 * S * E = E * g.1.1 := ext_iff_mulVec.2 fun x ↦ by
  have zero : E *ᵥ g.1.1 *ᵥ (1 - S * E) *ᵥ x = 0 := (h.mulVec_eq_zero_iff noncompact).2
    (mulVec_mem_compactPart g.2 (h.one_sub_mulVec_mem noncompact x))
  simpa [sub_mulVec, mulVec_sub, Matrix.mul_assoc, sub_eq_zero, eq_comm] using zero

/-- The restriction `g ↦ E g S` to the noncompact part `H'`, as a homomorphism on the automorphisms
of `H` that preserve the conjugacy class of `μ`. It discards their action on the compact factors. -/
def restrict : H.conjClassStabilizer K →* GL (Fin m) K := MonoidHom.toHomUnits
  { toFun g := E * g.1.1 * S
    map_one' := by simp [h.mul_eq_one]
    map_mul' g g' := by simp [← Matrix.mul_assoc, h.mul_mul_mul_eq noncompact] }

theorem coe_restrict : (h.restrict noncompact g).1 = E * g.1.1 * S := rfl

/-- The restriction of an automorphism of `H` that preserves the conjugacy class of `μ` is an
automorphism of `H'` that preserves the conjugacy class of its cocharacter `μ'`. -/
theorem restrict_mem_conjClassStabilizer : h.restrict noncompact g ∈ H'.conjClassStabilizer K := by
  have ⟨aut, conj⟩ := mem_conjClassStabilizer_iff.1 g.2
  refine mem_conjClassStabilizer_iff.2 ⟨(h.isHom.mul aut).mul h.isHom_inclusion, ?_⟩
  -- It takes `μ' = E μ` to `E g S μ' = E g μ`, and `E` preserves inner conjugacy.
  simpa only [coe_restrict, ← mulVec_mulVec, h.mulVec_coweight, h.mulVec_eq] using
    h.isHom.mulVec_mem_orbit H.isKilling conj le_top

/-- The inclusion `S` intertwines an automorphism `g` and its restriction `g'`: `S g' = g S`. So `g`
preserves the noncompact part, the image of `S`. -/
theorem mul_restrict : S * (h.restrict noncompact g).1 = g.1.1 * S := by
  -- This is adjoint to `g' E = E g`: for the Killing forms `S` is the adjoint of `E`, and `g`, `g'`
  -- are isometries.
  set g' := h.restrict noncompact g
  have aut : g' ∈ H'.autGroup K := (h.restrict_mem_conjClassStabilizer noncompact g).1
  have intertwines : g'.1 * E = E * g.1.1 := h.mul_mul_mul_eq noncompact g
  have := ((H.isKilling.isUnit_killing K).mul g.1.isUnit).invertible
  refine transpose_injective (mul_left_injective_of_invertible (H.killing K * g.1.1) ?_)
  calc (S * g'.1)ᵀ * (H.killing K * g.1.1) = g'.1ᵀ * H'.killing K * g'.1 * E := by
        simp [Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ, h.transpose_mul_killing, intertwines]
    _ = Sᵀ * (g.1.1ᵀ * H.killing K * g.1.1) := by
        rw [aut.transpose_mul_killing_mul g'.isUnit, g.2.1.transpose_mul_killing_mul g.1.isUnit,
          h.transpose_mul_killing]
    _ = _ := by simp [Matrix.mul_assoc]

/-- If `g` fixes each vector of the compact factors, then `g - 1` is the extension by zero of
`g' - 1` for the restriction `g'`. -/
theorem mul_restrict_sub_one_mul (fixes : g.1 ∈ H.fixingCompact K) :
    S * ((h.restrict noncompact g).1 - 1) * E = g.1.1 - 1 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, h.mul_restrict, Matrix.mul_one, Matrix.mul_assoc]
  linear_combination (norm := noncomm_ring) -h.mul_one_sub noncompact fixes

/-- If `g S = S a` for the inclusion `S`, then `a` is the restriction of `g`. -/
theorem restrict_eq {a} (eq : g.1.1 * S = S * a.1) : h.restrict noncompact g = a :=
  Units.ext <| by
    rw [coe_restrict, Matrix.mul_assoc, eq, ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul]

/-- An automorphism of `H` that preserves the conjugacy class of `μ` fixes `μ` (lies in the Levi
subgroup) if and only if its restriction fixes the cocharacter `μ'` of `H'`. -/
theorem restrict_mem_levi_iff : h.restrict noncompact g ∈ H'.levi K H'.μ ↔ g.1 ∈ H.levi K H.μ := by
  simp only [mem_levi_iff, g.2.1, (h.restrict_mem_conjClassStabilizer noncompact g).1, true_and]
  -- Both are automorphisms. Apply `S` to `E g S μ' = μ'`, and `E` to `g μ = μ`.
  constructor <;> intro eq
  · simpa only [mulVec_mulVec, h.mul_restrict, ← h.mulVec_coweight] using congr(S *ᵥ $eq)
  · simp only [coe_restrict, ← mulVec_mulVec, h.mulVec_coweight, eq, h.mulVec_eq]

/-- Each automorphism of `H'` that preserves the conjugacy class of its cocharacter `μ'` is the
restriction of an automorphism of `H` that preserves the conjugacy class of `μ` and fixes each
vector of the compact factors. -/
theorem exists_restrict_eq {a} (ha : a ∈ H'.conjClassStabilizer K) :
    ∃ g, h.restrict noncompact g = a ∧ g.1 ∈ H.fixingCompact K := by
  -- Extend `a` by the identity on the kernel of `E`: take `g = S a E + (1 - S E)`.
  have inverse : (S * a.1 * E + (1 - S * E)) * (S * a⁻¹.1 * E + (1 - S * E)) = 1 := by
    simp [add_mul, mul_add, sub_mul, mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc E, h.mul_eq_one]
  let g : GL (Fin n) K := .mkOfMulEqOne _ _ inverse
  have inclusion : g.1 * S = S * a.1 := by
    simp [g, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h.mul_eq_one]
  -- It takes `μ = S μ'` to `S a μ'`, and `S` preserves inner conjugacy.
  have ⟨aut, conj⟩ := mem_conjClassStabilizer_iff.1 ha
  have mem : g ∈ H.conjClassStabilizer K := by
    refine mem_conjClassStabilizer_iff.2 ⟨h.isEndomorphism_extension aut, ?_⟩
    rw [← h.mulVec_coweight, mulVec_mulVec, inclusion, ← mulVec_mulVec]
    exact h.isHom_inclusion.mulVec_mem_orbit H'.isKilling conj le_top
  refine ⟨⟨g, mem⟩, h.restrict_eq _ _ inclusion, fun x ↦ show g.1 *ᵥ x = x from ?_⟩
  simp [g, add_mulVec, sub_mulVec, ← mulVec_mulVec, (h.mulVec_eq_zero_iff noncompact).2 x.2]

/-- The value at `t` of the cocharacter `-μ` of `H` restricts to the value at `t` of the cocharacter
`-μ'` of `H'`. -/
theorem restrict_eq_cocharacter {t} (eq : g.1 = H.cocharacter (-H.μ) t) :
    h.restrict noncompact g = H'.cocharacter (-H'.μ) t := h.restrict_eq noncompact g <| by
  -- The inclusion intertwines the diagonal matrices `ad μ`, so it preserves degrees.
  ext i j
  obtain same | zero : H.degree H.μ i = H'.degree H'.μ j ∨ S i j = 0 := or_iff_not_imp_left.2
    (apply_eq_zero_of_degree_ne (h.mulVec_coweight ▸ h.isHom_inclusion _).symm)
  all_goals simp [val_cocharacter, mul_comm, *]

end LieLattice.IsHodgeProjection

import Lib.LinearAlgebra.Subspace.Avoidance
import Lib.LinearAlgebra.Spectrum.MinimalDegree
import Lib.Chevalley.Group.Conjugacy
import Lib.Lie.Automorphism.FixedVectors

/-!
# Regular elements and their centralisers

This file proves two standard facts on regular semisimple elements of a split semisimple Lie
algebra. The Lie algebra is that of the Chevalley lattice `H` over a field `k` of characteristic
zero, with its Chevalley group `G(k) = H.identityComponent k`, split torus `T = H.torus k` and
standard Cartan subalgebra `H.weightSpace k {0}`.

An element of `𝔤` is a regular element of the standard Cartan subalgebra if its centraliser lies in
that subalgebra. Then no root vanishes on it (`ad_apply_eq_zero_iff`). For algebraically closed
`k` its centraliser in `G(k)` lies in `T` (`mem_torus_of_mulVec_eq`): it centralises a
regular cocharacter, and Levi subgroups are connected. The file serves
`Lib.Chevalley.Torus.Density` and `Lib.Lie.Root.RegularGrading`.
-/

open Matrix

noncomputable section

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {k : Type} [Field k] {g : GL (Fin n) k}
    {x : Fin n → k}

/-- Let the centraliser of `x` lie in the standard Cartan subalgebra. Then the diagonal entries of
`ad x` vanish exactly at the weight zero: no root vanishes on `x`. -/
theorem ad_apply_eq_zero_iff (regular : H.kerAd x ≤ H.weightSpace k {0}) {i} :
    H.ad k x i i = 0 ↔ H.wt i = 0 := by
  have hx := regular (lie_self x)
  refine ⟨fun zero ↦ ?_, by simp +contextual [ad_eq_diagonal hx, dotProduct]⟩
  have commute : H.ad k x *ᵥ Pi.single i 1 = 0 := by
    rw [← (isDiag_ad hx).diagonal_diag]
    simp [zero]
  simpa [mem_weightSpace_iff, Pi.single_apply, not_imp_not] using regular commute

variable [CharZero k] [IsAlgClosed k]

/-- **The centraliser of a regular element.** If the centraliser of `x` in `𝔤` lies in the standard
Cartan subalgebra, then an element of `G(k)` that fixes `x` lies in the torus. Here `k` is
algebraically closed. -/
theorem mem_torus_of_mulVec_eq (hg : g ∈ H.identityComponent k)
    (regular : H.kerAd x ≤ H.weightSpace k {0}) (fixed : g.1 *ᵥ x = x) : g ∈ H.torus k := by
  -- Take a coweight `ν` with the algebra and the centraliser of `x`. The element `g` fixes it.
  have hx := regular (lie_self x)
  obtain ⟨ν, -, adjoin_eq, kernel⟩ := exists_coweight_kerAd_eq hx
  have commute : Commute g.1 (H.ad k x) := by simpa only [fixed] using! hg.1 x
  have fixes : g.1 *ᵥ H.coweight k ν = H.coweight k ν :=
    H.isKilling.mulVec_eq_of_ad_mem_adjoin hg.1 commute (adjoin_eq.le (by simp))
  -- So `g = e t`, with `t` in the torus and `e` a product of exponentials of elements of degree
  -- zero. These lie in the Cartan subalgebra.
  obtain ⟨e, he, t, ht, rfl⟩ := H.isLargeCharacteristic_of_charZero.exists_mul_eq_of_mem_levi hg
    (mem_levi_iff.2 ⟨hg.1, fixes⟩)
  have cartan : H.weightSpace k (AddSubgroup.perp ν) ≤ H.weightSpace k {0} :=
    fun y hy ↦ regular (kernel.le (coweight_lie_eq_zero_iff.2 hy))
  exact mul_mem (elementaryGroup_le_gradedAut (Λ := ⊥) (H.elementaryGroup_mono cartan he)) ht

/-- For algebraically closed `k`, an element of `G(k)` that fixes a conjugate `ϱ x` of a regular
element `x` of the standard Cartan subalgebra lies in the torus `ϱ T ϱ⁻¹`. -/
theorem conj_mem_torus_of_mulVec_eq {ϱ} (hϱ : ϱ ∈ H.identityComponent k)
    (hg : g ∈ H.identityComponent k) (regular : H.kerAd x ≤ H.weightSpace k {0})
    (fixed : g.1 *ᵥ ϱ.1 *ᵥ x = ϱ.1 *ᵥ x) : ϱ⁻¹ * g * ϱ ∈ H.torus k :=
  mem_torus_of_mulVec_eq (mul_mem (mul_mem (inv_mem hϱ) hg) hϱ) regular <| by
    simp only [Units.val_mul, ← mulVec_mulVec, fixed, ϱ.inv_mulVec_mulVec]

end ChevalleyLattice

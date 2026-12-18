import Lib.Hermitian.ArithmeticGroup.BorelDensity
import Lib.Hermitian.BoundedDomain.Rotation
import Lib.Lie.Padic.Group

/-!
# An arithmetic group and the rotations about one point have dense orbits

This file gives a criterion for a monoid of automorphisms of a hermitian symmetric domain to have
dense orbits. The domain of `D : HermitianDatum n` is realised in a real Lie algebra `ℝⁿ`, with the
Killing form `B` and the base point `y₀`. A monoid of automorphisms that contains an arithmetic
group `Λ` and comes arbitrarily near the rotations about `y₀` has dense orbits (`hasDenseOrbits`).

For the proof take the point of an orbit closure at which `B(p, ·)` is largest, for a given point
`p`. This function is critical there along the rotations about all points `γ y₀`, `γ ∈ Λ`, and by
Borel density this forces the point to be `p`. The result is used for the vanishing of invariant
forms on jets (`Lib.Automorphic.Jet.InvariantForm`) and for the rigidity of automorphic forms under
Hecke correspondences (`New.Shimura.SmallForms.Deformation.Rigidity`).
-/

open Matrix Set

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Λ : Subgroup D.aut} [Λ.FiniteIndex]

/-- **Density of orbits.** Let a monoid act on the domain by automorphisms `π w`, among them all
members of an arithmetic group `Λ`. If the rotations about the base point are limits of the `π w`,
then each orbit in the domain is dense. -/
theorem hasDenseOrbits {W : Type} [Monoid W] {π : W →* _} (isRealAut : ∀ w, D.IsRealAut (π w))
    (arithmetic : ∀ γ ∈ Λ, γ.1.1.map (↑) ∈ range π)
    (turns : ∀ t, D.rotation t D.base ∈ closure (range π)) : D.HasDenseOrbits π := by
  refine ⟨isRealAut, fun {x} hx p hp ↦ ?_⟩
  -- The automorphisms preserve the orbit of `x`, so their limits preserve its closure `S`.
  set S := closure (range (π · *ᵥ x))
  have keeps {g} (hg : g ∈ closure (range π)) : MapsTo g.mulVec S S := fun _ hy ↦
    map_mem_closure₂ (f := mulVec) (by fun_prop) hg hy <|
      forall_mem_range.2 fun v ↦ forall_mem_range.2 fun w ↦ ⟨v * w, by simp⟩
  have subset : S ⊆ D.domain :=
    closure_minimal (range_subset_iff.2 (isRealAut · |>.mapsTo hx)) isClosed_domain
  -- Let `B(p, ·)` be largest on `S` at `y`. Then `u = [y, p]` is orthogonal to each `b` whose flow
  -- through `y` stays in `S`.
  obtain ⟨y, mem, -, critical : ∀ b, (∀ t : ℝ, D.innerAut ℝ (t • b) *ᵥ y ∈ S) →
      b ⬝ᵥ D.killing ℝ *ᵥ ⁅y, p⁆ = 0⟩ :=
    exists_killing_lie_eq_zero hp (a := p) (q := 1) le_rfl (by simp)
      (by simp [LieLattice.hodgeNormSq]) isClosed_closure subset (subset_closure ⟨1, rfl⟩)
  have hy := subset mem
  set u := ⁅y, p⁆
  -- The conjugates by `Λ` of the rotations about `y₀` preserve `S`.
  have orbit {γ} (hγ : γ ∈ Λ) : γ • D.base ⬝ᵥ D.killing ℝ *ᵥ u = 0 := critical _ fun t ↦ by
    have back : γ⁻¹ • y ∈ S := keeps (subset_closure (arithmetic _ (inv_mem hγ))) mem
    -- The flow of `γ y₀` is `exp (t ad (γ y₀)) = γ exp (t ad y₀) γ⁻¹`.
    have conj : γ • D.rotation (-t) D.base *ᵥ γ⁻¹ • y = D.innerAut ℝ (t • γ • D.base) *ᵥ y := by
      rw [rotation, neg_neg, aut_smul_def, (isRealAut_coe γ).isHom.mulVec_innerAut_mulVec,
        mulVec_smul, ← aut_smul_def, ← aut_smul_def, smul_inv_smul]
    exact conj ▸ keeps (subset_closure (arithmetic γ hγ)) (keeps (turns (-t)) back)
  -- The space `W = u^⊥` contains all `γ y₀ - y₀`, so by Borel density also `[[y₀, u], y₀]`.
  let W := ((dotProductBilin ℝ ℝ).flip (D.killing ℝ *ᵥ u)).ker
  have orthogonal : ⁅⁅D.base, u⁆, D.base⁆ ∈ W :=
    borel_density (Λ := Λ) isSliceDirection_domainDirection
      (Submodule.lie_mem_comm.1 (lie_mem_domainDirection u base_mem_domain)) fun _ hγ _ ↦
        sub_mem (orbit hγ) (by simpa [W] using orbit Λ.one_mem)
  -- By invariance of `B` the tangent vector `[y₀, u]` is isotropic, hence zero.
  have isotropic : ⁅D.base, u⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅D.base, u⁆ = 0 :=
    (D.killing_assoc ..).symm.trans orthogonal
  have compact : ⁅D.base, u⁆ = 0 := by_contra fun ne ↦
    (D.killing_pos_of_mem_tangent D.base_mem lie_mem_tangent ne).ne' isotropic
  -- Then `u` lies in `𝔨(y₀) ∩ 𝔭(y) = 0`, and points that commute are equal.
  have commute : u = 0 :=
    D.eq_zero_of_lie_eq_zero_of_mem_tangent D.base_mem (mem_periodPoints hy) compact lie_mem_tangent
  have eq : p = y := eq_of_lie_eq_lie hp hy hy (commute.trans (lie_self y).symm)
  rwa [eq]

end HermitianDatum

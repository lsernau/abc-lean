import Lib.Lie.Lattice.Basic
import Lib.Theta.SiegelSpace.Reduction
import Lib.Hermitian.Slice.Direction

/-!
# Images of Mumford–Tate algebras and weakly special subdomains

This file describes how rational morphisms of hermitian data act on subalgebras and subdomains. A
datum `D` is a Lie algebra `𝔤` over `ℤ` with a hermitian symmetric domain in `𝔤_ℝ`; a morphism is
a Lie homomorphism that maps domain into domain. For a rational subalgebra `U` normalised by a point
`y`, the slice of `U` through `y` is the weakly special subdomain cut out by `y + U ⊗ ℝ`.

A rational morphism maps the Mumford–Tate algebra of a point onto that of its image
(`mumfordTateAlgebra_mulVec`), and slices onto slices, as these are orbits of inner automorphisms
(`IsMorphism.image_slice`). Reduction theory and the study of slices use these facts.

Reference: Viviani, A tour on Hermitian symmetric manifolds, 2013, Rem. 2.17; Milne, Introduction to
Shimura varieties, 2017, Def. 5.15.
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {x y : Fin n → ℝ}

/-! ### Morphisms -/

section Morphism

variable {n' : ℕ} {D' : HermitianDatum n'} {α : Matrix (Fin n') (Fin n) ℚ}

/-- Let `α` preserve brackets on a rational subalgebra `U`, and let `y` lie in the real span of `U`.
Then `α` maps the Mumford–Tate algebra of `y` into that of `α y`. -/
theorem mumfordTateAlgebra_le_comap_of_mem (hU : U.IsSubalgebra) (mem : y ∈ U.realSpan)
    (hom : ∀ a ∈ U, ∀ b ∈ U, α *ᵥ ⁅a, b⁆ = ⁅α *ᵥ a, α *ᵥ b⁆) :
    D.mumfordTateAlgebra y ≤ (D'.mumfordTateAlgebra (α.map (↑) *ᵥ y)).comap α.mulVecLin := by
  let V := U ⊓ (D'.mumfordTateAlgebra (α.map (↑) *ᵥ y)).comap α.mulVecLin
  have subalgebra : V.IsSubalgebra := fun a ha b hb ↦
    ⟨hU a ha.1 b hb.1,
      by simpa [← hom a ha.1 b hb.1] using isSubalgebra_mumfordTateAlgebra _ ha.2 _ hb.2⟩
  refine (mumfordTateAlgebra_le subalgebra ?_).trans inf_le_right
  exact Submodule.piBaseChange_inf.ge
    ⟨mem, Submodule.mem_piBaseChange_comap_iff.2 mem_realSpan_mumfordTateAlgebra⟩

/-- A rational homomorphism maps the Mumford–Tate algebra of a point onto that of its image. -/
theorem mumfordTateAlgebra_mulVec (hα : D.IsHom D'.toLieLattice α) (y : Fin n → ℝ) :
    D'.mumfordTateAlgebra (α.map (↑) *ᵥ y) = (D.mumfordTateAlgebra y).map α.mulVecLin := by
  refine le_antisymm
    (mumfordTateAlgebra_le (hα.isSubalgebra_map isSubalgebra_mumfordTateAlgebra) ?_)
    (Submodule.map_le_iff_le_comap.2 <|
      mumfordTateAlgebra_le_comap_of_mem Submodule.isSubalgebra_top
      (by simp) fun a _ b _ ↦ hα.mulVec_lie a b)
  rw [Submodule.realSpan_map]
  exact Submodule.mem_map_of_mem mem_realSpan_mumfordTateAlgebra

namespace IsMorphism

variable (hα : D.IsMorphism D' (α.map (↑)))
include hα

/-- A rational morphism is a homomorphism of the rational Lie algebras. -/
theorem isHom_rat : D.IsHom D'.toLieLattice α :=
  .of_map (f := Rat.castHom ℝ) hα.isHom Rat.cast_injective

/-- A rational morphism `α` maps a subalgebra normalised by `y` onto a subalgebra normalised by
`α y`. -/
theorem isNormalisedSubalgebra_map (hU : D.IsNormalisedSubalgebra U y) :
    D'.IsNormalisedSubalgebra (U.map α.mulVecLin) (α.map (↑) *ᵥ y) where
  mem := hα.mapsTo hU.mem
  isSubalgebra := hα.isHom_rat.isSubalgebra_map hU.isSubalgebra
  ad_mem := by
    rw [Submodule.realSpan_map]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⁅y, x⁆, hU.ad_mem x hx, hα.isHom.mulVec_lie y x⟩

/-- If `y` normalises the subalgebra `U`, a morphism `α` maps the slice of `U` through `y` onto the
slice of `α U` through `α y`. -/
theorem image_slice (hU : D.IsNormalisedSubalgebra U y) :
    (α.map ((↑) : ℚ → ℝ)).mulVec '' D.slice U y =
      D'.slice (U.map α.mulVecLin) (α.map (↑) *ᵥ y) := by
  apply subset_antisymm
  · rintro _ ⟨x, ⟨hx, sub_mem⟩, rfl⟩
    exact ⟨hα.mapsTo hx, (U.realSpan_map α).ge ⟨x - y, sub_mem, map_sub _ x y⟩⟩
  · intro x' hx'
    obtain ⟨b, ⟨hb, -⟩, rfl⟩ :=
      (hα.isNormalisedSubalgebra_map hU).mem_slice_iff_exists_innerAut.mp hx'
    obtain ⟨Z, hZ, rfl⟩ := (U.realSpan_map α).le hb
    exact ⟨_, hU.innerAut_mulVec_mem_slice hZ, hα.isHom.mulVec_innerAut_mulVec Z y⟩

end IsMorphism

/-- A morphism takes the direction of a slice to that of the image. -/
theorem IsSliceDirection.map (hU : D.IsSliceDirection U y) (hα : D.IsMorphism D' (α.map (↑))) :
    D'.IsSliceDirection (U.map α.mulVecLin) (α.map (↑) *ᵥ y) :=
  ⟨hα.isNormalisedSubalgebra_map hU.1, by
    rw [← hα.image_slice hU.1, rationalDirection_image, hU.rationalDirection_eq]⟩

end Morphism

/-! ### Integral automorphisms -/

section Aut

variable {γ : GL (Fin n) ℤ}

theorem isUnit_map_intCast (γ : GL (Fin n) ℤ) (R : Type*) [Ring R] :
    IsUnit (γ.1.map ((↑) : ℤ → R)) :=
  γ.isUnit.map (Int.castRingHom R).mapMatrix

/-- An integral automorphism that preserves the domain is a rational morphism. -/
theorem isMorphism_of_mem_aut (hγ : γ ∈ D.aut) :
    D.IsMorphism D ((γ.1.map ((↑) : ℤ → ℚ)).map (↑)) :=
  IsRealAut.toIsMorphism (by rwa [map_intCast_map_ratCast, ← mem_aut_iff])

theorem finrank_smul : Module.finrank ℚ ↥(γ • U) = Module.finrank ℚ U :=
  (DistribMulAction.toLinearEquiv ℚ _ γ).finrank_map_eq U

/-- The vector `γ x` lies in the real span of `γ U` if and only if `x` lies in that of `U`. -/
theorem smul_mem_realSpan_smul_iff : γ • x ∈ (γ • U).realSpan ↔ x ∈ U.realSpan := by
  simp only [int_smul_eq_map, Submodule.realSpan_map, Submodule.mem_map, mulVecLin_apply,
    map_intCast_map_ratCast, ← int_smul_def, smul_left_cancel_iff, exists_eq_right]

/-- If `y` normalises the subalgebra `U` and `γ` is an integral automorphism of the datum, then
`γ y` normalises the subalgebra `γ U`. -/
theorem IsNormalisedSubalgebra.smul (hU : D.IsNormalisedSubalgebra U y) (γ : D.aut) :
    D.IsNormalisedSubalgebra (γ • U) (γ • y) := by
  simpa only [map_intCast_map_ratCast] using!
    (isMorphism_of_mem_aut γ.2).isNormalisedSubalgebra_map hU

/-- An integral automorphism `γ` of the datum maps the slice of `U` through `y` onto the slice of
`γ U` through `γ y`. -/
theorem slice_smul (γ : D.aut) : D.slice (γ • U) (γ • y) = γ • D.slice U y := by
  ext x
  obtain ⟨x, rfl⟩ : ∃ z, γ • z = x := MulAction.surjective γ x
  rw [Set.smul_mem_smul_set_iff]
  exact and_congr (act_mem_domain_iff γ) (by rw [← smul_sub]; exact smul_mem_realSpan_smul_iff)

/-- An integral automorphism `γ` of the datum maps the Mumford–Tate algebra of `y` onto that of
`γ y`. -/
theorem mumfordTateAlgebra_act (γ : D.aut) :
    D.mumfordTateAlgebra (γ • y) = γ • D.mumfordTateAlgebra y := by
  simpa only [map_intCast_map_ratCast] using!
    mumfordTateAlgebra_mulVec (isEndomorphism_of_mem_aut γ.2 ℚ) y

end Aut

end HermitianDatum

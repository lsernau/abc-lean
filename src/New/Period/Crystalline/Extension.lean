import Lib.Chevalley.Building.PadicGroup
import Lib.Chevalley.Hodge.StructureGroup
import New.Period.Crystalline.Slope

/-!
# Extension of linear maps of the tangent space to the Levi subgroup

This file recognises the linear maps of `𝔤₋₁ ⊗ ℚ_p` that come from automorphisms of a graded Lie
algebra by their effect on lattices. Let `𝔤 = 𝔤₋₁ + 𝔤₀ + 𝔤₁` be a split semisimple Lie algebra over
`ℤ`, graded by a minuscule cocharacter `μ` (`MinusculeChevalleyLattice`) that vanishes on no simple
factor; `𝔤₋₁` is the tangent space of the flag variety of `μ`. Let `p` exceed an explicit bound
that depends on `𝔤` (`IsLargeCharacteristic`), let `M` be the Levi subgroup, of the automorphisms
that preserve the grading, and put `Λ = 𝔤₋₁ ⊗ ℤ_p`. The *tangent block* of a matrix is its block on
`𝔤₋₁`.

Main result (`exists_mem_levi_tangentBlock_eq`): a linear map `a` of `𝔤₋₁ ⊗ ℚ_p` that takes each
lattice `m Λ`, `m ∈ M(ℚ_p)`, onto some `m' Λ` is the restriction of an element of `M(ℚ_p)`. By
duality `a` extends to a graded isometry `A` of the Killing form, which again matches lattices in
the *odd part* `𝔤₋₁ + 𝔤₁`. The growth of denominators along the lattices `ν(t) Λ` of a cocharacter
`ν` shows that `A` conjugates `ad ν`, on the odd part, to some `ad z` (`Crystalline.Slope`). So `A`
normalises the action of `𝔤₀`, and such a map agrees on `𝔤₋₁` with an element of `M`
(`exists_mem_levi_of_normalizes`). Read by `Crystalline.Correspondence`.
-/

open Matrix LieLattice ChevalleyLattice

noncomputable section

variable {n d p : ℕ} [Fact p.Prime]

local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

namespace MinusculeChevalleyLattice

variable {H : MinusculeChevalleyLattice n d}

local notation "μ" => coweight (toChevalleyLattice H) _ (MinusculeChevalleyLattice.μ H)
local notation "𝐌" => levi H.toChevalleyLattice ℚ_[p] (MinusculeChevalleyLattice.μ H)
local notation "D" => ad (toLieLattice (toChevalleyLattice H)) ℚ_[p] μ

/-- For `x₁`, `x₂` in the Levi subgroup and any invertible `A`, the block on `𝔤₋₁` of `x₂⁻¹ A x₁` is
the product of the blocks of `x₂⁻¹`, `A` and `x₁`. -/
theorem tangentBlock_conj {x} (graded : x ∈ (𝐌).prod 𝐌) (A) : H.tangentBlock (x.2⁻¹ * A * x.1).1 =
    H.tangentBlock x.2⁻¹.1 * H.tangentBlock A.1 * H.tangentBlock x.1.1 := by
  rw [Units.val_mul, tangentBlock_mul_right (levi_le_parabolic_neg graded.1), Units.val_mul,
    tangentBlock_mul_left (levi_le_parabolic (inv_mem graded.2)).2]

variable (good : H.IsLargeCharacteristic ℤ_[p]) (noncompact : H.compactPart ℚ_[p] H.μ = ⊥)
include good noncompact

/-- Let `p` be large and let `μ` vanish on no simple factor. An element of `M(ℚ_p)` whose block on
`𝔤₋₁` lies in `GL_d(ℤ_p)` lies in `G(ℤ_p)`, the group of the automorphisms over `ℤ_p` that preserve
the conjugacy class of `μ`. -/
theorem mem_padicIntegralGroup_of_tangentBlock {g} (hg : g ∈ 𝐌)
    {u : GL (Fin d) ℤ_[p]} (block : H.tangentBlock g.1 = u.1.map ι) :
    g ∈ H.padicIntegralGroup p := by
  -- The integral vectors with an integral image under `g` form a subalgebra `M`. It contains the
  -- odd part, so it is everything.
  obtain ⟨Y, hY⟩ := exists_map_eq_mul_ad good ι (levi_le_gradedIsometryGroup hg) block
  let coe := (Algebra.linearMap ℤ_[p] ℚ_[p]).compLeft (Fin n)
  let M := coe.range.comap (g.1.mulVecLin.restrictScalars ℤ_[p] ∘ₗ coe)
  have mem_iff {x} : x ∈ M ↔ ∃ y, ι ∘ y = g.1 *ᵥ ι ∘ x := Iff.rfl
  have subalgebra : M.IsSubalgebra := fun x hx x' hx' ↦ by
    obtain ⟨⟨y, hy⟩, y', hy'⟩ := And.intro (mem_iff.1 hx) (mem_iff.1 hx')
    exact mem_iff.2 ⟨⁅y, y'⁆, by simp only [comp_lie, hg.1.mulVec_lie, hy, hy']⟩
  have all : M = ⊤ := eq_top_of_coweight_lie_mem good noncompact subalgebra fun x ↦
    mem_iff.2 ⟨Y *ᵥ x, by simp [RingHom.comp_mulVec, hY, comp_lie, comp_coweight, ← mulVec_mulVec]⟩
  obtain ⟨b, hb⟩ := exists_map_eq_of_mulVec_comp ι fun x ↦ mem_iff.1 (all.ge trivial)
  exact (good.mem_padicIntegralGroup_iff (gradedAut_le_classStabilizer hg)).2 fun i j ↦
    ⟨b i j, congr($hb i j)⟩

omit good in
/-- Let `μ` vanish on no simple factor (`noncompact`); here `p` is any prime. Let the image of the
matrix `B` over `ℚ_p` contain the odd part `𝔤₋₁ + 𝔤₁ = [μ, 𝔤]`. Suppose that for each `m ∈ M(ℚ_p)`
there is an automorphism `g` of `𝔤 ⊗ ℚ_p` such that the matrix `g B m` has entries in `ℤ_p`. Then
for each `w ∈ 𝔤₀ ⊗ ℚ_p` there is a `z ∈ 𝔤 ⊗ ℚ_p` with `ad z ∘ B = B ∘ ad w`. -/
theorem exists_ad_mul_eq_mul_ad {B : Matrix _ _ ℚ_[p]} (odd : ∀ x, ∃ y, B *ᵥ y = ⁅μ, x⁆)
    (integral : ∀ m ∈ 𝐌, ∃ g ∈ H.autGroup ℚ_[p], ∃ Y : Matrix _ _ ℤ_[p],
      Y.map ι = g.1 * B * m.1) (w) (hw : ⁅μ, w⁆ = 0) : ∃ z, H.ad _ z * B = B * H.ad _ w := by
  -- The `w` for which there is such a `z` form a subspace `N`. So it suffices to treat the
  -- conjugates `u ν` of the coweights, which span `𝔤₀`.
  have large : H.IsLargeCharacteristic ℚ_[p] := H.isLargeCharacteristic_of_charZero
  let N := (LinearMap.mulRight ℚ_[p] B ∘ₗ H.ad _).range.comap (.mulLeft _ B ∘ₗ H.ad _)
  have even : w ∈ H.weightSpace _ (AddSubgroup.perp H.μ) := coweight_lie_eq_zero_iff.1 hw
  refine large.weightSpace_le_of_mulVec_coweight_mem (V := N) (fun u ⟨_, hu⟩ ν ↦ ?_) even
  change ∃ z, H.ad _ z * B = B * H.ad _ (u.1 *ᵥ H.coweight _ ν)
  -- Let `g t` make `X ν(t)` integral, for `X = B u`. Then the columns of `X` have their degrees
  -- as slopes (`HasSlope`) along `g`.
  choose g hg Y hY using fun t ↦ integral (u * H.cocharacter ν t)
    (mul_mem hu cocharacter_mem_gradedAut)
  let X := B * u.1
  have column (i) : HasSlope g (H.degree ν i) (X.col i) := fun t ↦ by
    have scaled : (Y t).map ι = (g t).1 * X * diagonal (t.1 ^ H.degree ν ·) := by
      simp [hY, X, mul_assoc, val_cocharacter]
    exact ⟨(Y t).col i, funext fun r ↦ by
      simpa [← col_mul_eq_mulVec_col, mul_comm] using congr($scaled r i)⟩
  -- Their span `S` contains the image of `X`, so the odd part, which generates `𝔤`. So some `z`
  -- acts by the slopes.
  let S := Submodule.span ℚ_[p] {x | ∃ c, HasSlope g c x}
  have range : X.mulVecLin.range ≤ S := (range_mulVecLin X).trans_le
    (Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ ⟨_, column i⟩))
  have spans : S = ⊤ :=
    eq_top_of_coweight_lie_mem large noncompact (isSubalgebra_span_hasSlope hg) fun x ↦
      have ⟨y, eq⟩ := odd x
      range ⟨u⁻¹.1 *ᵥ y, by simp [X, ← eq]⟩
  obtain ⟨z, hz : ∀ c x, HasSlope g c x → ⁅z, x⁆ = (c : ℚ_[p]) • x⟩ :=
    exists_lie_eq_smul_of_hasSlope hg large.isUnit_killing spans
  have eigen : H.ad _ z * X = X * H.ad _ (H.coweight _ ν) := Matrix.ext fun r i ↦ by
    simpa [← ad_mulVec, ad_coweight, mul_comm] using! congrFun (hz _ _ (column i)) r
  -- As `u (ad ν) = ad (u ν) u`, the factor `u` cancels on the right.
  refine ⟨z, u.mul_left_inj.1 ?_⟩
  simpa only [X, mul_assoc, hu.1 _] using eigen

/-- **Extension from the tangent space.** Let `p` be large and let `μ` vanish on no simple factor.
Put `Λ = 𝔤₋₁ ⊗ ℤ_p`, and let `a` be a linear map of `𝔤₋₁ ⊗ ℚ_p`. For each `m` in the Levi subgroup
`M(ℚ_p)` let there be `x₁, x₂ ∈ M(ℚ_p)` such that `x₁⁻¹ m` is integral, so `m Λ = x₁ Λ`, and `a`
takes `x₁ Λ` onto `x₂ Λ`. Then `a` is the restriction to `𝔤₋₁` of an element of `M(ℚ_p)`. -/
theorem exists_mem_levi_tangentBlock_eq {a : Matrix (Fin d) (Fin d) ℚ_[p]}
    (maps : ∀ m ∈ 𝐌, ∃ x ∈ (𝐌).prod 𝐌, x.1⁻¹ * m ∈ H.padicIntegralGroup p ∧
      ∃ u : GL (Fin d) ℤ_[p], H.tangentBlock x.2⁻¹.1 * a * H.tangentBlock x.1.1 = u.1.map ι) :
    ∃ g ∈ 𝐌, H.tangentBlock g.1 = a := by
  -- The map `a` is invertible, so it extends to a graded isometry `A`.
  obtain ⟨_, -, -, u, eq⟩ := maps 1 (one_mem _)
  have unit : IsUnit (u.1.map ι) := u.rationalize.isUnit
  rw [← eq] at unit
  obtain ⟨A, hA, rfl⟩ :=
    H.exists_mem_gradedIsometryGroup (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left unit))
  -- It suffices that `A` normalises the action of `𝔤₀` on the odd part, the image of `D A = A D`.
  have odd (x) : (A.1 * D) *ᵥ A⁻¹.1 *ᵥ x = ⁅μ, x⁆ := by simp [← hA.1.eq]
  refine exists_mem_levi_of_normalizes noncompact hA <|
    exists_ad_mul_eq_mul_ad noncompact (fun x ↦ ⟨_, odd x⟩) fun m hm ↦ ?_
  -- The graded isometry `x₂⁻¹ A x₁` maps `Λ` onto itself, so `x₂⁻¹ A x₁ D = x₂⁻¹ A D x₁` is
  -- integral. Multiply by the integral matrix `k = x₁⁻¹ m`.
  obtain ⟨x, hx, ⟨k, -, hk⟩, u, block⟩ := maps m hm
  have graded : x.2⁻¹ * A * x.1 ∈ H.gradedIsometryGroup ℚ_[p] := mul_mem
    (mul_mem (levi_le_gradedIsometryGroup (inv_mem hx.2)) hA) (levi_le_gradedIsometryGroup hx.1)
  obtain ⟨Y, hY⟩ := exists_map_eq_mul_ad good ι graded ((tangentBlock_conj hx A).trans block)
  replace hk : k.1.map ι = (x.1⁻¹ * m).1 := congr(($hk).1)
  exact ⟨x.2⁻¹, (inv_mem hx).2.1, Y * k, by
    simp [hY, hk, mul_assoc, ← (levi_le_gradedIsometryGroup hx.1).1.left_comm]⟩

end MinusculeChevalleyLattice

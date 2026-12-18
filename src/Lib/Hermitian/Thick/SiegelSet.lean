import Lib.Hermitian.Thick.Cusp
import Lib.Hermitian.Adele.Denominator
import Lib.Khovanskii.BoxPrinciple

/-!
# Effective bounds for Siegel sets

This file makes two finiteness theorems of reduction theory effective. Here `D` is a semisimple Lie
algebra `𝔤` on `ℤⁿ` with a hermitian symmetric domain. A point with Cartan involution `θ` has the
positive definite *Hodge form* `-B(x, θ x)`, where `B` is the Killing form. The *Siegel set* of a
basis `P` of `ℤⁿ` consists of the points whose Hodge form is weakly reduced in `P` up to a given
constant (`siegelSet`); it is like a union of classical Siegel sets. *Small* means at most a term of
a fixed fast growing sequence (`GrowthScale`).

Let the rank satisfy `3 ^ n ≤ σ.dim s` on the scale `σ`. If the Killing discriminant and the index
of an arithmetic group are small, a small number of Siegel sets meet all its orbits
(`exists_finset_mul_mem_of_mem_siegelSet`), because the structure constants in a reduced basis are
small (`exists_isMorphism_sizeIn_of_mem_siegelSet`). Let a rational automorphism `β`, with `N β` and
`N β⁻¹` integral, map a point of one Siegel set to a point of another, both with small constant.
Then in the two bases the entries of `N β` are at most a small multiple of `N²`
(`IsHecke.exists_abs_num_le_of_mem_siegelSet`), by Siegel's bound for the adjoint of an integral
matrix. The results are used in `Lib.Hermitian.Slice.Commutant`,
`Lib.Hermitian.ArithmeticGroup.Representative`, `New.Period.Translates.SliceIsogeny.SliceCount`,
`New.Period.Translates.SliceIsogeny.Main` and `New.Shimura.ZilberPink.Counting.TameOnSiegelSet`.
-/

open Matrix Set

namespace HermitianDatum

variable {n s N : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {x y : Fin n → ℝ}
  {P P' : GL (Fin n) ℤ}

/-- **Change of basis.** Let the Siegel set of the basis `P` with constant `σ (s + 5)` be nonempty,
and let the rank and the Killing discriminant be small at level `s` (`DiscrLE`). Written in that
basis, the Lie algebra has small structure constants and its domain has a small point. That is, the
invertible matrix `P` is a morphism to `D` from a hermitian datum `D'` with structure constants
(`SizeIn`) and base point at most `σ (s + 73)`. -/
theorem exists_isMorphism_sizeIn_of_mem_siegelSet (disc : D.DiscrLE σ s)
    (hy : y ∈ D.siegelSet P (σ (s + 5))) :
    ∃ D' : HermitianDatum n, D'.IsMorphism D (P.1.map (↑)) ∧
      D'.SizeIn σ (s + 73) ∧ ‖D'.base‖ ≤ σ (s + 73) := by
  -- Move `y` back from the cusp to a point `c.x` where `P` is orthonormal up to a small factor for
  -- the Hodge form. So the Lie lattice `L`, which is `D` in the basis `P`, has small constants.
  have dim : n ≤ σ.dim s := disc.dim_le
  obtain ⟨c, short⟩ := exists_cuspPosition disc hy.1
  replace short : D.IsShortBasis P c.x (σ (s + 71)) := short P (siegelSet_mono (by small) hy)
  obtain ⟨L, hom : L.IsHom D.toLieLattice P.1, size : L.SizeLE (σ (s + 73))⟩ :=
    short.exists_isHom_structureConstants_le (by small)
  -- Take `P⁻¹ c.x` as base point. Then `P` maps it into the domain of `D`, so is a morphism.
  have inverse := (hom.of_mul_eq_one P.mul_inv).map (Int.castRingHom ℝ)
  have period : P⁻¹ • c.x ∈ L.periodPoints :=
    inverse.mulVec_mem_periodPoints (mem_periodPoints short.mem) (isUnit_map_intCast ..)
  let D' : HermitianDatum n := ⟨L, P⁻¹ • c.x, period⟩
  have base : P • D'.base ∈ D.domain := by simpa [D'] using short.mem
  have hP : D'.IsMorphism D (P.1.map (↑)) :=
    (hom.map (Int.castRingHom ℝ)).isMorphism base_mem_domain base
  -- The base point is small, as `c.x` has a small norm for its own Hodge form.
  have norm_le : ‖D'.base‖ ≤ σ (s + 71) := short.norm_act_inv_self_le (by small)
  exact ⟨D', hP, ⟨size, by small⟩, norm_le.trans (by small)⟩

/-- **An effective Siegel property.** Let `n ≤ σ.dim s`, and let `x` and `y` lie in the Siegel sets
of the bases `P'` and `P` with constant `σ s`. Let `β` be a rational automorphism with `N β` and
`N β⁻¹` integral and `y = β x`. Then the entries of `N P⁻¹ β P'` are integers of absolute value at
most `σ (s + 5) N²`. -/
theorem IsHecke.exists_abs_num_le_of_mem_siegelSet (dim_le : n ≤ σ.dim s)
    (hx : x ∈ D.siegelSet P' (σ s)) (hy : y ∈ D.siegelSet P (σ s)) {β : GL (Fin n) ℚ}
    (hβ : D.IsHecke N β) (eq : β • x = y) :
    ∃ A : Matrix _ _ ℤ, A.map (↑) = (N : ℚ) • (P.toRat⁻¹ * β * P'.toRat).1 ∧
      ∀ i j, (A i j).natAbs ≤ σ (s + 5) * N ^ 2 := by
  -- As `β` is an isometry, the adjoint of `N β` is the integral matrix `N β⁻¹`.
  obtain ⟨A, hA⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hβ.den_dvd
  obtain ⟨A', hA'⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hβ.inv.den_dvd
  refine ⟨P⁻¹.1 * A * P'.1, by simp [map_mul_intCast, hA, ← map_inv, -coe_units_inv], ?_⟩
  let g := GeneralLinearGroup.map (Rat.castHom ℝ) β
  have A_eq : A.map (↑) = (N : ℝ) • g.1 := map_intCast_eq_smul_map hA
  have A'_eq : A'.map (↑) = (N : ℝ) • g⁻¹.1 := map_intCast_eq_smul_map hA'
  have isometry : g.1ᵀ * D.hodgeForm y * g.1 = D.hodgeForm x :=
    eq ▸ hβ.mem.isHom.transpose_mul_hodgeForm_mul g.isUnit
  have adjoint : (A.map (↑))ᵀ * D.hodgeForm y = D.hodgeForm x * A'.map (↑) := by
    simp [A_eq, A'_eq, ← isometry, -coe_units_inv]
  have trace_eq : trace (R := ℝ) (A.map (↑) * A'.map (↑)) = N ^ 2 * n := by
    simp [A_eq, A'_eq, sq, mul_assoc, -coe_units_inv]
  -- In reduced bases, a matrix with an integral adjoint of bounded norm has bounded entries.
  intro i j
  grw [Int.natAbs_le_iff_abs_cast_le, Nat.cast_mul, Nat.cast_pow,
    abs_le_of_adjoint dim_le hy hx adjoint trace_eq.le,
    ← show (σ s * n * σ (s + 4) : ℝ) ≤ σ (s + 5) by small]
  exact le_of_eq (by ring)

/-- **Few Siegel sets suffice.** On a growth scale `σ`, whose companion `σ.dim` bounds exponents,
let `3 ^ n ≤ σ.dim s`. Let `σ s` bound the Killing discriminant and the index of the arithmetic
group `Γ` in the group of integral automorphisms of the domain. Take the constant `σ (s + 5)`, for
which the Siegel sets cover the domain. There is a set of at most `σ (s + 80)` bases that holds a
`Γ`-translate of each basis with a nonempty Siegel set. So their Siegel sets meet every orbit of
`Γ`. -/
theorem exists_finset_mul_mem_of_mem_siegelSet {Γ : Subgroup D.aut} [Γ.FiniteIndex]
    (hΓ : Γ.index ≤ σ s) (disc : D.DiscrLE σ s) :
    ∃ T : Finset _, T.card ≤ σ (s + 80) ∧
      ∀ P, ∀ x ∈ D.siegelSet P (σ (s + 5)), ∃ γ ∈ Γ, γ * P ∈ T := by
  -- These bases have small structure constants, so fall into few classes.
  let A := {P | (D.siegelSet P (σ (s + 5))).Nonempty}
  have constants (P) (hP : P ∈ A) :
      ∃ L : LieLattice n, L.IsHom D.toLieLattice P.1 ∧ L.SizeLE (σ (s + 73)) := by
    obtain ⟨D', morphism, size, -⟩ := exists_isMorphism_sizeIn_of_mem_siegelSet disc hP.some_mem
    exact ⟨_, morphism.isHom_int, size.toSizeLE⟩
  obtain ⟨T, -, card_le : T.card ≤ σ (s + 79) * Γ.index * 1, classes⟩ :=
    exists_finset_small_bases (Int.castRingHom ℝ) (by small [disc.dim_le]) (fun _ ↦ mem_aut_iff) Γ
      constants fun _ _ ↦ Finset.mem_singleton_self ()
  refine ⟨T, card_le.trans (by simpa using by small), fun P x hx ↦ ?_⟩
  obtain ⟨_, mem, γ, hγ, rfl, -⟩ := classes P ⟨x, hx⟩
  exact ⟨γ, hγ, mem⟩

end HermitianDatum


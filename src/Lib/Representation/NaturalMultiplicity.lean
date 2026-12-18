import Lib.Representation.Character

/-!
# Class functions with natural multiplicities

This file studies class functions `θ` on a finite group `G` whose means against all characters
(`Representation.multiplicity`) are natural numbers (`HasNatMultiplicities`).

Such a function is positive definite, which means that the matrix `θ (σ τ⁻¹)` is positive
semidefinite (`HasNatMultiplicities.isPosDefFun`): each eigenspace of the matrix is a
representation, and the eigenvalue is a positive multiple of the mean against its character. The
mean against a permutation character does not grow under passing to a quotient set
(`HasNatMultiplicities.exists_multiplicity_eq_add`), as the difference is the character of the
kernel (`Representation.IntertwiningMap.character_eq_add`). Both facts are applied to Artin
L-functions in `New.Zeta.Artin.Positivity`.
-/

open Finset Matrix Module
open scoped BigOperators ComplexConjugate ComplexOrder

variable {G : Type*} [Group G]

/-- A complex function `θ` on a group is positive definite if the matrix with the entries
`θ (σ τ⁻¹)` is positive semidefinite. The characters of a finite group are examples. -/
def IsPosDefFun (θ : G → ℂ) : Prop := (Matrix.of fun σ τ => θ (σ * τ⁻¹)).PosSemidef

/-- A class function `θ` on a finite group has *natural multiplicities* if its means against all
characters are natural numbers. By the orthogonality relations these functions are the
characters. -/
structure HasNatMultiplicities {G : Type} [Group G] [Fintype G] (θ : G → ℂ) : Prop where
  /-- The function is constant on conjugacy classes. -/
  isClassFun : IsClassFun θ
  /-- Its mean against each character is a natural number. -/
  natural {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : Representation ℂ G V) : ∃ n : ℕ, π.multiplicity θ = n

/-- **Characters are additive.** If `F` is a surjective map of representations from `ρ` to `π`, the
character of `ρ` is the sum of the characters of `π` and of the kernel of `F`. -/
theorem Representation.IntertwiningMap.character_eq_add {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W} (F : ρ.IntertwiningMap π)
    (onto : Function.Surjective F) (g : G) :
    ρ.character g = π.character g + F.ker.toRepresentation.character g := by
  -- For a section `S` of `F`, the map `A = S π(g) F` has the trace of `π(g)`. The map `ρ(g) - A`
  -- has its values in the kernel, on which it is `ρ(g)`.
  obtain ⟨S, section_eq⟩ :=
    F.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  let A := S ∘ₗ π g ∘ₗ F.toLinearMap
  have quotient : A.trace ℂ _ = π.character g := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, section_eq]
    rfl
  have mem (v) : (ρ g - A) v ∈ F.ker.toSubmodule := by
    simpa [A, F.isIntertwining, sub_eq_zero] using congr($section_eq (π g (F v))).symm
  have kernel : (ρ g - A).restrict (fun v _ => mem v) = F.ker.toRepresentation g := by
    ext v : 2
    exact sub_eq_self.2 (by simp [A, show F v = 0 from v.2])
  rw [← quotient, character, character, ← kernel, LinearMap.trace_restrict_eq_of_forall_mem _ _ mem]
  simp

namespace HasNatMultiplicities

variable {G : Type} [Group G] [Fintype G] {θ : G → ℂ} (hθ : HasNatMultiplicities θ)
include hθ

open Representation in
/-- Let `f : X → Y` be a surjective map of finite `G`-sets. The mean of `θ` against the permutation
character of `X` exceeds that for `Y` by a natural number. -/
theorem exists_multiplicity_eq_add {X Y : Type} [Finite X] [Finite Y] [MulAction G X]
    [MulAction G Y] {f : X → Y} (onto : f.Surjective) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ n : ℕ, (ofMulAction ℂ G X).multiplicity θ = (ofMulAction ℂ G Y).multiplicity θ + n := by
  -- The difference of the characters is that of the kernel of `F : ℂ[X] → ℂ[Y]`.
  let F : (ofMulAction ℂ G X).IntertwiningMap (ofMulAction ℂ G Y) :=
    ⟨MonoidAlgebra.mapDomainLinearMap ℂ ℂ f, fun g => by ext; simp [hf]⟩
  have surjective : Function.Surjective F := MonoidAlgebra.coeffEquiv.symm.surjective.comp
    ((Finsupp.mapDomain_surjective onto).comp MonoidAlgebra.coeffEquiv.surjective)
  simpa [Representation.multiplicity, F.character_eq_add surjective, mul_add,
    expect_add_distrib] using hθ.natural F.ker.toRepresentation

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A class function with natural multiplicities is positive definite. -/
theorem isPosDefFun : IsPosDefFun θ := by
  -- The matrix `M φ` of any function `φ` acts as a combination of the translations `R g`.
  classical
  let M (φ : G → ℂ) : Matrix G G ℂ := .of fun σ τ => φ (σ * τ⁻¹)
  let R : Representation ℂ G (G → ℂ) := TannakaDuality.FiniteGroup.leftRegular
  have sum_eq (φ) : (M φ).toLin' = ∑ g, φ g • R g := LinearMap.ext fun f => funext fun σ => by
    simpa [M, R, mulVec, dotProduct] using
      Fintype.sum_equiv (.divLeft σ) (fun τ => φ (σ * τ⁻¹) * f τ) _ (by simp [div_eq_mul_inv])
  -- The matrix of the class function `θ` commutes with the translations, and so with its adjoint.
  -- Hence it is enough to look at its eigenvalues `μ`.
  have commute (g : G) : Commute (M θ).toLin' (R g) := by
    simp only [Commute, SemiconjBy, sum_eq, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm,
      ← map_mul]
    exact (Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ (by simp [hθ.isClassFun _])).symm
  have normal : IsStarNormal (M θ) := by
    have adjoint : star (M θ) = M fun g => conj (θ g⁻¹) := Matrix.ext (by simp [M])
    have : Commute (M θ).toLin' (star (M θ)).toLin' := by
      rw [adjoint, sum_eq fun g => conj (θ g⁻¹)]
      exact .sum_right _ _ _ fun g _ => (commute g).smul_right _
    exact ⟨.symm (.of_map toLinAlgEquiv'.injective this)⟩
  suffices ∀ μ ∈ spectrum ℂ (M θ), 0 ≤ μ by
    simpa [nonneg_iff_posSemidef] using! algebraMap_le_of_le_spectrum this normal
  -- An eigenspace `E` is a representation, and the trace of the matrix on it is a pairing.
  intro μ hμ
  let E : Subrepresentation R :=
    ⟨End.eigenspace (M θ).toLin' μ, fun g => End.mapsTo_genEigenspace_of_comm (commute g) μ 1⟩
  have ne_bot : E.toSubmodule ≠ ⊥ := End.HasEigenvalue.of_mem_spectrum (by simpa using hμ)
  have scalar : ∑ g, θ g • E.toRepresentation g = μ • 1 := by
    ext v : 2
    simpa [sum_eq] using! End.mem_eigenspace_iff.1 v.2
  have trace_eq : ∑ g, θ g * E.toRepresentation.character g = μ * finrank ℂ E.toSubmodule := by
    simpa using! congrArg (LinearMap.trace ℂ _) scalar
  obtain ⟨n, mean⟩ := hθ.natural E.toRepresentation
  calc (0 : ℂ) ≤ Fintype.card G * n / finrank ℂ E.toSubmodule := by positivity
    _ = μ := by simp [← mean, Representation.multiplicity, trace_eq, ne_bot]

end HasNatMultiplicities

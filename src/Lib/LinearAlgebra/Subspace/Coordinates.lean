import Mathlib

/-!
# Counting dimensions by coordinates over a larger field

This file bounds the dimension of a space over a field `k` by means of coordinates over an extension
`F` of `k`. Let `M` be a vector space over `F`, let `W ⊆ M` and `V ⊆ F` be subspaces over `k`, with
`V` of finite dimension, and let `b₁, …, bₙ ∈ M` be linearly independent over `F`. The combinations
`∑ cᵢ bᵢ` with all `cᵢ ∈ V` form a space of dimension `n · dim V` over `k`. So `dim W ≥ n · dim V`
if `W` has finite dimension and contains them (`LinearIndependent.card_mul_finrank_le`), and
`dim W ≤ n · dim V` if `b` is a basis and all coordinates of the elements of `W` lie in `V`
(`Module.Basis.finrank_le_card_mul`). Sections of divisors on finite covers are counted in this way
in `Lib.BDivisor.Volume`.
-/

open Module

variable {k F M ι : Type*} [Field k] [Field F] [Algebra k F] [AddCommGroup M] [Module k M]
  [Module F M] [IsScalarTower k F M] [Fintype ι] {V : Submodule k F} [FiniteDimensional k V]
  {W : Submodule k M}

/-- Let `b` be a family of `n` vectors that are linearly independent over an extension `F` of `k`,
and let `V ⊆ F` have finite dimension over `k`. A space `W` of finite dimension over `k` that
contains all `c • b i` with `c ∈ V` has dimension at least `n · dim V`. -/
theorem LinearIndependent.card_mul_finrank_le {b : ι → M} (hb : LinearIndependent F b)
    [FiniteDimensional k W] (mem : ∀ c ∈ V, ∀ i, c • b i ∈ W) :
    Fintype.card ι * finrank k V ≤ finrank k W := by
  let φ : (ι → V) →ₗ[k] W :=
    ((Fintype.linearCombination F b).restrictScalars k ∘ₗ V.subtype.compLeft ι).codRestrict W
      fun c ↦ sum_mem fun i _ ↦ mem _ (c i).2 i
  have injective : Function.Injective φ := fun _ _ eq ↦ Subtype.val_injective.comp_left
    (hb.fintypeLinearCombination_injective (congrArg Subtype.val eq))
  simpa [finrank_pi_fintype] using φ.finrank_le_finrank_of_injective injective

/-- Let `b` be a basis of `n` vectors over an extension `F` of `k`, and let `V ⊆ F` have finite
dimension over `k`. A subspace `W` over `k` whose elements have all their coordinates in `V` has
dimension at most `n · dim V`. -/
theorem Module.Basis.finrank_le_card_mul (b : Basis ι F M)
    (mem : ∀ a ∈ W, ∀ i, b.repr a i ∈ V) :
    finrank k W ≤ Fintype.card ι * finrank k V := by
  let φ : W →ₗ[k] ι → V :=
    .pi fun i ↦ ((b.coord i).restrictScalars k ∘ₗ W.subtype).codRestrict V fun a ↦ mem a a.2 i
  have injective : Function.Injective φ := fun _ _ eq ↦
    Subtype.ext (b.ext_elem fun i ↦ congr(($eq i).1))
  simpa [finrank_pi_fintype] using φ.finrank_le_finrank_of_injective injective

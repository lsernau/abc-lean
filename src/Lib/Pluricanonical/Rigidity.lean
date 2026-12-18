import Lib.Birational.Adjunction
import Lib.Birational.BaseChange

/-!
# Rigidity of pluricanonical maps

This file shows that the pluricanonical map of a variety cannot move in a family. Let `X`, `Y` and
`B` be varieties in characteristic zero, with function fields `R / k`, `M / W` and `F / W`, where
`W / k` is finitely generated, and let `L ⊇ F, M` be the function field of a component of `B × Y`.
Let a rational map `B × Y → X` be dominant and generically finite on the generic fibre over `B`.
Then every ratio of regular `m`-canonical forms of `X` is algebraic over the function field of `Y`
(`IsFieldBaseChange.isAlgebraic_div_of_mem_pluriforms`).

Written in coordinates of `Y`, a form of `X` has a coefficient with no pole on the generic fibre
over `Y`, so the coefficient is constant along `B`. The result is used in
`Lib.Pluricanonical.FibrePower.Invariants` to recover a generic point, up to finitely many choices,
from projective invariants.

Reference: Matsumura, On algebraic groups of birational transformations, 1963; Kobayashi–Ochiai and
Maehara, 1983, as quoted in Abramovich, alg-geom/9604024, proof of Lemma 3.2.
-/

namespace FunctionField

open Set IntermediateField

variable {k R L : Type} [Field k] [CharZero k] [Field R] [Field L] [Algebra k R] [Algebra k L]
  {W : IntermediateField k L} {F M : IntermediateField W L} {n m : ℕ} {y : Fin n → R}

/-- **Rigidity**: pluricanonical maps do not move in a family. Let `W ⊆ F` and `W ⊆ M` be subfields
of a finitely generated extension `L / k` such that `L / F` is a base change of `M / W`, and let
`ι : R → L` send a transcendence basis of `R / k` to one of `L / F`; so `ι` is a family, with
parameters in `F`, of generically finite maps from the variety of `M` to that of `R`. Then the image
of any ratio of regular `m`-canonical forms of `R` is algebraic over `M`. -/
theorem IsFieldBaseChange.isAlgebraic_div_of_mem_pluriforms
    (hM : IsFieldBaseChange F M.val) (fg : Algebra.EssFiniteType k L)
    (hy : IsTranscendenceBasis k y) {ι : R →ₐ[k] L} (basis : IsTranscendenceBasis F (ι ∘ y))
    {f g : R} (hf : f ∈ pluriforms k y m) (hg : g ∈ pluriforms k y m) :
    IsAlgebraic M (ι (f / g)) := by
  -- The Jacobian `J` converts the forms to coordinates `x` of `M`, with fields `Δ = ∂/∂x`.
  have : CharZero L := Algebra.charZero_of_charZero k L
  have fgW : Algebra.EssFiniteType W L := fg.tower_top
  obtain ⟨x, hx⟩ : ∃ x : Fin n → M, IsTranscendenceBasis W x :=
    exists_isTranscendenceBasis_of_trdeg_eq (by simp [← hM.trdeg_eq, basis.trdeg_eq_fintypeCard])
  have image := hM.isTranscendenceBasis hx
  let Δ := partials F (M.val ∘ x)
  let J := jacobian Δ (ι ∘ y)
  have J_ne : J ≠ 0 := (image.jacobian_ne_zero_iff _).2 basis
  suffices ∀ f ∈ pluriforms k y m, IsAlgebraic M (ι f * J ^ m) by
    rw [map_div₀, ← mul_div_mul_right _ _ (pow_ne_zero m J_ne), div_eq_mul_inv]
    exact (this f hf).mul (this g hg).inv
  -- Suppose that this value has a pole at a valuation ring `U ⊇ M`. Generators `T` of `F / W` in
  -- `U` give the ring `B ⊆ U` of a model of `L / M`.
  refine fun f hf ↦ (isIntegral_iff_forall_mem_valuationSubring.2 fun U hU ↦ ?_).isAlgebraic
  by_contra pole
  have fgF : Algebra.EssFiniteType W F := fgW.tower_bot F
  obtain ⟨X, -⟩ := ProjectiveModel.exists_subset_coords (k := W) (K := F) finite_empty
  let T := X.coords ∩ U.comap (algebraMap F L)
  let B := Algebra.adjoin M (F.val '' T)
  have : Algebra.FiniteType M B := .adjoin_of_finite ((X.finite.inter_of_left _).image _)
  have generates : adjoin M (B : Set L) = ⊤ := eq_top_mono (adjoin.mono _ _ _ Algebra.subset_adjoin)
    ((adjoin_image_of_adjoin_eq_top F.val (X.adjoin_inter_eq_top _)).trans
      (adjoin_range_algebraMap_comm hM.adjoin_range))
  have subset : (B : Set L) ⊆ U := (adjoin_subset_iff hU).2 (image_subset_iff.2 inter_subset_right)
  -- So the value has a pole at a prime divisor `O` that the derivations of `B` preserve.
  obtain ⟨_, u, hu⟩ := exists_isTranscendenceBasis_fin (k := M) fgW.tower_top
  obtain ⟨O, hO : IsDivisorial M O, notMem : ι f * J ^ m ∉ O, -, preserves, -⟩ :=
    exists_isLocalCoordinates_notMem generates subset hu.trdeg_eq_fintypeCard pole
  -- The fields `Δ` kill `F` and preserve `M`. So they preserve `B`, hence `O`.
  have stable (l a) (ha : a ∈ B) : Δ l a ∈ B :=
    (Δ l).apply_mem_of_smul_mem ha (fun _ hb _ ↦ mul_mem hb)
      (forall_mem_image.2 fun c _ ↦ mem_of_eq_of_mem ((Δ l).map_algebraMap c) B.zero_mem)
      fun c ↦ mem_of_eq_of_mem (hx.partials_algHom image.1 l c) (B.algebraMap_mem _)
  -- But `O` is also a prime divisor over `k`, so the pull-back of the form has no pole there.
  have regular : ι f ∈ formsAt F ∅ O (ι ∘ y) m :=
    (hO.restrictScalars (k := k)).map_mem_formsAt hy (hf _) id
  exact notMem (regular Δ fun l ↦ isTangentAt_empty_iff.2 (preserves _ (stable l)))

end FunctionField

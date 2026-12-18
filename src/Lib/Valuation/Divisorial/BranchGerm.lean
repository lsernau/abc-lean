import Lib.Complex.Germ.Place
import Lib.Complex.Germ.Puiseux
import Lib.Curve.Divisor.Basic
import Lib.Field.Embedding
import Lib.Valuation.Divisorial.Basic

/-!
# Divisorial valuations are orders of meromorphic germs

This file realises the order of vanishing along a prime divisor as the order of vanishing along a
complex analytic arc. Let `k` be a subfield of `ℂ` over which `ℂ` has infinite transcendence degree
(a countable one, for example), `K` a finitely generated extension of `k`, and `O` a divisorial
valuation ring of `K / k`, that is, the local ring of a prime divisor on a normal model.

There is an embedding over `k` of `K` in the field of meromorphic germs at `0 : ℂ` such that `O` is
the preimage of the holomorphic germs and some element has order one
(`meromorphicGerms.exists_comap_holomorphic_eq_of_isDivisorial`). It is the restriction to an arc
that meets the divisor transversally at a generic complex point. The ring `O` belongs to a place of
a curve `K / F`; the embedding is the Laurent expansion in a uniformiser, after the residue field is
embedded in `ℂ`, and it converges by Puiseux's theorem. In
`New.Curves.SharpMordell.MilnorWood.AlgebraicTower` it shows that a covering with trivial monodromy
around a divisor is unramified there.
-/

open FunctionField IntermediateField LaurentSeries

namespace meromorphicGerms

/-- **Divisorial valuations are orders of germs.** Let `ℂ` have infinite transcendence degree over
`k`, and let `K / k` be finitely generated. A divisorial valuation ring of `K / k` is the preimage
of the holomorphic germs under an embedding over `k` of `K` in the meromorphic germs at `0`, whose
image contains a germ of order one. -/
theorem exists_comap_holomorphic_eq_of_isDivisorial {k K : Type} [Field k] [Algebra k ℂ]
    [Fact (Cardinal.aleph0 ≤ Algebra.trdeg k ℂ)] [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    {O : ValuationSubring K} (hO : IsDivisorial k O) :
    ∃ φ : K →ₐ[k] meromorphicGerms, holomorphic.comap φ.toRingHom = O ∧
      ∃ π, place.ord (φ π) = 1 := by
  -- The divisor is a place `P` of a curve `K / F`, with a uniformiser `π`.
  obtain ⟨F, constants, curve⟩ := hO.exists_curve
  obtain ⟨_, P, rfl⟩ := exists_place_ring_eq constants hO.ne_top curve
  obtain ⟨π, hπ⟩ : ∃ π, P.ord π = 1 := ⟨_, P.ord_uniformizer⟩
  -- Embed `F` in `ℂ`, and then the residue field of `P`, which is finite over `F`.
  have dim : Algebra.trdeg k F < Cardinal.aleph0 :=
    (trdeg_le_of_injective F.val F.val.injective).trans_lt (trdeg_lt_aleph0 k K)
  obtain ⟨g⟩ : Nonempty (F →ₐ[k] ℂ) := nonempty_algHom_of_trdeg_le (dim.le.trans Fact.out)
  let := g.toAlgebra
  have : IsScalarTower k F meromorphicGerms := .to₁₂₄ k F ℂ _
  let x : P.ResidueField →ₐ[F] ℂ := IsAlgClosed.lift
  -- The expansion `χ` at this complex point sends `π` to `X`. Its series converge, as `X` does
  -- and `K` is finite over `F(π)`.
  obtain ⟨χ, simple : χ π = param, regular⟩ := P.exists_algHom_laurentSeries x hπ
  have rational : F⟮π⟯ ≤ (meromorphicGerms.restrictScalars F).comap χ :=
    adjoin_simple_le_iff.2 (show χ π ∈ meromorphicGerms by simp [simple, -val_param])
  have := Curve.finiteDimensional_adjoin (P.transcendental_of_ord_ne_zero (hπ.trans_ne one_ne_zero))
  have converges (a) : χ a ∈ meromorphicGerms := map_mem_of_isIntegralElem (χ := χ.toRingHom)
    (fun r : F⟮π⟯ ↦ rational r.2) (IsIntegral.of_finite F⟮π⟯ a)
  let ψ : K →ₐ[F] meromorphicGerms :=
    ⟨χ.toRingHom.codRestrict _ converges, fun c ↦ Subtype.ext (χ.commutes c)⟩
  replace simple : ψ π = param := Subtype.ext simple
  -- The preimage of the holomorphic germs contains the ring of `P`, but not `1 / π`.
  have le : P.ring ≤ holomorphic.comap ψ.toRingHom := fun a ha ↦
    mem_holomorphic_iff.2 (regular a ha)
  have pole : π⁻¹ ∉ holomorphic.comap ψ.toRingHom := by
    simp [place.mem_ring_iff, simple, ← WithZero.exp_zero]
  exact ⟨ψ.restrictScalars k, (P.ring.eq_of_le_of_ne_top le fun top ↦ pole (top ▸ trivial)).symm,
    π, by simp [simple]⟩

end meromorphicGerms

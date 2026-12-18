import Lib.Complex.Multivalued.Galois
import Lib.Complex.Variety.Irreducible

/-!
# The universal cover of the complex points of an affine variety

This file shows that a dominant regular map of étale models lifts to their universal covers. Let
`k ⊆ ℂ`, and let `M` be an *étale model* of a function field `K / k`: an affine variety with
function field `K` that is finite and étale over the complement of a hypersurface `Δ = 0` in affine
space (`EtaleModel`).

If `k` is algebraically closed in `K`, then `M` is geometrically irreducible, and the universal
cover of `ℂ^σ ∖ {Δ = 0}` maps onto the complex points of `M`; this is their universal cover
(`EtaleModel.Cover`). A regular map of two models that comes from an embedding of their function
fields lifts to a holomorphic map of the covers that is equivariant for a homomorphism of the
fundamental groups (`ComplexPoint.Cover.exists_map`), by the lifting property of coverings. Used in
`Lib.Complex.Multivalued.FunctionField`, `Lib.Curve.ComplexArc` and
`New.Curves.SharpMordell.MilnorWood.OrderedMonodromy`.
-/

open Set

variable {k K σ : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype σ]
  {ξ : σ → K} {M : EtaleModel k ξ}

variable (M) in
/-- A universal cover of the complex points of the model `M`: a universal covering of
`ℂ^σ ∖ {Δ = 0}` together with a continuous map onto these points that commutes with the projections
to `ℂ^σ`. -/
abbrev EtaleModel.Cover := ComplexPoint.Cover M.coord M.discr

instance [IsIntegrallyClosedIn k K] : Nonempty M.Cover :=
  have := ComplexPoint.isDomain_tensorProduct k M.ring K
  ComplexPoint.nonempty_cover M.finiteEtale

/-- **Regular maps lift to the universal covers.** Let the ring of the model `M'` of `K' / k'`
contain that of `M`, so that `M'` maps to `M`. Let `y'` and `y` be points of the covers `B'` and `B`
such that the image of `y'` goes to that of `y`. Then the map lifts to a holomorphic map `F` of the
covers with `F y' = y`, equivariant for a homomorphism `π` of the fundamental groups. -/
theorem ComplexPoint.Cover.exists_map (B : M.Cover) {k' K' σ' : Type} [Field k']
    [Algebra k' ℂ] [Field K'] [Algebra k' K'] [Algebra k k'] [Algebra K K'] [Algebra k K']
    [IsScalarTower k k' ℂ] [IsScalarTower k k' K'] [IsScalarTower k K K'] [Fintype σ']
    {ξ' : σ' → K'} {M' : EtaleModel k' ξ'} (B' : M'.Cover)
    (le : MapsTo (algebraMap K K') M.ring M'.ring)
    {y y'} (start : B y = restrict le (B' y')) :
    ∃ (F : C(B'.Y, B.Y)) (π : B'.group →* B.group), F y' = y ∧ B ∘ F = restrict le ∘ B' ∧
      (∀ h y, F (h • y) = π h • F y) ∧ B'.p.Holomorphic (B.p ∘ F) := by
  obtain ⟨F, π, rfl, lifts, moves⟩ := B.isQuotientCoveringMap.exists_equivariant_lift
    ((restrict le).comp B'.branch.1) (fun h y ↦ congrArg (restrict le) (B'.apply_smul h y)) start
  -- The coordinates of `F y` are the values at `y` of the coordinates of `M`, regular on `M'`.
  have base (y l) : B.p (F y) l = B' y ⟨_, le (M.coord_mem l)⟩ :=
    calc B.p (F y) l = B (F y) (M.coord l) := congr($(B.branch.apply_eq (F y)) l).symm
      _ = restrict le (B' y) (M.coord l) := congr($lifts y (M.coord l))
  have holomorphic : B'.p.Holomorphic (B.p ∘ F) := by
    rw [show B.p ∘ F = _ from funext₂ base]
    exact B'.holomorphic_comp _
  exact ⟨F, π, rfl, lifts, moves, holomorphic⟩

import Lib.CommAlg.Smooth.Normal
import Lib.Scheme.AffineChart

/-!
# Smooth connected schemes are integral

This file proves that a connected smooth scheme over a field is integral
(`isIntegral_of_smooth_of_connectedSpace`). Its local rings are domains and it is locally
Noetherian, so each point has an irreducible neighbourhood; by connectedness each nonempty open set
is dense. Hence a smooth morphism with geometrically connected fibres has geometrically integral
fibres (`GeometricallyIntegral.of_smooth`). This is needed to treat the smooth fibres of a family as
curves (`Lib.CurveFamily.Pointed.SmoothFibre`).
-/

open CategoryTheory

namespace AlgebraicGeometry

/-- A connected smooth scheme over a field is integral. -/
theorem isIntegral_of_smooth_of_connectedSpace {k : Type} [Field k] {Y : Scheme.{0}}
    (s : Y ⟶ Spec (.of k)) [Smooth s] [ConnectedSpace Y] : IsIntegral Y := by
  -- A local ring of `Y` is a local ring of a smooth algebra over a field, so a domain.
  have domain (y : Y) : IsDomain (Y.presheaf.stalk y) := by
    obtain ⟨c, p, rfl⟩ := Curve.exists_affineChart s y
    obtain ⟨_, -⟩ :=
      Algebra.FormallySmooth.isDomain_and_isIntegrallyClosed k (Localization.AtPrime p.asIdeal)
    let e := asIso (c.ι.stalkMap p) ≪≫ Spec.stalkIso _ p
    exact e.commRingCatIsoToRingEquiv.toMulEquiv.isDomain
  -- Each point `y` has an affine neighbourhood `U y` whose ring embeds in the local ring, so that
  -- it is irreducible.
  have := LocallyOfFiniteType.isLocallyNoetherian s
  choose U mem affine injective using Y.exists_germ_injective
  have irreducible (y) : IsIrreducible (U y : Set Y) := by
    have : IsDomain Γ(Y, U y) := (injective y).isDomain
    simpa using (IrreducibleSpace.isIrreducible_univ _).image _
      (affine y).fromSpec.continuous.continuousOn
  -- The closure of an open set `V` contains `U y` for each of its points `y`, so it is open. In a
  -- connected space it is then empty or all.
  have : ExtremallyDisconnected Y := ⟨fun V hV ↦ isOpen_iff_forall_mem_open.2 fun y hy ↦
    have inside : (U y : Set Y) ⊆ closure (U y ∩ V) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen (irreducible y).2 hV
        (mem_closure_iff.1 hy _ (U y).isOpen (mem y))
    ⟨U y, inside.trans (closure_mono Set.inter_subset_right), (U y).isOpen, mem y⟩⟩
  have : PreirreducibleSpace Y := ExtremallyDisconnected.toPreirreducibleSpace
  have : IrreducibleSpace Y := ⟨inferInstance⟩
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- A smooth morphism with geometrically connected fibres has geometrically integral fibres. -/
theorem GeometricallyIntegral.of_smooth {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
    [GeometricallyConnected f] : GeometricallyIntegral f := by
  refine ⟨fun k _ y Y p s square ↦ ?_⟩
  have : Smooth s := MorphismProperty.of_isPullback square ‹_›
  have := GeometricallyConnected.geometrically_connectedSpace y p s square
  exact isIntegral_of_smooth_of_connectedSpace s

end AlgebraicGeometry

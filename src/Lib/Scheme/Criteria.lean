import Lib.Field.LinearDisjointness.BaseChange
import Lib.Scheme.AffineChart
import Lib.Scheme.Value

/-!
# Criteria for geometric connectedness and for closed subschemes

This file gives three criteria that reduce a property of a scheme or of a morphism to a check on
fibres or on affine open sets.

A morphism `X ⟶ S` is geometrically connected if over each point of `S` it has one connected fibre
over an algebraically closed field of characteristic zero (`GeometricallyConnected.of_isAlgClosed`);
any other fibre over that point is compared with this one over a common field extension. If on an
affine open set a closed set is the zero set of a function `a`, then the ideal of the closed set
there is the radical of `(a)` (`vanishingIdeal_ideal_eq_radical`). A closed subscheme is
étale over a base if its coordinate rings on an affine cover are étale (`etale_subschemeι_comp`).
The criteria are applied to a family of curves in `Lib.StableReduction.Families.RealizationFibre`
and to its marked divisor in `Lib.StableReduction.Families.Realization`.
-/

open CategoryTheory CommRingCat Limits
open IsLocalRing (closedPoint)

universe u

namespace AlgebraicGeometry

/-! ### Connectedness -/

/-- If `k` is algebraically closed of characteristic zero and `Ω` is a field extension of `k`, then
`Spec Ω` is geometrically connected over `k`. -/
theorem geometricallyConnected_of_isAlgClosed {k Ω : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Algebra k Ω] : GeometricallyConnected (Spec.algebraMap k Ω) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun F _ _ ↦ ?_⟩
  exact (pullbackSpecIso k Ω F).hom.homeomorph.connectedSpace_iff.2 inferInstance

/-- A morphism to `S` is geometrically connected if each point of `S` is the image of a geometric
point of characteristic zero over which the fibre is connected. -/
theorem GeometricallyConnected.of_isAlgClosed {X S : Scheme.{u}} {π : X ⟶ S}
    (h : ∀ s : S, ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k)
      (t : Spec (.of k) ⟶ S),
      t (closedPoint k) = s ∧ ConnectedSpace ↑(pullback π t)) : GeometricallyConnected π := by
  -- Over a common extension `κ` of `k` and `Ω` the fibre `F` is connected, and it maps onto the
  -- fibre `Z` over `Ω`.
  refine ⟨fun Ω _ y Z fst snd hZ ↦ ?_⟩
  obtain ⟨k, _, _, _, t, ht, connected⟩ := h (y (closedPoint Ω))
  obtain ⟨κ, _, _, _, same_point⟩ := exists_algebraMap_comp_eq ht
  let a := Spec.algebraMap k κ
  let F := pullback (pullback.snd π t) a
  let q : F ⟶ Spec (.of κ) := pullback.snd _ _
  have : GeometricallyConnected a := geometricallyConnected_of_isAlgClosed
  have over_S : IsPullback (pullback.fst _ a ≫ pullback.fst π t) q π (Spec.algebraMap Ω κ ≫ y) :=
    same_point ▸ (IsPullback.of_hasPullback _ a).paste_horiz (.of_hasPullback π t)
  obtain ⟨p, over_Ω⟩ : ∃ p : F ⟶ Z, IsPullback p q snd (Spec.algebraMap Ω κ) :=
    ⟨_, over_S.of_right' hZ⟩
  have : Surjective p := MorphismProperty.of_isPullback over_Ω.flip inferInstance
  exact p.surjective.connectedSpace p.continuous

/-! ### Closed subschemes -/

/-- If on the affine open set `U` the closed set `Z` is the zero set of `a`, then the ideal of
functions on `U` that vanish on `Z` is the radical of `(a)`. -/
theorem vanishingIdeal_ideal_eq_radical {X : Scheme.{u}} {Z : TopologicalSpace.Closeds X}
    {U : X.affineOpens} {a : Γ(X, U)} (hZ : ∀ y ∈ U.1, y ∈ Z ↔ y ∉ X.basicOpen a) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal U = (Ideal.span {a}).radical := by
  have preimage_eq : U.2.fromSpec ⁻¹' Z = PrimeSpectrum.zeroLocus (Ideal.span {a}) := by
    rw [PrimeSpectrum.zeroLocus_span, ← U.2.fromSpec_preimage_zeroLocus]
    ext p
    simpa using hZ _ (U.2.range_fromSpec.subset ⟨p, rfl⟩)
  exact (congrArg PrimeSpectrum.vanishingIdeal preimage_eq).trans
    (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical _)

/-- The closed subscheme of `X` with ideal sheaf `I` is étale over `T` if each point of `X` has an
affine neighbourhood `U`, lying over an affine open set `V` of `T`, such that `Γ(X, U) / I(U)` is
étale over `Γ(T, V)`. -/
theorem etale_subschemeι_comp {X T : Scheme.{u}} (π : X ⟶ T) (I : X.IdealSheafData)
    (h : ∀ y : X, ∃ (U : X.affineOpens) (V : T.affineOpens) (hle : U.1 ≤ π ⁻¹ᵁ V.1), y ∈ U.1 ∧
      ((Ideal.Quotient.mk (I.ideal U)).comp (π.appLE V.1 U.1 hle).hom).Etale) :
    Etale (I.subschemeι ≫ π) := by
  -- Étale means smooth of relative dimension zero, so one chart around each point is enough.
  refine (Etale.iff_smoothOfRelativeDimension_zero _).2 ⟨fun z ↦ ?_⟩
  obtain ⟨U, V, hle, mem, etale⟩ := h (I.subschemeι z)
  have factors : (I.subschemeι ≫ π).appLE V (I.subschemeι ⁻¹ᵁ U) (fun _ hz ↦ hle hz) =
      (π.appLE V U hle ≫ ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ (I.subschemeObjIso U).inv := by
    rw [Category.assoc, ← I.subschemeι_app, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  refine ⟨V, V.2, _, IsAffineOpen.preimage U.2 I.subschemeι, mem, fun _ hz ↦ hle hz, ?_⟩
  rw [factors, ← RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero]
  exact (RingHom.Etale.respectsIso.cancel_right_isIso ..).2 etale

end AlgebraicGeometry

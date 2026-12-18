import Lib.NumberField.Place.FewPlaces
import Lib.Optimal.Complexity.Small
import Lib.MixedDomain.Reduction.Near
import New.Mixed.ThetaModel.Bounded
import New.Shimura.GaloisOrbit.UniformizedModel.Basic

/-!
# A theta tower as a uniformised model

The dichotomy (a point has bounded height or a Galois degeneration) and the bounds for ramification
are stated for any `UniformizedModel`, so that they serve pure and mixed Shimura varieties alike.
This file presents the projective model of a mixed Shimura variety in that form. Let `M` be a mixed
datum, with domain `X × V_ℝ × W_ℂ`, `X` hermitian symmetric. A theta tower `𝒯` on `M` (`ThetaTower`)
gives an arithmetic group `Γ`, a number field `ℚ(ζ)` and homogeneous coordinates `θ`. Each is a
theta function times a coordinate of `𝒯.pureTower.baseModel`, the projective model of the pure
Shimura variety below; `𝒯.pureTower` adds to this model the Galois action on its congruence covers.

The image of `θ` is the quasi-projective variety `𝒯.model`. The definition
`ThetaTower.uniformizedModel` records how the domain covers it: the domain is connected, `Γ` acts
freely, `θ` embeds the quotient off a boundary cut out by monomials, and the image is stable under
the automorphisms of `ℂ` over `ℚ(ζ)`. The file also names the places at which a point is unramified
and reduces off the boundary (`IsGoodAt`). `Effective` and the folder `New.Mixed.Dichotomy` use
the model; that folder and `New.Mixed.Heights` use `IsGoodAt`.
-/

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β}

namespace ThetaTower

variable (𝒯 : M.ThetaTower)

instance : ConnectedSpace M.domain :=
  have pure : IsConnected M.pure.domain := isConnected_iff_connectedSpace.2 inferInstance
  Subtype.connectedSpace (by simpa only [Set.prod_univ] using! pure.prod isConnected_univ)

/-- The point `p` is *good* at the `ℓ`-adic place `w` of `ℂ`: the inertia group fixes the image of
`p` in projective space, and this image reduces off the boundary of the model. So the pure point
does not reduce to a cusp, nor a coordinate of the torus to `0` or `∞`. A rational point of `𝔾_m` is
good where its coordinate is a unit. -/
abbrev IsGoodAt (p : M.Point) (w : PadicPlace.WithPrime) : Prop :=
  HasRatiosIn w.v.inertiaField (𝒯.θ p) ∧ IsOffZeroLocus 𝒯.boundary (𝒯.θ p) w.v.ring

/-- The mixed Shimura variety `Γ \ (X × V_ℝ × W_ℂ)` in its theta embedding, as a `UniformizedModel`:
the domain with the free action of `Γ`, the homogeneous coordinates `θ`, the monomials that cut out
the boundary, and the field of definition `ℚ(ζ)`. It makes the results on covers, ramification and
Galois orbits of such models available in the mixed case. The image is stable under `Aut (ℂ / ℚ(ζ))`
because the tower records how these automorphisms act on the torsion points of the abelian fibres
(`exists_isConjugate`). -/
@[reducible] def uniformizedModel : UniformizedModel M.domain where
  κ := 𝒯.model.κ
  θ p := 𝒯.θ p
  boundary := 𝒯.boundary
  Γ := 𝒯.Γ
  ζ := 𝒯.pureTower.ζ
  isUniformization := 𝒯.isUniformization
  isBoundary :=
    (Topology.IsInducing.subtypeVal.isBoundary_comp_iff (Subtype.coe_image_univ _)).2 𝒯.isBoundary
  isIntegral_ζ := 𝒯.pureTower.isIntegral_ζ
  exists_proportional _ fixed p :=
    have ⟨q, _, hq, proportional⟩ := exists_isConjugate fixed p.2
    ⟨⟨q, hq⟩, proportional⟩

end ThetaTower

end PolarizedMixedDatum

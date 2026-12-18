import Lib.Curve.Scheme.Dictionary
import Lib.Curve.Scheme.Smooth
import Lib.CurveFamily.Pointed.Chart

/-!
# Smooth fibres of a family of nodal curves

This file recognises the smooth fibres of a proper family `π : X → T` of geometrically
connected nodal curves (`PointedFamily`). A *nodal chart* at a point is an affine neighbourhood with
the derivation `δ` dual to a generator of the dualising sheaf (`NodalChart`).

The fibre over a field-valued point of `T` is a smooth, proper, geometrically integral curve
(`Fibre`) if at each of its points some `δ b` does not vanish (`exists_fibre`), and only then
(`Fibre.exists_mem_basicOpen`). Near each of its points in a chart the fibre is a nodal affine
curve, singular at that point if and only if all `δ b` vanish there
(`NodalChart.exists_affineChart`), so both directions are the Jacobian criterion for this curve.
Hence the smooth fibres lie over an open set of `T` (`Fibre.exists_opens_mem_iff`). The results are
used in `New.Curves.SharpMordell.Family.Fibre` and `New.Curves.SharpMordell.Family.Limit`.
-/

open SmoothCurve
open CategoryTheory Limits AlgebraicGeometry
open Curve (AffineChart singularIdeal singularIdeal_le_iff)
open IsLocalRing (closedPoint)

noncomputable section

namespace SharpMordell

variable {Φ : PointedFamily} {E : Type} [Field E] {t : Spec (.of E) ⟶ Φ.T} {z : Φ.X}

variable (Φ) in
/-- A smooth fibre of `Φ` over a `K`-point of the base. -/
structure Fibre (K : Type) [Field K] : Type 1 where
  /-- The fibre, a smooth proper geometrically integral curve over `K`. -/
  C : SmoothCurve K
  /-- The `K`-point of the base `T` below the fibre. -/
  base : Spec (.of K) ⟶ Φ.T
  /-- The morphism to the total space that exhibits the curve as a fibre. -/
  toFamily : C.X ⟶ Φ.X
  /-- The curve is the fibre of `π` over `base`. -/
  isPullback : IsPullback toFamily C.hom Φ.π base

/-- The points of the fibre over `t` lie above the image of `t`. -/
theorem apply_eq_apply_closedPoint {Y : Scheme.{0}} {s : Y ⟶ Spec (.of E)} {i : Y ⟶ Φ.X}
    (hi : IsPullback i s Φ.π t) (y : Y) : Φ.π (i y) = t (closedPoint E) :=
  calc Φ.π (i y) = t (s y) := congr($(hi.w) y)
    _ = t (closedPoint E) := congrArg t (Subsingleton.elim (α := PrimeSpectrum E) ..)

/-- **The fibre of a nodal chart is locally a nodal curve.** Let `y` be a point of the fibre `Y`
over a point with values in a field `E`, and let it lie in the nodal chart `U`. Then `y` lies in an
affine chart of `Y` whose ring is a nodal curve over `E`, and it is outside the singular locus of
this curve if and only if some derivative `U.δ b` does not vanish at it. -/
theorem NodalChart.exists_affineChart (U : NodalChart Φ z) {Y : Scheme.{0}} {s : Y ⟶ Spec (.of E)}
    {i : Y ⟶ Φ.X} (hi : IsPullback i s Φ.π t) {y : Y} (hy : i y ∈ U.opens) :
    ∃ (c : AffineChart s) (q : Spec (.of c.Ring)) (δ : Derivation E c.Ring c.Ring),
      c.ι q = y ∧ Curve.IsNodal δ ∧
        (¬ singularIdeal δ ≤ q.asIdeal ↔ ∃ b, i y ∈ Φ.X.basicOpen (U.δ b)) := by
  -- The point `t` lies in the base of the chart, so it makes `E` an algebra over its ring.
  have below : t (closedPoint E) ∈ U.baseOpens := apply_eq_apply_closedPoint hi y ▸ U.le hy
  obtain ⟨e, rfl⟩ := exists_eq_specMap_comp _ t (U.isAffineOpen_base.range_fromSpec.ge below)
  algebraize [e]
  -- The part of the fibre in the chart is the spectrum of a tensor product.
  have over_base : U.isAffineOpen.fromSpec ≫ Φ.π =
      Spec.algebraMap Γ(Φ.T, U.baseOpens) Γ(Φ.X, U.opens) ≫ U.isAffineOpen_base.fromSpec := by
    rw [Spec.algebraMap, U.algebraMap_eq]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec ..).symm
  obtain ⟨ι, square, over_field⟩ := exists_isPullback_spec_tensorProduct hi over_base
  have : IsOpenImmersion ι := MorphismProperty.of_isPullback square.flip inferInstance
  obtain ⟨p, hp⟩ : ∃ p, U.isAffineOpen.fromSpec p = i y := U.isAffineOpen.range_fromSpec.ge hy
  obtain ⟨q, hq, above⟩ := Scheme.exists_preimage_of_isPullback square y p hp.symm
  -- It is a nodal curve, and the `U.δ b` generate its singular ideal.
  obtain ⟨δ, hδ, ideal_eq⟩ := U.isNodal.baseChange E
  refine ⟨⟨_, ι, over_field⟩, q, δ, hq, hδ, ?_⟩
  calc ¬ singularIdeal δ ≤ q.asIdeal
    _ ↔ ¬ singularIdeal U.δ ≤ p.asIdeal := by
      rw [ideal_eq, Ideal.map_le_iff_le_comap, ← above]
      rfl
    _ ↔ ∃ b, U.δ b ∉ p.asIdeal := by simp [singularIdeal_le_iff]
    _ ↔ ∃ b, i y ∈ Φ.X.basicOpen (U.δ b) := by
      simp only [← hp, ← Scheme.Hom.mem_preimage, U.isAffineOpen.fromSpec_preimage_basicOpen]
      rfl

/-- At each point of a smooth fibre that maps into the chart `U`, the derivative `δ b` along the
fibre of some section `b` of the chart does not vanish. -/
theorem Fibre.exists_mem_basicOpen (D : Fibre Φ E) (U : NodalChart Φ z) {y : D.C.X}
    (hU : D.toFamily y ∈ U.opens) : ∃ b, D.toFamily y ∈ Φ.X.basicOpen (U.δ b) := by
  obtain ⟨c, q, δ, -, hδ, regular_iff⟩ := U.exists_affineChart D.isPullback hU
  exact regular_iff.1 ((hδ.isSmoothAt_iff q.asIdeal).1 inferInstance)

/-- At each point of a smooth fibre there are a chart `U` and a section `b` of it whose derivative
`δ b` along the fibre does not vanish. -/
theorem Fibre.exists_chart_mem_basicOpen (D : Fibre Φ E) (y : D.C.X) :
    ∃ (U : NodalChart Φ (D.toFamily y)) (b : _), D.toFamily y ∈ Φ.X.basicOpen (U.δ b) :=
  have ⟨U⟩ := exists_chart (D.toFamily y)
  ⟨U, D.exists_mem_basicOpen U U.mem⟩

/-- **The Jacobian criterion for a fibre.** Suppose that at each point of the family above the image
of `t : Spec E ⟶ T` some derivative `δ b` on some nodal chart does not vanish. Then the fibre over
`t` is a smooth, proper, geometrically integral curve over `E`, that is, a `Fibre` with the base
`t`. -/
theorem exists_fibre (smooth : ∀ y, Φ.π y = t (closedPoint E) →
      ∃ (z : _) (U : NodalChart Φ z) (b : _), y ∈ Φ.X.basicOpen (U.δ b)) :
    ∃ D : Fibre Φ E, D.base = t := by
  -- Each point of the fibre is a regular point of a nodal affine curve. So some `δ a` does not
  -- vanish there; where it is invertible, `a` is an étale coordinate.
  let i := pullback.fst Φ.π t
  let s := pullback.snd Φ.π t
  have square : IsPullback i s Φ.π t := .of_hasPullback Φ.π t
  have curve : SmoothOfRelativeDimension 1 s := by
    refine Curve.smoothOfRelativeDimension_one fun y ↦ ?_
    obtain ⟨_, U, b, mem⟩ := smooth (i y) (apply_eq_apply_closedPoint square y)
    obtain ⟨c, q, δ, rfl, hδ, regular_iff⟩ := U.exists_affineChart square (Φ.X.basicOpen_le _ mem)
    obtain ⟨a, ha⟩ : ∃ a, δ a ∉ q.asIdeal := by
      simpa [singularIdeal_le_iff] using regular_iff.2 ⟨b, mem⟩
    exact ⟨c.away (δ a), _, c.mem_range_away q ha, hδ.isDualising.isEtaleCoordinates a⟩
  -- The fibre is proper and geometrically connected; being smooth, it is geometrically integral.
  have isSmooth : Smooth s := SmoothOfRelativeDimension.smooth 1 s
  have integral : GeometricallyIntegral s := .of_smooth s
  exact ⟨⟨{ X := pullback Φ.π t, hom := s }, t, i, square⟩, rfl⟩

variable (Φ) in
/-- **The smooth fibres lie over an open set.** There is an open set `V` of the base such that a
point with values in a field lies in `V` if and only if the fibre over it is a smooth curve. -/
theorem Fibre.exists_opens_mem_iff : ∃ V : Φ.T.Opens,
    ∀ {K : Type} [Field K] (t : Spec (.of K) ⟶ Φ.T),
      t (closedPoint K) ∈ V ↔ ∃ D : Fibre Φ K, D.base = t := by
  -- The family is smooth on the open set `S` where some `δ b` does not vanish. As `π` is proper,
  -- the points of `T` whose fibre lies inside `S` form an open set.
  let S := {z | ∃ (y : _) (U : NodalChart Φ y) (b : _), z ∈ Φ.X.basicOpen (U.δ b)}
  have isOpen : IsOpen S := isOpen_iff_forall_mem_open.2 fun _ ⟨y, U, b, mem⟩ ↦
    ⟨_, fun _ hz ↦ ⟨y, U, b, hz⟩, (Φ.X.basicOpen _).isOpen, mem⟩
  refine ⟨⟨{t | ∀ z, Φ.π z = t → z ∈ S}, isClosedMap_iff_kernImage.1 Φ.π.isClosedMap isOpen⟩,
    fun t ↦ ⟨exists_fibre, ?_⟩⟩
  -- A fibre inside `S` is a smooth curve. Conversely, a smooth fibre lies inside `S`.
  rintro ⟨D, rfl⟩ z above
  obtain ⟨c, rfl, -⟩ := Scheme.exists_preimage_of_isPullback D.isPullback z _ above
  exact ⟨_, D.exists_chart_mem_basicOpen c⟩

end SharpMordell

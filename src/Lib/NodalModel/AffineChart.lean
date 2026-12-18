import Lib.NodalModel.Node.Defs
import Lib.Scheme.AffineChart

/-!
# Nodes and nodal charts in commutative algebra

This file translates the nodes and the nodal charts of a curve `f : 𝒳 → Spec A` into statements on
the rings of its affine charts (`AffineChart`).

A node with parameter `b` is a point at which the curve is étale locally the curve `x y = b` at its
origin. The main result says that a point of a chart is a node of the scheme if and only if it is a
node of the ring (`AffineChart.isNode_iff`); the proof shrinks an étale neighbourhood to an affine
one over the chart. `Lib.NodalModel.Fibre` uses these translations.

The dualising derivation of a ring `A[X₀, …, Xₙ] / (f₁, …, fₙ)` is `p ↦ det ∂(p, f₁, …, fₙ) / ∂X`.
Its values define the singular locus, and the curve is nodal if this locus is unramified over `A`
(`IsNodal`). A nodal chart (`IsChart`) is an affine open set that is a nodal curve; such sets cover
the same points as the affine charts with a nodal ring (`exists_isChart_iff`).
-/

open CategoryTheory AlgebraicGeometry Algebra TensorProduct

noncomputable section

namespace Curve

export NodalModel (IsChart IsNode IsThick Node)

variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)}

/-- **Nodes on a chart.** A point of a chart is a node of the scheme with parameter `b` if and only
if its prime ideal is a node of the ring with parameter `b`. Both say that the point is étale
locally the origin of the curve `x y = b`. -/
theorem AffineChart.isNode_iff (c : AffineChart f) (p : Spec (.of c.Ring)) (b : A) :
    IsNode f (c.ι p) b ↔ IsNodeAt p.asIdeal b := by
  constructor
  · -- Shrink the étale neighbourhood to an affine open `Spec S` that lies over the chart.
    rintro ⟨Y, u, v, z, etale_u, etale_v, square, hz, coord_mem⟩
    obtain ⟨S, w, _, ⟨q, rfl⟩, over_chart⟩ :=
      Y.exists_affine_mem_range_and_range_subset (U := u ⁻¹ᵁ c.ι.opensRange) (x := z) ⟨p, hz.symm⟩
    -- Its maps to the node and to the chart come from ring maps `ψ` and `φ`.
    obtain ⟨ψ, hψ⟩ : ∃ ψ, Spec.map ψ = w ≫ v := Spec.map_surjective _
    let : Algebra A S := (ψ.hom.comp (algebraMap A (NodeRing b))).toAlgebra
    have over_base : (w ≫ u) ≫ f = Spec.algebraMap A S := by
      rw [Category.assoc, square, ← reassoc_of% hψ, ← Spec.map_comp]
      rfl
    obtain ⟨φ, hφ⟩ : ∃ φ : c.Ring →ₐ[A] S, c.point φ = w ≫ u :=
      c.exists_point_eq over_base fun s ↦ over_chart ⟨s, rfl⟩
    -- Both are étale, so `S` is an étale neighbourhood of `p` and of the node.
    have etale_φ : AlgebraicGeometry.Etale (c.point φ) := hφ ▸ inferInstance
    have etale_ψ : AlgebraicGeometry.Etale (Spec.map ψ) := hψ ▸ inferInstance
    rw [← Scheme.Hom.comp_apply, ← hψ] at coord_mem
    exact ⟨{
      Ring := .of A S
      fromCurve := φ
      fromNode := ⟨ψ.hom, fun _ ↦ rfl⟩
      prime := q
      etale_fromCurve := c.etale_point_iff.1 etale_φ
      etale_fromNode := HasRingHomProperty.Spec_iff.1 etale_ψ
      comap_prime := (c.point_apply_eq_iff p).1 (by rwa [hφ])
      coord_mem }⟩
  · -- The spectrum of an étale neighbourhood in the ring is one in the scheme.
    rintro ⟨N⟩
    let u := c.point N.fromCurve
    let v := Spec.map (CommRingCat.ofHom N.fromNode.toRingHom)
    let z : Spec (.of N.Ring) := N.prime
    have etale_u : AlgebraicGeometry.Etale u := c.etale_point_iff.2 N.etale_fromCurve
    have etale_v : AlgebraicGeometry.Etale v := HasRingHomProperty.Spec_iff.2 N.etale_fromNode
    have square : u ≫ f = v ≫ Spec.algebraMap A (NodeRing b) := by
      rw [c.point_comp, Spec.map_comp_algebraMap]
    have hz : u z = c.ι p := (c.point_apply_eq_iff p).2 N.comap_prime
    exact ⟨_, u, v, z, etale_u, etale_v, square, hz, N.coord_mem⟩

/-- **The Jacobian criterion on a chart.** A point of a chart whose ring is a nodal curve is not
smooth if and only if it is a zero of the singular ideal. -/
theorem AffineChart.not_formallySmooth_iff_le (c : AffineChart f) {δ : Derivation A c.Ring c.Ring}
    (hδ : IsNodal δ) (p : Spec (.of c.Ring)) :
    ¬ (f.stalkMap (c.ι p)).hom.FormallySmooth ↔ singularIdeal δ ≤ p.asIdeal := by
  rw [c.formallySmooth_stalkMap_iff, hδ.isSmoothAt_iff, not_not]

/-- Let `U` be a nodal chart with the Jacobian derivation `δ` (`IsChart`), which is given over an
open set of `Spec A`. Then `U` is affine, and `δ` makes its ring a nodal curve over `A` itself. -/
theorem exists_isNodal_of_isChart {U : 𝒳.Opens} {δ : Γ(𝒳, U) → Γ(𝒳, U)} (h : IsChart f U δ) :
    letI := (f.constSection U).toAlgebra
    IsAffineOpen U ∧ ∃ d : Derivation A Γ(𝒳, U) Γ(𝒳, U), IsNodal d ∧ ∀ a, d a = δ a := by
  -- The derivation is given over the ring of an affine open set `V` of `Spec A`. This ring is étale
  -- over `A`, because `Spec Γ(V) → Spec A` is an open immersion.
  obtain ⟨V, hUV, hU, hV, d, d_eq : ∀ a, d a = δ a, jacobian, unramified⟩ := h
  let : Algebra Γ(Spec (.of A), V) Γ(𝒳, U) := (f.appLE V U hUV).hom.toAlgebra
  let : Algebra A Γ(Spec (.of A), V) := (Scheme.Hom.constSection (𝟙 _) V).toAlgebra
  have : Algebra.Etale A Γ(Spec (.of A), V) := (AffineChart.ofIsAffineOpen (𝟙 _) hV).etale
  -- Restricting a constant to `V` and pulling it back to `U` gives that constant on `U`. So the
  -- chart is nodal over `A`.
  let := (f.constSection U).toAlgebra
  have : IsScalarTower A Γ(Spec (.of A), V) Γ(𝒳, U) := .of_algebraMap_eq fun a ↦
    congr($(Scheme.Hom.appLE_comp_appLE f (𝟙 _) ⊤ V U le_top hUV) _).symm
  have hd : IsNodal d := ⟨.of_presentation jacobian, unramified⟩
  exact ⟨hU, _, hd.restrictScalars A, d_eq⟩

/-- **Nodal charts.** A point lies in a nodal chart of `f` (`IsChart`) if and only if it lies in an
affine chart whose ring is a nodal curve over `A`. -/
theorem exists_isChart_iff {y : 𝒳} : (∃ U δ, y ∈ U ∧ IsChart f U δ) ↔
    ∃ (c : AffineChart f) (δ : Derivation A c.Ring c.Ring), y ∈ Set.range c.ι ∧ IsNodal δ := by
  constructor
  · -- A nodal chart is affine, and its vector field is a derivation of its ring.
    rintro ⟨U, _, hy, chart⟩
    let := (f.constSection U).toAlgebra
    obtain ⟨affine, δ, hδ, -⟩ := exists_isNodal_of_isChart chart
    exact ⟨.ofIsAffineOpen f affine, δ, affine.range_fromSpec.ge hy, hδ⟩
  · -- The ring of the image `U` of the chart is étale over that of the chart, by `φ`.
    rintro ⟨c, δ, hy, hδ⟩
    let U := c.ι.opensRange
    have affine : IsAffineOpen U := isAffineOpen_opensRange c.ι
    let := (f.constSection U).toAlgebra
    obtain ⟨φ, hφ⟩ : ∃ φ : c.Ring →ₐ[A] Γ(𝒳, U), c.point φ = affine.fromSpec := c.exists_point_eq
      (affine.fromSpec_comp_eq_specMap_constSection f) fun q ↦ affine.range_fromSpec.le ⟨q, rfl⟩
    have etale : φ.toRingHom.Etale := c.etale_point_iff.1 (hφ ▸ inferInstance)
    -- So it is a nodal curve over the ring `A'` of functions on `Spec A`, which is a copy of `A`.
    let A' := Γ(Spec (.of A), ⊤)
    let e : CommRingCat.of A ⟶ A' := (Scheme.ΓSpecIso (.of A)).inv
    have he : e.hom.Etale := .of_bijective (ConcreteCategory.bijective_of_isIso e)
    algebraize [e.hom, (f.appLE ⊤ U le_top).hom]
    have : IsScalarTower A A' Γ(𝒳, U) := .of_algebraMap_eq' rfl
    obtain ⟨d : Derivation A' _ _, hd : IsNodal d, -⟩ := hδ.exists_extension (etale.liftEquiv A')
    -- A chart asks for the Jacobian derivation `d'` of a presentation by polynomials.
    obtain ⟨d' : Derivation A' _ _, jacobian⟩ := hd.isDualising.exists_polynomial_jacobian
    have nodal : IsNodal d' := hd.of_isDualising (.of_presentation jacobian)
    -- Take all of `Spec A` as the base of the chart.
    have chart : IsChart f U d' :=
      ⟨⊤, le_top, affine, isAffineOpen_top _, d', fun _ ↦ rfl, jacobian, nodal.unramified⟩
    exact ⟨U, d', hy, chart⟩

end Curve

import Lib.StableReduction.Families.Realization
import Lib.StableReduction.Models.Scheme

/-!
# Connectedness of the fibres of a family of curves

This file proves that the family of curves `π : X → S` glued from a polarised atlas
(`PolarisedAtlas.Realization`) has geometrically connected fibres. Let `L / K` be a function field
of one variable, with `K` algebraically closed, and of characteristic zero in the statements about
`π`. A scheme is called a model (`IsModel`) if it is integral and comes with a schematically dense
`L`-point, so that its local rings are subrings of `L`.

The main step is Zariski's connectedness theorem for curves: a proper model over a valuation ring
`W` of `K` has a connected special fibre (`IsModel.connectedSpace_specialFibre`). Every point of
that fibre is the centre of a valuation ring of `L`. These centres are compared on the normalisation
of `ℙ¹_W` along a suitable function, whose special fibre is connected by
`Model.specialFibre_connected`. The map `π` is flat and its generic fibre is a model
(`isModel_genericFibre`), hence so is its base change to a valuation ring of `K`. Every point of `S`
is the centre of such a ring; this gives the result for `π`, which `Families.WeilFamily` uses.

Reference: Zariski's connectedness theorem; Green, Recent results in the theory of constant
reductions, JTNB 1991, 7.2.1 (discrete case).
-/

open CategoryTheory AlgebraicGeometry Limits CommRingCat IsLocalRing FunctionField
open scoped TensorProduct

noncomputable section

/-! ### Zariski's connectedness theorem -/

namespace AlgebraicGeometry.IsModel

open Curve

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [IsFunctionField K L]
  {W : ValuationSubring K} {X : Scheme.{0}} {t : X ⟶ Spec (.of W)} [IsProper t]
  {η : Spec (.of L) ⟶ X}
  (h : IsModel t η)
include h

/-- **Zariski's connectedness theorem for curves.** Let `W` be a valuation ring of the algebraically
closed field `K`, and `X` a proper `W`-scheme with a schematically dense point with values in a
function field `L / K` of one variable. Then the special fibre `Z` of `X` is connected. -/
theorem connectedSpace_specialFibre {Z : Scheme.{0}} {i : Z ⟶ X} {s}
    (square : IsPullback i s t (Spec.map (ofHom (residue W)))) : ConnectedSpace Z := by
  -- The special fibre contains a centre `pt U` of each valuation ring `U` that meets `K` in `W`,
  -- since the centre of `U` on `Spec W` is the closed point.
  have : IsClosedImmersion i :=
    MorphismProperty.of_isPullback square.flip (.spec_of_surjective _ residue_surjective)
  have lifts (U : ValuationSubring L) (hU : U.LiesOver W) : ∃ z, IsCentre η U (i z) := by
    have below : IsCentre (η ≫ t) U (closedPoint W) :=
      isCentre_of_specMap_comp_eq ((Category.comp_id _).trans h.comp_eq.symm) rfl hU.algebraMap_mem
        fun a ↦ (W.valuation_algebraMap_lt_one_iff hU).trans (W.valuation_lt_one_iff a).symm
    obtain ⟨y, centre, special⟩ := below.exists_lift
    obtain ⟨z, rfl, -⟩ := Scheme.exists_preimage_of_isPullback square y (closedPoint _)
      (special.trans (comap_closedPoint (residue W)).symm)
    exact ⟨z, centre⟩
  choose pt hpt using lifts
  -- Take a normal model `M` that dominates `X`. Compare the connected components of `Z` that
  -- contain the centres of the components of `M` and of their places (the branches).
  obtain ⟨M, hM⟩ : ∃ M : Model W L, h.components L W ⊆ M.components := by
    obtain ⟨f, hf⟩ := IsFunctionField.exists_isSeparating (k := K) (K := L)
    obtain ⟨V, -⟩ := exists_isGauss W hf.transcendental
    exact ⟨.ofFinset (h.finite_components.insert V).toFinset (by simp), by simp⟩
  let ofComponent (V : ConstantReduction W L) := ConnectedComponents.mk (pt V.ring V.liesOver)
  -- A centre above a point of `M` specialises to the centre of each branch through that point: it
  -- lies in each affine neighbourhood `A`.
  have eq_ofBranch (b : Branch W L) {U : ValuationSubring L} {z : Z} (hU : (M.point b : Set L) ⊆ U)
      (hz : IsCentre η U (i z)) :
      ConnectedComponents.mk z = .mk (pt b.ring b.liesOver) := by
    have down : i z ⤳ i (pt b.ring b.liesOver) := specializes_iff_forall_open.2 fun N hN mem ↦ by
      obtain ⟨A, affine, hA, le⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨N, hN⟩) mem
      obtain ⟨B, chart⟩ := h.exists_isAffineChart_of_isAffineOpen affine hA
      have hb : b.ring.IsOver B := chart.isOver_of_isCentre (hpt ..) hA
      exact le ((chart.mem_iff_of_isCentre hz).2
        fun a ↦ hU (chart.mem_localRing_of_components_subset hM b.liesOver hb a))
    exact ((i.isClosedEmbedding.isInducing.specializes_iff.1 down).map
      ConnectedComponents.continuous_coe).eq
  -- So does the centre of the component of the branch: both lie in one connected component.
  have eq_ofComponent (b : Branch W L) {U : ValuationSubring L} {z : Z}
      (hU : (M.point b : Set L) ⊆ U) (hz : IsCentre η U (i z)) :
      ConnectedComponents.mk z = ofComponent b.1 :=
    (eq_ofBranch b hU hz).trans (eq_ofBranch b (M.point_subset_component b) (hpt ..)).symm
  -- The model is connected, so all its components give one connected component, which is `Z`.
  obtain ⟨V₀, hV₀⟩ := M.components_nonempty
  have unique (z : Z) : ConnectedComponents.mk z = ofComponent V₀ := by
    obtain ⟨U, hz⟩ := h.exists_isCentre (i z)
    obtain ⟨b, hb, subset⟩ : ∃ b : Branch W L, b.1 ∈ M.components ∧ (M.point b : Set L) ⊆ U :=
      M.exists_point_subset (h.isOver_of_isCentre hz)
    calc ConnectedComponents.mk z = ofComponent b.1 := eq_ofComponent b subset hz
      _ = ofComponent V₀ := M.specialFibre_connected
        (fun c _ _ _ through ↦ eq_ofComponent c through (hpt ..)) hb hV₀
  exact connectedSpace_iff_connectedComponent.2
    ⟨pt V₀.ring V₀.liesOver, Set.eq_univ_of_forall fun z ↦
      ConnectedComponents.coe_eq_coe'.1 (unique z)⟩

end AlgebraicGeometry.IsModel

namespace Curve.PolarisedAtlas.Realization

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [IsFunctionField K L]
  {T : Finset (Place K L)} [CharZero K] [CharZero L] {A : PolarisedAtlas T} (Φ : A.Realization)

/-! ### The fibres of the family -/

/-- The family is flat, as each chart is flat over its base ring. -/
instance : Flat Φ.π := by
  have on_chart (γ) : Flat ((Φ.isAffineChart γ).fromSpec ≫ Φ.π) := by
    have : Flat (Spec.algebraMap (A.base γ) (A.ring γ)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 (A.isPolarised γ).flat)
    rw [fromSpec_π]
    exact MorphismProperty.comp_mem @Flat _ _ this inferInstance
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  exact IsZariskiLocalAtSource.of_openCover (P := @Flat)
    (.mkOfCovers A.ι _ (fun γ ↦ (Φ.isAffineChart γ).fromSpec) fun y ↦
      (Φ.exists_mem_U y).imp fun γ hy ↦ (Φ.isAffineChart γ).range_fromSpec.ge hy) on_chart

/-- The generic fibre `X ×_S Spec K` of the family `π : X → S` is a model over `K` (`IsModel`): the
point with values in the function field `L` that the generic point of `X` gives it is schematically
dense. -/
theorem isModel_genericFibre :
    IsModel (pullback.snd Φ.π Φ.ξ) (pullback.lift Φ.η _ Φ.η_comp_π) := by
  -- The part `w` of the generic fibre above a chart `B` over `R` is the spectrum of `K ⊗[R] B`.
  let R := A.base A.γ₀
  let B := A.ring A.γ₀
  have chart := Φ.isAffineChart A.γ₀
  let j : Spec (.of B) ⟶ Φ.X := chart.fromSpec
  have η_eq : Spec.algebraMap B L ≫ j = Φ.η := chart.specMap_algebraMap_fromSpec
  have ξ_eq : Spec.algebraMap R K ≫ _ = Φ.ξ :=
    (Φ.isAffineChart_base A.γ₀).specMap_algebraMap_fromSpec
  let inr : B →+* K ⊗[R] B := Algebra.TensorProduct.includeRight.toRingHom
  obtain ⟨w, square, w_snd⟩ : ∃ w, IsPullback w (Spec.map (ofHom inr)) (pullback.fst Φ.π Φ.ξ) j ∧
      w ≫ pullback.snd Φ.π Φ.ξ = Spec.algebraMap K _ := by
    refine exists_isPullback_spec_tensorProduct ?_ Φ.fromSpec_π
    rw [ξ_eq]
    exact .of_hasPullback _ _
  -- It is dense by flat base change, since the chart is dense in `X` and `ξ` is flat.
  have := Φ.isModel_base.flat
  have dense_chart : IsSchemeTheoreticallyDominant j :=
    Φ.isModel.isSchemeTheoreticallyDominant.of_comp_eq η_eq
  have := quasiCompact_of_compactSpace j
  have dense_part : IsSchemeTheoreticallyDominant w := .of_isPullback square.flip
  -- The `L`-point is dense in this part, as it is given by the embedding `χ` of `K ⊗[R] B` in `L`.
  let χ := AlgHom.liftEquiv R K B L B.val
  have dense_point : IsSchemeTheoreticallyDominant (Spec.map (ofHom χ.toRingHom)) :=
    isSchemeTheoreticallyDominant_specMap (A.isPolarised A.γ₀).injective_liftEquiv
  have on_chart : χ.toRingHom.comp inr = algebraMap B L := RingHom.ext (by simp [χ, inr, R])
  -- Dense morphisms compose.
  have generic_eq : pullback.lift Φ.η _ Φ.η_comp_π = Spec.map (ofHom χ.toRingHom) ≫ w := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, square.w, ← Spec.map_comp_assoc, ← ofHom_comp,
        on_chart, η_eq]
    · rw [pullback.lift_snd, Category.assoc, w_snd, Spec.map_comp_algebraMap]
  refine ⟨?_, pullback.lift_snd ..⟩
  rw [generic_eq]
  infer_instance

/-- If `K` is algebraically closed of characteristic zero, the family glued from a polarised atlas
has geometrically connected fibres. -/
instance : GeometricallyConnected Φ.π := by
  -- Each point of the base is the centre of a valuation ring `W` of `K`, whose residue field is
  -- algebraically closed. The base change to `W` is flat, so it is a model like its generic fibre,
  -- and Zariski's theorem applies.
  refine .of_isAlgClosed fun s ↦ ?_
  obtain ⟨W, l, hl : Spec.algebraMap W K ≫ l = Φ.ξ, rfl⟩ := Φ.isModel_base.exists_isCentre s
  have rational : W.IsOver ℚ := Φ.isModel_base.isOver_of_isCentre ⟨l, hl, rfl⟩
  have generic :
      IsPullback (pullback.fst Φ.π Φ.ξ) (pullback.snd Φ.π Φ.ξ) Φ.π (Spec.algebraMap W K ≫ l) :=
    hl ▸ .of_hasPullback _ _
  have model := Φ.isModel_genericFibre.of_isPullback (generic.of_right' (.of_hasPullback Φ.π l))
  exact ⟨_, _, W.isAlgClosed_residueField, W.charZero_residueField_of_ratCast_mem rational,
    Spec.map (ofHom (residue W)) ≫ l,
    congrArg l (comap_closedPoint (residue W)), model.connectedSpace_specialFibre
      ((IsPullback.of_hasPullback Φ.π _).of_right' (.of_hasPullback Φ.π l))⟩

end Curve.PolarisedAtlas.Realization

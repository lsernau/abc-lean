import Lib.Scheme.Model
import Lib.StableReduction.Models.Connected

/-!
# Models that dominate a proper scheme

This file gives a criterion for a normal model of a curve over a valuation ring to dominate a given
proper scheme. The scheme is an integral `R`-scheme `t : X → Spec R` with a dense point
`η : Spec K → X`, so its functions lie in the field `K`. The curve is a function field `E ⊇ K` of
one variable over an algebraically closed field `Ω`, with a valuation ring `O` of `Ω` over `R`. A
Gauss point of `z ∈ E` is an extension to `E` of the Gauss valuation of `Ω(z)`; the components of a
model are Gauss points.

Say that `X` does not contract `V` if `V` is a Gauss point of a function that is regular at the
centre of `V` on `X`. A proper `X` contracts all but finitely many Gauss points
(`IsModel.finite_components`): `X` is compact, and the uncontracted ones centred in an affine chart
are Gauss points of generators of its ring. By Zariski's main theorem a model that has all
uncontracted Gauss points among its components dominates a proper `X`, chart by chart
(`IsAffineChart.mem_localRing_of_components_subset`). This is used in `NodalModel.BaseChange` and
for the connectedness of fibres in `Families.RealizationFibre`.

Reference: Temkin, Stable modification of relative curves, 2010, Lemma 4.2.2, Prop. 4.2.3.
-/

open FunctionField Curve

noncomputable section

variable {R K Ω E : Type} [CommRing R] [Field K] [Field Ω] [Field E] [Algebra R K] [Algebra Ω E]
  [Algebra K E] {O : ValuationSubring Ω} {V : ConstantReduction O E} {U : ValuationSubring E}

namespace AlgebraicGeometry.IsModel

variable {X : Scheme.{0}} {t : X ⟶ Spec (.of R)} {η : Spec (.of K) ⟶ X}
  {h : IsModel t η} {N : X.Opens} {A : Subalgebra R K}

variable (h E O) in
/-- The Gauss points of `E` over `O` that `X` does not contract: the valuation rings `V` with a
centre `y` on `X` such that some function regular at `y` has a transcendental residue at `V`. -/
def components : Set (ConstantReduction O E) :=
  {V | ∃ y, IsCentre η (V.ring.comap (algebraMap K E)) y ∧
    ∃ z ∈ h.stalk y, V.IsGauss (algebraMap K E z)}

/-- A Gauss point of a member of the ring `A` of a chart is not contracted if it contains `A`. -/
theorem IsAffineChart.mem_components (hA : h.IsAffineChart N A) (integral : V.ring.IsOver A) {z}
    (hz : z ∈ A) (gauss : V.IsGauss (algebraMap K E z)) : V ∈ h.components E O :=
  have ⟨y, hy, centre⟩ := hA.exists_isCentre (W := V.ring.comap _) integral
  ⟨y, centre, z, hA.le_stalk hy hz, gauss⟩

variable [Algebra R O] [Algebra R E] [IsScalarTower R O E] [IsScalarTower R K E]

/-- If a valuation ring of `E` lies over `O`, then its restriction to `K` contains the image of
`R`. -/
theorem _root_.ValuationSubring.LiesOver.isOver_comap (hU : U.LiesOver O) :
    (U.comap (algebraMap K E)).IsOver R :=
  .comap (.of_tower hU.algebraMap_mem R) K

variable [IsAlgClosed Ω] [IsFunctionField Ω E] [IsProper t]

namespace IsAffineChart

variable (hA : h.IsAffineChart N A)
include hA

/-- **Generators detect the Gauss points that `X` does not contract.** Let such a Gauss point `V`
contain the ring `A` of an affine chart, and let `s` generate this ring over `R`. Then some
`g ∈ s` has a transcendental residue at `V`. -/
theorem exists_isGauss (hV : V ∈ h.components E O) (integral : V.ring.IsOver A) {s : Set K}
    (generates : Algebra.adjoin R s = A) : ∃ g ∈ s, V.IsGauss (algebraMap K E g) := by
  -- Otherwise the generators, hence all members of `A`, have no pole on a branch of `V`.
  by_contra! generators
  have no_pole (P) : (A : Set K) ⊆ (Branch.ring ⟨V, P⟩).comap (algebraMap K E) := by
    rw [← generates, adjoin_subset_iff (Branch.liesOver _).isOver_comap]
    exact fun g hg ↦ by_contra fun pole ↦ generators g hg <| V.isGauss_iff_exists_notMem.2
      ⟨integral ⟨g, generates.le (Algebra.subset_adjoin hg)⟩, P, pole⟩
  -- A function `z` that is regular at the centre `y` of `V` has a pole on a branch `P`. But it is a
  -- quotient of members of `A` whose denominator `d` is a unit of `V`.
  obtain ⟨y, centre, z, regular, gauss⟩ := hV
  rw [hA.stalk_eq_localAt centre ((hA.mem_iff_of_isCentre centre).2 integral)] at regular
  obtain ⟨-, P, pole⟩ := V.isGauss_iff_exists_notMem.1 gauss
  refine pole (localAt_subset (no_pole P) (fun d hd unit ↦ ?_) regular)
  rw [ValuationSubring.valuation_comap_eq_one_iff] at unit
  simpa using V.inv_mem_branch unit (no_pole · hd) P

omit [IsAlgClosed Ω] in
/-- **Domination of a proper scheme by a model.** Let the components of the model `M` include the
Gauss points that `X` does not contract. Then `M` dominates `X`: if a valuation ring `U` of `E` over
`O` contains the ring `A` of an affine chart, so does the local ring of `M` at the centre of
`U`. -/
theorem mem_localRing_of_components_subset {M : Model O E} (le : h.components E O ⊆ M.components)
    (above : U.LiesOver O) (hU : U.IsOver A) (a : A) :
    algebraMap _ E a ∈ M.localRing U := by
  -- Apply Zariski's main theorem to `a` and a finite set `s` of generators of `A`.
  obtain ⟨s, generates⟩ := (Subalgebra.fg_iff_finiteType _).2 hA.toAffineChart.finiteType
  have regular : insert a.1 ↑s ⊆ (A : Set K) :=
    Set.insert_subset a.2 (Algebra.adjoin_le_iff.1 generates.le)
  obtain subset | ⟨V, dominates, near, _, ⟨g, hg, rfl⟩, gauss : V.IsGauss (algebraMap K E g)⟩ :=
    subset_or_exists_isGauss above ((s.finite_toSet.insert a.1).image (algebraMap K E))
      (Set.image_subset_iff.2 fun g hg ↦ hU ⟨g, regular hg⟩) (M.dominates_localRing above)
  · exact subset ⟨a, .inl rfl, rfl⟩
  -- Otherwise a Gauss point `V` of a member of `A` contains `s`, hence `A`. So it is a component,
  -- and it is equal to the local ring that it dominates.
  have contains : (A : Set K) ⊆ V.ring.comap (algebraMap K E) := by
    rw [← generates, adjoin_subset_iff V.liesOver.isOver_comap]
    exact fun g hg ↦ near ⟨g, .inr hg, rfl⟩
  have component : V ∈ M.components := le (hA.mem_components (contains ·.2) (regular hg) gauss)
  exact (M.coe_localRing_eq component dominates).ge (contains a.2)

/-- Let a valuation ring `U` over `O` contain the ring `A` of an affine chart, and let some `z ∈ A`
be a nonconstant function on the curve `E / Ω`. Then `X` does not contract all Gauss points of `E`
over `O` to points. -/
theorem components_nonempty (above : U.LiesOver O) (hU : U.IsOver A) {z : A}
    (hz : Transcendental Ω (algebraMap K E z)) : (h.components E O).Nonempty := by
  -- Otherwise the normalisation `M` along `z` dominates `X`. But then a component `V` of `M`
  -- through the centre of `U` is not contracted.
  by_contra! empty
  obtain ⟨M, cut⟩ := exists_model_isNormalizationAlong O hz
  obtain ⟨V, hV, through⟩ := M.exists_localRing_subset above
  have gauss : V.IsGauss (algebraMap K E z) := cut.mem_components_iff.1 hV
  have integral : V.ring.IsOver A := fun a ↦
    through (hA.mem_localRing_of_components_subset (by simp [empty]) above hU a)
  exact empty.le (hA.mem_components integral z.2 gauss)

end IsAffineChart

variable (h) in
/-- There are only finitely many Gauss points that a proper scheme does not contract. -/
theorem finite_components : (h.components E O).Finite := by
  -- Let `C V` be the set of centres at which `V` is not contracted. As `X` is compact, it is enough
  -- that this family is locally finite.
  have := QuasiCompact.compactSpace_of_compactSpace t
  let C (V : ConstantReduction O E) : Set X := {y | IsCentre η (V.ring.comap (algebraMap K E)) y ∧
    ∃ z ∈ h.stalk y, V.IsGauss (algebraMap K E z)}
  refine LocallyFinite.finite_nonempty_of_compact (f := C) fun y ↦ ?_
  -- If `C V` meets a chart about `y`, then `V` is a Gauss point of one of its generators.
  obtain ⟨N, A, mem, chart⟩ := h.exists_isAffineChart y
  obtain ⟨s, generates⟩ := (Subalgebra.fg_iff_finiteType _).2 chart.toAffineChart.finiteType
  have finite : (⋃ g ∈ s, {V : ConstantReduction O E | V.IsGauss (algebraMap K E g)}).Finite :=
    s.finite_toSet.biUnion fun _ _ ↦ finite_setOf_isGauss _
  refine ⟨N, N.2.mem_nhds mem, finite.subset fun V ⟨y', free, inside⟩ ↦ ?_⟩
  simpa using chart.exists_isGauss ⟨y', free⟩ (chart.isOver_of_isCentre free.1 inside) generates

end AlgebraicGeometry.IsModel

import Lib.Field.Transcendence.Dimension
import Lib.Field.LinearDisjointness.RegularExtension
import Lib.Scheme.Model

/-!
# Varieties and their function fields

This file relates the dimension and geometric integrality of a variety to its function field.

Let `t : X ⟶ Spec k` be an integral scheme over a field and `η : Spec K ⟶ X` its generic point. Here
`IsModel t η` says that `η` is a schematically dense point over `k`, and `SurjectiveOnStalks η` that
`K` is the whole function field. If `X` is locally of finite type, then `K` is finitely generated
(`IsModel.essFiniteType`) and the dimension of `X` is the transcendence degree of `K`
(`IsModel.topologicalKrullDim_eq`). If `X` is smooth of relative dimension `n`, this degree is `n`
(`IsModel.trdeg_eq_of_smoothOfRelativeDimension`). If `X` is geometrically integral, `k` is
algebraically closed in `K` (`IsModel.isIntegrallyClosedIn`). The last three statements are
reduced to commutative algebra on an affine chart: a nonempty affine open set, whose ring is a
subring of `K`.
The results are used for curves, abelian varieties and smooth proper varieties.
-/

open CategoryTheory CommRingCat Module TensorProduct

noncomputable section

/-- If a ring `A` has `n` étale coordinates over the field `k`, then a fraction field of `A` has
transcendence degree `n`. -/
theorem Algebra.IsEtaleCoordinates.trdeg_eq {k A : Type} (K : Type) [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] {n : ℕ}
    {u : Fin n → A} (hu : IsEtaleCoordinates k u) : trdeg k K = n := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain
  simpa [trdeg_eq_of_isFractionRing k A K] using
    hu.isTranscendenceBasis.lift_cardinalMk_eq_trdeg.symm

namespace AlgebraicGeometry

variable {X : Scheme.{0}}

namespace IsModel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : X ⟶ Spec (.of k)}
  {η : Spec (.of K) ⟶ X} (h : IsModel t η) [SurjectiveOnStalks η] {n : ℕ}
include h

/-- The function field of an integral scheme locally of finite type over `k` is a localisation of a
finitely generated `k`-algebra. -/
theorem essFiniteType [LocallyOfFiniteType t] : Algebra.EssFiniteType k K :=
  let A := h.stalk (η (IsLocalRing.closedPoint K))
  have : Algebra.EssFiniteType A K := .of_isLocalization K (nonZeroDivisors A)
  .comp k A K

/-- The ground field is algebraically closed in the function field of a geometrically integral
scheme. -/
theorem isIntegrallyClosedIn [GeometricallyIntegral t] : IsIntegrallyClosedIn k K := by
  -- The ring `A` of a chart stays a domain over the algebraic closure `E` of `k`, as `E ⊗ A` is the
  -- ring of a chart of the integral scheme `X × Spec E`.
  obtain ⟨U, A, -, chart⟩ := h.exists_isAffineChart (η (IsLocalRing.closedPoint K))
  let E := AlgebraicClosure k
  let c := chart.toAffineChart.baseChange (IsPullback.of_hasPullback t (Spec.algebraMap k E))
  have : Nontrivial c.Ring := inferInstanceAs (Nontrivial (E ⊗[k] A))
  have : IsDomain (E ⊗[k] A) := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion c.ι)
  -- So does its fraction field `K`, since `E ⊗ K` is a localisation of `E ⊗ A`.
  have := chart.isFractionRing
  algebraize [(Algebra.TensorProduct.map (.id E E) A.val).toRingHom]
  have localization :=
    IsLocalization.tensorProduct_tensorProduct_right k E (nonZeroDivisors A) K rfl
  have : IsDomain (E ⊗[k] K) := localization.isDomain_of_le_nonZeroDivisors _ <|
    map_le_nonZeroDivisors_of_injective _
      (Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective) le_rfl
  exact Algebra.TensorProduct.isIntegrallyClosedIn_of_isDomain E

variable (n) in
/-- The function field of a smooth variety of dimension `n` has transcendence degree `n`. -/
theorem trdeg_eq_of_smoothOfRelativeDimension [smooth : SmoothOfRelativeDimension n t] :
    Algebra.trdeg k K = n := by
  -- Some affine open set is standard smooth, and so is its ring `A` of functions in `K`.
  let y := η (IsLocalRing.closedPoint K)
  obtain ⟨B, -, U, hU, hy, le, standard⟩ := smooth.exists_isStandardSmoothOfRelativeDimension y
  obtain ⟨A, chart⟩ := h.exists_isAffineChart_of_isAffineOpen hU hy
  have respects := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.{0} (n := n)
  have : Algebra.IsStandardSmoothOfRelativeDimension n k A := by
    rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    convert respects.1 _ chart.equiv (t.constSection_of_appLE respects hy standard)
    exact (RingHom.ext chart.equiv_constSection).symm
  -- So `A` has `n` étale coordinates.
  obtain ⟨φ, etale⟩ := this.exists_etale_mvPolynomial
  have := chart.isFractionRing
  exact (Algebra.isEtaleCoordinates_X.map etale).trdeg_eq K

/-- **The dimension of a variety.** An integral scheme locally of finite type over `k` whose
function field has transcendence degree `n` has Krull dimension `n`. -/
theorem topologicalKrullDim_eq [LocallyOfFiniteType t] (trdeg_eq : Algebra.trdeg k K = n) :
    topologicalKrullDim X = n := by
  -- Every chart has dimension `n`.
  have dim_chart {U A} (chart : h.IsAffineChart U A) : ringKrullDim A = n :=
    have := chart.toAffineChart.finiteType
    have := chart.isFractionRing
    ringKrullDim_eq_of_trdeg_eq ((Algebra.trdeg_eq_of_isFractionRing k _ K).trans trdeg_eq)
  apply le_antisymm
  · -- The codimension of a point is the height of its prime ideal in a chart.
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
      Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun y ↦ ?_
    obtain ⟨U, A, hy, chart⟩ := h.exists_isAffineChart y
    obtain ⟨p, rfl⟩ := chart.range_fromSpec.ge hy
    rw [coheight_eq_of_isOpenImmersion chart.fromSpec, ← idealHeight_eq_coheight, ← dim_chart chart]
    exact p.asIdeal.height_le_ringKrullDim_of_ne_top p.isPrime.ne_top
  · obtain ⟨U, A, -, chart⟩ := h.exists_isAffineChart (η (IsLocalRing.closedPoint K))
    rw [← dim_chart chart, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact chart.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le

end IsModel

end AlgebraicGeometry

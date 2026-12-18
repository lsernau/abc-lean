import Lib.Curve.Extension.Isomorphism
import Lib.Curve.Scheme.Dictionary
import Lib.Curve.Pointed.Punctured
import Lib.CommAlg.Smooth.Local
import Lib.Scheme.ProjectiveClosure
import Lib.Valuation.ZariskiRiemann.GraphClosure

/-!
# The curve of a function field, and proper models

This file constructs a curve from its function field, and a model of a curve over a Dedekind domain.
Let `K` be a function field of one variable over a field `F` of characteristic zero, with `F`
algebraically closed in `K`. Then `K` is the function field of a smooth proper geometrically
integral curve over `F` (`exists_smoothCurve`). If `R` is a Dedekind domain with perfect fraction
field `F`, every such curve is the generic fibre of a proper `R`-scheme
(`SmoothCurve.exists_proper_model`). Both schemes are closures of one point `ρ` of projective space
with coordinates in `K` (`exists_smooth_chart_localAt_eq`): for a separating element `t`, take the
graph of generators of the two rings of functions that are regular where `t`, or `1 / t`, is. Other
such points give other proper models (`SmoothCurve.exists_proper_model_chart`).

Used for nodal and stable models (`Lib.NodalModel.Fibre`, `Lib.NodalModel.Arithmetic.GenusTwo`), for
elliptic curves (`Lib.Abelian.Variety.Elliptic`) and for plane curves.

Reference: Hartshorne, Algebraic Geometry, 1977, I.6; proper models: Liu, Algebraic Geometry and
Arithmetic Curves, 2002, §10.1.1.
-/

open CategoryTheory Limits AlgebraicGeometry FunctionField

noncomputable section

variable {R F K : Type} [CommRing R] [Field F] [Field K] [Algebra F K]

namespace Curve

variable (F K) in
/-- **A curve embeds in projective space**, in terms of charts. Over a perfect field there are
finitely many functions `ρ i` such that each valuation ring `W` over `F` is a local ring of a chart
`F[ρ i / ρ j : i]`, with `ρ j ≠ 0`, that is smooth and has the fraction field `K`. -/
theorem exists_smooth_chart_localAt_eq [PerfectField F] [IsFunctionField F K] :
    ∃ (ι : Type) (_ : Finite ι) (ρ : ι → K), ∀ W : ValuationSubring K, W.IsOver F →
      ∃ j, (ρ j ≠ 0 ∧ (localAt (chart F ρ j) W : Set K) = W) ∧
        Algebra.Smooth F (chart F ρ j) ∧ IsFractionRing (chart F ρ j) K := by
  -- Take the graph of generators `s b` of the integral closure of `F[t]`, or of `F[1 / t]`.
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := F) (K := K)
  have separating : ∀ b, IsSeparating F (cond b t⁻¹ t) := Bool.forall_bool.2 ⟨ht, ht.inv⟩
  have finite (b) := (separating b).finite
  have separable (b) := (separating b).separable
  choose s generates using
    fun b ↦ (Subalgebra.fg_iff_finiteType (integralOver F {cond b t⁻¹ t})).2 inferInstance
  let T := ⋃ b, (s b : Set K)
  refine ⟨_, inferInstance, graphCoordinates T, fun W hW ↦ ?_⟩
  -- One chart lies between `T ∩ W` and `W`, and `W` contains `t` or `1 / t`, hence some `s b`.
  obtain ⟨j, subset : _ ⊆ (W : Set K), subset_chart⟩ :=
    exists_chart_graphCoordinates_subset (T := T) hW
  obtain ⟨b, mem⟩ : ∃ b, cond b t⁻¹ t ∈ W := Bool.exists_bool.2 (W.mem_or_inv_mem t)
  have regular : (s b : Set K) ⊆ W :=
    (Algebra.adjoin_le_iff.1 (generates b).le).trans (W.integralOver_subset hW (by simpa using mem))
  have inside : (s b : Set K) ⊆ chart F (graphCoordinates T) j :=
    (Set.subset_inter (Set.subset_iUnion _ b) regular).trans subset_chart
  -- The chart contains the normal ring that `s b` generates. So every valuation ring that contains
  -- it, in particular `K`, is a localisation of it, and it is smooth.
  have le := (generates b).ge.trans (Algebra.adjoin_le inside)
  have normal (O : ValuationSubring K) (hO) := coe_localAt_eq le (W := O) hO
  have : Algebra.FiniteType F (chart F (graphCoordinates T) j) :=
    .adjoin_of_finite (Set.finite_range _)
  exact ⟨j, ⟨graphCoordinates_ne_zero, normal W subset⟩, smooth_of_coe_localAt_eq normal,
    localAt_top_eq_top_iff.1 (SetLike.coe_injective (normal ⊤ le_top))⟩

/-! ### The smooth proper curve of a function field -/

/-- Let `F` have characteristic zero and be algebraically closed in `K`. A model in `K`, that is, an
`F`-scheme with a schematically dense `K`-point over `F`, is geometrically integral. -/
theorem _root_.AlgebraicGeometry.IsModel.geometricallyIntegral [CharZero F]
    [IsIntegrallyClosedIn F K] {X : Scheme.{0}} {s : X ⟶ Spec (.of F)} {η : Spec (.of K) ⟶ X}
    (h : IsModel s η) : GeometricallyIntegral s := by
  have := h.isSchemeTheoreticallyDominant
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro L _ _ Y p q square
  -- The base change of `Spec K` is the spectrum of the domain `L ⊗ K`.
  have outer := (IsPullback.of_hasPullback η p).paste_vert square
  rw [h.comp_eq] at outer
  have : IsIntegral (pullback η p) :=
    .of_isIso (outer.flip.isoPullback ≪≫ pullbackSpecIso F L K).inv
  -- It is dense in the base change `Y` of `X`, because `Y` is flat over `X`.
  have : Flat p := MorphismProperty.of_isPullback square.flip inferInstance
  exact .of_isSchemeTheoreticallyDominant (pullback.snd η p)

variable [IsFunctionField F K]

variable (F) in
/-- Let `R` be a ring with fraction field `F`, and let `B ⊆ K` be a finitely presented `R`-algebra
whose fraction field `K` is a function field of one variable over `F`. If `B` is smooth over `R` at
a prime `p`, then `B[1/s]` has one étale coordinate for some `s ∉ p`. -/
theorem exists_isEtaleCoordinates_away [Algebra R F] [IsFractionRing R F] [Algebra R K]
    [IsScalarTower R F K] {B : Subalgebra R K} [IsFractionRing B K]
    [Algebra.FinitePresentation R B] (p : Ideal B) [p.IsPrime] [Algebra.IsSmoothAt R p] :
    ∃ s ∉ p, ∃ u : Fin 1 → Localization.Away s, Algebra.IsEtaleCoordinates R u := by
  -- The number of étale coordinates is the transcendence degree.
  obtain ⟨s, hs, n, u, hu⟩ := Algebra.IsSmoothAt.exists_isEtaleCoordinates R p
  have := (IsFractionRing.injective R F).isDomain
  have := IsLocalization.Away.isDomain (Localization.Away s)
    (ne_of_mem_of_not_mem p.zero_mem hs).symm
  have : FaithfulSMul R K := .trans R F K
  have : FaithfulSMul B (Localization.Away s) := Module.IsTorsionFree.to_faithfulSMul
  have := IsLocalization.isAlgebraic (Localization.Away s) (.powers s)
  have := IsLocalization.isAlgebraic F (nonZeroDivisors R)
  have count : (n : Cardinal) = 1 :=
    calc (n : Cardinal)
      _ = Algebra.trdeg R (Localization.Away s) := by
        simpa using hu.isTranscendenceBasis.lift_cardinalMk_eq_trdeg
      _ = Algebra.trdeg R B := Algebra.trdeg_eq_of_isAlgebraic R B _
      _ = Algebra.trdeg R K := Algebra.trdeg_eq_of_isFractionRing R B K
      _ = Algebra.trdeg F K := by rw [← trdeg_add_eq R F, trdeg_eq_zero, zero_add]
      _ = 1 := IsFunctionField.trdeg_eq F K
  obtain rfl : n = 1 := mod_cast count
  exact ⟨s, hs, u, hu⟩

variable [CharZero F] [IsIntegrallyClosedIn F K]

variable (F K) in
/-- **The curve of a function field.** Let `K` be a function field of one variable over a field `F`
of characteristic zero that is algebraically closed in `K`. Then `K` is isomorphic over `F` to the
function field of a smooth proper geometrically integral curve. -/
theorem exists_smoothCurve : ∃ C : SmoothCurve F, Nonempty (K ≃ₐ[F] C.field) := by
  -- Take the closure `X` of an embedding `ρ`. Each point is the centre of a valuation ring `W`, and
  -- lies in the smooth chart that `W` contains. Near the point this chart has one étale coordinate.
  obtain ⟨ι, _, ρ, embeds⟩ := exists_smooth_chart_localAt_eq F K
  obtain ⟨j, ⟨ne, -⟩, -, fractions : IsFractionRing (chart F ρ j) K⟩ := embeds ⊤ fun _ ↦ trivial
  obtain ⟨X, s, η, h, U, proper, isChart⟩ :=
    exists_isModel_isAffineChart_adjoin F ρ (Function.ne_iff.2 ⟨j, ne⟩)
  have integral : GeometricallyIntegral s := h.geometricallyIntegral
  have smooth : SmoothOfRelativeDimension 1 s := by
    refine smoothOfRelativeDimension_one fun y ↦ ?_
    obtain ⟨W, centre : IsCentre η W y⟩ := h.exists_isCentre y
    obtain ⟨i, ⟨ne, eq⟩, _, _⟩ := embeds W (h.isOver_of_isCentre centre)
    have hU := isChart i ne
    have hy : y ∈ U i := hU.mem_of_subset centre (subset_localAt_adjoin.trans eq.le)
    obtain ⟨p, rfl⟩ := hU.range_fromSpec.ge hy
    obtain ⟨a, ha, u, hu⟩ := exists_isEtaleCoordinates_away F p.asIdeal
    let c := hU.toAffineChart
    exact ⟨c.away a, u, c.mem_range_away p ha, hu⟩
  -- So `X` is a smooth proper curve. Its function field is the fraction field of the chart `j`.
  have := h.isIntegral
  let := (Scheme.constants s).toAlgebra
  exact ⟨⟨X, s⟩, (isChart j ne).nonempty_algEquiv_functionField rfl⟩

end Curve

/-! ### Proper models of a curve -/

namespace SmoothCurve

open Curve

variable (C : SmoothCurve F) (R) [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

/-- **Proper models as closures.** Let `R` be a Dedekind domain with fraction field `F`. Let the
functions `ρ i` embed the curve `C` in projective space: each valuation ring over `F` is a local
ring of some `F[ρ i / ρ j : i]`. Then the closure of `C` over `R` is a proper flat `R`-scheme with
generic fibre `C`, and it has the charts `R[ρ i / ρ j : i]`. -/
theorem exists_proper_model_chart [Algebra R C.field] [IsScalarTower R F C.field] {ι : Type}
    [Finite ι] {ρ : ι → C.field} (embeds : ∀ W : ValuationSubring C.field, W.IsOver F →
      ∃ j, ρ j ≠ 0 ∧ (localAt (chart F ρ j) W : Set C.field) = W) :
    ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) (h : IsModel f (C.generic ≫ i))
      (U : ι → 𝒳.Opens), IsPullback i C.hom f (Spec.algebraMap R F) ∧
        IsProper f ∧ Flat f ∧ ∀ j, ρ j ≠ 0 → h.IsAffineChart (U j) (chart R ρ j) := by
  -- Let `𝒳` be the closure of the point `ρ`. Its generic point `η` lifts to a dense point `ξ` of
  -- the generic fibre `Y`. We show that `Y` is normal, so that it is the curve.
  obtain ⟨j, ne, -⟩ := embeds ⊤ fun _ ↦ trivial
  obtain ⟨𝒳, f, η, h, U, proper, isChart⟩ :=
    exists_isModel_isAffineChart_adjoin R ρ (Function.ne_iff.2 ⟨j, ne⟩)
  have : IsSchemeTheoreticallyDominant η := h.isSchemeTheoreticallyDominant
  let g := Spec.algebraMap R F
  let p := pullback.fst f g
  have square := IsPullback.of_hasPullback f g
  obtain ⟨ξ, ξ_p : ξ ≫ p = η, ξ_snd⟩ :=
    square.exists_lift η (Spec.algebraMap F _) (by rw [h.comp_eq, Spec.algebraMap_comp])
  have restricts : IsPullback (𝟙 _) ξ η p := .of_horiz_isIso_mono ⟨by simp [ξ_p]⟩
  have hY : IsModel (pullback.snd f g) ξ := ⟨.of_isPullback restricts, ξ_snd⟩
  -- A valuation ring `W` is a local ring of a chart over `F`, whose generators are regular at the
  -- centre `y` of `W`.
  have normal (W y) (hW : Dominates W (hY.stalk y)) : (W : Set C.field) ⊆ hY.stalk y := by
    obtain ⟨j, ne, eq⟩ := embeds W (.of_subalgebra_subset hW.subset)
    have below : IsCentre η W (p y) := ξ_p ▸ (hY.isCentre_of_dominates hW).comp p
    have hy : p y ∈ U j := (isChart j ne).mem_of_subset below (subset_localAt_adjoin.trans eq.le)
    have regular : chart F ρ j ≤ hY.stalk y := Algebra.adjoin_le <| Set.range_subset_iff.2 fun l ↦
      h.map_mem_stalk hY (i := .id _) (by simpa) ((isChart j ne).le_stalk hy (div_mem_chart ρ l j))
    exact eq.ge.trans (hW.localAt_le regular)
  obtain ⟨i, fibre, rfl⟩ : ∃ i : C.X ⟶ 𝒳, IsPullback i C.hom f g ∧ C.generic ≫ i = η :=
    ξ_p ▸ C.exists_isPullback_of_isModel square hY normal
  -- The rings of affine open sets are torsion-free, hence flat.
  have : FaithfulSMul R C.field := .trans R F C.field
  have flat : Flat f := Curve.AffineChart.of_cover @Flat fun y ↦
    have ⟨_, _, hy, chart⟩ := h.exists_isAffineChart y
    ⟨chart.toAffineChart, chart.range_fromSpec.ge hy, RingHom.flat_algebraMap_iff.2 inferInstance⟩
  exact ⟨𝒳, f, i, h, U, fibre, proper, flat, isChart⟩

/-- **Existence of proper models.** Let `R` be a Dedekind domain with perfect fraction field `F`.
Every smooth proper curve over `F` is the generic fibre of a proper `R`-scheme. The proof takes its
closure in a projective space over `R`; `exists_proper_model_chart` also states flatness and
charts. -/
theorem exists_proper_model [PerfectField F] :
    ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳),
      IsPullback i C.hom f (Spec.algebraMap R F) ∧ IsProper f := by
  -- Embed the curve in projective space over `F`, and take its closure over `R`.
  algebraize [(algebraMap F C.field).comp (algebraMap R F)]
  obtain ⟨ι, _, ρ, embeds⟩ := exists_smooth_chart_localAt_eq F C.field
  obtain ⟨𝒳, f, i, -, -, fibre, proper, -⟩ := C.exists_proper_model_chart R fun W hW ↦
    (embeds W hW).imp fun _ ↦ And.left
  exact ⟨𝒳, f, i, fibre, proper⟩

end SmoothCurve


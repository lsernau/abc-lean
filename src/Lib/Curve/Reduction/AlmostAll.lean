import Definitions.Curve.Pair
import Lib.Field.FiniteExtension.ReducedEtale
import Lib.Curve.Scheme.OfFunctionField

/-!
# Good reduction at almost all primes

This file proves that a curve, with a finite set of points on it, has good reduction at almost all
primes.

Let `R` be a Dedekind domain with perfect fraction field `F`, `C` a smooth proper curve over `F` and
`T` a finite closed subset of `C`. At all but finitely many primes, `C` has a smooth proper model in
which `T` extends to an étale closed subscheme (`SmoothCurve.finite_setOf_not_hasEtaleReduction`).
Indeed the smooth locus is open, so a proper scheme with smooth generic fibre is smooth at almost
all primes (`eventually_smooth_pullback`); this is applied to any proper model and to the reduced
closure of `T` in it. The result shows that the sets of bad primes in
`New.Curves.CanonicalClass.NumberField.ReductionWeight` and `New.Curves.SharpMordell` are finite.

Reference: Green, Roquette, An introduction to Deuring's theory of constant reductions, Contemp.
Math. 767, 2021, Thm 23; Grothendieck, EGA IV, 1966–67, §8, §17.
-/

open CategoryTheory AlgebraicGeometry Limits IsDedekindDomain
open Curve (AffineChart exists_affineChart)
open scoped TensorProduct nonZeroDivisors

namespace AlgebraicGeometry

variable {R F : Type} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F] {X Y : Scheme.{0}}
  {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of F)} {i : Y ⟶ X}

/-! ### Spreading out from the generic fibre -/

/-- A scheme over `R` and its generic fibre have the same local rings at the points of the fibre. -/
theorem isIso_stalkMap_genericFibre (fibre : IsPullback i g f (Spec.algebraMap R F)) (y : Y) :
    IsIso (i.stalkMap y) := by
  -- Like `Spec F ⟶ Spec R`, the map `i` is onto and flat on stalks. A flat local map is injective.
  have : IsPreimmersion i := MorphismProperty.of_isPullback fibre.flip inferInstance
  have : Flat i := MorphismProperty.of_isPullback fibre.flip inferInstance
  have faithful : (i.stalkMap y).hom.FaithfullyFlat :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ (_) _ _ (Flat.stalkMap i y) (i.prop y)
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨faithful.injective, i.stalkMap_surjective y⟩

/-- Let `X` be locally of finite presentation over `R`, with generic fibre `Y` smooth over the
fraction field. Then every point of `Y` lies in the smooth locus of `X` over `R`. -/
theorem mem_smoothLocus_of_smooth_genericFibre [LocallyOfFinitePresentation f] [Smooth g]
    (fibre : IsPullback i g f (Spec.algebraMap R F)) (y : Y) : i y ∈ f.smoothLocus := by
  -- On the local rings, `f` at `i y` and `g` at `y` agree up to isomorphisms.
  have respects := RingHom.FormallySmooth.respectsIso.{0}
  have := isIso_stalkMap_genericFibre fibre y
  have := isIso_stalkMap_genericFibre (R := R) .of_id_snd (g y)
  have smooth : ((g ≫ Spec.algebraMap R F).stalkMap y).hom.FormallySmooth := by
    rw [Scheme.Hom.stalkMap_comp]
    exact (respects.cancel_left_isIso ..).2 (g.smoothLocus_eq_top.ge trivial)
  rw [← fibre.w, Scheme.Hom.stalkMap_comp] at smooth
  exact (respects.cancel_right_isIso ..).1 smooth

/-- **Spreading out.** Let `X` be universally closed and locally of finite presentation over a
Dedekind domain `R`, with smooth generic fibre. Then the base change of `X` to the local ring is
smooth for all but finitely many primes of `R`. -/
theorem eventually_smooth_pullback [IsDedekindDomain R] [UniversallyClosed f]
    [LocallyOfFinitePresentation f] [Smooth g] (fibre : IsPullback i g f (Spec.algebraMap R F)) :
    ∀ᶠ l : HeightOneSpectrum R in .cofinite, ∀ {X'} {p : X' ⟶ X} {f'},
      IsPullback p f' f (Spec.algebraMap R (l.valuationSubringAtPrime F)) → Smooth f' := by
  -- The image of the points outside the smooth locus `U` is closed and misses the generic point, so
  -- it misses a basic open set `D(r)` with `r ≠ 0`.
  let U := f.smoothLocus
  have generic : Spec.algebraMap R F default ∈ (f '' (U : Set X)ᶜ)ᶜ := by
    rintro ⟨x, hx, eq⟩
    obtain ⟨y, rfl, -⟩ := Scheme.exists_preimage_of_isPullback fibre x _ eq
    exact hx (mem_smoothLocus_of_smooth_genericFibre fibre y)
  obtain ⟨_, ⟨r, rfl⟩, mem, subset⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open generic
      (f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl
  have ne_zero : r ≠ 0 := by
    rintro rfl
    exact mem (zero_mem _)
  -- If `r ∉ l`, then `r` is a unit of the local ring `O`, so `Spec O` maps into `D(r)` and the base
  -- change of `X` to `O` is also that of `U`.
  filter_upwards [HeightOneSpectrum.eventually_notMem ne_zero] with l hl X' p f' square
  let O := l.valuationSubringAtPrime F
  have unit : IsUnit (algebraMap R O r) :=
    IsLocalization.map_units (M := l.asIdeal.primeCompl) O ⟨r, hl⟩
  have range_le : Set.range p ⊆ Set.range U.ι := by
    rw [U.range_ι, Set.range_subset_iff]
    exact fun x ↦ by_contra fun hx ↦
      subset ((f' x).asIdeal.notMem_of_isUnit unit) ⟨p x, hx, congr($(square.w) x)⟩
  have smooth : Smooth (U.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact U.ι_preimage_self
  simpa using MorphismProperty.of_isPullback
    ((IsOpenImmersion.isPullback_lift_id _ U.ι range_le).paste_vert square) smooth

/-- A smooth scheme over `R` whose generic fibre is étale over the fraction field is étale over
`R`. -/
theorem etale_of_smooth_of_etale_genericFibre [Smooth f] [Etale g]
    (fibre : IsPullback i g f (Spec.algebraMap R F)) : Etale f := by
  -- For the ring `B` of a chart, the module of differentials is projective over `B`, so flat over
  -- `R`, so it embeds in that of the generic fibre, which is zero.
  refine AffineChart.of_cover @Etale fun x ↦ ?_
  obtain ⟨c, mem⟩ := exists_affineChart f x
  let B := c.Ring
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := F) (B := B)
  have : Algebra.Etale F (F ⊗[R] B) := (c.baseChange fibre).etale
  have : Subsingleton (F ⊗[R] Ω[B⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivBase R F B (F ⊗[R] B)).subsingleton
  have : Module.Flat R Ω[B⁄R] := .trans R B _
  have : Algebra.FormallyUnramified R B :=
    ⟨(Module.Flat.tensorProduct_mk_injective R Ω[B⁄R] F).subsingleton⟩
  exact ⟨c, mem, RingHom.etale_algebraMap.2 .of_formallyUnramified_of_flat⟩

/-- Let `X` be reduced, and let its generic fibre be locally of finite type over the perfect
fraction field and have finitely many points. Then the generic fibre is étale. -/
theorem etale_genericFibre_of_isReduced [PerfectField F] [IsReduced X] [LocallyOfFiniteType g]
    [Finite Y] (fibre : IsPullback i g f (Spec.algebraMap R F)) : Etale g := by
  -- The generic fibre is reduced, and the ring of each of its charts is finite over `F`.
  have (y : Y) : _root_.IsReduced (Y.presheaf.stalk y) :=
    have := isIso_stalkMap_genericFibre fibre y
    isReduced_of_injective (inv (i.stalkMap y)).hom (ConcreteCategory.bijective_of_isIso _).1
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  have : LocallyQuasiFinite g := .of_finite_preimage_singleton g fun _ ↦ Set.toFinite _
  refine AffineChart.of_cover @Etale fun y ↦ (exists_affineChart g y).imp fun c mem ↦ ⟨mem, ?_⟩
  have : Module.Finite F c.Ring := .of_quasiFinite
  have : _root_.IsReduced c.Ring := (affine_isReduced_iff _).1 (isReduced_of_isOpenImmersion c.ι)
  exact RingHom.etale_algebraMap.2 (Algebra.etale_of_isReduced F _)

/-! ### The closure of a finite set of closed points -/

/-- The closed subscheme defined by the functions that vanish on a closed set is reduced. -/
instance (Z : TopologicalSpace.Closeds X) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have (U : X.affineOpens) : IsReduced (I.subschemeCover.openCover.X U) :=
    (affine_isReduced_iff (.of (Γ(X, U) ⧸ I.ideal U))).2
      ((Ideal.isRadical_iff_quotient_reduced _).1 (PrimeSpectrum.isRadical_vanishingIdeal _))
  exact @IsReduced.of_openCover _ I.subschemeCover.openCover this

/-- Let the generic fibre `Y` of `X` be locally of finite type over the perfect fraction field `F`
of `R`. For each finite closed subset `T` of `Y` there is a closed subscheme of `X` whose generic
fibre is étale over `F` and has `T` as its set of points. -/
theorem exists_isClosedImmersion_etale_genericFibre [PerfectField F] [LocallyOfFiniteType g]
    (fibre : IsPullback i g f (Spec.algebraMap R F)) {T : Set Y} (finite : T.Finite)
    (closed : IsClosed T) : ∃ (Z : Scheme.{0}) (z : Z ⟶ X), IsClosedImmersion z ∧
      i ⁻¹' Set.range z = T ∧ Etale (pullback.snd z i ≫ g) := by
  -- Take the reduced closure. Its generic fibre embeds in `T`.
  have : IsPreimmersion i := MorphismProperty.of_isPullback fibre.flip inferInstance
  let z := (Scheme.IdealSheafData.vanishingIdeal (.closure (i '' T))).subschemeι
  have preimage_eq : i ⁻¹' Set.range z = T := by
    simpa [z, closed.closure_eq] using (i.isEmbedding.closure_eq_preimage_closure_image T).symm
  have : Finite ↥(pullback z i) := (Set.finite_range_iff (pullback.snd z i).isEmbedding.injective).1
    (by rwa [Scheme.Pullback.range_snd, preimage_eq])
  exact ⟨_, z, inferInstance, preimage_eq,
    etale_genericFibre_of_isReduced ((IsPullback.of_hasPullback z i).paste_vert fibre)⟩

end AlgebraicGeometry

/-! ### Curves -/

namespace SmoothCurve

open Curve

variable {F : Type} [Field F] [PerfectField F] (C : SmoothCurve F) (R : Type) [CommRing R]
  [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

/-- **Good reduction at almost all primes.** Let `T` be a finite closed subset of `C`. At all but
finitely many primes of the Dedekind domain `R`, the curve has a smooth proper model in which `T`
extends to an étale closed subscheme. -/
theorem finite_setOf_not_hasEtaleReduction {T : Set C.X} (finite : T.Finite) (closed : IsClosed T) :
    {l : HeightOneSpectrum R | ¬C.HasEtaleReduction T (l.valuation F).valuationSubring}.Finite := by
  -- A proper model `𝒳` and the closure `Z` of `T` are smooth over almost all local rings `O`.
  obtain ⟨𝒳, f, i, fibre, _⟩ := C.exists_proper_model R
  obtain ⟨Z, z, _, rfl, _⟩ := exists_isClosedImmersion_etale_genericFibre fibre finite closed
  have fibre_divisor := (IsPullback.of_hasPullback z i).paste_vert fibre
  rw [← Filter.eventually_cofinite]
  filter_upwards [eventually_smooth_pullback fibre, eventually_smooth_pullback fibre_divisor]
    with l smooth smooth_divisor
  rw [← l.valuationSubringAtPrime_eq_valuationSubring]
  let O := l.valuationSubringAtPrime F
  have model := IsPullback.of_hasPullback f (Spec.algebraMap R O)
  have divisor := (IsPullback.of_hasPullback z _).paste_vert model
  -- Base change to `O` keeps the generic fibres. That of `Z` is étale, so `Z` is étale over `O`.
  rw [← Spec.algebraMap_comp R O F] at fibre fibre_divisor
  have := smooth_divisor divisor
  refine ⟨_, _, _, _, _, smooth model, inferInstance, fibre.of_right' model, inferInstance,
    etale_of_smooth_of_etale_genericFibre (fibre_divisor.of_right' divisor), ?_⟩
  -- `Z` and its base change meet the generic fibre in the same points.
  ext x
  simp only [Scheme.Pullback.range_snd, Set.mem_preimage, ← Scheme.Hom.comp_apply,
    IsPullback.lift_fst]

/-- The curve `C` has a smooth proper model at all but finitely many primes of the Dedekind domain
`R`. -/
theorem finite_setOf_not_hasGoodReduction :
    {l : HeightOneSpectrum R | ¬C.HasGoodReduction (l.valuation F).valuationSubring}.Finite :=
  (C.finite_setOf_not_hasEtaleReduction R Set.finite_empty isClosed_empty).subset
    fun _ bad ⟨𝒳, _, t, i, _, smooth, proper, fibre, _⟩ ↦ bad ⟨𝒳, t, i, smooth, proper, fibre⟩

end SmoothCurve

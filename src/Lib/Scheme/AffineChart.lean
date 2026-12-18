import Lib.CommAlg.Etale.Coordinates
import Lib.Scheme.Value

/-!
# Affine charts of a scheme over a ring

This file translates local statements on a scheme `f : 𝒳 → Spec A` into commutative algebra.
An *affine chart* (`Curve.AffineChart`) is an `A`-algebra with an open immersion over `A` of its
spectrum into `𝒳`; the algebra need not be literally a ring of sections of `𝒳`. If `f` is flat,
smooth, étale or the like, the ring of each chart has the same property over `A`. The points of a
chart with values in an `A`-algebra are the homomorphisms from its ring
(`AffineChart.exists_point_eq`), and base change is the tensor product (`AffineChart.baseChange`).
Conversely, a property of morphisms that is defined on affine open sets, such as flatness, holds for
`f` if the rings of a covering family of charts have it (`AffineChart.of_cover`). The file also
shows that the target of a quasi-compact, scheme-theoretically dominant morphism is integral if the
source is (`IsIntegral.of_isSchemeTheoreticallyDominant`). These facts are used for limits of points
(`Lib.Scheme.LimitPoint`) and for models of function fields and of curves (`Lib.Scheme.Model`).
-/

open CategoryTheory Limits CommRingCat
open IsLocalRing (closedPoint)
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry

/-! ### Points that factor through the spectrum of a ring -/

/-- A point with values in a local ring factors through an affine chart that contains the image of
the closed point. -/
theorem exists_eq_specMap_comp {X : Scheme.{0}} {A O : Type} [CommRing A] [CommRing O]
    [IsLocalRing O] (v : Spec (.of A) ⟶ X) [IsOpenImmersion v] (t : Spec (.of O) ⟶ X)
    (ht : t (closedPoint O) ∈ Set.range v) : ∃ ψ : A →+* O, t = Spec.map (ofHom ψ) ≫ v := by
  have range_subset : Set.range t ⊆ Set.range v := Set.range_subset_iff.2 fun _ ↦
    (Scheme.preimage_eq_top_of_closedPoint_mem t (U := v.opensRange) ht).ge trivial
  exact ⟨(Spec.preimage (IsOpenImmersion.lift v t range_subset)).hom, by simp⟩

/-- Let `Spec B` be an open subscheme of `X`. At the point given by `φ : B → K`, the values of the
sections over `Spec B` are the elements of the image of `φ`. -/
theorem range_sectionValue_specMap_comp {X : Scheme.{0}} {B K : Type} [CommRing B] [CommRing K]
    (v : Spec (.of B) ⟶ X) [IsOpenImmersion v] (φ : B →+* K) :
    Set.range (sectionValue (Spec.map (ofHom φ) ≫ v) v.opensRange) = Set.range φ := by
  let e : Γ(X, v ''ᵁ ⊤) ≃+* B := (v.appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
  rw [← v.image_top_eq_opensRange, ← e.surjective.range_comp]
  refine congrArg Set.range (funext fun s ↦ ?_)
  calc _ = sectionValue (Spec.map (ofHom φ)) ⊤ ((v.appIso ⊤).hom s) := by
        rw [v.appIso_hom', sectionValue_appLE le_top]
    _ = φ (e s) := sectionValue_specMap φ _

/-- Let `z` and `q` be points of an `R`-scheme with values in the `R`-algebras `A` and `B`. If `q`
factors through `z`, then it does so by an `R`-algebra homomorphism from `A` to `B`. -/
theorem exists_algHom_comp_eq {Y : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {t : Y ⟶ Spec (.of R)} {z : Spec (.of A) ⟶ Y} {q : Spec (.of B) ⟶ Y}
    (hz : z ≫ t = Spec.algebraMap R A) (hq : q ≫ t = Spec.algebraMap R B)
    (factors : ∃ r, r ≫ z = q) :
    ∃ φ : A →ₐ[R] B, Spec.map (ofHom φ.toRingHom) ≫ z = q := by
  obtain ⟨r, rfl⟩ := factors
  -- The factor `r` lies over `R`, so it comes from a homomorphism of `R`-algebras.
  obtain ⟨φ, eq⟩ := Spec.homEquivAlgHom.symm.surjective ⟨r, by simpa [hz] using hq⟩
  exact ⟨φ, congr(($eq).1 ≫ z)⟩

/-- Let `Z` be the base change of `X ⟶ T` along `Spec E ⟶ Spec R ⟶ T`, where the second map is a
monomorphism, and let `μ : Spec B ⟶ X` lie over `Spec R`. Then the fibre product of `Z` and `Spec B`
over `X` is `Spec (E ⊗[R] B)`, as a scheme over `E`. -/
theorem exists_isPullback_spec_tensorProduct {X T Z : Scheme.{0}} {π : X ⟶ T} {R E B : Type}
    [CommRing R] [CommRing E] [CommRing B] [Algebra R E] [Algebra R B]
    {v : Spec (.of R) ⟶ T} [Mono v] {fst : Z ⟶ X} {snd : Z ⟶ Spec (.of E)}
    (hZ : IsPullback fst snd π (Spec.algebraMap R E ≫ v)) {μ : Spec (.of B) ⟶ X}
    (hμ : μ ≫ π = Spec.algebraMap R B ≫ v) :
    ∃ ν : Spec (.of (E ⊗[R] B)) ⟶ Z,
      IsPullback ν (Spec.map (ofHom Algebra.TensorProduct.includeRight.toRingHom)) fst μ ∧
        ν ≫ snd = Spec.algebraMap E (E ⊗[R] B) := by
  -- It is the fibre product over `Spec R`, hence over `T`, because `v` is a monomorphism.
  have outer : IsPullback (Spec.algebraMap E (E ⊗[R] B))
      (Spec.map (ofHom Algebra.TensorProduct.includeRight.toRingHom))
      (Spec.algebraMap R E ≫ v) (μ ≫ π) := by
    rw [hμ]
    exact .of_isLimit <| PullbackCone.isLimitOfCompMono _ _ v _
      (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_tensorProduct R E B)).isLimit
  exact ⟨_, outer.of_right' hZ.flip, hZ.flip.lift_fst _ _ _⟩

/-! ### Dense integral parts -/

/-- The target of a quasi-compact, scheme-theoretically dominant morphism from an integral scheme is
integral. -/
theorem IsIntegral.of_isSchemeTheoreticallyDominant {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [IsIntegral X] : IsIntegral Y where
  nonempty := .map f inferInstance
  component_integral U hU :=
    -- The sections over `U` embed in the domain of sections over the nonempty set `f⁻¹ U`.
    have : Nonempty (f ⁻¹ᵁ U) :=
      nonempty_subtype.2 (f.denseRange.exists_mem_open U.isOpen (nonempty_subtype.1 hU))
    (f.app_injective U).isDomain

end AlgebraicGeometry

/-! ### Affine charts -/

namespace Curve

open AlgebraicGeometry Algebra TensorProduct

variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}}

/-- An affine chart of the `A`-scheme `𝒳`: an `A`-algebra with an open immersion, over `A`, of its
spectrum into `𝒳`. It describes an affine open set by any ring isomorphic to its ring of
sections. -/
structure AffineChart (f : 𝒳 ⟶ Spec (.of A)) where
  /-- The ring of the chart. -/
  Ring : Type
  /-- The ring of the chart is commutative. -/
  [commRing : CommRing Ring]
  /-- The ring of the chart is an `A`-algebra. -/
  [algebra : Algebra A Ring]
  /-- The map from the spectrum of the ring to the scheme. -/
  ι : Spec (.of Ring) ⟶ 𝒳
  /-- The map is an open immersion. -/
  [isOpenImmersion : IsOpenImmersion ι]
  /-- The immersion is a morphism over `A`. -/
  ι_comp : ι ≫ f = Spec.algebraMap A Ring

attribute [instance] AffineChart.commRing AffineChart.algebra AffineChart.isOpenImmersion

instance (p : Spec (.of A)) : p.asIdeal.IsPrime := p.isPrime

variable {f : 𝒳 ⟶ Spec (.of A)}

namespace AffineChart

variable (f) in
/-- An affine open set `U` as an affine chart, with the ring `Γ(𝒳, U)`. -/
abbrev ofIsAffineOpen {U : 𝒳.Opens} (hU : IsAffineOpen U) : AffineChart f where
  Ring := Γ(𝒳, U)
  algebra := (f.constSection U).toAlgebra
  ι := hU.fromSpec
  isOpenImmersion := hU.isOpenImmersion_fromSpec
  ι_comp := hU.fromSpec_comp_eq_specMap_constSection f

variable (c : AffineChart f) (p : Spec (.of c.Ring))

/-- Let `P` be a property of morphisms that is defined on affine open sets by the property `Q` of
ring homomorphisms, such as being flat or smooth. If `f` has `P`, the ring of each chart has `Q`. -/
theorem of_hasRingHomProperty (P : MorphismProperty Scheme.{0})
    {Q : ∀ {A B : Type} [CommRing A] [CommRing B], (A →+* B) → Prop} [HasRingHomProperty P Q]
    (hf : P f) : Q (algebraMap A c.Ring) := by
  have comp := HasRingHomProperty.comp_of_isOpenImmersion P c.ι f hf
  rwa [c.ι_comp, HasRingHomProperty.Spec_iff (P := P)] at comp

/-- The ring of a chart of an `A`-scheme locally of finite type is of finite type over `A`. -/
instance finiteType [LocallyOfFiniteType f] : FiniteType A c.Ring :=
  RingHom.finiteType_algebraMap.1 (c.of_hasRingHomProperty @LocallyOfFiniteType ‹_›)

/-- The ring of a chart of an `A`-scheme locally of finite presentation is finitely presented. -/
instance finitePresentation [LocallyOfFinitePresentation f] : FinitePresentation A c.Ring :=
  RingHom.finitePresentation_algebraMap.1 (c.of_hasRingHomProperty @LocallyOfFinitePresentation ‹_›)

/-- The ring of a chart of a flat `A`-scheme is flat over `A`. -/
instance flat [Flat f] : Module.Flat A c.Ring :=
  RingHom.flat_algebraMap_iff.1 (c.of_hasRingHomProperty @Flat ‹_›)

/-- The ring of a chart of a smooth `A`-scheme is smooth over `A`. -/
instance smooth [AlgebraicGeometry.Smooth f] : Algebra.Smooth A c.Ring :=
  RingHom.smooth_algebraMap.1 (c.of_hasRingHomProperty @AlgebraicGeometry.Smooth ‹_›)

/-- The ring of a chart of an étale `A`-scheme is étale over `A`. -/
instance etale [AlgebraicGeometry.Etale f] : Algebra.Etale A c.Ring :=
  RingHom.etale_algebraMap.1 (c.of_hasRingHomProperty @AlgebraicGeometry.Etale ‹_›)

/-- The ring of a chart of a locally quasi-finite `A`-scheme is quasi-finite over `A`. -/
instance quasiFinite [LocallyQuasiFinite f] : QuasiFinite A c.Ring :=
  RingHom.quasiFinite_algebraMap.1 (c.of_hasRingHomProperty @LocallyQuasiFinite ‹_›)

/-- The image in `Spec A` of a point of a chart is the contraction to `A` of its prime ideal. -/
theorem asIdeal_apply : (f (c.ι p)).asIdeal = p.asIdeal.under A := by
  rw [← Scheme.Hom.comp_apply, c.ι_comp]
  rfl

/-! ### Points with values in an algebra -/

section Point

variable {S : Type} [CommRing S] [Algebra A S]

/-- The point of `𝒳` with values in `S` given by a homomorphism from the ring of a chart. -/
def point (ρ : c.Ring →ₐ[A] S) : Spec (.of S) ⟶ 𝒳 :=
  Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ c.ι

/-- The point given by a homomorphism of `A`-algebras is a morphism over `A`. -/
theorem point_comp (ρ : c.Ring →ₐ[A] S) : c.point ρ ≫ f = Spec.algebraMap A S := by
  rw [point, Category.assoc, c.ι_comp, Spec.map_comp_algebraMap]

/-- The point given by `ρ` maps the prime `q` to the point `p` of the chart if and only if
`ρ⁻¹ q = p`. -/
theorem point_apply_eq_iff {ρ : c.Ring →ₐ[A] S} {q : Spec (.of S)} :
    c.point ρ q = c.ι p ↔ q.asIdeal.comap ρ = p.asIdeal :=
  c.ι.isOpenEmbedding.injective.eq_iff.trans PrimeSpectrum.ext_iff

/-- The point with values in a field given by `ρ` lies at the kernel of `ρ`. -/
theorem point_closedPoint {k : Type} [Field k] [Algebra A k] (ρ : c.Ring →ₐ[A] k) :
    c.point ρ (IsLocalRing.closedPoint _) = c.ι ⟨RingHom.ker ρ, RingHom.ker_isPrime ρ⟩ :=
  (c.point_apply_eq_iff _).2 (congrArg (Ideal.comap ρ) IsLocalRing.maximalIdeal_eq_bot)

/-- The morphism `Spec S → 𝒳` given by `ρ` is étale if and only if `ρ` is étale. -/
theorem etale_point_iff {ρ : c.Ring →ₐ[A] S} :
    AlgebraicGeometry.Etale (c.point ρ) ↔ ρ.toRingHom.Etale := by
  refine .trans ?_ (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)
    (φ := CommRingCat.ofHom ρ.toRingHom))
  rw [point]
  exact ⟨fun _ ↦ .of_comp _ c.ι, fun _ ↦ inferInstance⟩

/-- A morphism `Spec S → 𝒳` over `A` whose image lies in a chart is given by a homomorphism of
`A`-algebras from the ring of the chart to `S`. -/
theorem exists_point_eq {x : Spec (.of S) ⟶ 𝒳}
    (hx : x ≫ f = Spec.algebraMap A S)
    (mem : ∀ q, x q ∈ Set.range c.ι) : ∃ ρ : c.Ring →ₐ[A] S, c.point ρ = x :=
  exists_algHom_comp_eq c.ι_comp hx
    ⟨_, IsOpenImmersion.lift_fac c.ι x (Set.range_subset_iff.2 mem)⟩

end Point

/-! ### Localisation -/

/-- The part of a chart where the function `s` is invertible, as a chart with the ring
`c.Ring[1 / s]`. -/
def away (s : c.Ring) : AffineChart f where
  Ring := Localization.Away s
  ι := c.point (IsScalarTower.toAlgHom A c.Ring _)
  isOpenImmersion := inferInstanceAs
    (IsOpenImmersion (Spec.algebraMap c.Ring _ ≫ c.ι))
  ι_comp := c.point_comp _

/-- A point of a chart at which `s` does not vanish lies in the chart where `s` is invertible. -/
theorem mem_range_away {s : c.Ring} (hs : s ∉ p.asIdeal) : c.ι p ∈ Set.range (c.away s).ι := by
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap c.Ring (Localization.Away s))) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).ge hs
  exact ⟨q, rfl⟩

/-! ### Smooth points -/

/-- The morphism `f` is formally smooth at a point of a chart if and only if the ring of the chart
is formally smooth over `A` at its prime (`IsSmoothAt`). -/
theorem formallySmooth_stalkMap_iff :
    (f.stalkMap (c.ι p)).hom.FormallySmooth ↔ IsSmoothAt A p.asIdeal := by
  have respects := RingHom.FormallySmooth.respectsIso.{0}
  let := Localization.AtPrime.algebraOfLiesOver (p.asIdeal.under A) p.asIdeal
  calc (f.stalkMap (c.ι p)).hom.FormallySmooth
    _ ↔ ((c.ι ≫ f).stalkMap p).hom.FormallySmooth := by
      rw [Scheme.Hom.stalkMap_comp]
      exact (respects.cancel_right_isIso _ (c.ι.stalkMap p)).symm
    _ ↔ FormallySmooth (Localization.AtPrime (p.asIdeal.under A))
        (Localization.AtPrime p.asIdeal) := by
      rw [c.ι_comp, ← RingHom.formallySmooth_algebraMap]
      exact respects.arrow_mk_iso_iff (Scheme.arrowStalkMapSpecIso _ p)
    _ ↔ IsSmoothAt A p.asIdeal := FormallySmooth.iff_restrictScalars.symm

/-! ### Base change -/

variable {A' : Type} [CommRing A'] [Algebra A A'] {𝒴 : Scheme.{0}} {g : 𝒴 ⟶ Spec (.of A')}
  {i : 𝒴 ⟶ 𝒳} (h : IsPullback i g f (Spec.algebraMap A A'))

include h in
/-- Let `𝒴` be the base change of `𝒳` along `A → A'`. The preimage in `𝒴` of the chart `c` is, as a
scheme over `A'`, the spectrum of `A' ⊗[A] c.Ring`. -/
theorem exists_isPullback_baseChange : ∃ j : Spec (.of (A' ⊗[A] c.Ring)) ⟶ 𝒴,
    IsPullback j (Spec.map (CommRingCat.ofHom (includeRight (R := A)).toRingHom)) i c.ι ∧
      j ≫ g = Spec.algebraMap A' _ :=
  exists_isPullback_spec_tensorProduct (v := 𝟙 _) (π := f)
    (by simpa using h) (by simpa using c.ι_comp)

/-- The base change of a chart along `A → A'`: the chart of `𝒴` with the ring `A' ⊗ c.Ring`. -/
def baseChange : AffineChart g where
  Ring := A' ⊗[A] c.Ring
  ι := (c.exists_isPullback_baseChange h).choose
  isOpenImmersion := MorphismProperty.of_isPullback
    (c.exists_isPullback_baseChange h).choose_spec.1.flip c.isOpenImmersion
  ι_comp := (c.exists_isPullback_baseChange h).choose_spec.2

/-- A point of the base change whose image lies in a chart lies in the base change of that chart. -/
theorem exists_baseChange_ι_eq {y : 𝒴} (hp : c.ι p = i y) : ∃ Q, (c.baseChange h).ι Q = y :=
  (Scheme.exists_preimage_of_isPullback (c.exists_isPullback_baseChange h).choose_spec.1 y p
    hp.symm).imp fun _ ↦ And.left

end AffineChart

/-! ### Covering by charts -/

variable (f) in
/-- Every point lies in an affine chart. -/
theorem exists_affineChart (y : 𝒳) : ∃ (c : AffineChart f) (p : Spec (.of c.Ring)), c.ι p = y := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  exact ⟨.ofIsAffineOpen f hU, hU.range_fromSpec.ge hy⟩

/-- Let `P` be a property of morphisms that is defined on affine open sets by the property `Q` of
ring homomorphisms. Then `f` has `P` if each point lies in a chart whose ring has `Q`. -/
theorem AffineChart.of_cover (P : MorphismProperty Scheme.{0})
    {Q : ∀ {A B : Type} [CommRing A] [CommRing B], (A →+* B) → Prop} [HasRingHomProperty P Q]
    (cover : ∀ y, ∃ c : AffineChart f, y ∈ Set.range c.ι ∧ Q (algebraMap A c.Ring)) : P f := by
  choose c mem holds using cover
  let 𝒰 : 𝒳.OpenCover := .mkOfCovers 𝒳 _ (fun y ↦ (c y).ι) fun y ↦ ⟨y, mem y⟩
  refine IsZariskiLocalAtSource.of_openCover 𝒰 fun y : 𝒳 ↦ ?_
  change P ((c y).ι ≫ f)
  rw [(c y).ι_comp]
  exact HasRingHomProperty.Spec_iff.2 (holds y)

/-- A scheme is smooth of relative dimension one over `A` if each of its points lies in a chart
with one étale coordinate. -/
theorem smoothOfRelativeDimension_one (cover : ∀ y, ∃ (c : AffineChart f) (u : Fin 1 → c.Ring),
    y ∈ Set.range c.ι ∧ IsEtaleCoordinates A u) : SmoothOfRelativeDimension 1 f := by
  refine AffineChart.of_cover (@SmoothOfRelativeDimension 1) fun y ↦ ?_
  obtain ⟨c, u, mem, hu⟩ := cover y
  -- The ring of the chart is standard smooth of relative dimension one.
  refine ⟨c, mem, RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).2 ?_)⟩
  simpa using hu.isStandardSmoothOfRelativeDimension

end Curve

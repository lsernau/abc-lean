import Definitions.Variety.Affine
import Theorems.BombieriLang
import Theorems.Bridge.Curves
import Theorems.Bridge.FermatCurve
import Theorems.Bridge.FermatForms
import Theorems.Bridge.MixedShimura
import Theorems.Bridge.ModularCurve
import Theorems.Bridge.ProjectiveLineHeights
import Theorems.Bridge.ThreePoints
import Theorems.Bridge.VarietySize
import Theorems.Bridge.WeilFunction
import Lib.Complex.Holomorphic.Kobayashi
import Lib.Curve.PlaneModel.Genus
import Lib.Curve.Reduction.AlmostAll
import Lib.Curve.Scheme.OfFunctionField
import Lib.NodalModel.Arithmetic.GenusTwo
import Lib.Projective.Canonical.Uniqueness
import New.Curves.CanonicalClass.Bounds
import New.Vojta.Inequality.Scheme.Constants

/-!
# Tests of the definitions

Where Mathlib lacks a notion, a file in `Definitions` defines it. A theorem about such a notion
could be true for a poor reason: nothing might satisfy the definition, or it might take a default
value. The theorems here show that the data asked for in hypotheses exist, compare definitions with
classical ones, and work out examples. Some such tests stand beside the theorems they serve, in the
other files. Not every definition is tested.
-/

namespace Theorems

/-! ### Curves: plane models, good reduction and the genus -/

open Curve in
/-- Every irreducible plane curve over an algebraically closed field of characteristic zero, other
than a vertical line, is a plane model of a smooth proper curve. So the curve `C` in
`Theorems.mordell_effective` and `Theorems.siegel_effective` exists for every geometrically
irreducible equation that involves `y`. -/
theorem exists_smoothCurve_isPlaneModel {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : MvPolynomial (Fin 2) k} (irreducible : Irreducible G) (ne : G.degreeOf 1 ≠ 0) :
    ∃ (C : SmoothCurve k) (x y : C.field), IsPlaneModel G x y := by
  obtain ⟨Ω, _, _, x, y, model⟩ := exists_isPlaneModel_of_irreducible irreducible ne
  have := model.isFunctionField
  obtain ⟨C, ⟨e⟩⟩ := exists_smoothCurve k Ω
  exact ⟨C, e x, e y, model.map e⟩

open Curve CategoryTheory in
/-- A plane model determines the smooth proper curve up to isomorphism over the base field. -/
theorem exists_iso_of_isPlaneModel {F : Type} [Field F] {C C' : SmoothCurve F}
    {G : MvPolynomial (Fin 2) F} {x y : C.field} {x' y' : C'.field} (model : IsPlaneModel G x y)
    (model' : IsPlaneModel G x' y') : ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom :=
  Bridge.exists_iso_of_isPlaneModel model model'

open Curve Polynomial in
/-- Over an algebraically closed field of characteristic zero, for `f` separable with
`(N - 1) deg f > 2 N`, the equation `y ^ N = f (x)` is a plane model of a smooth proper curve of
genus at least two. So the hypotheses of `Theorems.mordell_effective` can be met. -/
theorem exists_isPlaneModel_superelliptic {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {f : k[X]} {N : ℕ} (separable : f.Separable) (large : 2 * N < (N - 1) * f.natDegree) :
    ∃ (C : SmoothCurve k) (x y : C.field),
      IsPlaneModel (Bivariate.equivMvPolynomial k (X ^ N - Polynomial.C f)) x y ∧ 2 ≤ C.genus := by
  obtain ⟨Ω, _, _, x, y, model, two_le⟩ := exists_superelliptic_two_le_genus separable large
  have := model.isFunctionField
  obtain ⟨C, ⟨e⟩⟩ := exists_smoothCurve k Ω
  exact ⟨C, e x, e y, model.map e,
    two_le.trans_eq (C.genus_eq_genus_field.trans (genus_congr e)).symm⟩

open NumberField IsDedekindDomain in
/-- Every curve over a number field has good reduction outside some finite set of primes, so
`Theorems.shafarevich_effective` applies to every curve of genus at least two. -/
theorem exists_isGoodOutside {K : Type} [Field K] [NumberField K] (C : SmoothCurve K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), C.IsGoodOutside S :=
  ⟨(C.finite_setOf_not_hasGoodReduction (𝓞 K)).toFinset, fun _ h ↦ by simpa using h⟩

open Curve WithZero in
/-- **Riemann–Roch for divisors of large degree.** The genus `g`, defined by regular differentials,
is the genus of the Riemann–Roch theorem. Over an algebraically closed field, a divisor `D` is an
integer combination of places of the function field, that is, of normalised discrete valuations
trivial on the constants. If `deg D ≥ 2 g - 1`, the functions with poles bounded by `D` form a space
`L` of dimension `deg D + 1 - g`. -/
theorem riemannRoch_genus {k : Type} [Field k] [IsAlgClosed k] (C : SmoothCurve k)
    (D : {v : Valuation C.field ℤᵐ⁰ //
      Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k C.field a) = 1} →₀ ℤ)
    (large : 2 * C.genus - 1 ≤ D.degree)
    {L : Submodule k C.field} (mem_iff : ∀ f, f ∈ L ↔ ∀ v, v.1 f ≤ exp (D v)) :
    Module.finrank k L = D.degree + 1 - C.genus := by
  obtain rfl : L = Divisor.sections (k := k) D := SetLike.ext mem_iff
  have deg_eq : Divisor.deg (k := k) D = D.degree := Divisor.deg_eq_degree _
  rw [C.genus_eq_genus_field, ← deg_eq] at large ⊢
  exact Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg large

/-! ### Nodal models of curves and their Arakelov degrees -/

/-- A curve has a base change to every extension of its ground field. -/
theorem exists_isBaseChange {F : Type} [Field F] (C : SmoothCurve F) (E : Type) [Field E]
    [Algebra F E] : ∃ (C' : SmoothCurve E) (p : C'.X ⟶ C.X), SmoothCurve.IsBaseChange p :=
  C.exists_isBaseChange E

/-- In characteristic zero the genus does not change under extension of the ground field. -/
theorem genus_eq_of_isBaseChange {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    {C : SmoothCurve F} {C' : SmoothCurve E} {p : C'.X ⟶ C.X}
    (base : SmoothCurve.IsBaseChange p) : C'.genus = C.genus :=
  C'.genus_eq_genus_field.trans base.genus_eq

open CategoryTheory Limits AlgebraicGeometry NodalModel in
/-- The definition of a nodal model by charts is the usual one, over a Dedekind domain whose
fraction field is a number field: a proper flat scheme with generic fibre `C` is a nodal model if
and only if each point of each geometric fibre is smooth or an ordinary double point. -/
theorem isModel_iff_fibres {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A]
    [Algebra A E] [IsFractionRing A E] {C : SmoothCurve E} {𝒳 : Scheme} (f : 𝒳 ⟶ Spec (.of A))
    (i : C.X ⟶ 𝒳) :
    IsModel C f i ↔
      IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
        ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A))
          (y : ↥(pullback f o)),
          ((pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (pullback.snd f o) y 0 := by
  constructor
  · exact fun h ↦ ⟨h.fibre, h.proper, h.flat, fun _ _ _ ↦ h.formallySmooth_or_isNode⟩
  · rintro ⟨fibre, proper, flat, fibres⟩
    exact .of_fibres fibre fibres

open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain NodalModel in
/-- A nodal model over `𝓞 F` gives a nodal model over the local ring of `F` at each prime. -/
theorem exists_isModel_localRing {F : Type} [Field F] [NumberField F] {C : SmoothCurve F}
    {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 F))} {i : C.X ⟶ 𝒳} (model : IsModel C f i)
    (l : HeightOneSpectrum (𝓞 F)) :
    ∃ (𝒴 : Scheme) (h : 𝒴 ⟶ Spec (.of (l.valuation F).valuationSubring)) (j : C.X ⟶ 𝒴),
      IsModel C h j := by
  -- The geometric fibres of the base change are geometric fibres of the model.
  let φ : 𝓞 F →+* (l.valuation F).valuationSubring :=
    (algebraMap (𝓞 F) F).codRestrict _ fun a ↦ l.valuation_le_one a
  let g := Spec.map (CommRingCat.ofHom φ)
  obtain ⟨fibre, proper, flat, nodes⟩ := (isModel_iff_fibres f i).1 model
  have comp_eq : Spec.map (CommRingCat.ofHom (algebraMap (l.valuation F).valuationSubring F)) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) F)) := by
    rw [← Spec.map_comp]
    rfl
  rw [← comp_eq] at fibre
  refine ⟨_, pullback.snd f g, pullback.lift i _ (fibre.w.trans (Category.assoc ..).symm),
    (isModel_iff_fibres _ _).2 ⟨?_, inferInstance, inferInstance, fun k _ _ o y ↦ ?_⟩⟩
  · exact .of_right (by simpa using fibre) (by simp) (.of_hasPullback f g)
  · let e := pullbackLeftPullbackSndIso f g o
    have he : e.hom ≫ pullback.snd f (o ≫ g) = pullback.snd _ o := by simp [e]
    rw [← he]
    obtain smooth | ⟨Y, u, v, z, hu, hv, comm, hz, mem⟩ := nodes k (o ≫ g) (e.hom y)
    · left
      rw [Scheme.Hom.stalkMap_comp]
      exact smooth.comp (.of_bijective (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap y)))
    · right
      exact ⟨Y, u ≫ e.inv, v, z, inferInstance, hv, by simpa using comm, by simp [hz], mem⟩

open AlgebraicGeometry NodalModel in
/-- On a nodal model the points that are not smooth are those with a thickness. The thickness is
positive and unique, and there are finitely many geometric nodes; so `nodeSum` is a finite sum that
counts each geometric node once. -/
theorem isThick_spec {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A]
    [Algebra A E] [IsFractionRing A E] {C : SmoothCurve E} {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of A)}
    {i : C.X ⟶ 𝒳} (model : IsModel C f i) :
    (∀ y, ¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick f (f y).asIdeal y m) ∧
      (∀ y m m', IsThick f (f y).asIdeal y m → IsThick f (f y).asIdeal y m' → 0 < m ∧ m' = m) ∧
      Finite (Σ P : PrimeSpectrum A, Node f P.asIdeal) :=
  ⟨model.not_formallySmooth_iff,
    fun _ _ _ hm hm' ↦ ⟨Curve.pos_of_isThick hm, model.isThick_unique hm hm'⟩, model.finite_node⟩

open AlgebraicGeometry NumberField KaehlerDifferential NodalModel in
/-- On a nodal model over `𝓞 E` the functions on a nonempty chart embed in the function field of the
curve, and exactly one differential `ϑ` is dual to the derivation `δ` of the chart: the generator of
the dualising sheaf in `IsGenerator`. As charts cover the model, so do the open sets with a
generator. -/
theorem existsUnique_generator {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} {𝒳 : Scheme}
    {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} (model : IsModel C f i) {U : 𝒳.Opens}
    {δ : Γ(𝒳, U) → Γ(𝒳, U)} (chart : IsChart f U δ) (nonempty : U ≠ ⊥) :
    ∃ h, Function.Injective (restrict C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
      ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ := by
  obtain ⟨y, hy⟩ := U.ne_bot_iff_nonempty.1 nonempty
  have hη := model.genericPoint_mem_preimage hy
  obtain ⟨c, -, eq_form⟩ := model.exists_nodalChart chart hη
  refine ⟨hη, ?_, (existsUnique_congr eq_form).2 existsUnique_eq⟩
  rw [restrict_eq_sectionValue]
  exact model.isModel.sectionValue_injective (model.isModel.top_le_preimage_of_mem hy)

open KaehlerDifferential in
/-- A nonzero regular `m`-fold differential has positive and finite mass, for `m > 0`. -/
theorem mass_pos_and_lt_top {F : Type} [Field F] (C : SmoothCurve F) (σ : F →+* ℂ) {m : ℕ}
    (hm : 0 < m) {s t : C.field} (ht : Transcendental F t) (hs : s ≠ 0)
    (regular : s • Curve.power F m (D F _ t) ∈ C.pluriforms ∅ m) :
    0 < C.mass σ m s t ∧ C.mass σ m s t < ⊤ := by
  let := σ.toAlgebra
  have := σ.charZero
  obtain ⟨C', π, base⟩ := C.exists_isBaseChange ℂ
  have h := base.isConstantExtension
  have mem := h.map_mem_pluricanonical ht (φ := s) (n := m) fun P ↦ by
    simpa using (C.smul_power_mem_pluriforms_iff ht.diff_ne_zero).1 regular P (Set.notMem_empty _)
  rw [← σ.algebraMap_toAlgebra, base.mass_eq]
  exact ⟨Curve.mass_pos (h.transcendental ht) hm mem ((map_ne_zero _).2 hs),
    Curve.mass_lt_top_of_mem_pluricanonical (h.transcendental ht) hm mem⟩

open NNReal in
/-- For coefficients in the ground field, the integral that defines the norms at infinity in the
Arakelov degree is a multiple of the mass. -/
theorem integral_eq_mul_mass {E : Type} [Field E] (C : SmoothCurve E) (a : ℝ≥0) (σ : E →+* ℂ)
    (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → E) :
    NodalModel.integral C a σ m s t (fun j ↦ σ (c j)) = a * C.mass σ m (∑ j, c j • s j) t :=
  Curve.integral_map σ c

open AlgebraicGeometry NumberField NodalModel TensorProduct in
/-- On a nodal model over `𝓞 E`, being a global section of `ω ^ m` is a local condition: it is
enough to be a regular multiple of `ϑ ^ m` for some generator `ϑ` on a chart around each point. -/
theorem mem_globalSections_iff_local {E : Type} [Field E] [NumberField E] {C : SmoothCurve E}
    {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} (model : IsModel C f i) (m : ℕ)
    (ω : ⨂[C.field]^m Ω[C.field⁄E]) :
    ω ∈ GlobalSections C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a,
      y ∈ U ∧ IsGenerator C f i U h ϑ ∧ ω = restrict C i U h a • Curve.power E m ϑ := by
  obtain ⟨x, hx, -⟩ := Curve.IsFunctionField.exists_isSeparating (k := E) (K := C.field)
  obtain ⟨φ, rfl⟩ := (Curve.bijective_smul_power hx.diff_ne_zero).2 ω
  exact model.smul_mem_globalSections_iff.trans model.mem_globalSectionCoeffs_iff_local

open AlgebraicGeometry NumberField NodalModel in
/-- On a nodal model over `𝓞 E` the global sections of `ω ^ m` form a lattice in `H⁰(C, Ω^{⊗m})`:
they are finitely generated, and span the regular `m`-fold differentials of the curve over `E`. -/
theorem span_globalSections {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} {𝒳 : Scheme}
    {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} (model : IsModel C f i) (m : ℕ) :
    Module.Finite (𝓞 E) (GlobalSections C f i m) ∧
      Submodule.span E (GlobalSections C f i m : Set _) = C.pluriforms ∅ m := by
  -- Each form is `φ (dx) ^ m`. The coefficients `φ` of the sections span those of regular forms.
  obtain ⟨x, hx, -⟩ := Curve.IsFunctionField.exists_isSeparating (k := E) (K := C.field)
  let toForm : C.field →ₗ[E] _ := LinearMap.id.smulRight (Curve.power E m (Curve.diff E x))
  have onto : Function.Surjective toForm := (Curve.bijective_smul_power hx.diff_ne_zero).2
  have sections : toForm ⁻¹' GlobalSections C f i m = model.globalSectionCoeffs x m :=
    Set.ext fun _ ↦ model.smul_mem_globalSections_iff
  have regular : (C.pluriforms ∅ m).comap toForm = Curve.pluricanonical E x m := by
    ext φ
    rw [Curve.mem_pluricanonical_iff]
    exact (C.smul_power_mem_pluriforms_iff hx.diff_ne_zero).trans
      (forall_congr' fun _ ↦ imp_iff_right (Set.notMem_empty _))
  refine ⟨model.finite_globalSections, ?_⟩
  calc _ = (Submodule.span E (model.globalSectionCoeffs x m : Set C.field)).map toForm := by
        rw [← sections, Submodule.map_span, onto.image_preimage]
    _ = (Curve.pluricanonical E x m).map toForm := congrArg _ (model.span_globalSectionCoeffs hx)
    _ = C.pluriforms ∅ m := by rw [← regular, Submodule.map_comap_eq_of_surjective onto]

open AlgebraicGeometry NumberField Module NodalModel in
/-- On a nodal model of a curve of genus `g ≥ 2` the global sections of `ω` have rank `g`, and those
of `ω ^ m` have rank `(2 m - 1) (g - 1)` for `m ≥ 2`, as Riemann–Roch gives on the generic fibre. -/
theorem finrank_globalSections {E : Type} [Field E] [NumberField E] {C : SmoothCurve E}
    (two_le : 2 ≤ C.genus) {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳}
    (model : IsModel C f i) :
    finrank (𝓞 E) (GlobalSections C f i 1) = C.genus ∧
      ∀ m ≥ 2, finrank (𝓞 E) (GlobalSections C f i m) = (2 * m - 1) * (C.genus - 1) := by
  obtain ⟨x, hx, -⟩ := Curve.IsFunctionField.exists_isSeparating (k := E) (K := C.field)
  have genus_eq := C.genus_eq_genus_field
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [model.finrank_globalSections hx, Curve.finrank_pluricanonical_one hx.diff_ne_zero, genus_eq]
  · zify [show 1 ≤ 2 * m by omega, show 1 ≤ C.genus by omega]
    rw [model.finrank_globalSections hx,
      Curve.finrank_pluricanonical hx.diff_ne_zero (by omega) hm, genus_eq]

open AlgebraicGeometry NumberField NodalModel in
/-- The Arakelov degree of `det H⁰(ω ^ m)` takes no default value on a nodal model, for `m > 0`.
Frames exist; for each frame the index of the wedge is finite, its norms at infinity (for the
measure `2 • volume`) are positive and finite, and the degree computed from it is `hodgeDegree`. -/
theorem hodgeDegree_spec {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} {𝒳 : Scheme}
    {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} (model : IsModel C f i) {m : ℕ} (hm : 0 < m) :
    (∃ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field),
      IsFrame C f i m ξ s t) ∧
    ∀ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field),
      IsFrame C f i m ξ s t → wedgeIndex (𝓞 E) ξ ≠ 0 ∧
        (∀ σ, 0 < wedgeNorm C 2 σ m s t ∧ wedgeNorm C 2 σ m s t < ⊤) ∧
        hodgeDegree C f i m = detDegree C 2 ξ s t := by
  obtain ⟨x, hx, -⟩ := Curve.IsFunctionField.exists_isSeparating (k := E) (K := C.field)
  obtain ⟨n, ξ, s, frame⟩ := model.exists_isFrame (m := m) hx
  refine ⟨⟨n, ξ, s, x, frame⟩, fun n ξ s t frame ↦ ⟨frame.wedgeIndex_ne_zero model, fun σ ↦ ?_,
    CanonicalClass.hodgeDegree_eq model hm frame⟩⟩
  exact ENNReal.toReal_pos_iff.1 <|
    Curve.toReal_wedgeNorm_pos frame.coordinate hm (frame.isPluricanonicalBasis model) two_pos σ

open AlgebraicGeometry NumberField IsDedekindDomain NodalModel in
/-- In genus `g ≥ 2` the weight of a prime `l` lies between `0` and `2 g - 2`, is at most three
times the number of geometric nodes of any nodal model at `l`, and is zero for good reduction. -/
theorem reductionWeight_le {F : Type} [Field F] [NumberField F] {C : SmoothCurve F}
    (two_le : 2 ≤ C.genus) (l : HeightOneSpectrum (𝓞 F)) :
    0 ≤ reductionWeight C l ∧ reductionWeight C l ≤ 2 * C.genus - 2 ∧
      (∀ (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (l.valuation F).valuationSubring)) (i : C.X ⟶ 𝒳),
        IsModel C f i → reductionWeight C l ≤ 3 * Nat.card (Node f (IsLocalRing.maximalIdeal _))) ∧
      (C.HasGoodReduction (l.valuation F).valuationSubring → reductionWeight C l = 0) := by
  open CanonicalClass in
  exact ⟨reductionWeight_nonneg two_le l, reductionWeight_le_two_mul_genus_sub_two two_le l,
    fun _ _ _ ↦ reductionWeight_le_three_mul_card two_le, reductionWeight_eq_zero two_le⟩

open AlgebraicGeometry NumberField NodalModel in
/-- Some curve of genus at least two over `ℚ` has a stable model over `ℤ`, so the hypotheses of
`Theorems.bogomolov_miyaoka_yau` can be met; the local models come from
`Theorems.exists_isModel_localRing`. That every curve of genus at least two has a stable model
over a finite extension (Deligne and Mumford) is not proved in this form. -/
theorem exists_isStable :
    ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
      2 ≤ C.genus ∧ IsStable C f i :=
  Curve.GenusTwo.exists_isStable

/-! ### Weil functions and heights in Vojta's conjecture -/

/-- Every Cartier divisor on a smooth complete variety over a number field has a Weil function, so
the hypothesis on Weil functions can always be met. -/
theorem exists_isWeilFunction {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}
    (D : V.Divisor) : ∃ l : V.LocalHeight, D.IsWeilFunction l :=
  Bridge.exists_isWeilFunction D

/-- At an algebraic point off the divisor, a Weil function vanishes at all but finitely many places.
So the sums over all places in `height` and `truncatedCount` are finite sums, and do not take the
default value `0` of `finsum`.
The same holds, but is not stated here, for a local height that only has a modulus, as in
`Theorems.vojta_explicit`: at almost all places the coordinates are integral, and `N` and the value
of the equation are units. -/
theorem finite_setOf_weilFunction_ne_zero {k : Type} [Field k] [NumberField k]
    {V : SmoothProperVariety k} {D : V.Divisor} {l : V.LocalHeight} (hl : D.IsWeilFunction l)
    {F : Type} [Field F] [NumberField F] [Algebra k F] {P : V.Point F} (hP : P.pt ∉ D.support) :
    {w | l F P w ≠ 0}.Finite :=
  Bridge.hasFiniteSupport_weilFunction hl hP

open NumberField in
/-- Off the divisor, the proximity function plus the truncated counting function is at most the
height, so `Theorems.vojta_truncated` implies `Theorems.vojta`. -/
theorem proximity_add_truncatedCount_le_height {k : Type} [Field k] [NumberField k]
    {V : SmoothProperVariety k} {D : V.Divisor} {l : V.LocalHeight} (hl : D.IsWeilFunction l)
    {F : Type} [Field F] [NumberField F] [Algebra k F] {P : V.Point F} (hP : P.pt ∉ D.support)
    (S : Finset (Place k)) : l.proximity P S + l.truncatedCount P S ≤ l.height P :=
  Bridge.proximity_add_truncatedCount_le hl hP S

/-- The divisor determines its height up to a bounded function: for two Weil functions of `D`, the
heights of all algebraic points off `D`, of whatever degree, differ by at most a constant. -/
theorem exists_abs_height_sub_height_le {k : Type} [Field k] [NumberField k]
    {V : SmoothProperVariety k} {D : V.Divisor} {l l' : V.LocalHeight}
    (hl : D.IsWeilFunction l) (hl' : D.IsWeilFunction l') :
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F),
      P.pt ∉ D.support → |l.height P - l'.height P| ≤ C :=
  Bridge.exists_abs_height_sub_height_le hl hl'

open SmoothProperVariety in
/-- A variety with a canonical divisor `K`, any divisor `D` and a big divisor `A` has a presentation
of some size, so this hypothesis of `Theorems.vojta_explicit` can always be met. -/
theorem exists_presentation {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}
    {K A : V.Divisor} (D : V.Divisor) (canonical : K.IsCanonical) (big : A.IsBig) :
    ∃ g, Nonempty (Presentation K D A g) :=
  exists_presentation_of_bounded_size D canonical big

open SmoothProperVariety in
/-- The exceptional sets in `Theorems.vojta_explicit` are proper closed subsets. -/
theorem isClosed_exceptional_and_ne_univ {k : Type} [Field k] [NumberField k]
    {V : SmoothProperVariety k} {K D A : V.Divisor} {g : ℕ} (Δ : Presentation K D A g) (e : ℕ) :
    IsClosed (Δ.exceptional e) ∧ Δ.exceptional e ≠ Set.univ :=
  ⟨Δ.isClosed_exceptional e, Δ.exceptional_ne_univ e⟩

open SmoothProperVariety in
/-- Weil functions of the divisors of a presentation have a common modulus `N` for each bound `M` on
the coordinates, so the hypotheses on moduli in `Theorems.vojta_explicit` can be met. -/
theorem exists_hasModulus {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}
    {K D A : V.Divisor} {g : ℕ} (Δ : Presentation K D A g) {lK lD lA : V.LocalHeight}
    (hK : K.IsWeilFunction lK) (hD : D.IsWeilFunction lD) (hA : A.IsWeilFunction lA) (M : ℕ+) :
    ∃ N, Δ.atlas.HasModulus K Δ.κ lK M N ∧ Δ.atlas.HasModulus D Δ.h lD M N ∧
      Δ.atlas.HasModulus A Δ.a lA M N :=
  Δ.exists_hasModulus hK hD hA M

open Real Growth SmoothProperVariety in
/-- The height of a big divisor is bounded below off a proper closed set: in the setting of
`Theorems.vojta_explicit`, `h_A ≥ -2 (log N + log M + 1)` off an exceptional set that depends
only on `Δ`. -/
theorem neg_le_height_big {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}
    {K D A : V.Divisor} {g : ℕ} (Δ : Presentation K D A g) {lA : V.LocalHeight}
    {M N : ℕ+} (hM : (tower 5 ((400 * (g + 1)) ^ 2)).factorial ∣ M)
    (hA : Δ.atlas.HasModulus A Δ.a lA M N) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {P : V.Point F} (hP : P.pt ∉ Δ.exceptional (2 ^ 2 ^ (400 * (g + 1)) ^ 2)) :
    -(2 * (log (N : ℕ) + log (M : ℕ) + 1)) ≤ lA.height P := by
  have dvd := shadowError_dvd.trans hM
  have lower := Presentation.height_add_nonneg
    (Presentation.notMem_exceptional_of_le hP maxSize_le) (hA.of_dvd dvd)
  have le : log (Presentation.shadowError g : ℕ) ≤ log (M : ℕ) :=
    log_le_log (mod_cast PNat.pos _) (mod_cast Nat.le_of_dvd M.pos dvd)
  unfold Presentation.heightShift at lower
  linarith only [lower, le]

/-! ### Vojta's conjecture on the projective line -/

open AlgebraicGeometry NumberField SmoothProperVariety in
/-- **On the projective line minus `{0, 1, ∞}` the terms of Vojta's inequality are those of `abc`.**
Over every number field `k` there is a variety of dimension one with function field `k(t)`, the
projective line, with divisors that satisfy the hypotheses of the conjecture: the divisor `K` of
`dt`, a normal crossings divisor `D` with support `{0, 1, ∞}`, and a big divisor `A` with support
`{∞}`. The points off `D` over a field `F` correspond to the values `x ≠ 0, 1` of `t`. For all Weil
functions, up to a constant that does not depend on `F`, the heights `h_K + h_D` and `h_A` are the
absolute height of `x`, and the truncated counting function, with no place left out, is the
logarithmic radical of `x + (1 - x) = 1`. -/
theorem exists_projectiveLine_vojta_terms (k : Type) [Field k] [NumberField k] :
    ∃ (V : SmoothProperVariety k) (t : V.K) (K D A : V.Divisor),
      V.dim = 1 ∧ Transcendental k t ∧ IntermediateField.adjoin k {t} = ⊤ ∧
      K.IsDivisorOf (FunctionField.topWedge k fun _ ↦ t) ∧ K.IsCanonical ∧
      D.IsNormalCrossings ∧ A.IsBig ∧
      D.support = {p | ¬Scheme.IsUnitAt p t ∨ ¬Scheme.IsUnitAt p (1 - t)} ∧
      A.support = {p | t ∉ Scheme.localRing p} ∧
      (∀ (F : Type) [Field F] [Algebra k F],
        Set.BijOn (fun P : V.Point F ↦ P.value t) {P | P.pt ∉ D.support} {0, 1}ᶜ) ∧
      ∀ lK lD lA : V.LocalHeight, K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA →
        ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (x : F),
          P.pt ∉ D.support → P.value t = x →
            |lK.height P + lD.height P - absLogHeight₁ x| ≤ C ∧
            |lA.height P - absLogHeight₁ x| ≤ C ∧
            |lD.truncatedCount P ∅ - logRadical x| ≤ C := by
  obtain ⟨V, ⟨L⟩⟩ := Bridge.exists_lineCharts k
  exact ⟨V, L.t, L.infinity (-2), L.threePoints, L.infinity 1, L.dim_eq, L.transcendental,
    L.adjoin_eq_top, L.isDivisorOf_wedge, ⟨_, L.isDivisorOf_wedge⟩,
    L.isNormalCrossings_threePoints, L.isBig_infinity, L.support_threePoints,
    L.support_infinity one_ne_zero, fun _ _ _ ↦ L.bijOn_value, fun _ _ _ ↦ L.exists_abs_sub_abc_le⟩

/-! ### General type, hyperbolicity and sizes of equations -/

open FunctionField in
/-- In characteristic zero, logarithmic general type for the empty boundary is general type. -/
theorem isLogGeneralType_empty_iff_isGeneralType {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] : IsLogGeneralType k K ∅ ↔ IsGeneralType k K :=
  isLogGeneralType_empty_iff

/-- The projective line is not Brody hyperbolic. -/
theorem not_isBrodyHyperbolic_projectiveLine : ¬ IsBrodyHyperbolic {Y : Fin 2 → ℂ | Y ≠ 0} := by
  intro hyperbolic
  obtain ⟨c, proportional⟩ := hyperbolic (fun z ↦ ![1, z])
    (differentiable_pi.2 fun i ↦ by fin_cases i <;> simp)
    (fun z e ↦ by simpa using congrFun e 0) 1 0
  simpa using congrFun proportional 1

open MvPolynomial in
/-- **Brody's theorem** (1978). A Brody hyperbolic closed algebraic subset of projective space is
Kobayashi hyperbolic. No theorem here gives a hyperbolic variety of positive dimension. -/
theorem isHyperbolicModulo_of_isBrodyHyperbolic {N : ℕ} {E : Set (MvPolynomial (Fin N) ℂ)}
    (homogeneous : ∀ P ∈ E, ∃ a, P.IsHomogeneous a)
    (hyperbolic : IsBrodyHyperbolic {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0}) :
    IsHyperbolicModulo {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0} ∅ :=
  hyperbolic.isHyperbolicModulo homogeneous (by simp)

open Size Filter in
/-- Over a number field every polynomial has size `g` for all large `g`, so the hypothesis on size
in `Theorems.lang_vojta_effective` and the theorems beside it can be met for all finite sets of
forms. -/
theorem eventually_algebraicPolySizeLE {k ι : Type} [Field k] [NumberField k]
    (P : MvPolynomial ι k) : ∀ᶠ g in atTop, AlgebraicPolySizeLE g P :=
  Size.eventually_algebraicPolySizeLE P

open Size Filter in
/-- Over a number field every variety given by a generic point has parameters among its coordinates,
and size `g` for all large `g`, so the hypothesis on size in `Theorems.lang_vojta_effective` can
be met. -/
theorem exists_eventually_isGenericPointOfSize {k K : Type} [Field k] [NumberField k] [Field K]
    [Algebra k K] {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤) :
    ∃ (n : ℕ) (T : Fin n → Fin (M + 1)), ∀ᶠ g in atTop, IsGenericPointOfSize k g x T :=
  Size.exists_eventually_isGenericPointOfSize x_zero generates

open MvPolynomial FunctionField in
/-- In characteristic zero the projective line minus `0`, `1`, `∞` is of logarithmic general type,
so the hypotheses of `Theorems.lang_vojta` can be met with a nonempty boundary. The generic point
is `(1 : t)` in the field `k(t)` of rational functions. -/
theorem isLogGeneralType_projectiveLine_three_points (k : Type) [Field k] [CharZero k] :
    IsLogGeneralType k (RatFunc k) (commonZeroValuations ![1, RatFunc.X]
      (fun _ : Unit ↦ (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) k)) fun _ ↦ 3) :=
  isLogGeneralType_three_points RatFunc.transcendental_X RatFunc.adjoin_X

open MvPolynomial FunctionField in
/-- In characteristic zero the Fermat curve `x ^ d + y ^ d = z ^ d` of degree `d ≥ 4` is a
`ProjVariety` of dimension one and of general type, so the hypotheses of
`Theorems.bombieri_lang` can be met. The bijection `i` names the three coordinates. -/
theorem exists_fermatCurve_isGeneralType (k : Type) [Field k] [CharZero k] {d : ℕ} (hd : 4 ≤ d) :
    ∃ (V : ProjVariety k) (i : Fin 3 ≃ Fin (V.M + 1)),
      V.ideal = Ideal.span {X (i 0) ^ d + X (i 1) ^ d - X (i 2) ^ d} ∧
      Algebra.trdeg k V.functionField = 1 ∧ IsGeneralType k V.functionField := by
  obtain ⟨prime, homogeneous, relevant, x, y, transcendental, generate, on_curve⟩ :=
    Bridge.exists_fermatCurve k (d := d) (by omega)
  exact ⟨.mk 2 _ homogeneous relevant, .refl _, rfl,
    Bridge.isGeneralType_of_pow_add_pow_eq_one hd transcendental generate on_curve⟩

open MvPolynomial FunctionField in
/-- Projective space of positive dimension over a number field is not of general type, since its
rational points are dense. So `IsGeneralType` does not hold for all varieties. -/
theorem not_isGeneralType_projectiveSpace {k : Type} [Field k] [NumberField k] (V : ProjVariety k)
    (M_pos : 0 < V.M) (whole : V.ideal = ⊥) : ¬IsGeneralType k V.functionField := by
  intro generalType
  have notMem : X 0 ∉ V.ideal := by simp [whole]
  -- The ratio of the last coordinate to the first takes every value, so it is transcendental.
  have ratio : Transcendental k (V.coord (.last _) / V.coord 0) := by
    refine Bridge.transcendental_div_of_forall_exists_algHom
      (mt Ideal.Quotient.eq_zero_iff_mem.1 notMem) fun a : k ↦ ?_
    exact ⟨Ideal.Quotient.liftₐ _ (aeval fun i ↦ if i = 0 then 1 else a) (by simp [whole]),
      (aeval_X ..).trans (by simp [M_pos.ne']), (aeval_X ..).trans (by simp)⟩
  have dim_pos : 0 < Algebra.trdeg k V.functionField := pos_iff_ne_zero.2 <| trdeg_ne_zero_iff.2
    ⟨V.affineCoord notMem (.last _), fun alg ↦ ratio (alg.algHom V.functionField.val)⟩
  -- A form `G` that vanishes at all points is zero, since `X 0 * G` vanishes on all vectors.
  obtain ⟨G, -, -, ne, vanishes⟩ := bombieri_lang V dim_pos generalType k
  have zero : X 0 * G = 0 := MvPolynomial.funext fun x ↦ by
    obtain rfl | hx := eq_or_ne x 0
    · simp
    · simpa using .inr (vanishes x ⟨hx, by simp [whole]⟩)
  simp_all

open MvPolynomial FunctionField AffineVariety in
/-- The affine cone over a projective variety of general type and positive dimension dominates it.
So `Theorems.bombieri_lang_uniform` applies to the cones over such varieties over `ℂ`, such as
Fermat curves of degree at least four. -/
theorem dominatesGeneralType_cone {k : Type} [Field k] [IsAlgClosed k] (V : ProjVariety k)
    (dim_pos : 0 < Algebra.trdeg k V.functionField)
    (generalType : IsGeneralType k V.functionField) :
    DominatesGeneralType (zeroLocus k V.ideal) := by
  -- The homogeneous coordinates are a generic point of the cone.
  have value (P) : aeval V.coord P = algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal P) :=
    congr($(algHom_ext (f := aeval V.coord) (g := (IsScalarTower.toAlgHom k _ V.FracField).comp
      (Ideal.Quotient.mkₐ k V.ideal)) fun i ↦ by simp [ProjVariety.coord]) P)
  refine ⟨_, _, _, V.coord, V.functionField, ?_, ?_, trdeg_ne_zero_iff.1 dim_pos.ne', generalType⟩
  · rw [IsPrime.vanishingIdeal_zeroLocus]
    ext P
    rw [mem_vanishingIdeal_singleton_iff, value, FaithfulSMul.algebraMap_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, j, -, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

/-! ### Pure Shimura varieties -/

open Matrix in
/-- The special points are those that come from tori: for an arithmetic group `Γ`, the `Γ`-orbit of
a point `y` of the domain is a special subvariety if and only if `y` lies in the real span of a
commutative rational subalgebra. -/
theorem special_orbit_iff_exists_commutative {n : ℕ} {D : HermitianDatum n}
    {Γ : Subgroup (GL (Fin n) ℤ)} (arithmetic : D.IsArithmetic Γ) {y : Fin n → ℝ}
    (hy : y ∈ D.domain) :
    D.IsSpecial Γ (Γ.translates {y}) ↔ ∃ U : Submodule ℚ (Fin n → ℚ),
      (∀ a ∈ U, ∀ b ∈ U, D.ad ℚ a *ᵥ b = 0) ∧ y ∈ U.realSpan :=
  Bridge.special_orbit_iff D arithmetic.le hy

open Matrix in
/-- **Siegel space with `Sp(2g, ℤ)` is a pure Shimura datum.** Classically its quotient is the
moduli space `𝒜_g` of principally polarised abelian varieties; this is not proved here. The Lie
algebra is `𝔰𝔭(2g, ℚ)`, by `e`, and the dimension is `g (g + 1) / 2`. The domain is homeomorphic to
the Siegel upper half-space: the point `φ τ` is the real matrix that acts on the columns of `(τ; 1)`
by `i / 2`. The group `Sp(2g, ℤ)` acts on the Lie algebra by conjugation, through an arithmetic
group, and on the domain this is the action `τ ↦ (A τ + B) (C τ + D)⁻¹`. The complex structure and
the modular forms of Siegel space are not compared here with those of the datum. -/
theorem exists_siegel_datum (g : ℕ) :
    ∃ (n : ℕ) (S : HermitianDatum n) (e : (Fin n → ℚ) ≃ₗ[ℚ] LieAlgebra.Symplectic.sp (Fin g) ℚ)
      (φ : {τ : Matrix (Fin g) (Fin g) ℂ // τ.IsSymm ∧ (τ.map Complex.im).PosDef} ≃ₜ S.domain)
      (ρ : symplecticGroup (Fin g) ℤ →* GL (Fin n) ℤ),
      (∀ x y, e (S.ad ℚ x *ᵥ y) = ⁅e x, e y⁆) ∧ S.dim = g * (g + 1) / 2 ∧
      S.IsArithmetic ρ.range ∧
      (∀ τ, (∑ i, (φ τ).1 i • (e (Pi.single i 1)).1.map ((↑) : ℚ → ℂ)) *
        fromRows τ.1 (1 : Matrix (Fin g) (Fin g) ℂ) = (Complex.I / 2) • fromRows τ.1 1) ∧
      (∀ γ x, (e ((ρ γ).1.map (↑) *ᵥ x)).1 =
        γ.1.map (↑) * (e x).1 * (γ.1.map ((↑) : ℤ → ℚ))⁻¹) ∧
      ∀ γ A B C D, γ.1.map ((↑) : ℤ → ℂ) = fromBlocks A B C D → ∀ τ τ',
        (ρ γ).1.map (↑) *ᵥ (φ τ).1 = φ τ' ↔ τ'.1 = (A * τ.1 + B) * (C * τ.1 + D)⁻¹ := by
  -- The library lets `Sp(ℤ)` act through the conjugation `c` by the standard symplectic matrix.
  let c := MulAut.conj (SymplecticGroup.symJ (Fin g) ℤ)
  refine ⟨_, Siegel.datum (Fin g), Bridge.spEquiv (Fin g),
    (Bridge.siegelHomeomorph _).trans (Bridge.periodHomeomorph _),
    (Bridge.adjointAction _).comp c.toMonoidHom, Bridge.spEquiv_lie _, ?_, ?_,
    fun τ ↦ Bridge.spEquiv_periodPoint_mul (Bridge.siegelHomeomorph _ τ),
    Bridge.spEquiv_adjointAction, fun γ A B C D blocks τ τ' ↦ ?_⟩
  · exact (Bridge.dim_datum (Fin g)).trans (by simp)
  · simpa [MonoidHom.range_comp, ← MonoidHom.range_eq_map] using
      Bridge.isArithmetic_range_adjointAction (Fin g)
  · exact Bridge.adjointAction_eq_iff (Bridge.map_conj_symJ blocks) _ _

open Matrix MatrixGroups UpperHalfPlane in
/-- **The modular curve is a pure Shimura variety, and its special points are the CM points.** The
Lie algebra is `𝔰𝔩₂`, by `M`, and the dimension is `1`. The domain is homeomorphic to the upper
half-plane: the point of `τ = u + i v` is the matrix `(u -|τ|²; 1 -u) / (2 v)`. The group `SL(2, ℤ)`
acts by Möbius maps, through an arithmetic group. The orbit of `τ` is a special subvariety if and
only if `τ` is an imaginary quadratic number. The forms and closed sets of the datum are not
compared here with classical modular forms. -/
theorem exists_modularCurve_datum :
    let M (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x 0, x 1; x 2, -x 0]
    ∃ (D : HermitianDatum 3) (φ : ℍ ≃ₜ D.domain) (ρ : SL(2, ℤ) →* GL (Fin 3) ℤ),
      (∀ x y, M (D.ad ℝ x *ᵥ y) = M x * M y - M y * M x) ∧
      (∀ τ, M (φ τ) = (2 * τ.im)⁻¹ • !![τ.re, -Complex.normSq τ; 1, -τ.re]) ∧
      D.dim = 1 ∧ D.IsArithmetic ρ.range ∧
      (∀ γ τ, (ρ γ).1.map (↑) *ᵥ (φ τ).1 = φ (γ • τ)) ∧
      ∀ τ : ℍ, D.IsSpecial ρ.range (Set.range fun γ : SL(2, ℤ) ↦ (φ (γ • τ)).1) ↔
        ∃ b c : ℚ, (τ : ℂ) ^ 2 + b * τ + c = 0 := by
  intro M
  refine ⟨Bridge.modularDatum, Bridge.modularHomeomorph, Bridge.modularAction, fun x y ↦ ?_,
    fun τ ↦ ?_, Bridge.slTwoIso.dim_eq.trans (Bridge.dim_datum Unit),
    Bridge.isArithmetic_range_modularAction, Bridge.modularAction_modularHomeomorph,
    Bridge.special_orbit_iff_quadratic⟩
  · refine (congrArg M (Bridge.slTwo_ad_mulVec x y)).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> ring
  · refine (congrArg M (Bridge.coe_modularHomeomorph τ)).trans ?_
    simp [M, Complex.normSq_apply, sq]

/-! ### Mixed Shimura varieties -/

open Matrix in
/-- For `r ≥ 1` the torus `(ℂˣ)^r` is, as a set, a mixed Shimura variety (its closed sets are not
compared here with those of the torus), with the expected special subvarieties. The Lie algebra is
`ℚ w ⊕ ℚ^r`, where `w` acts on `ℚ^r` by `2`, and the group is that of all integral automorphisms.
The domain is a copy of `ℂ^r`, by `μ`, and its dimension is `r`. Two of its points are equivalent if
and only if they have the same image under `e z = (exp (2πi z₁), …, exp (2πi z_r))`. The special
sets are the preimages of the torsion cosets `e a · e H_ℂ` of subtori, for rational `a` and `H`. -/
theorem exists_mixedShimura_torus (r : ℕ) [NeZero r] :
    let μ (z : Fin r → ℂ) : Fin (r + 1) → ℂ := (-2⁻¹ : ℂ) • Fin.cons 1 z
    let e (z : Fin r → ℂ) : Fin r → ℂ := fun i ↦ Complex.exp (2 * Real.pi * Complex.I * z i)
    ∃ D : MixedShimuraDatum (r + 1),
      (∀ x y, D.ad ℚ x *ᵥ y = (2 * x 0) • y - (2 * y 0) • x) ∧
      D.w = Pi.single 0 1 ∧ D.u = ⊥ ∧ D.base = μ 0 ∧ D.IsArithmetic D.aut ∧
      D.domain = Set.range μ ∧ D.dim = r ∧
      (∀ z z', D.OrbitEquivalent D.aut (μ z) (μ z') ↔ e z' = e z) ∧
      ∀ S, D.IsSpecial D.aut S ↔ ∃ (a : Fin r → ℚ) (H : Submodule ℚ (Fin r → ℚ)),
        S = μ '' {z | ∃ h ∈ H.complexSpan, e z = e ((fun i ↦ (a i : ℂ)) + h)} := by
  open Bridge.Mixed in
  exact ⟨torus r, torus_bracket, rfl, rfl, rfl, isArithmetic_aut _, domain_torus, dim_torus,
    fun _ _ ↦ orbitEquivalent_torusPoint_iff, fun _ ↦ special_torus_iff⟩

open Matrix ComplexConjugate UpperHalfPlane in
/-- The Heisenberg extension of the datum of the universal elliptic curve is a mixed Shimura datum.
(Classically its domain covers a `𝔾ₘ`-torsor over the universal elliptic curve, and dividing by `u`
gives that family, of dimension `2`; no group or special subvariety is described
here.) The Lie algebra is the semidirect product of `𝔤𝔩₂` with the Heisenberg algebra
`ℚ² ⊕ ℚ`, given by the faithful representation `M`. The grading element is the identity of `𝔤𝔩₂`,
and `u` is the centre of the Heisenberg algebra, a line. The domain consists of the points
`μ τ z s`, for `τ` in the upper half-plane and complex `z` and `s`, and its dimension is `3`. -/
theorem exists_mixedShimura_ellipticFamily :
    let M (x : Fin 7 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
      !![x 0 + x 3, -x 5, x 4, x 6;
         0,          x 0, x 1, x 4;
         0,          x 2, x 3, x 5;
         0,            0,   0,   0]
    let μ (τ : ℍ) (z s : ℂ) : Fin 7 → ℂ :=
      (τ - conj (τ : ℂ))⁻¹ • ![conj (τ : ℂ), -(conj (τ : ℂ) * τ), 1, -τ, conj (τ : ℂ) * z, z, s]
    ∃ D : MixedShimuraDatum 7, (∀ x y, M (D.ad ℚ x *ᵥ y) = M x * M y - M y * M x) ∧
      D.w = ![1, 0, 0, 1, 0, 0, 0] ∧ D.u = ℚ ∙ Pi.single 6 1 ∧ D.base = μ I 0 0 ∧
      D.domain = {x | ∃ τ z s, μ τ z s = x} ∧ D.dim = 3 ∧ Module.finrank ℚ D.u = 1 := by
  open Bridge.Mixed in
  exact ⟨ellipticFamily, ellipticMatrix_bracket, rfl, rfl, rfl, domain_ellipticFamily,
    dim_ellipticFamily, finrank_span_singleton (by simp)⟩

/-! ### Hypersurfaces and smooth projective varieties -/

open MvPolynomial NumberField IsDedekindDomain in
/-- The Fermat hypersurface `∑ Xᵢ ^ d = 0` has good reduction at every prime that does not divide
`d`. So `Theorems.shafarevich_hypersurfaces` applies to it for `d ≥ 3`. -/
theorem fermatHypersurface_hasGoodReduction {K : Type} [Field K] [NumberField K] (n : ℕ) {d : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} (notMem : (d : 𝓞 K) ∉ v.asIdeal) :
    (∑ i : Fin n, X i ^ d : MvPolynomial (Fin n) K).HasGoodReduction v := by
  refine ⟨1, 1, ∑ i, X i ^ d, by simp [Matrix.toMvPolynomial_one], fun k _ φ x _ singular ↦ ?_⟩
  have unit : IsUnit (d : (v.valuation K).valuationSubring) := by
    rw [(Valuation.valuationSubring.integers _).isUnit_iff_valuation_eq_one]
    simpa using (v.valuation_eq_one_iff_notMem (K := K) (r := (d : 𝓞 K))).2 notMem
  have ne : (d : k) ≠ 0 := by simpa using (unit.map φ).ne_zero
  -- The partial derivatives are `d xᵢ ^ (d - 1)`.
  have power (i) : x i ^ (d - 1) = 0 := by
    simpa [Pi.single_apply, ne, apply_ite] using singular i
  exact funext fun i ↦ eq_zero_of_pow_eq_zero (power i)

open MvPolynomial NumberField ProjectiveIdeal in
/-- Projective space `ℙⁿ`, with the zero ideal, is a smooth variety of dimension `n` with good
reduction at every prime. No theorem here gives an example of `IsOfGeneralType`,
`IsCanonicallyPolarised` or `HasSemiampleCanonicalClass`. -/
theorem projectiveSpace_isSmoothVariety (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    IsSmoothVariety n d (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) ∧
      ∀ v, HasSmoothReduction n (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) v := by
  have saturated (A : Type) [CommRing A] :
      saturation (⊥ : Ideal (MvPolynomial (Fin (n + 1)) A)) = ⊥ :=
    bot_unique fun f hf ↦ (hf 0).elim fun e ↦ (isRegular_X.pow e).left.mul_left_eq_zero_iff.1
  have tangent (A : Type) [CommRing A] :
      HasTangentDimension (⊥ : Ideal (MvPolynomial (Fin (n + 1)) A)) n := fun k _ φ x _ _ ↦ by
    rw [show coneTangentSpace ⊥ φ x = ⊤ by simp [coneTangentSpace], finrank_top,
      Module.finrank_fin_fun]
  refine ⟨⟨?_, ?_, tangent K⟩, fun v ↦ ⟨1, ?_⟩⟩
  · rw [Ideal.span_eq_bot.2 (by exact fun _ ↦ And.left), saturated]
  · rw [Ideal.map_bot, saturated]
    exact Ideal.isPrime_bot
  · rw [Ideal.map_bot, Ideal.comap_bot_of_injective _ (map_injective _ Subtype.val_injective)]
    exact tangent _

open ProjectiveIdeal in
/-- A smooth projective variety in characteristic zero has a generic point. So the notions that
speak of all generic points are not void. -/
theorem exists_isGenericZero {K : Type} [Field K] [CharZero K] {N n d : ℕ}
    {I : Ideal (MvPolynomial (Fin N) K)} (smooth : IsSmoothVariety n d I) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), IsGenericZero I x :=
  have ⟨R, _, _, x, generic, _⟩ := FunctionField.exists_isGenericZero smooth
  ⟨R, _, _, x, generic⟩

open ProjectiveIdeal in
/-- A smooth canonically polarised variety in characteristic zero is of general type. So over a
number field `Theorems.shafarevich_generalType_effective` applies to it, given a finite set of
primes outside which it has smooth reduction; that one exists is classical, and not proved here. -/
theorem isOfGeneralType_of_isCanonicallyPolarised {K : Type} [Field K] [CharZero K] {N n d : ℕ}
    {I : Ideal (MvPolynomial (Fin N) K)} (smooth : IsSmoothVariety n d I)
    (polarised : IsCanonicallyPolarised n I) : IsOfGeneralType I :=
  FunctionField.isOfGeneralType_of_isCanonicallyPolarised smooth polarised

end Theorems

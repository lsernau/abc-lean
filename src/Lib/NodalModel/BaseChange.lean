import Lib.Curve.CanonicalNorm.Basic
import Lib.NodalModel.Scheme
import Lib.StableReduction.Models.Contraction
import Lib.StableReduction.Models.Scheme
import Lib.StableReduction.Stability.Disc

/-!
# The base change of a nodal model to a valuation ring

This file describes the base change of a nodal model to a valuation ring by valuations of the
function field. Let `𝒳` be a nodal model over `R` of a smooth curve `C` over `F = Frac R`. Let
`Ω` be an algebraically closed extension of `F`, `O` a valuation ring of `Ω` over `R`, and
`E = Ω(C)`. A Gauss point (`ConstantReduction`) is a valuation ring of `E` over `O` whose residue
field is transcendental over that of `O`; a normal model over `O` (`Model`) is given by the Gauss
points that are the components of its special fibre. A branch is a Gauss point with a place of its
residue field.

The model `IsModel.modelOver` has as components the Gauss points that `𝒳` does not contract: some
function regular at their centre on `𝒳` has a transcendental residue. It dominates `𝒳`. Now let
`R` be a Dedekind domain. A nodal chart (an affine open set that is a nodal curve) stays normal
over `O`, so by Zariski's main theorem the model is the base change of `𝒳`
(`NodalChart.localRing_eq`). So the generator `θ` of the dualising sheaf on a chart has norm one on
the components, and the model is nodal (`isNodal_modelOver`). Each place of `E` reduces to a point
of `𝒳` with values in the residue field (`reduction`), and two places lie above one point of the
model if and only if their reductions are equal (`sp_eq_iff_reduction_eq`).
`Lib.NodalModel.Sections` and `Lib.Curve.Reduction.Good` use this model.

Reference: Deligne, Mumford, The irreducibility of the space of curves of given genus, 1969, §1; for
components as Gauss points, Baker, Payne, Rabinoff, On the structure of non-archimedean analytic
curves, 2013, Theorem 4.11.
-/

open CategoryTheory Limits AlgebraicGeometry FunctionField IsLocalRing Curve

noncomputable section

/-- Let `E` extend the fields `Ω` and `K` over `F`. A valuation ring of `Ω` that contains the image
of `R` is an `R`-algebra, and all maps from `R` are compatible. This allows base change of a model
from `R` to the valuation ring, with `E` the extended function field. -/
theorem ValuationSubring.IsOver.exists_algebra {R Ω : Type} (F E K : Type) [CommRing R] [Field F]
    [Field Ω] [Field E] [Field K] [Algebra R F] [Algebra F Ω] [Algebra Ω E] [Algebra F E]
    [IsScalarTower F Ω E] [Algebra F K] [Algebra K E]
    [IsScalarTower F K E] [Algebra R K] [Algebra R Ω] [Algebra R E] [IsScalarTower R F K]
    [IsScalarTower R F Ω] [IsScalarTower R F E] {O : ValuationSubring Ω} (hO : O.IsOver R) :
    ∃ _ : Algebra R O, IsScalarTower R O Ω ∧ IsScalarTower R O E ∧ IsScalarTower R K E :=
  letI := ((algebraMap R Ω).codRestrict O hO).toAlgebra
  have : IsScalarTower R Ω E := .to₁₃₄ R F Ω E
  ⟨_, .of_algebraMap_eq' rfl, .of_algebraMap_eq (IsScalarTower.algebraMap_apply R Ω E),
    .to₁₃₄ R F K E⟩

namespace NodalModel.IsModel

variable {R F Ω E : Type} [CommRing R] [Field F] [Field Ω] [Field E] {O : ValuationSubring Ω}
  [Algebra R F] [IsFractionRing R F] {C : SmoothCurve F} [Algebra R C.field]
  [IsScalarTower R F C.field] {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of R)} {i : C.X ⟶ 𝒳}
  {h : IsModel C f i} [Algebra C.field E] {U : ValuationSubring E}

/-- **An unramified subscheme has an equation with a unit differential.** Let the closed subscheme
`Z` of a smooth model be unramified over the base, and let the valuation ring `U` contain the ring
of a chart. Then for some function `a` of the chart `da / θ` is a unit of `U`, and `a` vanishes on
`Z`: it lies in the maximal ideal of each valuation ring `T` of the function field that is centred
on `Z` and contains the ring of the chart. -/
theorem NodalChart.exists_equation_of_formallyUnramified [Smooth f] (c : h.NodalChart)
    (hc : U.IsOver c.ring) {Z : Scheme.{0}} (z : Z ⟶ 𝒳) [IsClosedImmersion z]
    [FormallyUnramified (z ≫ f)] :
    ∃ a : c.ring, U.valuation (algebraMap _ E (c.derivation a)) = 1 ∧
      ∀ w T, IsCentre (C.generic ≫ i) T (z w) → T.IsOver c.ring → T.valuation a < 1 := by
  -- The part of `Z` in the chart is the zero set of an ideal `I`. It is open in `Z`, so unramified.
  let ι := c.toAffineChart.ι
  obtain ⟨I, e, eq⟩ := (IsClosedImmersion.Spec_iff (f := pullback.snd z ι)).1 inferInstance
  let part : AffineChart (z ≫ f) :=
    { Ring := c.ring ⧸ I
      ι := e.inv ≫ pullback.fst z ι
      ι_comp := by
        simpa [pullback.condition_assoc, eq] using!
          c.toAffineChart.point_comp (Ideal.Quotient.mkₐ R I) }
  have : Algebra.FormallyUnramified R (c.ring ⧸ I) :=
    RingHom.formallyUnramified_algebraMap.1 (part.of_hasRingHomProperty @FormallyUnramified ‹_›)
  -- The chart is smooth, so `1` is a combination of the `da / θ` with `a ∈ I`. One of these is a
  -- unit of `U`.
  have mem : 1 ∈ Ideal.span (c.derivation '' I) :=
    singularIdeal_le_span_image _ (by simp [c.isNodal.smooth_iff.1 c.toAffineChart.smooth])
  obtain ⟨_, ⟨a, equation, rfl⟩, unit⟩ :=
    U.valuation.exists_eq_one_of_mem_span hc.valuation_le_one mem (by simp)
  refine ⟨a, unit, fun w T centre hT ↦ ?_⟩
  -- The centre of `T` is the prime `p` of the functions that are not units of `T`.
  let l := Spec.map (CommRingCat.ofHom ((algebraMap c.ring _).codRestrict T hT))
  let p := l (closedPoint _)
  have := h.proper
  have := f.isSeparated_source
  have centre_eq : z w = ι p := centre.unique ⟨l ≫ ι,
    (Spec.map_comp_assoc ..).symm.trans c.isAffineChart.specMap_algebraMap_fromSpec, rfl⟩
  -- It lies on `Z`, so it contains `I`.
  obtain ⟨y, hy : pullback.snd z ι y = p⟩ := (Scheme.Pullback.range_snd z ι).ge ⟨w, centre_eq⟩
  have vanishes : a ∈ p.asIdeal := by
    rw [← hy, eq]
    exact Ideal.ker_le_comap _ (Ideal.mk_ker.ge equation)
  exact (T.valuation_lt_one_iff _).1 vanishes

variable (h) [Algebra Ω E] [Algebra R O] [Algebra R E] [IsScalarTower R O E]
  [IsScalarTower R C.field E]

/-- Every valuation ring of `E` over `O` contains the ring of some nodal chart. -/
theorem exists_liesOver (hU : U.LiesOver O) : ∃ c : h.NodalChart, U.IsOver c.ring :=
  h.exists_isOver_ring hU.isOver_comap

variable [IsAlgClosed Ω] {V : ConstantReduction O E}

variable [IsFunctionField Ω E]

/-! ### The reduction of a place

Let `π` be a local map from `O` to a field `κ`, for example the residue map. -/

variable {κ : Type} [Field κ] [Algebra R κ] (π : O →ₐ[R] κ) {Q Q' : Place Ω E}

variable (Q) in
/-- The reduction of the place `Q`, a point of `𝒳` with values in `κ`: on a chart whose functions
have values in `O` at `Q`, take these values and apply `π`. The chart does not matter
(`NodalChart.reduction_eq`). -/
def reduction : Spec (.of κ) ⟶ 𝒳 :=
  have chart := h.exists_liesOver (Q.liesOver_compositeRing (W := O))
  chart.choose.toAffineChart.point (π.comp (Q.evalOn R chart.choose_spec))

namespace NodalChart

variable {h} (c : h.NodalChart)

/-- Let the functions of a chart lie in the ring `U` of the functions that have a value in `O` at
`Q`. Then the generic point of `𝒳` extends to a point `l` over `U`. Taking the value and applying
`π` turns it into the point of the chart given by evaluation at `Q`. -/
theorem exists_lift (hQ : (Q.compositeRing O).IsOver c.ring) :
    ∃ l : Spec (.of (Q.compositeRing O)) ⟶ 𝒳,
      Spec.algebraMap _ E ≫ l = Spec.algebraMap C.field E ≫ C.generic ≫ i ∧
      Spec.map (CommRingCat.ofHom (π.toRingHom.comp (Q.compositeValue O))) ≫ l =
        c.toAffineChart.point (π.comp (Q.evalOn R hQ)) :=
  -- The point comes from the inclusion `ι` of the rings; compose it with the two maps out of `U`.
  let ι : c.ring →+* Q.compositeRing O := (algebraMap c.ring E).codRestrict _ hQ
  ⟨Spec.map (CommRingCat.ofHom ι) ≫ c.toAffineChart.ι,
    (Spec.map_comp_assoc ..).symm.trans (c.isAffineChart.algebraMap_comp_fromSpec E),
    (Spec.map_comp_assoc ..).symm⟩

/-- On a chart the reduction of `Q` is evaluation at `Q` followed by `π`. -/
theorem reduction_eq (hQ : (Q.compositeRing O).IsOver c.ring) :
    h.reduction π Q = c.toAffineChart.point (π.comp (Q.evalOn R hQ)) := by
  -- This chart and the chosen one extend the generic point. As `𝒳` is separated, there is only one
  -- such extension.
  have := h.proper
  have := f.isSeparated_source
  obtain ⟨l, generic, special : _ = h.reduction π Q⟩ :=
    exists_lift π _ (h.exists_liesOver Q.liesOver_compositeRing).choose_spec
  obtain ⟨l', generic', special'⟩ := c.exists_lift π hQ
  obtain rfl : l = l' := eq_of_specMap_comp_eq Subtype.val_injective (generic.trans generic'.symm)
  rw [← special, special']

/-- If the reduction of `Q` lies in a chart, the functions of the chart have values in `O` at
`Q`. -/
theorem isOver_of_reduction_mem [IsLocalHom π.toRingHom]
    (mem : h.reduction π Q (closedPoint κ) ∈ c.opens) : (Q.compositeRing O).IsOver c.ring := by
  -- Evaluation at `Q` and `π` are local maps. So the reduction lies at the image of the closed
  -- point under `l`, which is the centre of the valuation ring.
  obtain ⟨l, generic, special : _ = h.reduction π Q⟩ :=
    exists_lift π _ (h.exists_liesOver Q.liesOver_compositeRing).choose_spec
  have closed : l (closedPoint _) = h.reduction π Q (closedPoint κ) := by
    rw [← special]
    exact congrArg l (comap_closedPoint (π.toRingHom.comp (Q.compositeValue O))).symm
  have centre : IsCentre _ (Q.compositeRing O) (h.reduction π Q (closedPoint κ)) :=
    ⟨l, generic, closed⟩
  -- The ring dominates the local ring of `𝒳` at its centre, which contains that of the chart.
  have dominates := h.isModel.dominates_comap_stalk centre
  exact fun z ↦ dominates.subset (c.isAffineChart.le_stalk mem z.2)

end NodalChart

/-! ### The model over `O` -/

variable [Algebra F Ω] (ext : IsConstantExtension F C.field Ω E)

variable (O) in
/-- The normalised base change of the model `𝒳` to the valuation ring `O`, in a form that lets one
study `𝒳` by valuations. It is given by the list of the irreducible components of its special fibre,
each represented by its local ring, a valuation ring of the function field `E = Ω(C)`. A valuation
ring over `O` is on the list if `𝒳` does not contract it to a point: some function that is regular
at its centre on `𝒳` has a nonconstant residue (one transcendental over the residue field of
`O`). -/
def modelOver : Model O E :=
  have := h.proper
  .ofFinset h.isModel.finite_components.toFinset <| by
    -- Take a chart inside a valuation ring over `O`, and a nonconstant function `z` on it.
    obtain ⟨U, hU⟩ := O.exists_liesOver (L := E)
    obtain ⟨c, hc⟩ := h.exists_liesOver hU
    obtain ⟨_, _, _⟩ := ext.exists_isScalarTower
    obtain ⟨z, hz⟩ := (c.isTangentField_form.baseChange ext).exists_diff_ne_zero
    simpa using c.isAffineChart.components_nonempty hU hc (transcendental_of_diff_ne_zero hz)

variable {h ext}

local notation "M" => modelOver O h ext

/-- The components of `modelOver` are exactly the Gauss points that `𝒳` does not contract. -/
theorem mem_components_iff : V ∈ (M).components ↔ V ∈ h.isModel.components E O := by
  simp [modelOver]

/-- Let a component `V` of the model contain the ring `A` of an affine chart of `𝒳`. Then some
function of the chart has a residue at `V` that is transcendental over the residue field of `O`
(`IsGauss`). -/
theorem exists_isGauss {N A} (chart : h.isModel.IsAffineChart N A) (hV : V ∈ (M).components)
    (hA : V.ring.IsOver A) : ∃ z : A, V.IsGauss (algebraMap _ E z) := by
  have := h.proper
  simpa using! chart.exists_isGauss (mem_components_iff.1 hV) hA (Algebra.adjoin_eq _)

namespace NodalChart

variable (c : h.NodalChart)

variable (ext) in
/-- If a valuation ring `U` over `O` contains the ring of a nodal chart of `𝒳`, then so does the
local ring of the model over `O` at the centre of `U`. That is, this model dominates the chart. -/
theorem mem_localRing (hU : U.LiesOver O) (hc : U.IsOver c.ring) (a : c.ring) :
    algebraMap _ E a ∈ (M).localRing U :=
  have := h.proper
  c.isAffineChart.mem_localRing_of_components_subset (fun _ ↦ mem_components_iff.2) hU hc a

variable [Algebra F E] [IsScalarTower F Ω E] [IsScalarTower F C.field E]

variable (Ω E) in
/-- The generator `θ` of the dualising sheaf on a nodal chart, as a differential form on the
function field `E` with constants extended to `Ω`. -/
abbrev formOver : Ω[E⁄Ω] := KaehlerDifferential.map F Ω C.field E c.form

section Form

omit [IsAlgClosed Ω] [IsFunctionField Ω E] [Algebra R E] [IsScalarTower R C.field E]
variable (ext)
include ext

/-- After extending the constants to `Ω`, the generator `θ` of a chart is still the form dual to its
derivation `δ`: one has `da = δ a • θ` on `E`. -/
theorem isTangentField : IsTangentField R (algebraMap _ E) c.derivation (c.formOver Ω E) :=
  c.isTangentField_form.baseChange ext

/-- **The dualising form of a nodal curve has at most logarithmic poles.** For every valuation ring
`U` of `E` that contains the ring of a chart, the generator `θ` of the chart has the form `a du / u`
with `a ∈ U` and `u ∈ E`. At the node `x y = π`, with `δ = x ∂/∂x - y ∂/∂y`, it is `θ = dx / x`. -/
theorem isIntegralLogForm (hc : U.IsOver c.ring) : IsIntegralLogForm U (c.formOver Ω E) := by
  -- We have `db = δ b • θ`. As the chart is nodal, some `b` has `δ b ≠ 0` and `|b| ≤ |δ b|`.
  obtain ⟨b₀, hb₀⟩ := c.isNodal.exists_apply_ne_zero
  have δ_b₀ : algebraMap _ E (c.derivation b₀) ≠ 0 := by simpa using hb₀
  obtain ⟨b, δ_ne, le⟩ := c.isNodal.exists_valuation_le_valuation_derivation U _ hc δ_b₀
  exact isIntegralLogForm_of_valuation_le ((c.isTangentField ext).diff_eq b) δ_ne le

end Form

variable [IsDedekindDomain R]

/-! Let `A` be the ring that `O` and the chart generate, the chart over `O`. -/

local notation "A" => Algebra.adjoin O (algebraMap C.field E '' NodalChart.ring c)

section

variable (ext) (hU : U.LiesOver O) (hc : U.IsOver c.ring)
include hU hc

/-- **The local rings of the model over `O` are those of the base change.** Let the valuation ring
`U` over `O` contain the functions of a nodal chart of the scheme, and let `A` be the ring that they
generate with `O`. Then the local ring of `modelOver` at the centre of `U` is the localisation of
`A` at this centre. -/
theorem localRing_eq : (M).localRing U = localAt A U := by
  have generators (a : c.ring) : algebraMap _ E a ∈ A := Algebra.subset_adjoin ⟨a, a.2, rfl⟩
  have le : A ≤ (M).localRing U := Algebra.adjoin_le <|
    Set.image_subset_iff.2 fun a ha ↦ c.mem_localRing ext hU hc ⟨a, ha⟩
  refine ge_antisymm ((Model.dominates_localRing hU).localAt_le le) ?_
  -- The ring `A` is normal, so Zariski's main theorem applies.
  have : IsIntegrallyClosedIn A E :=
    Subring.isIntegrallyClosedIn_iff.2 fun _ ↦ c.mem_adjoin_of_isIntegral ext O
  have centre : Dominates U (localAt A U) :=
    dominates_localAt (.trans le (Model.localRing_subset hU))
  obtain inside | ⟨V, hV, through, dominates : Dominates V.ring (localAt A U)⟩ :=
    (M).localRing_le_or_exists_dominates hU centre
  · exact inside
  -- A component `V` that dominates the local ring of `A` is equal to it, as some function `z` of
  -- the chart is not constant on `V`.
  obtain ⟨z, gauss⟩ := exists_isGauss c.isAffineChart hV fun a ↦ through (le (generators a))
  have eq : (localAt A U : Set E) = V.ring :=
    gauss.coe_eq_ring dominates (le_localAt A U (generators z))
  exact through.trans eq.ge

/-- **Derivatives on the model come from those on a chart.** Let `θ` be the generator of the
dualising sheaf on the chart. For each member `g` of the local ring of the model, `dg / θ` is a
combination over this ring of the `da / θ` for functions `a` of the chart. -/
theorem formRatio_diff_mem {g : E} (hg : g ∈ (M).localRing U) :
    formRatio (diff Ω g) (c.formOver Ω E) ∈
      Submodule.span ((M).localRing U) (.range fun a ↦ algebraMap _ E (c.derivation a)) := by
  -- The local ring is a localisation of `A`. Let `J` be the module of these combinations.
  rw [c.localRing_eq ext hU hc] at hg ⊢
  set J := Submodule.span (localAt A U) (.range fun a ↦ algebraMap _ E (c.derivation a))
  have field := c.isTangentField ext
  let D := dualVectorField (c.formOver Ω E)
  have value (a : c.ring) : D (algebraMap _ E a) = algebraMap _ E (c.derivation a) := by
    rw [dualVectorField_apply, field.diff_eq, formRatio_smul_self field.ne_zero]
  -- By the product rule `D = d / θ` maps `A` into `J`, and by the quotient rule its localisation.
  have on_A (a : A) : D a ∈ J := (D.restrictScalars O).apply_mem_of_smul_mem a.2
    (fun b hb _ ↦ J.smul_mem ⟨b, le_localAt A U hb⟩)
    (Set.forall_mem_image.2 fun a ha ↦ (value ⟨a, ha⟩).symm ▸ Submodule.subset_span ⟨_, rfl⟩)
  have : Algebra.FormallyUnramified A (localAt A U) := .of_isLocalization (valueOneSubmonoid A U)
  exact D.map_mem_of_formallyUnramified A (localAt A U).val.toRingHom (fun b _ ↦ J.smul_mem b)
    on_A ⟨g, hg⟩

end

variable (ext) in
/-- **The closed points of the model are those of the charts.** Let the functions of a chart have
values in `O` at two places. These places lie above the same point of the model over `O` if and only
if each function of the chart has values with the same image under `π`. -/
theorem sp_eq_iff [IsLocalHom π.toRingHom] (hQ : (Q.compositeRing O).IsOver c.ring)
    (hQ' : (Q'.compositeRing O).IsOver c.ring) :
    (M).sp Q' = (M).sp Q ↔ ∀ a, π (Q'.evalOn R hQ' a) = π (Q.evalOn R hQ a) := by
  refine ⟨fun same a ↦ (O.map_eq_iff_valuation_sub_lt_one π.toRingHom).2 <|
    (M).valuation_value_sub_lt_one same (c.mem_localRing ext Q'.liesOver_compositeRing hQ' a),
    fun close ↦ ?_⟩
  -- Evaluation at a place `P` followed by `π` is a map `ρ` on the chart `A` over `O`. It is local,
  -- so it shows which functions are units at `P`.
  algebraize [π.toRingHom]
  have regular {P : Place Ω E} (hP : (P.compositeRing O).IsOver c.ring) :
      (P.compositeRing O).IsOver A := fun s ↦
    (adjoin_subset_iff P.liesOver_compositeRing.algebraMap_mem).2
      (Set.forall_mem_image.2 fun a ha ↦ hP ⟨a, ha⟩) s.2
  let ρ {P : Place Ω E} (hP) : A →ₐ[O] κ := (Algebra.ofId O κ).comp (P.evalOn O (regular hP))
  have unit {P : Place Ω E} (hP) (s : A) :
      IsUnit (ρ hP s) ↔ (P.compositeRing O).valuation s = 1 :=
    (isUnit_map_iff (π.toRingHom.comp (P.compositeValue O)) ⟨s, regular hP s⟩).trans
      (ValuationSubring.valuation_eq_one_iff ..)
  -- The two maps agree on the functions of the chart, which generate `A`.
  have same : ρ hQ' = ρ hQ := AlgHom.adjoin_ext <| by
    rintro _ ⟨a, ha, rfl⟩
    exact close ⟨a, ha⟩
  -- Both local rings are localisations of `A`, and they invert the same functions.
  rw [Model.sp, Model.sp, c.localRing_eq ext Q.liesOver_compositeRing hQ,
    c.localRing_eq ext Q'.liesOver_compositeRing hQ']
  exact SetLike.ext fun g ↦ exists_congr fun s ↦ and_congr_right fun hs ↦ by
    rw [← unit hQ ⟨s, hs⟩, ← unit hQ' ⟨s, hs⟩, same]

/-- The generator `θ` of the dualising sheaf on a chart has no zero or pole along a component `V` of
the special fibre that meets the chart: `|θ/dz| = 1` at `V`, for any function `z` whose residue has
a nonzero differential. -/
theorem formNorm_formOver (hV : V ∈ (M).components) (hc : V.ring.IsOver c.ring) :
    V.formNorm (c.formOver Ω E) = 1 := by
  -- The form `θ` is logarithmic, so `|θ| ≤ 1`. Take a function `z` with `|dz| = 1`.
  refine (c.isIntegralLogForm ext hc).formNorm_le_one.antisymm ?_
  set θ := c.formOver Ω E
  have hz := V.isSeparating_red_separatingLift
  set z := V.separatingLift
  -- The ring of `V` is a local ring of the model, so `dz / θ` is a combination of the `da / θ`.
  have local_eq : ((M).localRing V.ring : Set E) = V.ring :=
    Model.coe_localRing_eq hV (Model.dominates_localRing V.liesOver)
  have integral : V.norm (formRatio (diff Ω z) θ) ≤ 1 := V.norm.le_of_mem_span
    (c.formRatio_diff_mem ext V.liesOver hc (local_eq.ge hz.mem_ring))
    (fun b ↦ V.norm_le_one_iff.2 (local_eq.le b.2))
    (Set.forall_mem_range.2 fun _ ↦ V.norm_le_one_iff.2 (hc _))
  calc 1 = V.formNorm (formRatio (diff Ω z) θ • θ) := by
        rw [formRatio_smul_cancel (c.isTangentField ext).ne_zero, hz.formNorm_diff]
    _ ≤ V.formNorm θ := by grw [V.formNorm_smul, integral, one_mul]

variable (ext) in
/-- **The generator of a chart generates the dualising sheaf of the model over `O`** at the centre
of every valuation ring `U` over `O` that contains the chart. -/
theorem isDualisingGeneratorAt (hU : U.LiesOver O) (hc : U.IsOver c.ring) :
    (M).IsDualisingGeneratorAt ∅ ((M).localRing U) (c.formOver Ω E) :=
  -- A valuation ring that contains the local ring at the centre of `U` contains the chart.
  have contains {U' : ValuationSubring E} (subset : ((M).localRing U : Set E) ⊆ U') :
      U'.IsOver c.ring := fun a ↦ subset (c.mem_localRing ext hU hc a)
  { ne_zero := (c.isTangentField ext).ne_zero
    ordForm_eq _ hQ := by simpa using c.ordForm_eq_zero (c.isTangentField ext) (contains hQ)
    formNorm_eq_one _ hV on := c.formNorm_formOver hV (contains on)
    isIntegralLogForm _ hU' := c.isIntegralLogForm ext (contains hU') }

end NodalChart

variable (h O ext) in
/-- The model of `𝒳` over `O` is nodal: the dualising sheaf has a generator at every closed point of
the special fibre. -/
theorem isNodal_modelOver [IsDedekindDomain R] : (M).IsNodal := by
  -- At the centre of a branch `b`, take the generator of a chart `c` that contains the centre.
  obtain ⟨_, _, _⟩ := ext.exists_isScalarTower
  refine ⟨fun b _ ↦ ?_⟩
  obtain ⟨c, hc⟩ := h.exists_liesOver b.liesOver
  exact ⟨c.formOver Ω E, c.isDualisingGeneratorAt ext b.liesOver hc⟩

variable (h ext) in
/-- **The closed points of the model are points of `𝒳`.** Two places lie above the same point of the
model over `O` if and only if they have the same reduction on `𝒳`. -/
theorem sp_eq_iff_reduction_eq [IsDedekindDomain R] [IsLocalHom π.toRingHom] :
    (M).sp Q' = (M).sp Q ↔ h.reduction π Q' = h.reduction π Q := by
  -- Take a chart `c` whose functions have values in `O` at `Q`. If this holds at `Q'` too, both
  -- sides say that the values at the two places are congruent.
  obtain ⟨_, _, _⟩ := ext.exists_isScalarTower
  obtain ⟨c, hQ⟩ := h.exists_liesOver (Q.liesOver_compositeRing (W := O))
  have on_chart (hQ' : (Q'.compositeRing O).IsOver c.ring) :
      (M).sp Q' = (M).sp Q ↔ h.reduction π Q' = h.reduction π Q := by
    simp [c.sp_eq_iff π ext hQ hQ', c.reduction_eq π hQ, c.reduction_eq π hQ', AffineChart.point,
      cancel_mono, Spec.map_inj, CommRingCat.hom_ext_iff, DFunLike.ext_iff]
  refine ⟨fun same ↦ (on_chart fun z ↦ ?_).1 same, fun same ↦ (on_chart ?_).2 same⟩
  · -- The functions of the chart are regular at the point below both places.
    exact Model.localRing_subset Q'.liesOver_compositeRing
      (same.ge (c.mem_localRing ext Q.liesOver_compositeRing hQ z))
  · -- The common reduction lies in the chart.
    refine c.isOver_of_reduction_mem π ?_
    rw [same, c.reduction_eq π hQ]
    exact c.isAffineChart.range_fromSpec.le ⟨_, rfl⟩

end NodalModel.IsModel

import Lib.NodalModel.Chart
import Lib.Scheme.Criteria
import Lib.Scheme.ProjectiveClosure
import Lib.StableReduction.Families.Atlas

/-!
# The family of curves of a polarised atlas

This file spreads out a marked curve to a proper family over a proper `ℚ`-scheme. Let `L / K` be a
function field of one variable over an algebraically closed field of characteristic zero, and `T` a
finite set of places (the marks). A polarised atlas `A` (`PolarisedAtlas`) has a tuple `r` of
constants and finitely many charts: nodal open parts of plane curves `G(φ, z) = 0` with the marks
on `φ = 0` and the rings `A.ring γ ⊆ L`, over the rings `A.base γ ⊆ K` of ratios of the `r`. Each
chart has a section of a power `ω(T)ᵏ` of `ω(T)`, the dualising sheaf with simple poles on `T`.

The chart `γ` lies above `r (j γ) ≠ 0`. Its section times `r (j γ) ^ N`, for the exponent
`N = A.twist`, is regular on all charts as a section of `ω(T)ᵏ ⊗ 𝓛ᴺ`, where `r` generates `𝓛`, and
so are the products with the coordinates of `γ` (`PolarisedAtlas.twisted`). The closures in
projective spaces of `r` and of the products of the `r`, the twisted sections and the coordinates
of the charts give a morphism `π : X → S` of proper `ℚ`-schemes, and the charts cover
`X` (`PolarisedAtlas.nonempty_realization`). On the intersection of two charts the forms `dφ / G_Y`
differ by a unit, as both generate the dualising sheaf. The powers of `dφ / (φ G_Y)` generate one
bundle, so the functions `φ` have the same zeros. These form the marked divisor
(`Realization.markIdeal`), which is étale over `S` and has the equation `φ = 0` on each chart.
`Families.RealizationFibre` shows that the fibres of `π` are geometrically connected.

Reference: Temkin, Stable modification of relative curves, 2010, §1 (stable extension theorem);
compare Thm 1.5 (stable modification theorem).
-/

open CategoryTheory AlgebraicGeometry FunctionField CommRingCat

noncomputable section

namespace Curve.PolarisedAtlas

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [IsFunctionField K L] {T : Finset (Place K L)} (A : PolarisedAtlas T)

theorem degree_ne_zero : A.degree ≠ 0 := (A.isPolarised A.γ₀).degree_ne_zero

/-- The local equation on the chart `γ` of the polarising section of the chart `γ'`: its ratio to
the `k`-th power of the logarithmic form of `γ`, where `k` is the degree. -/
def coeff (γ γ' : A.ι) : L :=
  A.e γ' * formRatio (A.planeChart γ').model.logForm (A.planeChart γ).model.logForm ^ A.degree

/-- On its own chart the polarising section has the local equation `e γ`. -/
theorem coeff_self (γ : A.ι) : A.coeff γ γ = A.e γ := by
  simp [coeff, formRatio_self (A.planeChart γ).model.logForm_ne_zero]

theorem r_div_mem (γ : A.ι) (b : A.κ) : algebraMap K L (A.r b / A.r (A.j γ)) ∈ A.ring γ :=
  (A.ring γ).algebraMap_mem ⟨_, div_mem_chart A.r b _⟩

/-- The homogeneous coordinates of the family. Each is a product of a coordinate
`r b` of the base, the twist `r (j γ) ^ N`, the polarising section of the chart `γ` (written on the
fixed chart `γ₀`) and a coordinate of the plane chart `γ`. -/
def coordinate : A.κ × A.ι × Fin 4 → L
  | (b, γ, i) =>
    algebraMap K L (A.r b * A.r (A.j γ) ^ A.twist) * (A.coeff A.γ₀ γ * (A.planeChart γ).coord i)

/-- The index of the coordinate that is inverted on the chart `γ`. -/
abbrev index (γ : A.ι) : A.κ × A.ι × Fin 4 := (A.j γ, γ, 0)

/-- The ratios of the homogeneous coordinates (`coordinate`) to the one that is inverted on a chart
`γ` (`index`) generate over `ℚ` exactly the ring of this chart. So the plane charts are standard
affine charts of the closure of the curve in projective space. -/
theorem chart_coordinate (γ : A.ι) :
    chart ℚ A.coordinate (A.index γ) = (A.ring γ).restrictScalars ℚ := by
  -- The ratio of two coordinates is a product of three functions on the chart.
  have unit := (A.isPolarised γ).isUnitIn_coeff
  have ratio (b γ' i) : A.coordinate (b, γ', i) / A.coordinate (A.index γ) =
      algebraMap K L (A.r b / A.r (A.j γ)) *
        (algebraMap K L (A.r (A.j γ') / A.r (A.j γ)) ^ A.twist *
          (A.coeff γ γ' * (A.planeChart γ').coord i)) * (A.e γ)⁻¹ := by
    have ne (γ) := (A.planeChart γ).model.logForm_ne_zero
    simp only [coordinate, coeff, ← formRatio_div_formRatio (ne γ) (ne A.γ₀), map_mul, map_pow,
      map_div₀, div_pow, PlaneChart.coord_zero]
    ring
  refine le_antisymm (chart_le_iff.2 fun (b, γ', i) ↦ ?_) ?_
  · rw [ratio]
    exact mul_mem (mul_mem (A.r_div_mem γ b) (A.twisted γ γ' i)) unit.inv_mem
  -- For `γ` itself it is the product of a ratio of the `r` and a coordinate of the plane chart.
  have mem (b i) : algebraMap K L (A.r b / A.r (A.j γ)) * (A.planeChart γ).coord i ∈
      chart ℚ A.coordinate (A.index γ) := by
    convert div_mem_chart (k := ℚ) A.coordinate (b, γ, i) (A.index γ) using 1
    rw [ratio, coeff_self, div_self (A.r_ne_zero _), map_one]
    field [unit.ne_zero]
  -- So the standard chart contains the ratios of the `r` and these coordinates, which generate the
  -- ring over `ℚ`.
  refine (Algebra.adjoin_algebraMap_image_union_eq_adjoin_adjoin ℚ _ _).ge.trans
    (Algebra.adjoin_le ?_)
  rintro _ (⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨i, rfl⟩)
  · -- The ratio `r b / r (j γ)` is its own product with the coordinate `1`.
    simpa using mem b 0
  · -- The coordinate `i` is its own product with `r (j γ) / r (j γ)`.
    simpa [A.r_ne_zero] using mem (A.j γ) i

/-- A family of curves glued from the polarised atlas `A`: a proper morphism `π : X → S` of integral
proper `ℚ`-schemes, with function fields embedded in `L` and `K`, such that the rings of the charts
of `A` are those of an affine open cover of `X` and their base rings are those of affine open sets
of `S`. -/
structure Realization : Type 1 where
  /-- The total space. -/
  X : Scheme.{0}
  /-- The base. -/
  S : Scheme.{0}
  /-- The projection of the family to its base. -/
  π : X ⟶ S
  /-- The structure morphism of the base. -/
  b : S ⟶ Spec (.of ℚ)
  /-- The generic point of the total space, with values in `L`. -/
  η : Spec (.of L) ⟶ X
  /-- The generic point of the base, with values in `K`. -/
  ξ : Spec (.of K) ⟶ S
  /-- The charts, as open sets of the total space. -/
  U : A.ι → X.Opens
  /-- The open sets of the base below the charts. -/
  V : A.ι → S.Opens
  [isProper : IsProper π]
  [isProper_base : IsProper b]
  /-- The total space is integral, and `η` embeds its function field in `L`. -/
  isModel : IsModel (π ≫ b) η
  /-- The base is integral, and `ξ` embeds its function field in `K`. -/
  isModel_base : IsModel b ξ
  /-- The open set `U γ` is affine, and its ring is that of the chart `γ` of the atlas. -/
  isAffineChart : ∀ γ, isModel.IsAffineChart (U γ) ((A.ring γ).restrictScalars ℚ)
  /-- The open set `V γ` is affine, and its ring is the base ring of the chart `γ`. -/
  isAffineChart_base : ∀ γ, isModel_base.IsAffineChart (V γ) (A.base γ)
  /-- The charts cover the total space. -/
  exists_mem_U : ∀ y, ∃ γ, y ∈ U γ
  /-- On the generic points `π` is given by the inclusion of `K` in `L`. -/
  η_comp_π : η ≫ π = Spec.algebraMap K L ≫ ξ

/-- **The family of a polarised atlas.** For every polarised atlas there is a proper family of
curves `X → S` over a proper `ℚ`-scheme that is covered by the charts of the atlas. -/
theorem nonempty_realization : Nonempty A.Realization := by
  -- Let `S` and `X` be the closures of the two points with the given coordinates. The plane charts
  -- cover `X`, and each maps to its chart of the base. These maps glue to `π`.
  have ne (γ) : A.coordinate (A.index γ) ≠ 0 := by
    simp [coordinate, coeff, A.r_ne_zero, (A.isPolarised γ).isUnitIn_coeff.ne_zero,
      IsMonicPlaneModel.logForm_ne_zero, formRatio_eq_zero_iff]
  obtain ⟨S, b, ξ, isModel_base, V, _, standard_base⟩ :=
    exists_isModel_isAffineChart_adjoin ℚ A.r (Function.ne_iff.2 ⟨_, A.r_ne_zero (A.j A.γ₀)⟩)
  obtain ⟨X, t, η, isModel, U, _, standard⟩ :=
    exists_isModel_isAffineChart_adjoin ℚ A.coordinate (Function.ne_iff.2 ⟨_, ne A.γ₀⟩)
  have isChart_base (γ) : isModel_base.IsAffineChart (V (A.j γ)) (A.base γ) :=
    standard_base _ (A.r_ne_zero _)
  have isChart (γ) : isModel.IsAffineChart (U (A.index γ)) ((A.ring γ).restrictScalars ℚ) :=
    A.chart_coordinate γ ▸ standard _ (ne γ)
  have exists_mem_U (y) : ∃ γ, y ∈ U (A.index γ) := by
    -- The point is the centre of a valuation ring, which contains the ring of some chart.
    obtain ⟨W, centre⟩ := isModel.exists_isCentre y
    obtain ⟨γ, subset⟩ := A.cover W (isModel.isOver_of_isCentre centre)
    exact ⟨γ, ((isChart γ).mem_iff_of_isCentre centre).2 fun a ↦ subset a.2⟩
  obtain ⟨π, η_comp_π, rfl⟩ : ∃ π : X ⟶ S, η ≫ π = Spec.algebraMap K L ≫ ξ ∧ π ≫ b = t := by
    -- The rational map is defined at `y ∈ U γ`, since the functions on `V γ` are regular there.
    refine isModel.exists_extension_of_forall_mem_stalk (hom_ext_spec_rat ..) fun y ↦ ?_
    obtain ⟨γ, hy⟩ := exists_mem_U y
    let φ := ofHom (algebraMap (A.base γ) L)
    have factors : Spec.map φ ≫ (isChart_base γ).fromSpec = Spec.algebraMap K L ≫ ξ :=
      (isChart_base γ).algebraMap_comp_fromSpec L
    have regular (a : A.base γ) : φ a ∈ isModel.stalk y :=
      (isChart γ).le_stalk hy ((A.ring γ).algebraMap_mem a)
    exact ⟨.of (A.base γ), φ, (isChart_base γ).fromSpec, factors, regular⟩
  exact ⟨{
    X, S, π, b, η, ξ, isModel, isModel_base, exists_mem_U, η_comp_π
    isAffineChart := isChart, isAffineChart_base := isChart_base, isProper := .of_comp π b, .. }⟩

namespace Realization

attribute [instance] isProper isProper_base

variable {A} (Φ : A.Realization) {γ γ' : A.ι} {y : Φ.X} {x : L}

instance : IsIntegral Φ.X := Φ.isModel.isIntegral

instance : Φ.S.IsSeparated := Φ.b.isSeparated_source

instance : Φ.X.IsSeparated := Φ.π.isSeparated_source

/-- The local ring of the total space at `y`, as a subalgebra of `L`. -/
abbrev stalk (y : Φ.X) : Subalgebra ℚ L := Φ.isModel.stalk y

/-- The embedding of the function field of the total space in `L`. -/
abbrev fieldMap : Φ.X.functionField →+* L := Φ.isModel.stalkMap (genericPoint Φ.X)

variable {Φ}

/-! ### The charts and their overlaps -/

/-- A point lies in a chart if and only if all functions of that chart are regular at it. -/
theorem mem_U_iff : y ∈ Φ.U γ ↔ (A.ring γ : Set L) ⊆ Φ.stalk y :=
  (Φ.isAffineChart γ).mem_iff_le_stalk

variable (Φ) in
/-- The functions on a chart are rational functions on the total space. -/
theorem exists_fieldMap_eq (hx : x ∈ A.ring γ) : ∃ f, Φ.fieldMap f = x :=
  mem_U_iff.1 (Φ.isAffineChart γ).genericPoint_mem hx

/-- The functions of the base ring of a chart are regular at every point above the corresponding
open set of the base. -/
theorem algebraMap_mem_stalk (hy : Φ.π y ∈ Φ.V γ) {a : K} (ha : a ∈ A.base γ) :
    algebraMap K L a ∈ Φ.stalk y :=
  Φ.isModel_base.map_mem_stalk Φ.isModel Φ.η_comp_π ((Φ.isAffineChart_base γ).le_stalk hy ha)

/-- On a chart, `π` is the morphism of affine schemes given by the inclusion of the base ring in the
ring of the chart. -/
theorem fromSpec_π : (Φ.isAffineChart γ).fromSpec ≫ Φ.π =
    Spec.algebraMap (A.base γ) (A.ring γ) ≫ (Φ.isAffineChart_base γ).fromSpec := by
  -- It is enough to compare the two morphisms at the generic point.
  let j : Spec (.of (A.ring γ)) ⟶ Φ.X := (Φ.isAffineChart γ).fromSpec
  have generic : Spec.algebraMap _ L ≫ j = Φ.η := (Φ.isAffineChart γ).specMap_algebraMap_fromSpec
  apply eq_of_specMap_comp_eq (φ := algebraMap _ L) (l := j ≫ Φ.π) Subtype.val_injective
  rw [reassoc_of% generic, Φ.η_comp_π, ← Spec.map_comp_assoc]
  exact ((Φ.isAffineChart_base γ).algebraMap_comp_fromSpec L).symm

variable (Φ γ) in
theorem U_le_preimage_V : Φ.U γ ≤ Φ.π ⁻¹ᵁ Φ.V γ := fun _ hy ↦ by
  obtain ⟨p, rfl⟩ := (Φ.isAffineChart γ).range_fromSpec.ge hy
  exact (Φ.isAffineChart_base γ).range_fromSpec.le ⟨_, congr($(Φ.fromSpec_π (γ := γ)) p).symm⟩

/-- A point lies in the locus `a ≠ 0` of a chart if and only if it lies in the chart and `a` is a
unit of its local ring. -/
theorem mem_basicOpen_iff {a : A.ring γ} : y ∈ Φ.X.basicOpen ((Φ.isAffineChart γ).equiv.symm a) ↔
    y ∈ Φ.U γ ∧ IsUnitIn (Φ.stalk y) (a : L) := by
  rw [← and_iff_right_of_imp (@Φ.X.basicOpen_le _ _ y)]
  refine and_congr_right fun hy ↦ ?_
  rw [Φ.isModel.mem_basicOpen_iff hy, (Φ.isAffineChart γ).sectionValue_equiv_symm a]

/-- The products of the polarising section of the chart `γ` with the coordinates of `γ` are regular
above the open set `V γ` of the base: so are their local equations on each chart `γ'`. -/
theorem coeff_mul_mem_stalk (hy : y ∈ Φ.U γ') (above : Φ.π y ∈ Φ.V γ) (i : Fin 4) :
    A.coeff γ' γ * (A.planeChart γ).coord i ∈ Φ.stalk y := by
  -- The twist is a power of `r (j γ) / r (j γ')`, which is a unit there.
  have unit : IsUnitIn (Φ.stalk y) (algebraMap K L (A.r (A.j γ) / A.r (A.j γ'))) :=
    ⟨by simp [A.r_ne_zero], mem_U_iff.1 hy (A.r_div_mem γ' _),
      by simpa using algebraMap_mem_stalk above (div_mem_chart A.r (A.j γ') _)⟩
  exact (unit.pow _).mem_of_mul_mem (mem_U_iff.1 hy (A.twisted γ' γ i))

variable (Φ) in
/-- **The section of a chart clears the poles of its functions.** Let `σ` be the polarising section
of the chart `γ`. For a function `β` on this chart and some `n`, the section `σⁿ β` is regular above
the open set `V γ` of the base. On the chart `γ'` the local equation of `σ` is `A.coeff γ' γ`. -/
theorem exists_pow_mul_mem_stalk {β : L} (hβ : β ∈ A.ring γ) :
    ∃ n : ℕ, ∀ γ', ∀ y ∈ Φ.U γ', Φ.π y ∈ Φ.V γ → A.coeff γ' γ ^ n * β ∈ Φ.stalk y := by
  -- As one coordinate is `1`, the function `β` is a form `F` of some degree `n` in the coordinates.
  obtain ⟨n, F, hF, value⟩ := (eventually_exists_isHomogeneous (x := (A.planeChart γ).coord)
    (b := 0) one_ne_zero (by simpa [chart] using! hβ)).exists
  -- So `σⁿ β` is the same form in the products of `σ` with the coordinates, which are regular.
  refine ⟨n, fun γ' y hy above ↦ ?_⟩
  have form : A.coeff γ' γ ^ n * β = F.aeval (A.coeff γ' γ • (A.planeChart γ).coord) := by
    simp [hF.aeval_smul_eq_pow_mul, value]
  rw [form]
  exact F.eval₂_mem (fun m _ ↦ algebraMap_mem_stalk above (F.coeff m).2)
    (coeff_mul_mem_stalk hy above)

/-- The polarising section of `γ` generates at the points of the chart `γ`. -/
theorem isUnitIn_coeff_self (hy : y ∈ Φ.U γ) : IsUnitIn (Φ.stalk y) (A.coeff γ γ) :=
  A.coeff_self γ ▸ (A.isPolarised γ).isUnitIn_coeff.mono (mem_U_iff.1 hy)

/-- Above `V γ` the polarising section of `γ` generates only at points of the chart `γ`. -/
theorem mem_U_of_isUnitIn_coeff (hy : y ∈ Φ.U γ') (above : Φ.π y ∈ Φ.V γ)
    (unit : IsUnitIn (Φ.stalk y) (A.coeff γ' γ)) : y ∈ Φ.U γ :=
  mem_U_iff.2 fun _ hβ ↦ by
    obtain ⟨n, clears⟩ := Φ.exists_pow_mul_mem_stalk hβ
    exact (unit.pow n).mem_of_mul_mem (clears γ' y hy above)

/-- **The charts are nodal.** Let `U` be an affine open subset of the chart `γ`, the plane curve
`G(φ, z) = 0`, above an affine open subset `V` of its base, and let `U` contain a point `y`. Then
`U` is a nodal curve over `V` for a derivation `δ` with `ds = δ s • form`. So the form
`dφ / (∂G/∂z)` of the chart generates the dualising sheaf on `U`. -/
theorem exists_isNodal {U V} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (le : U ≤ Φ.π ⁻¹ᵁ V)
    (U_le : U ≤ Φ.U γ) (V_le : V ≤ Φ.V γ) (hy : y ∈ U) :
    letI := (Φ.π.appLE V U le).hom.toAlgebra
    ∃ δ : Derivation Γ(Φ.S, V) Γ(Φ.X, U) Γ(Φ.X, U), IsNodal δ ∧ ∀ s, diff K (sectionValue Φ.η U s) =
      sectionValue Φ.η U (δ s) • (A.planeChart γ).model.form := by
  -- The restriction `e` of functions on the base is étale, and `π` pulls `e a` back to `a ∈ L`.
  let := (Φ.π.appLE V U le).hom.toAlgebra
  have mem := Φ.isModel.top_le_preimage_of_mem hy
  have mem_base := Φ.isModel_base.top_le_preimage_of_mem (le hy)
  obtain ⟨e, he, e_value⟩ := (Φ.isAffineChart_base γ).exists_etale hV V_le mem_base
  have value (a) : sectionValue Φ.η U (Φ.π.appLE V U le (e a)) = algebraMap K L a := by
    rw [sectionValue_appLE mem, Φ.η_comp_π, sectionValue_specMap_comp mem_base, e_value]
  -- The whole chart is a nodal curve over its base ring. Restrict it to `U` and extend the base.
  algebraize [e, (Φ.π.appLE V U le).hom.comp e]
  obtain ⟨δ, nodal, diff_eq⟩ := (A.isPolarised γ).exists_derivation_isNodal
  exact nodal.exists_dual_of_le (Φ.isAffineChart γ) diff_eq hU U_le mem value Γ(Φ.S, V)

/-- At a point of two charts, the ratio of their forms `dφ / G_Y` is a unit. -/
theorem isUnitIn_formRatio_form (hy : y ∈ Φ.U γ) (hy' : y ∈ Φ.U γ') :
    IsUnitIn (Φ.stalk y) (formRatio (A.planeChart γ').model.form (A.planeChart γ).model.form) := by
  -- Both forms generate the dualising sheaf on the intersection of the charts, which is affine and
  -- lies above the intersection of their bases.
  have hU := (Φ.isAffineChart γ).isAffineOpen.inf (Φ.isAffineChart γ').isAffineOpen
  have hV := (Φ.isAffineChart_base γ).isAffineOpen.inf (Φ.isAffineChart_base γ').isAffineOpen
  have le : Φ.U γ ⊓ Φ.U γ' ≤ Φ.π ⁻¹ᵁ (Φ.V γ ⊓ Φ.V γ') :=
    inf_le_inf (Φ.U_le_preimage_V γ) (Φ.U_le_preimage_V γ')
  let := (Φ.π.appLE _ _ le).hom.toAlgebra
  obtain ⟨δ, nodal, dual⟩ := exists_isNodal hU hV le inf_le_left inf_le_left ⟨hy, hy'⟩
  obtain ⟨δ', nodal', dual'⟩ := exists_isNodal hU hV le inf_le_right inf_le_right ⟨hy, hy'⟩
  exact nodal.isUnitIn_formRatio Φ.isModel nodal' (A.planeChart γ).model.form_ne_zero dual dual'
    ⟨hy, hy'⟩

/-- **The first coordinates of two charts have the same zeros.** At a point of two charts, if the
first coordinate `φ'` of one is a unit, so is the first coordinate `φ` of the other. -/
theorem isUnitIn_φ_of_overlap (hy : y ∈ Φ.U γ) (hy' : y ∈ Φ.U γ')
    (unit : IsUnitIn (Φ.stalk y) (A.planeChart γ').φ) :
    IsUnitIn (Φ.stalk y) (A.planeChart γ).φ := by
  -- The logarithmic forms have the ratio `φ' ρ / φ`, where the ratio `ρ` of the forms is a unit. So
  -- the local equation `s = A.coeff γ' γ` of the section of `γ` satisfies `s φᵏ = e (φ' ρ)ᵏ`, a
  -- unit.
  set φ := (A.planeChart γ).φ
  let φ' := (A.planeChart γ').φ
  let ρ := formRatio (A.planeChart γ).model.form (A.planeChart γ').model.form
  have product : A.coeff γ' γ * φ ^ A.degree = A.e γ * (φ' * ρ) ^ A.degree := by
    rw [coeff, IsMonicPlaneModel.formRatio_logForm, mul_assoc, ← mul_pow, mul_right_comm,
      div_mul_cancel₀ _ (A.planeChart γ).model.transcendental.ne_zero]
  have factor : IsUnitIn (Φ.stalk y) (A.coeff γ' γ * φ ^ A.degree) :=
    product ▸ ((A.isPolarised γ).isUnitIn_coeff.mono (mem_U_iff.1 hy)).mul
      ((unit.mul (isUnitIn_formRatio_form hy' hy)).pow _)
  -- Both `s` and `φ` are regular, so they are units.
  have regular : A.coeff γ' γ ∈ Φ.stalk y := by
    simpa using coeff_mul_mem_stalk hy' (Φ.U_le_preimage_V γ hy) 0
  have φ_mem : φ ∈ Φ.stalk y := mem_U_iff.1 hy PlaneChart.φ_mem_ring
  rw [← pow_sub_one_mul A.degree_ne_zero, ← mul_assoc,
    IsUnitIn.mul_iff (mul_mem regular (pow_mem φ_mem _)) φ_mem] at factor
  exact factor.2

/-! ### The marked divisor -/

variable (Φ) in
/-- The equation of the marked divisor on a chart: its first coordinate `φ`, as a section of the
structure sheaf. -/
def markEquation (γ : A.ι) : Γ(Φ.X, Φ.U γ) :=
  (Φ.isAffineChart γ).equiv.symm ⟨_, PlaneChart.φ_mem_ring⟩

/-- The value of the equation of the marked divisor at the generic point is `φ`. -/
@[simp]
theorem sectionValue_markEquation (γ : A.ι) :
    sectionValue Φ.η _ (Φ.markEquation γ) = (A.planeChart γ).φ :=
  (Φ.isAffineChart γ).sectionValue_equiv_symm _

variable (Φ) in
/-- The ideal sheaf of the marked divisor: the reduced closed subscheme of the total space that is
given on each chart by `φ = 0`. -/
def markIdeal : Φ.X.IdealSheafData :=
  .vanishingIdeal (⨆ γ, Φ.X.basicOpen (Φ.markEquation γ)).compl

/-- A point of a chart lies on the marked divisor if and only if `φ` is not a unit there. -/
theorem mem_support_markIdeal_iff (hy : y ∈ Φ.U γ) :
    y ∈ Φ.markIdeal.support ↔ ¬IsUnitIn (Φ.stalk y) (A.planeChart γ).φ := by
  -- The support is the complement of the union of the loci `φ ≠ 0` of all charts.
  refine not_congr (TopologicalSpace.Opens.mem_iSup.trans
    ⟨fun ⟨γ', mem⟩ ↦ ?_, fun unit ↦ ⟨γ, mem_basicOpen_iff.2 ⟨hy, unit⟩⟩⟩)
  obtain ⟨hy', unit⟩ := mem_basicOpen_iff.1 mem
  exact isUnitIn_φ_of_overlap hy hy' unit

/-- Let the chart `γ` of the family `Φ` be the plane curve `G(φ, z) = 0`. Its closed subscheme
`φ = 0` (`markEquation`), which is where the marks lie, is étale over the base. -/
theorem etale_quotient_markEquation (γ : A.ι) :
    ((Ideal.Quotient.mk (.span {Φ.markEquation γ})).comp
      (Φ.π.appLE _ _ (Φ.U_le_preimage_V γ)).hom).Etale := by
  -- The chart is a nodal curve for a derivation `δ` with `δ φ = G_Y`, which is coprime to `φ`.
  let := (Φ.π.appLE _ _ (Φ.U_le_preimage_V γ)).hom.toAlgebra
  have chart := Φ.isAffineChart γ
  obtain ⟨δ, nodal, dual⟩ := exists_isNodal chart.isAffineOpen
    (Φ.isAffineChart_base γ).isAffineOpen _ le_rfl le_rfl chart.genericPoint_mem
  have value : sectionValue Φ.η _ (δ (Φ.markEquation γ)) = (A.planeChart γ).model.derivY := by
    apply smul_left_injective L (A.planeChart γ).model.form_ne_zero
    simp only [← dual, IsMonicPlaneModel.derivY_smul_form, sectionValue_markEquation]
  have coprime : IsCoprime (Φ.markEquation γ) (δ (Φ.markEquation γ)) := by
    -- In the ring of the chart `G_Y` is coprime to `φ` times the Hessian, hence to `φ`. It remains
    -- to see that `G_Y` corresponds to the section `δ φ`.
    convert! (A.isPolarised γ).nodal.of_mul_right_left.symm.map chart.equiv.symm.toRingHom using 1
    exact chart.equiv.eq_symm_apply.2 (Subtype.ext value)
  exact (nodal.isDualising.etale_iff_isCoprime Ideal.Quotient.mk_surjective Ideal.mk_ker).2 coprime

/-- On a chart the first coordinate `φ` generates the ideal of the marked divisor. -/
theorem markIdeal_ideal (γ : A.ι) :
    Φ.markIdeal.ideal ⟨_, (Φ.isAffineChart γ).isAffineOpen⟩ = Ideal.span {Φ.markEquation γ} := by
  -- The ideal `(φ)` is radical, as its zero scheme is étale over an integral base.
  have radical : (Ideal.span {Φ.markEquation γ}).IsRadical := by
    have : IsDomain Γ(Φ.S, Φ.V γ) := (Φ.isAffineChart_base γ).equiv.toMulEquiv.isDomain
    exact (Ideal.isRadical_iff_quotient_reduced _).2 ((etale_quotient_markEquation γ).isReduced
      (by simp [IsDomain.minimalPrimes_eq_singleton_bot]))
  have support (y) (hy : y ∈ Φ.U γ) :
      y ∈ Φ.markIdeal.support ↔ y ∉ Φ.X.basicOpen (Φ.markEquation γ) := by
    rw [mem_support_markIdeal_iff hy, Φ.isModel.mem_basicOpen_iff hy, sectionValue_markEquation]
  exact (vanishingIdeal_ideal_eq_radical support).trans radical.radical

/-- **The marked divisor is étale over the base.** -/
instance : Etale (Φ.markIdeal.subschemeι ≫ Φ.π) := by
  refine etale_subschemeι_comp _ _ fun y ↦ ?_
  obtain ⟨γ, hy⟩ := Φ.exists_mem_U y
  refine ⟨⟨_, (Φ.isAffineChart γ).isAffineOpen⟩, ⟨_, (Φ.isAffineChart_base γ).isAffineOpen⟩,
    Φ.U_le_preimage_V γ, hy, ?_⟩
  rw [markIdeal_ideal]
  exact etale_quotient_markEquation γ

end Realization

end Curve.PolarisedAtlas

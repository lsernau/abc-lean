import Lib.NodalModel.BaseChange
import Lib.StableReduction.Stability.Dualising

/-!
# Stable models

This file treats proper flat models `𝒳` over `R` of a smooth curve that are stable, that is, nodal
with ample dualising sheaf `ω` (`IsStable`). A nodal chart is an affine open set,
at worst nodal, on which a differential form generates `ω`.

The model is stable if the generators of two nodal charts define a map to the projective line whose
standard charts pull back to these charts (`isStable_of_mem_iff`): each generator is then a global
section whose non-vanishing locus is its own affine chart. This is applied in
`Lib.NodalModel.Arithmetic.GenusTwo`.

Let `modelOver` be the normalised base change of `𝒳` to a valuation ring `O` of an algebraically
closed field. If `R` is a Dedekind domain and `𝒳` is stable, then `modelOver` is stable in the sense
of `Model.IsStable`: it is nodal, and `ω` has positive degree on each of its components
(`isStable_modelOver`). Indeed some section of `ωⁿ` is nonzero exactly on an affine open set that
meets the component; as the component is complete, the section has a zero on it. This is used in
`New.Curves.CanonicalClass.NodeValue.Scheme`.

Reference: Deligne, Mumford, The irreducibility of the space of curves of given genus, 1969,
Definition 1.1, Theorem 1.2.
-/

open FunctionField

noncomputable section

namespace NodalModel.IsModel

open CategoryTheory AlgebraicGeometry Curve

variable {R F Ω E : Type} [CommRing R] [Field F] [Algebra R F]
  [IsFractionRing R F] {C : SmoothCurve F} [Algebra R C.field] [IsScalarTower R F C.field]
  {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of R)} {i : C.X ⟶ 𝒳}

/-- **Criterion for stability.** Let two nodal charts with the generators `θ` and `θ'` cover a nodal
model. Let the first be the set of points where `θ' / θ` is regular, and the second the set where
`θ / θ'` is regular, like the two charts of the projective line. Then the model is stable: its
dualising sheaf is ample. -/
theorem isStable_of_mem_iff (model : IsModel C f i) (c c' : model.NodalChart)
    (cover : ∀ y, y ∈ c.opens ∨ y ∈ c'.opens)
    (hc : ∀ y, y ∈ c.opens ↔ formRatio c'.form c.form ∈ model.isModel.stalk y)
    (hc' : ∀ y, y ∈ c'.opens ↔ formRatio c.form c'.form ∈ model.isModel.stalk y) :
    IsStable C f i := by
  -- By symmetry let the point lie in `c`. The form `θ` is a global section whose non-vanishing
  -- locus is `c`. Check this on a chart `c₀`, where the section has the coefficient `r`.
  refine ⟨model, fun x ↦ ?_⟩
  wlog hx : x ∈ c.opens generalizing c c'
  · exact this c' c (cover · |>.symm) hc' hc ((cover x).resolve_left hx)
  refine ⟨1, one_pos, power F 1 c.form, c.opens, hx, c.isAffineChart.isAffineOpen,
    fun V hη ϑ hϑ ↦ ?_⟩
  obtain ⟨c₀, rfl, rfl⟩ := model.exists_nodalChart_of_isGenerator hϑ
  let r := formRatio c.form c₀.form
  -- Two generators at a point differ by a unit. So `r` is regular, and a unit exactly on `c`.
  have regular (y) (hy : y ∈ c₀.opens) : r ∈ model.isModel.stalk y := by
    obtain mem | mem := cover y
    · exact (c₀.isUnitIn_formRatio c hy mem).mem
    · simpa only [formRatio_mul_formRatio c'.form_ne_zero] using
        mul_mem ((hc' y).1 mem) (c₀.isUnitIn_formRatio c' hy mem).mem
  have unit_iff (y) (hy : y ∈ c₀.opens) : y ∈ c.opens ↔ IsUnitIn (model.isModel.stalk y) r := by
    refine ⟨c₀.isUnitIn_formRatio c hy, fun unit ↦ (cover y).elim id fun mem ↦ (hc y).2 ?_⟩
    rw [← formRatio_div_formRatio c.form_ne_zero c₀.form_ne_zero, div_eq_mul_inv]
    exact mul_mem (c₀.isUnitIn_formRatio c' hy mem).mem unit.inv_mem
  obtain ⟨a, eq⟩ : ∃ a, restrict C i c₀.opens hη a = r :=
    (c₀.mem_ring_iff hη).1 (c₀.isAffineChart.mem_iff_forall_mem_stalk.2 regular)
  have form_eq : power F 1 c.form = r • power F 1 c₀.form := by
    rw [← pow_one r, ← power_smul, formRatio_smul_cancel c₀.form_ne_zero]
  have locus (y) (hy : y ∈ c₀.opens) : y ∈ c.opens ↔ y ∈ 𝒳.basicOpen a := by
    rw [model.isModel.mem_basicOpen_iff hy, unit_iff y hy, ← eq, restrict_eq_sectionValue]
  refine ⟨a, by rwa [eq], ?_⟩
  calc c₀.opens ⊓ c.opens = c₀.opens ⊓ 𝒳.basicOpen a :=
        SetLike.ext fun y ↦ and_congr_right (locus y)
    _ = 𝒳.basicOpen a := inf_eq_right.2 (𝒳.basicOpen_le a)

variable [Field Ω] [IsAlgClosed Ω] [Field E] [Algebra Ω E]
  [Algebra C.field E] [IsFunctionField Ω E] (O : ValuationSubring Ω)
  [Algebra R O] [Algebra R E] [IsScalarTower R O E]
  [IsScalarTower R C.field E] [Algebra F Ω] [IsDedekindDomain R]

/-- **A stable model stays stable.** Let `𝒳` be a nodal model over a Dedekind domain. If `ω` is
ample, then its model over a valuation ring `O` of an algebraically closed field is nodal and `ω`
has positive degree on every component. -/
theorem isStable_modelOver (stable : IsStable C f i)
    (ext : IsConstantExtension F C.field Ω E) : (stable.1.modelOver O ext).IsStable ∅ := by
  -- Let `V` be a component, with centre `y`. Some section of `ωⁿ` has as non-vanishing locus an
  -- affine neighbourhood `A` of `y`. Write it as `s θ₀ⁿ`, for `θ₀` the generator of a chart.
  obtain ⟨h, ample⟩ := stable
  have := h.proper
  obtain ⟨_, _, _⟩ := ext.exists_isScalarTower
  let M := h.modelOver O ext
  have nodal : M.IsSemistable ∅ := h.isNodal_modelOver O ext
  refine ⟨nodal, fun V hV ↦ ?_⟩
  obtain ⟨y, centre⟩ := h.isModel.exists_isCentre_of_isOver V.liesOver.isOver_comap
  obtain ⟨n, -, ω, A, mem, affine, locus⟩ := ample y
  obtain ⟨c₀, -⟩ := h.exists_mem_opens y
  obtain ⟨s, rfl⟩ : ∃ s : C.field, s • power F n c₀.form = ω :=
    (bijective_smul_power c₀.form_ne_zero).2 ω
  -- For each form `θ` the section is `coeff θ • θⁿ`.
  let θ₀ := c₀.formOver Ω E
  let s' := algebraMap C.field E s
  let coeff (θ : Ω[E⁄Ω]) : E := s' * formRatio θ₀ θ ^ n
  -- At the centre of a valuation ring `U` over `O` take the generator `θ` of a chart `c`. Its
  -- coefficient is regular there, and a unit of `U` if and only if `U` contains the ring `B` of
  -- `A`.
  obtain ⟨B, chart⟩ := h.isModel.exists_isAffineChart_of_isAffineOpen affine mem
  have exists_generator {U : ValuationSubring E} (hU : U.LiesOver O) :
      ∃ θ, M.IsDualisingGeneratorAt ∅ (M.localRing U) θ ∧ coeff θ ∈ M.localRing U ∧
        (U.IsOver B ↔ U.valuation (coeff θ) = 1) := by
    obtain ⟨y, centre⟩ := h.isModel.exists_isCentre_of_isOver hU.isOver_comap
    obtain ⟨c, hy, hη, generator⟩ := h.exists_isGenerator y
    obtain ⟨a, eq, inf_eq : c.opens ⊓ A = 𝒳.basicOpen a⟩ := locus _ hη _ generator
    have coeff_eq : coeff (c.formOver Ω E) = algebraMap C.field E (c.isAffineChart.equiv a) := by
      unfold coeff
      rw [ext.formRatio_map c.form_ne_zero, ← map_pow, ← map_mul,
        (smul_power_eq_smul_power_iff c.form_ne_zero).1 eq, restrict_eq_sectionValue]
      rfl
    have hc : U.IsOver c.ring := c.isAffineChart.isOver_of_isCentre centre hy
    refine ⟨_, c.isDualisingGeneratorAt ext hU hc,
      coeff_eq ▸ c.mem_localRing ext hU hc (c.isAffineChart.equiv a), ?_⟩
    calc U.IsOver B ↔ y ∈ A := (chart.mem_iff_of_isCentre centre).symm
      _ ↔ y ∈ 𝒳.basicOpen a := by simp [← inf_eq, hy]
      _ ↔ U.valuation (coeff (c.formOver Ω E)) = 1 := by
        rw [centre.mem_basicOpen_iff hy, ValuationSubring.valuation_comap_eq_one_iff, coeff_eq]
        rfl
  -- The section has norm one along `V`, whose centre lies in `A`.
  have on_A : V.ring.IsOver B := chart.isOver_of_isCentre centre mem
  have one : V.norm s' * V.formNorm θ₀ ^ n = 1 := by
    obtain ⟨θ, hθ, -, unit⟩ := exists_generator V.liesOver
    rw [← V.norm_formRatio (hθ.formNorm_eq_one V hV (Model.localRing_subset V.liesOver)),
      ← map_pow, ← map_mul]
    exact V.isEquiv_norm.eq_one_iff_eq_one.2 (unit.1 on_A)
  -- It is a regular multiple of each generator, as two generators differ by a unit.
  have regular (P θ) (hθ : M.IsDualisingGeneratorAt ∅ (M.point ⟨V, P⟩) θ) :
      coeff θ ∈ M.point ⟨V, P⟩ := by
    obtain ⟨θ', hθ', mem, -⟩ := exists_generator (Branch.liesOver ⟨V, P⟩)
    exact mul_formRatio_pow_mem_of_mem hθ'.ne_zero mem (hθ'.isUnitIn_formRatio hθ).mem
  -- Some function `z` on `A` is not constant on `V`, so it has a pole `b` there.
  obtain ⟨z, nonconstant : V.IsGauss (algebraMap _ E z.1)⟩ := exists_isGauss chart hV on_A
  obtain ⟨P, pole⟩ : ∃ P, algebraMap _ E z ∉ Branch.ring ⟨V, P⟩ :=
    (V.isGauss_iff_exists_notMem.1 nonconstant).2
  let b : Branch O E := ⟨V, P⟩
  obtain ⟨θ, hθ, -, unit⟩ := exists_generator b.liesOver
  -- If `ω` had no positive degree on `V`, the section would generate `ωⁿ` at `b`. Then `b` would
  -- lie over `A`, and `z` would be regular there.
  by_contra! nonpos : M.logDegree ∅ V ≤ 0
  have generates : IsUnitIn (M.point b) (coeff θ) :=
    nodal.isUnitIn_of_logDegree_nonpos hV nonpos regular one hθ
  have b_on_A : b.ring.IsOver B := unit.2 (generates.valuation_eq_one (Model.point_subset_ring b))
  exact pole (b_on_A z)

end NodalModel.IsModel

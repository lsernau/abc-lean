import Lib.Curve.CanonicalNorm.Basic
import Lib.Curve.Scheme.Pluriform
import Lib.NodalModel.Chart
import Lib.NodalModel.Fibre

/-!
# Nodal charts and sections of the dualising sheaf of a model

This file describes the powers of the dualising sheaf `ω` of a model of a curve by differential
forms on the curve. Let `C` be a smooth curve over the fraction field `F` of a domain `R`, and let
`f : 𝒳 → Spec R` be a nodal model with generic fibre `i : C → 𝒳`. A nodal chart (`NodalChart`) is
an affine open set of `𝒳` that is a complete intersection with singular locus unramified over `R`,
together with a form `θ` that generates `ω` on it, in the sense that `d / θ` is a dualising
(Jacobian) derivation of its ring.

The ring of a chart is a subring of the function field, and each valuation ring over `R` contains
such a ring (`exists_isOver_ring`). The generators of `ω` on open sets of the scheme
(`IsGenerator`) are forms of nodal charts (`exists_nodalChart`), and two generators at a point
differ by a unit. For functions `x` and `φ` on `C`, the form `φ (dx)ⁿ` is a global section if
`φ (dx / θ)ⁿ` is regular on each nodal chart (`globalSectionCoeffs`); these are the global sections
of the scheme (`mem_globalSectionCoeffs_iff_forall`). Over a Dedekind domain `R` the charts stay
normal under base change to a normal domain `R'` whose fraction field is perfect and contains `F`
(`NodalChart.mem_adjoin_of_isIntegral`), and a form that is regular at every valuation ring over
`R'` is an `R'`-combination of global sections over `R` (`mem_span_globalSectionCoeffs`).
`Lib.NodalModel.BaseChange` uses the charts to make nodal models over valuation rings.
-/

open CategoryTheory AlgebraicGeometry FunctionField

noncomputable section

namespace NodalModel.IsModel

open Curve

variable {R F : Type} [CommRing R] [Field F] [Algebra R F] {C : SmoothCurve F}
  {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of R)} {i : C.X ⟶ 𝒳} [IsFractionRing R F] [Algebra R C.field]
  [IsScalarTower R F C.field] (h : IsModel C f i)

include h in
/-- A nodal model of `C` is a model in the function field `F(C)`, in the sense of
`Lib.Scheme.Model`: the morphism `Spec F(C) ⟶ 𝒳` is schematically dense and lies over `R`. -/
theorem isModel : AlgebraicGeometry.IsModel f (C.generic ≫ i) :=
  have := h.flat
  have generic : AlgebraicGeometry.IsModel (K := C.field) C.hom C.generic :=
    C.isModel
  generic.of_isPullback h.fibre

/-- A nodal chart of a nodal model: an affine open set that is a complete intersection curve
with singular locus unramified over `R`, together with a differential form `θ` that generates the
dualising sheaf on it. An example is `x y = c`, for `c ≠ 0`, with `θ = dx / x`. -/
structure NodalChart (h : IsModel C f i) where
  /-- The underlying open set of the model. -/
  opens : 𝒳.Opens
  /-- The ring of regular functions, as a subalgebra of the function field. -/
  ring : Subalgebra R C.field
  /-- The open set is affine and not empty, with this ring. -/
  isAffineChart : h.isModel.IsAffineChart opens ring
  /-- The generator `θ` of the dualising sheaf. -/
  form : Ω[C.field⁄F]
  /-- The derivation `a ↦ da / θ` of the ring of regular functions. -/
  derivation : Derivation R ring ring
  /-- The chart is a nodal curve over `R`, and the derivation is its Jacobian. -/
  isNodal : Curve.IsNodal derivation
  /-- The derivation is dual to the form: `da = δ a • θ`. -/
  diff_eq (a) : diff F a.1 = (derivation a).1 • form

variable {U : 𝒳.Opens} {y : 𝒳} {W : ValuationSubring C.field} {x φ : C.field} {n : ℕ}

/-! ### Generators of the dualising sheaf -/

/-- The restriction of a section to the function field (`restrict`) is its value at
the generic point of the curve. -/
theorem _root_.NodalModel.restrict_eq_sectionValue (hη) :
    ⇑(restrict C i U hη) = sectionValue (C.generic ≫ i) U :=
  funext fun a ↦ (sectionValue_fromSpecStalk_comp i hη a).symm

include h in
/-- Every non-empty open set of a nodal model contains the image of the generic point of `C`. -/
theorem genericPoint_mem_preimage (hy : y ∈ U) : genericPoint C.X ∈ i ⁻¹ᵁ U :=
  Set.mem_of_eq_of_mem Scheme.fromSpecStalk_closedPoint.symm
    (h.isModel.top_le_preimage_of_mem hy (x := IsLocalRing.closedPoint C.field) trivial)

variable {h} in
/-- The ring of a nodal chart consists of the restrictions of the sections over the chart. -/
theorem NodalChart.mem_ring_iff (c : h.NodalChart) (hη) :
    φ ∈ c.ring ↔ ∃ a, restrict C i c.opens hη a = φ := by
  rw [restrict_eq_sectionValue]
  exact (Set.ext_iff.1 c.isAffineChart.range_sectionValue φ).symm

/-- Let `U` be a nonempty affine open set that is a complete intersection, and let the zero scheme
of its Jacobian derivation `δ` be unramified over the base (`IsChart`). Then `U` carries a
`NodalChart`, whose generator of the dualising sheaf is the only form `ϑ` with `da = δ a • ϑ` for
all functions `a` on `U`. -/
theorem exists_nodalChart {δ : Γ(𝒳, U) → Γ(𝒳, U)} (hδ : IsChart f U δ) (hη) :
    ∃ c : h.NodalChart, c.opens = U ∧ ∀ ϑ,
      (∀ a, diff F (restrict C i U hη a) = restrict C i U hη (δ a) • ϑ) ↔ ϑ = c.form := by
  -- Carry `δ` to a derivation `d` of the ring of regular functions. By Cramer's rule `b ↦ db` is
  -- a multiple of it, so `θ = da / d a` for any `a` with `d a ≠ 0`.
  let := (f.constSection U).toAlgebra
  obtain ⟨affine, δ', nodal', δ'_eq⟩ := exists_isNodal_of_isChart hδ
  obtain ⟨A, hU⟩ := h.isModel.exists_isAffineChart_of_isAffineOpen affine hη
  obtain ⟨d, nodal, -, d_eq : ∀ a, d (hU.equiv a) = hU.equiv (δ' a)⟩ :=
    nodal'.exists_extension (φ := ⟨hU.equiv.toRingHom, hU.equiv_constSection⟩)
      (.liftEquiv R (.of_bijective hU.equiv.bijective))
  obtain ⟨a, ha⟩ : ∃ a, (d a).1 ≠ 0 := by simpa using nodal.exists_apply_ne_zero
  let θ := (d a).1⁻¹ • diff F a.1
  have diff_eq (b) : diff F b.1 = (d b).1 • θ := nodal.isDualising.D_eq_smul F ha b
  refine ⟨⟨U, A, hU, θ, d, nodal, diff_eq⟩, rfl, fun ϑ ↦ ?_⟩
  -- The condition on `ϑ` says that `d b • θ = d b • ϑ` for all `b`. Cancel `d a`.
  calc _ ↔ ∀ b, (d b).1 • θ = (d b).1 • ϑ := by
        simp only [restrict_eq_sectionValue, ← hU.coe_equiv, diff_eq, d_eq, δ'_eq,
          hU.equiv.surjective.forall]
    _ ↔ ϑ = θ := ⟨fun eq ↦ smul_right_injective _ ha (eq a).symm, by simp +contextual⟩

/-- A generator of the dualising sheaf on an open set (`IsGenerator`) is the form of a nodal chart.
-/
theorem exists_nodalChart_of_isGenerator {hη ϑ} (hϑ : IsGenerator C f i U hη ϑ) :
    ∃ c : h.NodalChart, c.opens = U ∧ ϑ = c.form := by
  obtain ⟨δ, chart, generates⟩ := hϑ
  obtain ⟨c, opens_eq, unique⟩ := h.exists_nodalChart chart hη
  exact ⟨c, opens_eq, (unique ϑ).1 generates⟩

/-- Each point lies in a nodal chart whose form is dual to the Jacobian of a presentation by
polynomials (`IsGenerator`). -/
theorem exists_isGenerator (y : 𝒳) :
    ∃ c : h.NodalChart, y ∈ c.opens ∧ ∃ hη, IsGenerator C f i c.opens hη c.form := by
  obtain ⟨U, δ, hy, chart⟩ := h.nodes y
  have hη := h.genericPoint_mem_preimage hy
  obtain ⟨c, rfl, unique⟩ := h.exists_nodalChart chart hη
  exact ⟨c, hy, hη, δ, chart, (unique _).2 rfl⟩

/-- Each point lies in a nodal chart. -/
theorem exists_mem_opens (y : 𝒳) : ∃ c : h.NodalChart, y ∈ c.opens :=
  (h.exists_isGenerator y).imp fun _ ↦ And.left

namespace NodalChart

variable {h} (c c' : h.NodalChart)

/-- A nodal chart as an `R`-algebra with an open immersion of its spectrum into `𝒳`. -/
abbrev toAffineChart : AffineChart f := c.isAffineChart.toAffineChart

variable (x n) in
/-- The map `φ ↦ φ (dx / θ)ⁿ`, for `θ` the generator of the chart. It gives the coefficient of the
form `φ (dx)ⁿ` as a multiple of `θⁿ`. -/
abbrev coeff : C.field →ₗ[R] C.field := .mulRight R (formRatio (diff F x) c.form ^ n)

/-- Let `θ` be the generator of the dualising sheaf on a nodal chart. The vector field `δ = d / θ`
of the chart is a tangent field with the dual form `θ` (`IsTangentField`): each derivation of the
ring of the chart is proportional to `δ`, and `da = δ a • θ` on the generic fibre. -/
theorem isTangentField_form : IsTangentField R (algebraMap _ C.field) c.derivation c.form :=
  have := surjectiveOnStalks_comp_of_isPullback (ξ := C.generic) h.fibre
  have := c.isAffineChart.isFractionRing
  have := c.isNodal.isDualising.finitePresentation
  { essFiniteType := inferInstance
    constant a := ⟨algebraMap R F a, by simp [← IsScalarTower.algebraMap_apply]⟩
    adjoin_eq_top := IsFractionRing.adjoin_range_eq_top
    smul_D := c.isNodal.isDualising.smul_comm _
    diff_eq := c.diff_eq }

/-- The generator of the dualising sheaf on a chart is a nonzero form. -/
theorem form_ne_zero : c.form ≠ 0 := c.isTangentField_form.ne_zero

/-- The ratio of the generators of two nodal charts is a unit at each point of both. -/
theorem isUnitIn_formRatio (hy : y ∈ c.opens) (hy' : y ∈ c'.opens) :
    IsUnitIn (h.isModel.stalk y) (formRatio c'.form c.form) := by
  -- Restrict both charts to an affine neighbourhood `V` of `y` that lies in both.
  obtain ⟨V, hV, y_mem, le : V ≤ c.opens ⊓ c'.opens⟩ :=
    exists_isAffineOpen_mem_and_subset (U := c.opens ⊓ c'.opens) ⟨hy, hy'⟩
  let := (f.constSection V).toAlgebra
  have mem := h.isModel.top_le_preimage_of_mem y_mem
  let value := sectionValue (C.generic ≫ i) V
  have restrict (a : h.NodalChart) (le : V ≤ a.opens) : ∃ d : Derivation R Γ(𝒳, V) Γ(𝒳, V),
      Curve.IsNodal d ∧ ∀ s, diff F (value s) = value (d s) • a.form :=
    a.isNodal.exists_dual_of_le a.isAffineChart a.diff_eq hV le mem
      (sectionValue_constSection h.isModel.comp_eq mem) R
  obtain ⟨d, hd, dual⟩ := restrict c (le.trans inf_le_left)
  obtain ⟨d', hd', dual'⟩ := restrict c' (le.trans inf_le_right)
  exact hd.isUnitIn_formRatio h.isModel hd' c.form_ne_zero dual dual' y_mem

/-! ### The generic fibre of a chart, over a field of constants `Ω` -/

variable {Ω E : Type} [Field Ω] [Field E] [Algebra Ω E] [Algebra C.field E] {θ : Ω[E⁄Ω]}
  (field : IsTangentField R (algebraMap _ E) c.derivation θ) {Q : Place Ω E}
  (hQ : Q.ring.IsOver c.ring)
include field hQ

variable (Q) in
/-- **The generic fibre of a nodal chart is smooth.** Let `E` be the function field of the curve
over a field `Ω` of constants. The values `δ a = da / θ` of the derivation of the chart cut out the
singular locus. At each place `Q` of `E` where the functions of the chart are regular, one of them
is a unit. -/
theorem exists_isUnitIn : ∃ a, IsUnitIn Q.ring (algebraMap _ E (c.derivation a)) := by
  -- The ideal of the `da / θ` contains a constant `r ≠ 0`, which is a unit at `Q`.
  have : FaithfulSMul R C.field := .trans R F _
  obtain ⟨r, mem, ne⟩ :=
    (Submodule.ne_bot_iff _).1 (h.under_singularIdeal_ne_bot c.toAffineChart c.isNodal)
  have nonzero : algebraMap C.field E (algebraMap R C.field r) ≠ 0 := by simpa
  obtain ⟨e, eq⟩ := field.constant r
  have unit : Q.ring.valuation (algebraMap Ω E e) = 1 :=
    ValuationSubring.IsOver.valuation_algebraMap Q.algebraMap_mem_ring
      (ne_zero_of_map (eq.trans_ne nonzero))
  -- So they do not all vanish at `Q`.
  obtain ⟨_, ⟨a, rfl⟩, one⟩ :=
    Q.ring.valuation.exists_eq_one_of_mem_span hQ.valuation_le_one mem (eq ▸ unit)
  exact ⟨a, Q.ring.valuation_eq_one_iff_isUnitIn.1 one⟩

variable [PerfectField Ω] [IsFunctionField Ω E]

/-- Over a perfect field `Ω` of constants, the generator `θ` of a chart has no zero or pole at the
places of its generic fibre. -/
theorem ordForm_eq_zero : Q.ordForm θ = 0 :=
  have ⟨_, unit⟩ := c.exists_isUnitIn field Q hQ
  field.ordForm_eq_zero hQ unit

/-- Let the field `Ω` of constants be perfect. At a place of the generic fibre of a chart with
generator `θ`, the coefficient `η (dx / θ)ⁿ` is regular if and only if the form `η (dx)ⁿ` is. -/
theorem mul_formRatio_pow_mem_ring_iff {η x : E} (dx : diff Ω x ≠ 0) :
    η * formRatio (diff Ω x) θ ^ n ∈ Q.ring ↔ Q.1 η ≤ .exp ((n • divForm (diff Ω x)) Q) := by
  -- The ratio `dx / θ` has the order of `dx`.
  have order : Q.1 (formRatio (diff Ω x) θ) = .exp (-Q.ordForm (diff Ω x)) := by
    rw [Q.valuation_formRatio dx field.ne_zero, c.ordForm_eq_zero field hQ, zero_sub]
  simp [Q.mem_ring_iff, order, ← WithZero.exp_nsmul, ← le_mul_inv_iff₀]

end NodalChart

/-- Finitely many nodal charts cover the model. -/
theorem exists_finset_mem_opens : ∃ s : Finset h.NodalChart, ∀ y, ∃ c ∈ s, y ∈ c.opens := by
  have := h.proper
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace f
  simpa [Set.eq_univ_iff_forall] using isCompact_univ.elim_finite_subcover
    (fun c : h.NodalChart ↦ (c.opens : Set 𝒳))
      (·.opens.isOpen) fun y _ ↦ by simpa using h.exists_mem_opens y

/-- Each valuation ring of the function field that contains the image of `R` contains the ring of
some nodal chart. -/
theorem exists_isOver_ring (hW : W.IsOver R) : ∃ c : h.NodalChart, W.IsOver c.ring :=
  have := h.proper
  let ⟨y, centre⟩ := h.isModel.exists_isCentre_of_isOver hW
  (h.exists_mem_opens y).imp fun c ↦ c.isAffineChart.isOver_of_isCentre centre

/-! ### Global sections -/

variable (x n) in
/-- The functions `φ` such that `φ (dx)ⁿ` is a regular multiple of `θⁿ` on each nodal chart, where
`θ` is the generator of the chart. For `dx ≠ 0` this is `H⁰(𝒳, ωⁿ)` as an `R`-submodule of the
function field. -/
def globalSectionCoeffs : Submodule R C.field :=
  ⨅ c : h.NodalChart, c.ring.toSubmodule.comap (c.coeff x n)

theorem mem_globalSectionCoeffs :
    φ ∈ h.globalSectionCoeffs x n ↔ ∀ c : h.NodalChart, c.coeff x n φ ∈ c.ring :=
  Submodule.mem_iInf _

/-- The form `φ (dx)ⁿ` is a global section of `ωⁿ` if each point lies in some nodal chart on which
it is a regular multiple of `θⁿ`, for `θ` the generator of the chart. -/
theorem mem_globalSectionCoeffs_of_forall_exists
    (locally : ∀ y, ∃ c : h.NodalChart, y ∈ c.opens ∧ c.coeff x n φ ∈ c.ring) :
    φ ∈ h.globalSectionCoeffs x n := by
  -- At a point `y` of a chart `c` the coefficient is that on `c'` times a unit.
  refine h.mem_globalSectionCoeffs.2 fun c ↦
    c.isAffineChart.mem_iff_forall_mem_stalk.2 fun y hy ↦ ?_
  obtain ⟨c', hy', regular⟩ := locally y
  exact mul_formRatio_pow_mem_of_mem c'.form_ne_zero (c'.isAffineChart.le_stalk hy' regular)
    (c.isUnitIn_formRatio c' hy hy').mem

/-- The coefficient of `φ (dx)ⁿ` on a chart with generator `θ` is regular if and only if
`φ (dx)ⁿ = a θⁿ` for a section `a` over the chart. -/
theorem coeff_mem_ring_iff (c : h.NodalChart) (hη) : c.coeff x n φ ∈ c.ring ↔
    ∃ a, φ • power F n (diff F x) = restrict C i c.opens hη a • power F n c.form := by
  simp only [c.mem_ring_iff hη, smul_power_eq_smul_power_iff c.form_ne_zero]
  exact exists_congr fun _ ↦ eq_comm

/-- The form `φ (dx)ⁿ` is a global section of `ωⁿ` if and only if, for each generator `ϑ` on an open
set `U`, it is `a ϑⁿ` with `a` regular on `U`. -/
theorem mem_globalSectionCoeffs_iff_forall :
    φ ∈ h.globalSectionCoeffs x n ↔ ∀ U hη ϑ, IsGenerator C f i U hη ϑ →
      ∃ a, φ • power F n (diff F x) = restrict C i U hη a • power F n ϑ := by
  refine ⟨fun mem U hη ϑ hϑ ↦ ?_,
    fun regular ↦ h.mem_globalSectionCoeffs_of_forall_exists fun y ↦ ?_⟩
  · obtain ⟨c, rfl, rfl⟩ := h.exists_nodalChart_of_isGenerator hϑ
    exact (h.coeff_mem_ring_iff c hη).1 (h.mem_globalSectionCoeffs.1 mem c)
  · obtain ⟨c, hy, hη, generator⟩ := h.exists_isGenerator y
    exact ⟨c, hy, (h.coeff_mem_ring_iff c hη).2 (regular _ _ _ generator)⟩

/-- The form `φ (dx)ⁿ` is a global section of `ωⁿ` if and only if each point lies in some open set,
with generator `ϑ`, on which it is a regular multiple of `ϑⁿ`. -/
theorem mem_globalSectionCoeffs_iff_local :
    φ ∈ h.globalSectionCoeffs x n ↔ ∀ y : 𝒳, ∃ U hη ϑ a, y ∈ U ∧ IsGenerator C f i U hη ϑ ∧
      φ • power F n (diff F x) = restrict C i U hη a • power F n ϑ := by
  refine ⟨fun mem y ↦ ?_, fun locally ↦ h.mem_globalSectionCoeffs_of_forall_exists fun y ↦ ?_⟩
  · obtain ⟨c, hy, hη, generator⟩ := h.exists_isGenerator y
    obtain ⟨a, eq⟩ := (h.coeff_mem_ring_iff c hη).1 (h.mem_globalSectionCoeffs.1 mem c)
    exact ⟨_, hη, _, a, hy, generator, eq⟩
  · obtain ⟨U, hη, ϑ, a, hy, hϑ, eq⟩ := locally y
    obtain ⟨c, rfl, rfl⟩ := h.exists_nodalChart_of_isGenerator hϑ
    exact ⟨c, hy, (h.coeff_mem_ring_iff c hη).2 ⟨a, eq⟩⟩

/-! ### Base change to a normal ring

Let `R` be a Dedekind domain, `R'` a normal domain over `R` with a perfect field of fractions
`Ω ⊇ F`, and `E` the function field of the curve over `Ω`. -/

variable {Ω E : Type} [Field Ω] [PerfectField Ω] [Field E] [Algebra F Ω] [Algebra Ω E]
  [Algebra C.field E] [Algebra F E] [IsScalarTower F Ω E] [IsScalarTower F C.field E] [Algebra R E]
  [IsScalarTower R C.field E] [IsFunctionField Ω E] [IsDedekindDomain R]
  (ext : IsConstantExtension F C.field Ω E) (R' : Type) [CommRing R'] [IsDomain R']
  [IsIntegrallyClosed R'] [Algebra R' Ω] [IsFractionRing R' Ω] [Algebra R' E]
  [IsScalarTower R' Ω E] [Algebra R R'] [IsScalarTower R R' E] {η : E}
include ext

variable {h} in
/-- **A chart stays normal under base change.** The ring that `R'` and the functions of a nodal
chart generate in `E` contains each function that is integral over it. -/
theorem NodalChart.mem_adjoin_of_isIntegral (c : h.NodalChart)
    (integral : IsIntegral (Algebra.adjoin R' (algebraMap C.field E '' c.ring)) η) :
    η ∈ Algebra.adjoin R' (algebraMap C.field E '' c.ring) := by
  -- Off the nodes `η` is regular, so a power of each `δ a` clears its poles.
  let δ := c.derivation
  have base (r) : algebraMap _ E (algebraMap R C.field r) ∈ (algebraMap R' E).range :=
    ⟨algebraMap R R' r, by simp [← IsScalarTower.algebraMap_apply]⟩
  have smooth (a) : ∃ N : ℕ, η * algebraMap C.field E (δ a ^ N) ∈
      Algebra.adjoin R' (algebraMap C.field E '' c.ring) := by
    rw [Set.image_eq_range] at integral ⊢
    simpa using! (c.isTangentField_form.baseChange ext).exists_mul_pow_mem_adjoin base integral a
  choose N smooth using smooth
  -- The `δ (u i)` for the coordinates `u i` generate the singular ideal, which is not zero.
  obtain ⟨_, P, -⟩ := c.isNodal.isDualising
  let u (i) := P.π (P.coord i)
  have le_iff {I} : singularIdeal δ ≤ I ↔ ∀ i, δ (u i) ∈ I := singularIdeal_le_iff_coord P
  obtain ⟨j, ne⟩ : ∃ j, δ (u j) ≠ 0 := by
    simpa using le_iff.not.1 (c.isNodal.not_singularIdeal_le_sq ⊥)
  -- By flat base change `η` is a combination of the set `S` of functions on `C` whose poles the
  -- same powers clear.
  let S := {φ : C.field | ∀ i, φ * δ (u i) ^ N (u i) ∈ c.ring}
  have combination : η ∈ Submodule.span R' (algebraMap _ E '' S) :=
    ext.mem_span_image_of_mul_mem_adjoin R' ⟨j, by simp [ne]⟩ (smooth <| u ·)
  -- By Hartogs' lemma these are regular at the nodes too.
  have : FaithfulSMul R C.field := .trans R F _
  have regular : S ⊆ c.ring := fun φ hφ ↦ by
    apply c.isNodal.mem_of_le_radical (h.under_singularIdeal_ne_bot c.toAffineChart c.isNodal)
    exact le_iff.2 fun i ↦ ⟨N (u i), by simpa [Subalgebra.smul_def, mul_comm φ] using hφ i⟩
  exact Algebra.span_le_adjoin _ _ (Submodule.span_mono (Set.image_mono regular) combination)

/-- **Base change for sections.** Let `dx ≠ 0`. On a nodal chart with generator `θ` write the form
`η (dx)ⁿ` of `E` as `a θⁿ`, so that `a = η (dx / θ)ⁿ`. Let each valuation ring of `E` over `R'`
contain, for some chart, its functions and this `a`. Then `η (dx)ⁿ` is a combination over `R'` of
global sections of `ωⁿ` on the model over `R`. -/
theorem mem_span_globalSectionCoeffs (dx : diff F x ≠ 0)
    (regular : ∀ V : ValuationSubring E, V.IsOver R' → ∃ c : h.NodalChart, V.IsOver c.ring ∧
      η * algebraMap _ E (formRatio (diff F x) c.form) ^ n ∈ V) :
    η ∈ Submodule.span R' (algebraMap C.field E '' h.globalSectionCoeffs x n) := by
  -- If `V` contains two charts, its centre `y` lies on both, so it holds the ratio of the
  -- generators.
  have := h.proper
  have ratio {V : ValuationSubring E} {c c' : h.NodalChart} (hc : V.IsOver c.ring)
      (hc' : V.IsOver c'.ring) : algebraMap _ E (formRatio c'.form c.form) ∈ V := by
    obtain ⟨y, hy, centre⟩ := c.isAffineChart.exists_isCentre (W := V.comap _) hc
    have hy' : y ∈ c'.opens := (c'.isAffineChart.mem_iff_of_isCentre centre).2 hc'
    exact (h.isModel.dominates_stalk centre).subset (c.isUnitIn_formRatio c' hy hy').mem
  -- So the coefficient on a chart `c` is integral over the chart over `R'`, which is normal.
  let τ (c : h.NodalChart) := formRatio (diff F x) c.form ^ n
  have on_chart (c) :
      η * algebraMap _ E (τ c) ∈ Algebra.adjoin R' (algebraMap C.field E '' c.ring) := by
    apply c.mem_adjoin_of_isIntegral ext R'
    refine isIntegral_adjoin_iff_forall_valuationSubring.2 fun V hV subset ↦ ?_
    have hc : V.IsOver c.ring := fun a ↦ subset ⟨a, a.2, rfl⟩
    obtain ⟨c', hc', mem⟩ := regular V hV
    rw [map_pow, ← formRatio_mul_formRatio c'.form_ne_zero, map_mul, mul_pow, ← mul_assoc]
    exact mul_mem mem (pow_mem (ratio hc hc') n)
  -- Apply flat base change to a finite cover by charts.
  obtain ⟨s, cover⟩ := h.exists_finset_mem_opens
  obtain ⟨c₀, mem, -⟩ := cover (i (genericPoint C.X))
  have ne : τ c₀ ≠ 0 := by simp [τ, formRatio_eq_zero_iff c₀.form_ne_zero, dx]
  have global : {φ | ∀ c : s, φ * τ c ∈ c.1.ring} ⊆ h.globalSectionCoeffs x n := fun φ hφ ↦
    h.mem_globalSectionCoeffs_of_forall_exists fun y ↦
      (cover y).imp fun c ⟨hc, hy⟩ ↦ ⟨hy, hφ ⟨c, hc⟩⟩
  exact Submodule.span_mono (Set.image_mono global)
    (ext.mem_span_image_of_mul_mem_adjoin R' ⟨⟨c₀, mem⟩, ne⟩ (on_chart ·))

end NodalModel.IsModel

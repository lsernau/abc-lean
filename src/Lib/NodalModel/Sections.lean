import Definitions.Curve.Arakelov
import Lib.Birational.Growth
import Lib.Curve.CanonicalNorm.Model
import Lib.Curve.Extension.Constant
import Lib.NodalModel.BaseChange
import Lib.Valuation.ZariskiRiemann.Chart

/-!
# Global sections of the powers of the dualising sheaf

This file shows that `H⁰(𝒳, ωⁿ)` is a lattice in the regular `n`-canonical forms of a curve and
commutes with base change to valuation rings. Here `R` is a Dedekind domain with fraction field `F`
of characteristic zero, and `𝒳` is a proper nodal model over `R` of a smooth curve `C` with
function field `K`. It is covered by nodal charts: affine open sets, at worst nodal, on which a
form `θ` generates the dualising sheaf `ω`. We fix a nonconstant `x ∈ K`; `Λ` is the module of the
`φ ∈ K` such that `φ (dx)ⁿ` is a global section, that is, a regular multiple of `θⁿ` on each chart.

The module `Λ` spans the regular forms (`span_globalSectionCoeffs`). It is finitely generated
(`finite_globalSectionCoeffs`): finitely many functions bound its poles at all valuation rings over
`R` (`exists_finrank_polesLE_le`). It spans the integral forms (`canonicalBall`) over a valuation
ring `O ⊇ R` of an algebraically closed field `Ω ⊇ F` (`canonicalBall_eq`); `E` is the function
field over `Ω`. Both spans come from base change to a normal ring
(`mem_span_globalSectionCoeffs`). This is used for the lattices of forms in
`Lib.NodalModel.Arithmetic.SectionLattice`.

Reference: Deligne, Mumford, The irreducibility of the space of curves of given genus, 1969, Cor. to
Thm 1.2 (stable case); for the norm, Temkin, Metrization of differential pluriforms on Berkovich
analytic spaces, 2016.
-/

open CategoryTheory AlgebraicGeometry FunctionField IsLocalRing TensorProduct Curve

noncomputable section

variable {R F Ω E : Type} [CommRing R] [Field F] [Algebra R F]
  [Field Ω] [Field E] [Algebra F Ω] [Algebra Ω E] [Algebra F E] [IsScalarTower F Ω E]

namespace NodalModel.IsModel

variable [IsFractionRing R F] {C : SmoothCurve F} [Algebra R C.field] [IsScalarTower R F C.field]
  {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of R)} {i : C.X ⟶ 𝒳} (h : IsModel C f i)
  {x φ : C.field} {n : ℕ}

local notation "K" => C.field
local notation "Λ" => globalSectionCoeffs h x n

variable [CharZero F] (hx : Transcendental F x)
include hx

/-! ### The generic fibre -/

/-- A global section of `ωⁿ` is a regular `n`-canonical form on the generic fibre. -/
theorem mem_pluricanonical (hφ : φ ∈ Λ) : φ ∈ pluricanonical F x n := by
  -- Each place lies on a chart, and the generator of that chart has order zero there.
  intro P
  obtain ⟨c, hP⟩ := h.exists_isOver_ring (W := P.ring) (.of_tower P.algebraMap_mem_ring R)
  exact (c.mul_formRatio_pow_mem_ring_iff c.isTangentField_form hP hx.diff_ne_zero).1
    (hP ⟨_, h.mem_globalSectionCoeffs.1 hφ c⟩)

/-- The global sections of `ωⁿ` span over `F` the regular `n`-canonical forms on the generic
fibre. -/
theorem span_globalSectionCoeffs [IsDedekindDomain R] :
    Submodule.span F (Λ : Set K) = pluricanonical F x n := by
  refine le_antisymm (Submodule.span_le.2 fun _ ↦ h.mem_pluricanonical hx) fun φ hφ ↦ ?_
  -- Apply base change from `R` to `F`. A valuation ring `V` over `F` contains some chart `c`.
  rw [← Set.image_id (Λ : Set K)]
  refine h.mem_span_globalSectionCoeffs .refl F hx.diff_ne_zero fun V hV ↦ ?_
  obtain ⟨c, hc⟩ := h.exists_isOver_ring (hV.of_tower R)
  use c, hc
  -- It is the field `K`, or the ring of a place, where the generator of `c` has order zero.
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq V hV
  · exact ValuationSubring.mem_top _
  · exact (c.mul_formRatio_pow_mem_ring_iff c.isTangentField_form hc hx.diff_ne_zero).2 (hφ P)

/-! ### Finite generation -/

/-- **Finiteness of sections.** Let `ω` be the dualising sheaf of a proper flat model with at most
nodes over a Dedekind domain `R` of characteristic zero, and `x` a nonconstant function on the
curve. The module `Λ` of the coefficients `φ` of the global sections `φ (dx)ⁿ` of `ωⁿ` is finitely
generated over `R`. -/
theorem finite_globalSectionCoeffs [IsDedekindDomain R] : Module.Finite R Λ := by
  -- Take a finite cover by charts `c`. The functions with no worse poles than the `u c = (θ / dx)ⁿ`
  -- form a finite module.
  have := h.proper
  obtain ⟨s, cover⟩ := h.exists_finset_mem_opens
  let u (c : s) := (formRatio (diff F x) c.1.form ^ n)⁻¹
  obtain ⟨_, growth⟩ :=
    exists_finrank_polesLE_le R u (hx.isTranscendenceBasis (Fin 1) (IsFunctionField.trdeg_eq F K))
  have : Module.Finite R (polesLE R u 1) := (growth 1 one_pos).1
  suffices le : Λ ≤ polesLE R u 1 from .of_injective _ (Submodule.inclusion_injective le)
  -- A valuation ring `W` has its centre on some chart `c`. There `φ` is its coefficient times
  -- `u c`.
  intro φ hφ W hW γ _ cancels
  obtain ⟨y, centre⟩ := h.isModel.exists_isCentre_of_isOver hW
  obtain ⟨c, mem, hy⟩ := cover y
  have regular : c.coeff x n φ ∈ W :=
    c.isAffineChart.isOver_of_isCentre centre hy ⟨_, h.mem_globalSectionCoeffs.1 hφ c⟩
  have eq : γ ^ 1 * φ = γ * u ⟨c, mem⟩ * c.coeff x n φ := by
    simp [u, mul_assoc, mul_comm φ, formRatio_eq_zero_iff c.form_ne_zero, hx.diff_ne_zero]
  exact eq ▸ mul_mem (cancels _) regular

/-! ### Base change to a valuation ring -/

variable [Algebra C.field E] [IsScalarTower F C.field E] [IsFunctionField Ω E]
  (ext : IsConstantExtension F C.field Ω E)

local notation "x'" => algebraMap K E x

omit hx [CharZero F] in
include ext in
variable {h} in
/-- The coefficient `φ (dx / θ)ⁿ` of a form on a chart may be computed after extending the constants
from `F` to `Ω`. -/
theorem NodalChart.algebraMap_coeff (c : h.NodalChart) : algebraMap K E (c.coeff x n φ) =
    algebraMap K E φ * formRatio (diff Ω x') (c.formOver Ω E) ^ n := by
  simp [← ext.formRatio_map c.form_ne_zero]

variable [IsAlgClosed Ω] [Algebra R E] [IsScalarTower R C.field E]

section Ball

variable {O : ValuationSubring Ω} [Algebra R O] [IsScalarTower R O E]
include ext

/-- If `φ (dx)ⁿ` is a global section of `ωⁿ` on the model over `R`, then over `Ω` it is a regular
form of norm at most one at every Gauss point over `O` (`canonicalBall`). -/
theorem mem_canonicalBall (hφ : φ ∈ Λ) : algebraMap K E φ ∈ canonicalBall O x' n := by
  refine ⟨ext.map_mem_pluricanonical hx (h.mem_pluricanonical hx hφ), fun V ↦ ?_⟩
  -- A Gauss point contains a chart. There the coefficient and the generator are integral.
  obtain ⟨c, hc⟩ := h.exists_liesOver V.liesOver
  refine (c.isIntegralLogForm ext hc).norm_mul_pow_le_one (c.isTangentField ext).ne_zero ?_
  rw [← c.algebraMap_coeff ext]
  exact hc ⟨_, h.mem_globalSectionCoeffs.1 hφ c⟩

variable [IsDedekindDomain R]

omit hx [CharZero F] in
variable {h} in
/-- If `η (dx)ⁿ` is an integral form over `O`, its coefficient `η (dx / θ)ⁿ` on a
chart is regular on the model over `O` at the centre of each valuation ring `U` over `O` that
contains the chart. -/
theorem NodalChart.mul_formRatio_pow_mem (c : h.NodalChart) {η : E}
    (hη : η ∈ canonicalBall O x' n) {U : ValuationSubring E} (hU : U.LiesOver O)
    (hc : U.IsOver c.ring) :
    η * formRatio (diff Ω x') (c.formOver Ω E) ^ n ∈ (h.modelOver O ext).localRing U :=
  (c.isDualisingGeneratorAt ext hU hc).mul_formRatio_pow_mem_of_mem_canonicalBall hη hU

variable (n) in
/-- **Base change for sections.** The regular forms `η (dx)ⁿ` over `Ω` that have norm at most one at
every Gauss point over `O` (`canonicalBall`) are the combinations over `O` of global sections of
`ωⁿ`. -/
theorem canonicalBall_eq : canonicalBall O x' n = Submodule.span O (algebraMap K E '' Λ) := by
  refine ge_antisymm ?_ fun η hη ↦ ?_
  · exact Submodule.span_le.2 (Set.image_subset_iff.2 fun _ ↦ h.mem_canonicalBall hx ext)
  -- A valuation ring `V` that contains `O` contains one, `U`, that extends `O`. On a chart in `U`
  -- the coefficient of `η` is regular on the model over `O`.
  refine h.mem_span_globalSectionCoeffs ext O hx.diff_ne_zero fun V hV ↦ ?_
  obtain ⟨U, le, hU⟩ := ValuationSubring.exists_liesOver_le hV
  obtain ⟨c, hc⟩ := h.exists_liesOver hU
  refine ⟨c, (le <| hc ·), le ?_⟩
  rw [← ext.formRatio_map c.form_ne_zero, KaehlerDifferential.map_D]
  exact Model.localRing_subset hU (c.mul_formRatio_pow_mem ext hη hU hc)

end Ball

end NodalModel.IsModel

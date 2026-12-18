import Lib.Abelian.Analytic.InvariantForm
import Lib.Valuation.Derivation.Coordinates
import Lib.Valuation.Divisorial.Basic
import Lib.Valuation.Extension.Finite
import Lib.Valuation.ZariskiRiemann.UniformBounds

/-!
# Regular top forms on an abelian variety

This file shows that the regular forms of top degree on an abelian variety `A` over a number field
`K` span a line. A form is called regular (`TopFormModel.Regular`)
if its `L²` norm at every complex embedding is finite and nonzero. Such a form exists,
and the others are its nonzero constant multiples (`exists_regular_and_forall_regular_iff`).
There is also an algebraic notion: a form is regular on a ring `O` (`RegularOn`) if it is a sum of
forms `a df₁ ∧ ⋯ ∧ df_g` with `a` and the `fᵢ` in `O`. Some nonzero integer multiple of a regular
form has this property for all valuation rings of the function field
(`exists_nat_mul_regularOn_valuationSubring`).

A top form is determined by its value on the invariant vector fields (`formPairing_injective`). On
the complex torus these fields are the constant ones, and a rational function with a pole is not
square integrable. So the regular forms are those with a nonzero constant value on these fields
(`regular_iff_formPairing_const`). For the last result, each valuation ring over `K` contains `g`
functions `x` whose Jacobian `J` for these fields has an inverse in that ring; there the form is a
constant times `dx / J`, and by compactness finitely many such expressions suffice. The file is used
for the height of a form and for reduction at primes.

Reference: Milne, Abelian Varieties (notes v2.0), 2008, IV Prop. 6.7.
-/

open AlgebraicGeometry CategoryTheory FunctionField
open Scheme (localRing)

noncomputable section

/-- **Poles lie on prime divisors.** Let `X` be a smooth model over a normal Noetherian domain, with
function field `K`. If `f ∈ K` is not regular at `y`, then it is not regular at some generisation
`z` of `y` whose local ring is a valuation ring: it contains `g` or `g⁻¹` for each `g ∈ K`. -/
theorem AlgebraicGeometry.IsModel.exists_specializes_stalk_eq_notMem {R K : Type} [CommRing R]
    [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
    [FaithfulSMul R K] {X : Scheme.{0}} {t : X ⟶ Spec (.of R)} {η : Spec (.of K) ⟶ X}
    (h : IsModel t η) [Smooth t] [SurjectiveOnStalks η] {y f} (notMem : f ∉ h.stalk y) :
    ∃ z, z ⤳ y ∧ f ∉ h.stalk z ∧ ∀ g, g ∈ h.stalk z ∨ g⁻¹ ∈ h.stalk z := by
  -- The local ring at `y` is normal, so `f` has a pole at one of its localisations `W`.
  have := Algebra.EssFiniteType.isNoetherianRing R (h.stalk y)
  have := FaithfulSMul.tower_bot R (h.stalk y) K
  have := IsIntegrallyClosed.of_formallySmooth R (h.stalk y)
  obtain ⟨W, hW, pole⟩ := exists_coe_localAt_eq_and_notMem notMem
  -- The ring `W` has a centre `z` in the spectrum of the local ring at `y`.
  obtain ⟨z, mem, centre⟩ := exists_isCentre_mem_range (W := W)
    (h.specMap_stalkMap_fromSpecStalk y) fun a ↦ hW.le (le_localAt _ W ⟨a, rfl⟩)
  have near : z ⤳ y := Scheme.range_fromSpecStalk.le mem
  have mem_iff : ∀ g, g ∈ h.stalk z ↔ g ∈ W :=
    Set.ext_iff.1 (by rwa [h.stalk_eq_localAt_stalk centre near])
  exact ⟨z, near, by simpa only [mem_iff] using ⟨pole, W.mem_or_inv_mem⟩⟩

namespace AbelianVariety

variable {K : Type} [Field K] {A : AbelianVariety K}

/-! ### The value of a form on the invariant fields -/

/-- **The invariant top form has no pole.** For each valuation ring `O` of the function field that
contains `K`, some form `φ dx₁ ∧ ⋯ ∧ dx_g` with `φ` and the `xᵢ` in `O` has the value `1` on the
invariant vector fields. -/
theorem exists_mul_jacobian_eq_one {O : ValuationSubring A.functionField} (hO : O.IsOver K) :
    ∃ φ ∈ O, ∃ x, (∀ i, x i ∈ O) ∧ φ * jacobian A.invariantVectorField x = 1 := by
  -- The generic point comes from a point `X` over `O`, which lies in an open set `U` with étale
  -- coordinates `x`. Let `φ` be the inverse of their Jacobian.
  obtain ⟨X, generic⟩ := (bijective_mapPoints_val hO).2 (A.pointOfEmbedding (.id K _))
  have : IsLocalRing hO.toSubalgebra := O.isLocalRing
  obtain ⟨U, hU, inside, x, etale⟩ := nonempty_etaleChart X
  obtain ⟨φ, inverse⟩ := (isUnit_jacobian hU etale).exists_left_inv
  -- Regarded as rational functions, the sections over `U` are their values at `X`, so lie in `O`.
  have := inside.nonempty
  let germ := A.toOver.left.germToFunctionField U
  have mem (s) : germ s ∈ O := by
    have value := pointValue_mapPoints inside hO.toSubalgebra.val s
    rw [generic, pointValue_pointOfEmbedding] at value
    exact Set.mem_of_eq_of_mem value (pointValue X U s).2
  refine ⟨germ φ, mem φ, germ ∘ x, fun i ↦ mem (x i), ?_⟩
  rw [jacobian_hom_comp (invariantVectorField_germToFunctionField hU), ← map_mul, inverse, map_one]

/-- In characteristic zero, a transcendence basis of the function field has a nonzero Jacobian with
respect to the invariant vector fields. -/
theorem jacobian_ne_zero [CharZero K] {x : Fin A.dim → A.functionField}
    (hx : IsTranscendenceBasis K x) : jacobian A.invariantVectorField x ≠ 0 := by
  -- The Jacobian of some `y` is invertible, and by the chain rule it is a multiple of that of `x`.
  obtain ⟨φ, -, y, -, one : φ * jacobian A.invariantVectorField y = 1⟩ :=
    A.exists_mul_jacobian_eq_one (O := ⊤) fun _ ↦ trivial
  rw [hx.jacobian_chain_rule] at one
  exact fun zero ↦ by simp [zero] at one

/-- In characteristic zero, a top form is determined by its value on the invariant vector fields. -/
theorem formPairing_injective [CharZero K] :
    Function.Injective (formPairing A.invariantVectorField) :=
  have ⟨_, hx⟩ := exists_isTranscendenceBasis_of_trdeg_eq A.trdeg_functionField
  (hx.formPairing_bijective (jacobian_ne_zero hx)).1

/-- The field `K` is algebraically closed in the function field, as `A` is geometrically
integral. -/
instance : IsIntegrallyClosedIn K A.functionField :=
  A.isModel_functionField.isIntegrallyClosedIn

/-- **A nonconstant rational function has a pole**, and one at which its inverse is regular. -/
theorem exists_notMem_localRing_and_inv_mem {f : A.functionField}
    (nonconstant : ∀ a, f ≠ algebraMap K _ a) :
    ∃ y : A.toOver.left, f ∉ localRing y ∧ f⁻¹ ∈ localRing y := by
  -- Some valuation ring `V` over `K` misses `f`, and so does the local ring at its centre.
  obtain ⟨V, hV, notMem⟩ : ∃ V : ValuationSubring A.functionField, V.IsOver K ∧ f ∉ V := by
    by_contra! mem
    obtain ⟨a, rfl⟩ : ∃ a, algebraMap K _ a = f :=
      IsIntegrallyClosedIn.isIntegral_iff.1 (isIntegral_iff_forall_mem_valuationSubring.2 mem)
    exact nonconstant a rfl
  obtain ⟨y, centre⟩ := A.isModel_functionField.exists_isCentre_of_isOver hV
  -- So `f` has a pole on a prime divisor `z`, whose local ring is a valuation ring.
  obtain ⟨z, -, pole, valuation⟩ := A.isModel_functionField.exists_specializes_stalk_eq_notMem
    (y := y) fun mem ↦ notMem ((A.isModel_functionField.dominates_stalk centre).subset mem)
  simp only [mem_stalk_fromSpecStalk_iff] at pole valuation
  exact ⟨z, pole, (valuation f).resolve_left pole⟩

/-- **A top form without poles is invariant.** If a top form is regular on every local ring of `A`
(`RegularOn`), then its value on the invariant vector fields lies in `K`. -/
theorem formPairing_const_of_regularOn {ω : ⋀[A.functionField]^A.dim Ω[A.functionField⁄K]}
    (hω : ∀ y : A.toOver.left, RegularOn K (localRing y) ω) :
    ∃ a, formPairing A.invariantVectorField ω = algebraMap K _ a := by
  -- The invariant vector fields map each local ring to itself, so the value has no pole.
  by_contra! nonconstant
  obtain ⟨y, pole, -⟩ := exists_notMem_localRing_and_inv_mem nonconstant
  refine pole (RegularOn.formPairing_mem (hω y) subset_rfl fun l f hf ↦ ?_)
  obtain ⟨U, hU, hy, s, rfl⟩ := mem_localRing_iff.1 hf
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  rw [A.invariantVectorField_germToFunctionField hU l s]
  exact germ_mem_localRing hy _

/-! ### Square-integrable forms -/

/-- If a rational function `f` is not constant, then its inverse, as a function on `ℂ^g`, has a zero
at which it is analytic. -/
theorem exists_valueAtExp_inv_eq_zero [Algebra K ℂ] {f : A.functionField}
    (nonconstant : ∀ a, f ≠ algebraMap K _ a) :
    ∃ z, AnalyticAt ℂ (A.valueAtExp f⁻¹) z ∧ A.valueAtExp f⁻¹ z = 0 := by
  -- Near a pole `1 / f` is a section `s` that is not a unit. So it has a zero `x = exp z`.
  obtain ⟨y, pole, inv_mem⟩ := exists_notMem_localRing_and_inv_mem nonconstant
  obtain ⟨U, hU, hy, s, s_eq⟩ := mem_localRing_iff.1 inv_mem
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  have nonunit : ¬IsUnit s := fun ⟨s', eq⟩ ↦ pole <| by
    simpa [eq, s_eq] using germ_mem_localRing hy ↑s'⁻¹
  have := finiteType_sections hU
  obtain ⟨x, x_zero⟩ : ∃ x : ComplexPoint K _, x s = 0 := by
    simpa using IsAlgClosed.exists_algHom_le_ker K ℂ (Ideal.span_singleton_ne_top nonunit)
  obtain ⟨z, hz⟩ := A.exp_surjective (A.mapPoints x (universalPoint hU))
  have mem : PointMem (A.exp z) U := hz ▸ (pointMem_universalPoint hU).pointsMap ..
  obtain ⟨value, analytic, -⟩ := A.valueAtExp_germ hU mem s
  rw [← s_eq]
  refine ⟨z, analytic, ?_⟩
  simp [value, hz, x_zero]

section NumberField

open MeasureTheory

variable [NumberField K] {m : TopFormModel K A.functionField A.dim}

/-- A form with the constant value `a` on the invariant vector fields has the squared `L²` norm
`|a|²` times the covolume of the period lattice. -/
theorem archSqNorm_eq_mul_covolume [Algebra K ℂ] {a : K}
    (value : formPairing A.invariantVectorField (m.formIn K _) = algebraMap K _ a) :
    m.archSqNorm (algebraMap K ℂ) = ‖algebraMap K ℂ a‖ₑ ^ 2 * .ofReal A.covolume := by
  have constant (z) : A.valueAtExp (algebraMap K _ a) z = algebraMap K ℂ a :=
    evalAt_constants (Over.w (A.exp z).toMul) a
  -- The integrand is constant, and the unit cube has the covolume as its volume.
  rw [A.archSqNorm_eq_lintegral m 0, covolume, ← A.periodMap.volume_preimage_symm_cube]
  simp [value, constant]

/-- If the nonzero top form `m` has the constant value `a` on the invariant vector fields, then
`a ≠ 0`. -/
theorem ne_zero_of_formPairing_eq {a : K}
    (value : formPairing A.invariantVectorField (m.formIn K _) = algebraMap K _ a) : a ≠ 0 :=
  fun zero ↦ by
    simp [zero, formIn_eq_smul_topWedge, formPairing_topWedge,
      A.jacobian_ne_zero m.isTranscendenceBasis, m.coeff_ne_zero] at value

/-- **A form of finite norm is invariant.** If a form has a finite `L²` norm at one complex
embedding, then its value on the invariant vector fields lies in `K`. -/
theorem formPairing_const_of_archSqNorm_lt_top {s : K →+* ℂ} (finite : m.archSqNorm s < ⊤) :
    ∃ a, formPairing A.invariantVectorField (m.formIn K _) = algebraMap K _ a := by
  -- Otherwise the inverse of the value `f` has a zero `z` on the torus.
  let := s.toAlgebra
  set f := formPairing A.invariantVectorField (m.formIn K _)
  by_contra! nonconstant
  obtain ⟨z, analytic, zero⟩ := A.exists_valueAtExp_inv_eq_zero nonconstant
  -- But `f` is square integrable on the unit cube with centre `z`.
  let t := A.periodMap.symm z - fun _ ↦ 1 / 2
  have near : A.periodMap.symm ⁻¹' Set.univ.pi (fun k ↦ .Ico (t k) (t k + 1)) ∈ nhds z :=
    A.periodMap.symm.continuousAt <| set_pi_mem_nhds Set.finite_univ fun k _ ↦
      Ico_mem_nhds (by simp [t]) (by norm_num [t, sub_add])
  have f_ne : f ≠ 0 := by simpa using nonconstant 0
  have inverse : ∀ᵐ y, ‖A.valueAtExp f⁻¹ y‖ₑ⁻¹ ^ 2 = ‖A.valueAtExp f y‖ₑ ^ 2 := by
    filter_upwards [A.ae_exp_mem_range_pointOfEmbedding] with y ⟨χ, hχ⟩
    simp [A.valueAtExp_of_exp_eq hχ.symm, eNorm_inv, f_ne]
  refine analytic.ne_zero_of_lintegral_inv_sq_lt_top near ?_ zero
  rwa [lintegral_congr_ae (ae_restrict_of_ae inverse), ← A.archSqNorm_eq_lintegral m t]

/-- **The regular forms are the invariant ones.** Let `m` be a nonzero rational form of top degree
on `A`, and `V₁, …, V_g` the invariant vector fields. The integral of `|m|²` over `A(ℂ)` is finite
and nonzero at every complex embedding of `K` (`TopFormModel.Regular`) if and only if
`m(V₁, …, V_g)` is a constant `a ∈ K`. -/
theorem regular_iff_formPairing_const :
    m.Regular ↔ ∃ a, formPairing A.invariantVectorField (m.formIn K _) = algebraMap K _ a := by
  refine ⟨fun hm ↦ A.formPairing_const_of_archSqNorm_lt_top (hm (Classical.arbitrary _)).2,
    fun ⟨a, value⟩ s ↦ ?_⟩
  let := s.toAlgebra
  have norm_eq : m.archSqNorm s = ‖s a‖ₑ ^ 2 * .ofReal A.covolume :=
    A.archSqNorm_eq_mul_covolume value
  have ne : a ≠ 0 := A.ne_zero_of_formPairing_eq value
  rw [norm_eq]
  exact ⟨by simp [pos_iff_ne_zero, ne, A.covolume_pos], by finiteness⟩

variable (A) in
/-- **The regular forms span a line.** An abelian variety over a number field has a regular top form
`m`, and the regular top forms are the nonzero multiples of `m` by elements of `K`. -/
theorem exists_regular_and_forall_regular_iff : ∃ m : TopFormModel K A.functionField A.dim,
    m.Regular ∧ ∀ m' : TopFormModel K A.functionField A.dim, m'.Regular ↔ ∃ a : K,
      m'.formIn K A.functionField =
        algebraMap K A.functionField a • m.formIn K A.functionField := by
  -- Take the form `dx / J`, which has the value one on the invariant fields. Forms are determined
  -- by these values.
  obtain ⟨x, basis⟩ := exists_isTranscendenceBasis_of_trdeg_eq A.trdeg_functionField
  have ne := A.jacobian_ne_zero basis
  obtain ⟨m, coeff_eq, coord_eq⟩ := basis.exists_topFormModel_coeff_eq_coord_eq (inv_ne_zero ne)
  have one : formPairing A.invariantVectorField (m.formIn K _) = 1 := by
    simp [formIn_eq_smul_topWedge, coeff_eq, coord_eq, formPairing_topWedge, ne]
  refine ⟨m, regular_iff_formPairing_const.2 ⟨1, by simp [one]⟩, fun m' ↦ ?_⟩
  simp only [regular_iff_formPairing_const, ← A.formPairing_injective.eq_iff, map_smul, one,
    smul_eq_mul, mul_one]

/-- **A regular form has a bounded denominator.** Let a top form have a finite nonzero `L²` norm at
every complex embedding. There is an integer `n > 0` such that, for every valuation ring `O` of the
function field, `n` times the form is a sum of forms `a df₁ ∧ ⋯ ∧ df_g` with `a` and the `fᵢ` in `O`
(`RegularOn`). The ring `O` need not contain `K`. -/
theorem exists_nat_mul_regularOn_valuationSubring (hm : m.Regular) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ O : ValuationSubring A.functionField,
    RegularOn K (O : Set _) ((n : A.functionField) • m.formIn K A.functionField) := by
  -- The form has a constant value `a`. So for each valuation ring `V` over `K` it is `φ dx` with
  -- `φ` and `x` in `V`.
  obtain ⟨a, value⟩ := regular_iff_formPairing_const.1 hm
  have regular (V : {V : ValuationSubring A.functionField // V.IsOver K}) :
      ∃ φ ∈ V.1, ∃ x, (∀ i, x i ∈ V.1) ∧ m.formIn K A.functionField = φ • topWedge K x := by
    obtain ⟨φ, φ_mem, x, x_mem, one⟩ := A.exists_mul_jacobian_eq_one V.2
    exact ⟨_, mul_mem (V.2 a) φ_mem, x, x_mem, A.formPairing_injective <|
      value.trans (by simp [formPairing_topWedge, mul_assoc, one])⟩
  choose φ φ_mem x x_mem form_eq using regular
  -- By compactness there is a finite set `C` of constants such that, at each valuation ring, a
  -- function that cancels the poles of `C` cancels those of `φ` and `x` in one such expression.
  obtain ⟨C, spread⟩ := ValuationSubring.exists_finset_mul_mem_of_cover K
    (fun V (i : Option _) ↦ i.elim (φ V) (x V))
    fun V hV ↦ ⟨⟨V, hV⟩, fun i ↦ i.rec (φ_mem ⟨V, hV⟩) (x_mem ⟨V, hV⟩)⟩
  -- Let `N` clear the denominators of these constants.
  obtain ⟨N, hN, integral⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ t ∈ C, IsIntegral ℤ (N * t) := by
    obtain ⟨z, hz, integral⟩ := exists_integral_multiples ℤ ℚ C
    obtain ⟨N, rfl | rfl⟩ := z.eq_nat_or_neg <;> exact ⟨N, by omega, by simpa using integral⟩
  refine ⟨N ^ (A.dim + 1), pow_ne_zero _ hN, fun O ↦ ?_⟩
  obtain ⟨V, cancels⟩ := spread O
  -- The `N t` with `t` in `C` lie in `O`, so `N φ` and the `N xᵢ` do.
  have constant_mem (t : C) : N * algebraMap K A.functionField t ∈ O := by
    simpa using O.mem_of_valuation_le_one _
      (O.valuation.le_one_of_isIntegral (integral _ t.2).algebraMap)
  have scaled : ((N ^ (A.dim + 1) : ℕ) : A.functionField) • m.formIn K A.functionField =
      (N * φ V) • topWedge K (N * x V ·) := by
    rw [form_eq V]
    simp [topWedge, AlternatingMap.map_smul_univ, smul_smul, pow_succ', mul_right_comm]
  rw [scaled]
  exact regularOn_smul_topWedge (cancels N constant_mem none) fun i ↦
    cancels N constant_mem (some i)

end NumberField

end AbelianVariety

end

import Lib.CommAlg.Affine.JacobianCriterion
import Lib.CommAlg.Etale.UnramifiedNormal
import Lib.CommAlg.Generators
import Lib.Curve.Extension.Centre
import Lib.Curve.Extension.Constant
import Lib.Curve.Extension.Fibre
import Lib.Curve.SmoothAffine
import Lib.Polynomial.Derivative.Bivariate
import Lib.Derivation.Unramified
import Lib.Valuation.Derivation.Coordinates
import Lib.Field.Transcendence.Derivation

/-!
# The Jacobian criterion for an affine curve with a tangent field

This file proves the Jacobian criterion for a relative affine curve, in terms of valuation rings.

Let `B` be the coordinate ring of a curve over a ring `A`, and let `ρ : B → L` map it to the
function field `L` of its fibre over a field `K`. A tangent field (`IsTangentField`) is an operator
`δ` on `B` proportional to the universal derivation, together with a differential `θ` of `L / K`
such that `df = δ f • θ`. For a plane curve `G(x, y) = 0` one takes `δ = G_y ∂/∂x - G_x ∂/∂y` and
`θ = dx / G_y`.

Let `K` be perfect. Where `δ b` is a unit, the curve is unramified over the `b`-line
(`IsTangentField.isLocalCoordinates_localAt_adjoin`), so over a normal domain with fraction field
`K` the curve is normal there. Over `K` the local ring is a valuation ring
(`IsTangentField.coe_localAt_adjoin`), and `θ` has no zero or pole at such a place
(`IsTangentField.ordForm_eq_zero`). These results give the local rings and differentials at the
smooth points of nodal charts (`Lib.NodalModel.Scheme`) and of models
(`Lib.StableReduction.Stability.Disc`). A smooth local ring `B ⊆ L` of a curve over a domain
`A ⊆ K`, with `K` algebraic over `A`, has a tangent field `d/du`
(`exists_isTangentField_of_formallySmooth`).
-/

open FunctionField KaehlerDifferential

namespace Curve

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L] [Algebra A B] [Algebra K L]
  {ρ : B →+* L} {δ : B → B} {θ : Ω[L⁄K]} {b : B} {P : Place K L} {f : L}

/-- In a family that generates a function field of one variable, some member has a non-zero
differential. -/
theorem exists_diff_ne_zero_of_adjoin_eq_top [IsFunctionField K L] {ι : Type*} {y : ι → L}
    (generates : IntermediateField.adjoin K (Set.range y) = ⊤) : ∃ i, diff K (y i) ≠ 0 := by
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := K) (K := L)
  by_contra! kills
  exact ht.diff_ne_zero ((D K L).apply_eq_zero_of_isSeparable (Set.forall_mem_range.2 kills)
    (isSeparable_algebraMap (⟨t, generates.ge trivial⟩ : IntermediateField.adjoin K _)))

/-! ### Tangent fields -/

variable (A ρ δ θ) in
/-- The operator `δ` is a tangent field of the affine curve `B` over `A`, with the dual form `θ` on
the fibre whose generic point is `ρ : B → L`. All derivations of `B` over `A` are proportional to
`δ`, and `df = δ f • θ` on the fibre. For a plane curve `G(x, y) = 0` one takes
`δ = G_y ∂/∂x - G_x ∂/∂y` and `θ = dx / G_y`. -/
structure IsTangentField : Prop where
  essFiniteType : Algebra.EssFiniteType A B
  /-- The elements of the base `A` map to constants. -/
  constant (a : A) : ρ (algebraMap A B a) ∈ (algebraMap K L).range
  /-- The image of `B` generates the function field of the fibre over `K`. -/
  adjoin_eq_top : IntermediateField.adjoin K (Set.range ρ) = ⊤
  /-- The universal derivation of `B` over `A` is proportional to `δ`. -/
  smul_D (f g : B) : δ f • D A B g = δ g • D A B f
  /-- The form `θ` is dual to `δ`: on the fibre `df = δ f • θ`. -/
  diff_eq (f : B) : diff K (ρ f) = ρ (δ f) • θ

namespace IsTangentField

variable (h : IsTangentField A ρ δ θ)
include h

/-- A tangent field remains one when the constants of the fibre are extended from `K` to `K'`; the
dual form is replaced by its image. -/
theorem baseChange {K' L' : Type*} [Field K'] [Field L'] [Algebra K K']
    [Algebra K L'] [Algebra K' L']
    [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']
    (extension : IsConstantExtension K L K' L') :
    IsTangentField A ((algebraMap L L').comp ρ) δ (map K K' L L' θ) where
  essFiniteType := h.essFiniteType
  constant a := (h.constant a).elim fun c hc ↦
    ⟨algebraMap K K' c, by simp [← hc, ← IsScalarTower.algebraMap_apply]⟩
  adjoin_eq_top := by simpa [Set.range_comp] using extension.adjoin_image_eq_top h.adjoin_eq_top
  smul_D := h.smul_D
  diff_eq f := by simpa using congrArg (map K K' L L') (h.diff_eq f)

/-- Some element of `B` has a non-zero differential on the fibre. -/
theorem exists_diff_ne_zero [IsFunctionField K L] : ∃ f, diff K (ρ f) ≠ 0 :=
  exists_diff_ne_zero_of_adjoin_eq_top h.adjoin_eq_top

/-- The dual form of a tangent field is not zero. -/
theorem ne_zero [IsFunctionField K L] : θ ≠ 0 :=
  h.exists_diff_ne_zero.elim fun f hf ↦ right_ne_zero_of_smul (h.diff_eq f ▸ hf)

/-- If `δ b` is not zero on the fibre, then neither is `db`. -/
theorem diff_ne_zero [IsFunctionField K L] (ne : ρ (δ b) ≠ 0) : diff K (ρ b) ≠ 0 :=
  (h.diff_eq b).trans_ne (smul_ne_zero ne h.ne_zero)

section Jacobian

variable {W : Type*} [CommRing W] [Algebra W K] [IsFractionRing W K] [Algebra W L]
    [IsScalarTower W K L]

local notation "C" => Algebra.adjoin W (Set.range ρ)

/-- If `K` is the fraction field of `W`, then `L` is that of `W[ρ B]`. -/
theorem isFractionRing_adjoin : IsFractionRing C L :=
  Subalgebra.isFractionRing_of_adjoin_eq_top h.adjoin_eq_top Algebra.subset_adjoin

variable [PerfectField K] [IsFunctionField K L] {U : ValuationSubring L}
  (unit : IsUnitIn U (ρ (δ b)))
include unit

/-- **The Jacobian criterion.** Let `K` be perfect and the fraction field of `W`. Let `W` contain
the image of the base `A`, and let `δ b` be a unit in a valuation ring `U`; for a plane curve
`G(x, y) = 0` and `b = x` this says that `G_y` is a unit. Then `b` is a coordinate on the
localisation of `W[ρ B]` at its units of `U`, the local ring at the centre of `U` if `U` contains
`W[ρ B]`: this ring is unramified over `W[b]` (`IsLocalCoordinates`). So it is normal if `W` is,
and `d / db` maps it to itself. -/
theorem isLocalCoordinates_localAt_adjoin
    (base : ∀ a, ρ (algebraMap A B a) ∈ (algebraMap W L).range) :
    IsLocalCoordinates (localAt C U) fun _ : Fin 1 ↦ ρ b := by
  -- Make `W` and `L` algebras over `A`. Then `W[ρ B]` is a quotient of `W ⊗[A] B`.
  have := h.essFiniteType
  have : FaithfulSMul W L := .trans W K L
  let := (ρ.comp (algebraMap A B)).toAlgebra
  obtain ⟨e, he⟩ := RingHom.exists_comp_eq_of_forall_mem_range
    (FaithfulSMul.algebraMap_injective W L) (algebraMap A L) base
  let := e.toAlgebra
  have : IsScalarTower A W L := .of_algebraMap_eq fun a ↦ (he a).symm
  have : Algebra.EssFiniteType W C := .adjoin_range (R := A) ⟨ρ, fun _ ↦ rfl⟩
  have : IsFractionRing C L := h.isFractionRing_adjoin
  let S := localAt C U
  let σ : B →+* S := ρ.codRestrict _ fun f ↦ le_localAt C U (Algebra.subset_adjoin ⟨f, rfl⟩)
  -- As `db ≠ 0`, the function `b` is transcendental.
  have over_K : Transcendental K (ρ b) :=
    transcendental_of_diff_ne_zero (h.diff_ne_zero unit.ne_zero)
  have over_W : Transcendental W (ρ b) := over_K.restrictScalars (IsFractionRing.injective W K)
  -- The differentials of the members of `B` generate, and they are proportional to `db`.
  let := σ.toAlgebra
  have : IsScalarTower A B S := .of_algebraMap_eq fun a ↦ rfl
  have proportional (f) : σ (δ b) • D W S (σ f) = σ (δ f) • D W S (σ b) := by
    simpa using! congr(map A W B S $(h.smul_D b f))
  let N := Submodule.span S (.range fun _ : Fin 1 ↦ D W S (σ b))
  have invertible : IsUnit (σ (δ b)) := isUnitIn_iff_isUnit.1 <|
    isUnitIn_localAt_of_valuation_eq_one (σ (δ b)).2 (U.valuation_eq_one_iff_isUnitIn.2 unit)
  have multiple (f) : D W S (σ f) ∈ N := by
    rw [← N.smul_mem_iff_of_isUnit invertible, proportional]
    exact N.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)
  have span : N = ⊤ := eq_top_mono (Submodule.span_le.2 (Set.range_subset_iff.2 multiple))
    (span_range_eq_top_of_eq_localAt (y := σ) rfl)
  exact ⟨algebraicIndependent_unique_type_iff.2 over_W, fun _ ↦ (σ b).2, span⟩

omit unit in
/-- **Integral functions have no poles at smooth points.** Let `ρ` map the coordinate ring `B` of a
curve over `A` to the function field, and let `δ` be a tangent field on `B` (`IsTangentField`); the
curve is smooth where some `δ b` does not vanish. Let the perfect field `K` of constants be the
fraction field of a normal domain `W` that contains the image of `A`. If `f` is integral over the
ring `C` that `W` and `ρ B` generate, then a power of each `δ b` multiplies `f` into `C`. -/
theorem exists_mul_pow_mem_adjoin [IsDomain W] [IsIntegrallyClosed W]
    (base : ∀ a, ρ (algebraMap A B a) ∈ (algebraMap W L).range) (integral : IsIntegral C f) (b) :
    ∃ n : ℕ, f * ρ (δ b) ^ n ∈ C := by
  -- It is enough that `δ b` lies in each prime that contains the ideal `I` of denominators of `f`.
  let I := (1 : Submodule C L).colon {f}
  suffices ⟨ρ (δ b), Algebra.subset_adjoin ⟨_, rfl⟩⟩ ∈ I.radical by
    simpa [I, Ideal.mem_radical_iff, Subalgebra.smul_def, mul_comm f] using this
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro p ⟨le, _⟩
  -- The prime is the centre of a valuation ring `U`. If `δ b` is a unit there, the local ring is
  -- normal, so `f` has a denominator `s` outside the prime.
  obtain ⟨U, hU, rfl⟩ := exists_eq_centre p
  by_contra unit
  rw [notMem_centre, U.valuation_eq_one_iff_isUnitIn] at unit
  have chart := h.isLocalCoordinates_localAt_adjoin unit base
  have := chart.isFractionRing
  have := chart.isIntegrallyClosed
  obtain ⟨⟨_, s, hs, one, cleared⟩, rfl⟩ :=
    IsIntegrallyClosed.isIntegral_iff.1 (integral.tower_top (A := localAt C U))
  have denominator : ⟨s, hs⟩ ∈ I := by simpa [I, Subalgebra.smul_def]
  exact (notMem_centre hU).2 one (le denominator)

end Jacobian

variable [PerfectField K] [IsFunctionField K L]

section Place

variable (regular : ∀ f, ρ f ∈ P.ring) (unit : IsUnitIn P.ring (ρ (δ b)))
include regular unit

/-- Let `K` be perfect. If `ρ B` is regular at the place `P` and `δ b` is a unit there, then the
ring of `P` is a local ring of the affine curve `K[ρ B]`, as this local ring is normal. -/
theorem coe_localAt_adjoin :
    (localAt (Algebra.adjoin K (.range ρ)) P.ring : Set L) = P.ring := by
  have subset := (adjoin_subset_iff P.algebraMap_mem_ring).2 (Set.range_subset_iff.2 regular)
  have chart := h.isLocalCoordinates_localAt_adjoin unit h.constant
  have := chart.isFractionRing
  have := chart.isIntegrallyClosed
  exact (dominates_localAt subset).coe_eq_of_trdeg_le_one (IsFunctionField.trdeg_eq K L).le

/-- At such a place `b` is a coordinate: a derivation that maps the constants and `b` to functions
regular at `P` maps every function regular at `P` to such a function. -/
theorem mapsTo_ring {R : Type*} [CommRing R] [Algebra R L] (E : Derivation R L L)
    (constants : ∀ c, E (algebraMap K L c) ∈ P.ring) (coordinate : E (ρ b) ∈ P.ring) :
    Set.MapsTo E P.ring P.ring := fun f hf ↦ by
  -- The ring of `P` is the local ring `S` of the curve, whose differentials `db` generates.
  let S := localAt (Algebra.adjoin K (.range ρ)) P.ring
  have eq : (S : Set L) = P.ring := h.coe_localAt_adjoin regular unit
  have chart : IsLocalCoordinates S fun _ : Fin 1 ↦ ρ b :=
    h.isLocalCoordinates_localAt_adjoin unit h.constant
  exact E.map_mem_of_span_eq_top chart.span_eq_top S.subtype (fun g _ ↦ mul_mem (eq.le g.2))
    constants (fun _ ↦ coordinate) ⟨f, eq.ge hf⟩

/-- At such a place `db` has no zero or pole. -/
theorem ordForm_diff_eq_zero : P.ordForm (diff K (ρ b)) = 0 :=
  P.ordForm_diff_eq_zero_of_mapsTo (regular b) <| h.mapsTo_ring regular unit _ (by simp)
    (by simp [derivation_self (h.diff_ne_zero unit.ne_zero)])

/-- At such a place the dual form `θ` has no zero or pole. -/
theorem ordForm_eq_zero : P.ordForm θ = 0 := by
  simpa [h.diff_eq, P.ordForm_smul unit.ne_zero h.ne_zero, P.ord_eq_zero_of_isUnitIn unit]
    using h.ordForm_diff_eq_zero regular unit

end Place

/-- Let each `f ∈ B` have the value `ξ f ∈ K` at the place `P`. If the value of `δ b` is not zero,
then `b - ξ b` is a uniformiser at `P`. -/
theorem ord_sub_eq_one {ξ : B → K} (value : ∀ f, P ∈ fibre K (ρ f) (ξ f))
    (hb : ξ (δ b) ≠ 0) : P.ord (ρ b - algebraMap K L (ξ b)) = 1 := by
  have regular (f) : ρ f ∈ P.ring := fibre.valuation_le_one (value f)
  have unit : IsUnitIn P.ring (ρ (δ b)) :=
    P.isUnitIn_ring_iff.2 (fibre.valuation_eq_one (value _) hb)
  exact P.ord_eq_one_of_ordForm_diff_eq_zero (by simpa using h.diff_ne_zero unit.ne_zero) (value b)
    (by simpa using h.ordForm_diff_eq_zero regular unit)

end IsTangentField

/-! ### Coordinates -/

section Coordinate

variable [IsFunctionField K L]

omit [IsFunctionField K L] in
/-- A ring generates its field of fractions. -/
theorem _root_.IsFractionRing.adjoin_range_eq_top [Algebra B L] [IsFractionRing B L] :
    IntermediateField.adjoin K (.range (algebraMap B L)) = ⊤ :=
  top_unique <| (IsFractionRing.closure_range_algebraMap B L).ge.trans
    (Subfield.closure_mono Set.subset_union_right)

variable [Algebra A K] [Algebra A L] [Algebra B L] [IsScalarTower A K L] [IsScalarTower A B L]
  [Algebra.EssFiniteType A B] [FaithfulSMul B L]

/-- Let the subring `B` generate `L` over `K`. If `du` generates the differentials of `B` over `A`,
then there is a map `δ = d/du` on `B` with `df = δ f • du` for all `f`, a tangent field
(`IsTangentField`). -/
theorem exists_isTangentField_of_span_eq_top {u : B} (span : Submodule.span B {D A B u} = ⊤)
    (generates : IntermediateField.adjoin K (.range (algebraMap B L)) = ⊤) :
    ∃ δ : B → B, δ u = 1 ∧ IsTangentField A (algebraMap B L) δ (diff K (algebraMap B L u)) := by
  choose δ hδ using fun f ↦ (Submodule.span_singleton_eq_top_iff B _).1 span (D A B f)
  have field : IsTangentField A (algebraMap B L) δ (diff K (algebraMap B L u)) :=
    { essFiniteType := inferInstance
      constant a := ⟨algebraMap A K a, by simp [← IsScalarTower.algebraMap_apply]⟩
      adjoin_eq_top := generates
      smul_D f g := by rw [← hδ f, ← hδ g, smul_comm]
      diff_eq f := by simpa using congr(map A K B L $(hδ f)).symm }
  have one : algebraMap B L (δ u) = 1 :=
    smul_left_injective L field.ne_zero (by simp [← field.diff_eq])
  exact ⟨δ, by simpa using one, field⟩

variable (A) in
/-- **A smooth local ring of a curve has a coordinate.** Let `K` be algebraic over the domain `A`,
and let the subring `B` generate `L` over `K`. If `B` is local, essentially of finite type and
formally smooth over `A`, then for some `u ∈ B` there is a map `δ = d/du` with `df = δ f • du` for
all `f ∈ B`, a tangent field (`IsTangentField`). -/
theorem exists_isTangentField_of_formallySmooth [IsDomain A] [FaithfulSMul A K]
    [Algebra.IsAlgebraic A K] [IsLocalRing B] [Algebra.FormallySmooth A B]
    (generates : IntermediateField.adjoin K (.range (algebraMap B L)) = ⊤) : ∃ (u : B) (δ : B → B),
      δ u = 1 ∧ IsTangentField A (algebraMap B L) δ (diff K (algebraMap B L u)) := by
  -- The ring has coordinates `u`. They are algebraically independent, so there is at most one.
  have : FaithfulSMul A L := .trans A K L
  have : FaithfulSMul A B := .tower_bot A B L
  obtain ⟨τ, _, u, over_A : AlgebraicIndependent A u, span⟩ :=
    Algebra.FormallySmooth.exists_algebraicIndependent_span_eq_top (span_range_derivation A B)
  have over_K : AlgebraicIndependent K (IsScalarTower.toAlgHom A B L ∘ u) :=
    (over_A.map' (FaithfulSMul.algebraMap_injective B L)).extendScalars K
  have : Subsingleton τ := Fintype.card_le_one_iff_subsingleton.1 <| by
    simpa [IsFunctionField.trdeg_eq K L] using over_K.lift_cardinalMk_le_trdeg
  -- So the differential of their sum generates.
  refine ⟨∑ i, u i, exists_isTangentField_of_span_eq_top (eq_top_mono ?_ span) generates⟩
  exact Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ by simp [Fintype.sum_subsingleton u i])

/-- Over a perfect field, the valuation ring of a place has a tangent field `δ = d/du` with the
dual form `du`. Take a uniformiser for `u`. -/
theorem Place.exists_isTangentField [PerfectField K] (P : Place K L) :
    ∃ (u : P.ring) (δ : _), δ u = 1 ∧ IsTangentField K P.ring.subtype δ (diff K u.1) :=
  let u : P.ring := ⟨P.uniformizer, P.uniformizer_mem_ring⟩
  have span : Submodule.span P.ring {D K P.ring u} = ⊤ := by
    simpa using P.span_D_eq_top (u := u) P.ord_uniformizer
  ⟨u, exists_isTangentField_of_span_eq_top span IsFractionRing.adjoin_range_eq_top⟩

end Coordinate

/-! ### Plane curves -/

open Polynomial Bivariate

theorem _root_.Polynomial.Bivariate.range_aevalAeval (x y : B) :
    (aevalAeval (R := A) x y).range = Algebra.adjoin A {x, y} := by
  rw [← Matrix.range_cons_cons_empty x y ![], Algebra.adjoin_range_eq_range_aeval]
  ext
  simp [(equivMvPolynomial A).surjective.exists, aeval_equivMvPolynomial]

end Curve

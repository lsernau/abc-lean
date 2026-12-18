import Lib.Automorphic.FormRing.Generation
import Lib.Derivation.Covariant
import Lib.Polynomial.Derivative.Directional
import Lib.Hermitian.IntegralModel.Point

/-!
# Symmetries act on the function field

The function field of a tower `T` of congruence covers consists of the meromorphic functions `F / G`
on the domain, for forms `F`, `G` of equal degree and any level
(`Lib.Automorphic.Tower.FunctionField`). Let `T` be canonical (`IsCanonical`). A symmetry `ψ` acts
on the field by `F / G ↦ ψ F / ψ G`. A chart `θ_(J 0) = 1` has a generic point with values in the
function field (`WronskianChart.ξ`). The file ends with the Jacobian matrices of symmetries in
affine coordinates, and the Jacobian formula (`det_jacobian_pow_mul_monomial_eq`). All this is
standard.
-/

noncomputable section

namespace HermitianDatum

open HermitianDatum.Meromorphic CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {j : ℕ} {F G : T.formRing}
  {A : Type} [CommRing A] {t : T.formRing →+* A} {a : A}

local notation "φ" => formToMeromorphic (D := D) (k := CongruenceTower.weight T)

variable (T) in
/-- The function field of the tower: the quotients of forms of equal degree and any level. -/
abbrev CongruenceTower.FunctionField : Type := D.functionField T.weight

open CongruenceTower.FunctionField

/-! ### The action of the symmetries -/

variable [T.IsCanonical] {ψ κ : T.Symmetry} {H : Subgroup T.Symmetry}

namespace CongruenceTower

theorem IsHomogeneous.formToMeromorphic_smul_ne_zero (hF : IsHomogeneous j F) (ne : F ≠ 0) :
    φ (ψ • F) ≠ 0 :=
  (hF.smul ψ).formToMeromorphic_ne_zero ((smul_ne_zero_iff_ne ψ).2 ne)

namespace FunctionField

open evaluationGraph

variable (ψ) in
/-- The action `F / G ↦ ψ F / ψ G` of a symmetry on functions is a well-defined ring map `ρ`: the
function `ρ f` is the value of `f` (`evaluationGraph`) at the map `F ↦ ψ F`. -/
theorem exists_ringHom_smul : ∃ ρ : T.FunctionField →+* T.FunctionField,
    ∀ f, (f, val (ρ f)) ∈ evaluationGraph ((φ).compSMul ψ) := by
  -- Evaluation is a ring map `x`. The value `ψ F / ψ G` of `F / G` is again a quotient of forms.
  obtain ⟨x, hx⟩ :=
    exists_ringHom_of_ne_zero (t := (φ).compSMul ψ) (·.formToMeromorphic_smul_ne_zero)
  have mem (f) : x f ∈ homogeneousQuotients φ :=
    have ⟨j, _, _, hF, hG, ⟨_, unit⟩, _, value⟩ := mem_iff.1 (hx f)
    ⟨j, _, _, hF.smul ψ, hG.smul ψ, unit, value⟩
  exact ⟨x.codRestrict _ mem, hx⟩

/-- A symmetry acts on a quotient of forms through its numerator and denominator. -/
instance : SMul T.Symmetry T.FunctionField := ⟨fun ψ ↦ (exists_ringHom_smul ψ).choose⟩

/-- If `f = F / G`, then `ψ f = ψ F / ψ G`. -/
theorem val_smul_mul {f : T.FunctionField} (hF : IsHomogeneous j F) (hG : IsHomogeneous j G)
    (eq : val f * φ G = φ F) : val (ψ • f) * φ (ψ • G) = φ (ψ • F) :=
  mul_eq (t := (φ).compSMul ψ) ((exists_ringHom_smul ψ).choose_spec f) hF hG eq

/-- If `f` has the value `a` at the map `F ↦ t(ψ F)`, then `ψ f` has the value `a` at `t`. -/
theorem _root_.HermitianDatum.CongruenceTower.evaluationGraph.of_compSMul {f}
    (h : (f, a) ∈ evaluationGraph (t.compSMul ψ)) : (ψ • f, a) ∈ evaluationGraph t :=
  have ⟨j, _, _, hF, hG, ⟨ne, unit⟩, quotient, value⟩ := mem_iff.1 h
  mem_iff.2 ⟨j, _, _, hF.smul ψ, hG.smul ψ,
    ⟨hG.formToMeromorphic_smul_ne_zero (ne_zero_of_map ne), unit⟩,
    val_smul_mul hF hG quotient, value⟩

instance : MulSemiringAction T.Symmetry T.FunctionField where
  one_smul f := by
    obtain ⟨j, F, G, hF, hG, unit, eq : val f * φ G = φ F⟩ := val_mem f
    have moved : val ((1 : T.Symmetry) • f) * φ G = φ F := by
      simpa using val_smul_mul (ψ := 1) hF hG eq
    exact val.injective (unit.mul_right_cancel (moved.trans eq.symm))
  mul_smul ψ χ f := by
    -- Both sides are values of `χ f` at the map `F ↦ ψ F`, and the value is unique.
    have twice : (χ • f, val (ψ • χ • f)) ∈ evaluationGraph ((φ).compSMul ψ) :=
      (exists_ringHom_smul ψ).choose_spec (χ • f)
    have once : (χ • f, val ((ψ * χ) • f)) ∈ evaluationGraph ((φ).compSMul ψ) :=
      of_compSMul ((exists_ringHom_smul (ψ * χ)).choose_spec f)
    exact val.injective (unique once twice)
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- A function is `F / G` for forms of equal degree, and each translate of it is `ψ F / ψ G`. -/
theorem exists_val_smul_eq_div (f : T.FunctionField) : ∃ j F G, IsHomogeneous j F ∧
    IsHomogeneous j G ∧ ∀ ψ : T.Symmetry, val (ψ • f) = φ (ψ • F) / φ (ψ • G) :=
  have ⟨j, F, G, hF, hG, unit, eq⟩ := val_mem f
  have ne : G ≠ 0 := ne_zero_of_map unit.ne_zero
  ⟨j, F, G, hF, hG, fun _ ↦
    eq_div_of_mul_eq (hG.formToMeromorphic_smul_ne_zero ne) (val_smul_mul hF hG eq)⟩

/-- A Hecke map acts on functions as the pull-back by `α⁻¹`. -/
theorem val_hecke_smul (α : D.rationalGroup) (f : T.FunctionField) :
    val (Symmetry.hecke T α • f) = D.ratPull α.1⁻¹.1 (val f) := by
  -- A form of degree `j` is a holomorphic function `u`, and its translate is `u ∣ α⁻¹`.
  obtain ⟨j, F, G, hF, hG, quotient⟩ := exists_val_smul_eq_div f
  let ψ := Symmetry.hecke T α
  let slash := D.slash (T.weight * j) (α⁻¹.1.1.map (↑))
  have form {E} (hE : IsHomogeneous j E) : ∃ u, D.IsHolomorphic u ∧
      φ E = D.meromorphicOfFun u ∧ φ (ψ • E) = D.meromorphicOfFun (slash u) := by
    obtain ⟨_, -, u, hu, values⟩ := hE.exists_mem_forms
    refine ⟨u, (boundedForms_le_automorphicForms hu).1.1, values.formToMeromorphic_eq, ?_⟩
    simpa only [inv_inv, ← Symmetry.hecke_smul] using
      (values.inv_smul_slash α⁻¹).formToMeromorphic_eq
  obtain ⟨⟨u, hu, F_eq, ψF_eq⟩, w, hw, G_eq, ψG_eq⟩ := form hF, form hG
  -- So `f = u / w`, and both sides are `(u ∣ α⁻¹) / (w ∣ α⁻¹)`.
  have eq : val f = φ F / φ G := by simpa using quotient 1
  rw [quotient ψ, ψF_eq, ψG_eq, eq, F_eq, G_eq]
  exact (compAut_div _ α⁻¹.2 hu hw).symm

/-- The orbit maps of a group of symmetries on the function field are locally constant. -/
theorem isLocallyConstant_smul (a : T.FunctionField) : IsLocallyConstant fun κ : H ↦ κ • a := by
  -- The translate of `F / G` depends only on those of the forms `F` and `G`.
  obtain ⟨j, F, G, -, -, quotient⟩ := exists_val_smul_eq_div a
  have meromorphic : IsLocallyConstant fun κ : T.Symmetry ↦ val (κ • a) := by
    simpa only [quotient] using
      (CongruenceTower.isLocallyConstant_smul F).comp₂
        (CongruenceTower.isLocallyConstant_smul G) (φ · / φ ·)
  exact .desc _ val (meromorphic.comp_continuous continuous_subtype_val) val.injective

instance : CompactSpace T.deckGroup := isCompact_iff_compactSpace.1 isCompact_deckGroup

/-- The function field is algebraic over the fixed field of any group of deck transformations, since
the compact deck group has finite orbits. -/
theorem isIntegral (le : H ≤ T.deckGroup) :
    Algebra.IsIntegral (FixedPoints.subfield H T.FunctionField) T.FunctionField := by
  refine Algebra.IsInvariant.isIntegral_of_finite_orbit H fun a ↦ ?_
  exact (isLocallyConstant_smul (H := T.deckGroup) a).range_finite.subset
    fun _ ⟨κ, eq⟩ ↦ ⟨⟨κ, le κ.2⟩, eq⟩

end FunctionField

open evaluationGraph

/-- The function `ψ a` has the value `y` at `η` if and only if `a` has the value `y` at the
translate `η ψ`. -/
theorem smul_mem_evaluationGraph_iff {Ω : Type} [Field Ω] {η : T.Point Ω}
    {a : T.FunctionField} {y : Ω} : (ψ • a, y) ∈ evaluationGraph η.toRingHom ↔
      (a, y) ∈ evaluationGraph (η.translate ψ).toRingHom := by
  refine ⟨fun value ↦ ?_, of_compSMul⟩
  rw [← η.translate_one, ← mul_inv_cancel ψ, Point.translate_mul] at value
  simpa using of_compSMul value

end CongruenceTower

/-! ### Generic points -/

namespace Model.WronskianChart

open evaluationGraph

variable (J : T.WronskianChart) {R : Type} [CommRing R] {x : T.formRing →+* R}

/-- The generic point of the chart `J`. It has values in the function field, and sends a form `F`
of degree `j` to `F / θ_(J 0) ^ j`. -/
def ξ : T.Point T.FunctionField :=
  ⟨divCoord T.weight (J 0), J, ne_zero_of_map (f := val)
    (by simp [val_divCoord (isHomogeneous_coord _), formToMeromorphic_coord_ne_zero])⟩

-- In this file the generic point is read through `ξ_apply` only.
attribute [local irreducible] ξ

theorem ξ_apply (F) : J.ξ F = divCoord T.weight (J 0) F := by
  unfold ξ
  rfl

theorem val_ξ_mul (hF : IsHomogeneous j F) : val (J.ξ F) * φ (T.coord (J 0)) ^ j = φ F := by
  simp [ξ_apply, val_divCoord hF, formToMeromorphic_coord_ne_zero]

/-- For forms `F`, `G` of equal degree the quotient `ξ F / ξ G` is the function `F / G`. So it does
not depend on the chart. -/
theorem val_ξ_div_ξ (hF : IsHomogeneous j F) (hG : IsHomogeneous j G) :
    val (J.ξ F / J.ξ G) = φ F / φ G := by
  rw [map_div₀, ← J.val_ξ_mul hF, ← J.val_ξ_mul hG,
    mul_div_mul_right _ _ (pow_ne_zero j (formToMeromorphic_coord_ne_zero (J 0)))]

/-- Every element of the function field is `ξ F / ξ G` for forms of equal degree with `G ≠ 0`. -/
theorem exists_eq_div (a) : ∃ j F G, IsHomogeneous j F ∧ IsHomogeneous j G ∧
    G ≠ 0 ∧ a = J.ξ F / J.ξ G := by
  obtain ⟨j, F, G, hF, hG, unit, eq : val a * φ G = φ F⟩ := val_mem a
  refine ⟨j, F, G, hF, hG, ne_zero_of_map unit.ne_zero, val.injective ?_⟩
  -- Both sides are the meromorphic function `F / G`.
  rw [J.val_ξ_div_ξ hF hG, eq_div_of_mul_eq unit.ne_zero eq]

/-- The first coordinate `θ_(J 0)` of the chart has the value one at the generic point. -/
@[simp] theorem ξ_coord : J.ξ (T.coord (J 0)) = 1 := val.injective <| by
  simpa [formToMeromorphic_coord_ne_zero] using J.val_ξ_mul (isHomogeneous_coord (J 0))

/-- A nonzero homogeneous form does not vanish at the generic point. -/
theorem ξ_ne_zero (hF : IsHomogeneous j F) (ne : F ≠ 0) : J.ξ F ≠ 0 :=
  fun zero ↦ hF.formToMeromorphic_ne_zero ne (by simp [← J.val_ξ_mul hF, zero])

/-- Forms of equal degree with the same value at the generic point are equal. -/
theorem eq_of_ξ_eq (hF : IsHomogeneous j F) (hG : IsHomogeneous j G) (eq : J.ξ F = J.ξ G) :
    F = G :=
  hF.eq_of_formToMeromorphic_eq hG (by rw [← J.val_ξ_mul hF, ← J.val_ξ_mul hG, eq])

/-- If `G ≠ 0` and `x G` is a unit, the quotient `F / G` has the value `x F / x G` at `x`. -/
theorem div_mem_evaluationGraph (hF : IsHomogeneous j F) (hG : IsHomogeneous j G) (ne : G ≠ 0)
    (unit : IsUnit (x G)) {a} (eq : a * x G = x F) : (J.ξ F / J.ξ G, a) ∈ evaluationGraph x :=
  have ne := hG.formToMeromorphic_ne_zero ne
  mem_iff.2 ⟨j, F, G, hF, hG, ⟨ne, unit⟩, J.val_ξ_div_ξ hF hG ▸ div_mul_cancel₀ _ ne, eq⟩

/-- Let `x` be a ring map on forms with `x θ_(J 0) = 1`. Then the function `ξ F` is defined at `x`,
with the value `x F` (`evaluationGraph` is the ring of the pairs of a function and its value). -/
theorem ξ_mem_evaluationGraph (one : x (T.coord (J 0)) = 1) (F) :
    (J.ξ F, x F) ∈ evaluationGraph x := by
  -- The graph is a ring, so let `F` have degree `j`. Then `ξ F` is the quotient `F / θ_(J 0) ^ j`.
  refine apply_mem_of_isHomogeneous («φ» := J.ξ.toRingHom.prod x) (fun j F hF ↦ ?_) F
  have quotient : (J.ξ F / J.ξ (T.coord (J 0) ^ j), x F) ∈ evaluationGraph x :=
    J.div_mem_evaluationGraph hF (isHomogeneous_coord_pow _ j) (pow_ne_zero j (coord_ne_zero _))
      (by simp [one]) (by simp [one])
  simpa using quotient

/-- If the function `ξ F = F / θ_(J 0) ^ j` of a form of degree `j` has the value `a` at `t`, then
`a · t (θ_(J 0)) ^ j = t F`. Here `t (θ_(J 0))` need not be a unit. -/
theorem mul_pow_eq (hF : IsHomogeneous j F) (value : (J.ξ F, a) ∈ evaluationGraph t) :
    a * t (T.coord (J 0)) ^ j = t F :=
  map_pow t .. ▸ mul_eq value hF (isHomogeneous_coord_pow (J 0) j) (by simpa using J.val_ξ_mul hF)

/-- A ring map `t` to a field with `t (θ_(J 0)) ≠ 0` is, up to scale, the map `s` that gives the
values at `t` of the functions `ξ F`. -/
theorem isScalarMultiple_of_mem_evaluationGraph {Ω : Type} [Field Ω] {s t : T.formRing →+* Ω}
    (ne : t (T.coord (J 0)) ≠ 0) (values : ∀ F, (J.ξ F, s F) ∈ evaluationGraph t) :
    IsScalarMultiple s t :=
  ⟨_, ne, fun _ _ hF ↦ (J.mul_pow_eq hF (values _)).symm.trans (mul_comm ..)⟩

/-- Every function is defined at the generic point and is its own value there. -/
theorem self_mem_evaluationGraph (a) : (a, a) ∈ evaluationGraph J.ξ.toRingHom := by
  obtain ⟨j, F, G, hF, hG, ne, rfl⟩ := J.exists_eq_div a
  have value_ne : J.ξ G ≠ 0 := J.ξ_ne_zero hG ne
  exact J.div_mem_evaluationGraph hF hG ne value_ne.isUnit (div_mul_cancel₀ _ value_ne)

/-- Change of chart: `F / θ' ^ j · (θ' / θ) ^ j = F / θ ^ j`, for the first coordinates `θ` of `J`
and `θ'` of `I` and a form `F` of degree `j`. -/
theorem ξ_mul_pow (I : T.WronskianChart) (hF : IsHomogeneous j F) :
    I.ξ F * J.ξ (T.coord (I 0)) ^ j = J.ξ F :=
  (I.mul_pow_eq hF (J.self_mem_evaluationGraph _) :)

/-- At the translate of the generic point by `ψ` the function `a` has the value `ψ a`. -/
theorem smul_mem_evaluationGraph (ψ : T.Symmetry) (a) :
    (a, ψ • a) ∈ evaluationGraph (J.ξ.translate ψ).toRingHom :=
  smul_mem_evaluationGraph_iff.1 (J.self_mem_evaluationGraph _)

/-- No coordinate vanishes at the translate `F ↦ ξ (ψ F)` of the generic point. -/
theorem translate_coord_ne_zero (ψ : T.Symmetry) (l : T.baseModel.κ) :
    J.ξ.translate ψ (T.coord l) ≠ 0 :=
  J.ξ_ne_zero ((isHomogeneous_coord l).smul ψ) ((smul_ne_zero_iff_ne ψ).2 (coord_ne_zero l))

/-- Let `θ'` be the first coordinate of the chart `I`. A symmetry `ψ` takes the function
`F / θ' ^ j` of a form of degree `j` to `ψ F / (ψ θ') ^ j`. -/
theorem smul_ξ_mul (I : T.WronskianChart) (ψ : T.Symmetry)
    (hF : IsHomogeneous j F) : ψ • I.ξ F * J.ξ (ψ • T.coord (I 0)) ^ j = J.ξ (ψ • F) :=
  -- This function has its translate by `ψ` as its value at `ξ ψ`.
  (I.mul_pow_eq hF (J.smul_mem_evaluationGraph ψ (I.ξ F)) :)

/-- The automorphism of the function field given by `ψ` takes the generic point to a scalar multiple
of its translate by `ψ`; that is, `ψ` is a marking of it (`Point.IsMarking`). -/
theorem isMarking_ξ (ψ : T.Symmetry) :
    J.ξ.IsMarking (MulSemiringAction.toRingEquiv _ T.FunctionField ψ) ψ :=
  .symm (J.isScalarMultiple_of_mem_evaluationGraph (J.translate_coord_ne_zero ψ _)
    fun F ↦ J.smul_mem_evaluationGraph ψ (J.ξ F))

/-- The generic points of two charts are scalar multiples of each other. -/
theorem isMultiple_ξ (I : T.WronskianChart) : I.ξ.IsMultiple J.ξ :=
  ⟨J.ξ (T.coord (I 0)), J.ξ_ne_zero (isHomogeneous_coord _) (coord_ne_zero _),
    fun _ _ hF ↦ by simpa [mul_comm] using (J.smul_ξ_mul I 1 hF).symm⟩

/-- A symmetry acts on a quotient of forms of equal degree through its numerator and denominator. -/
theorem smul_ξ_div_ξ (ψ : T.Symmetry) (hF : IsHomogeneous j F) (hG : IsHomogeneous j G) :
    ψ • (J.ξ F / J.ξ G) = J.ξ (ψ • F) / J.ξ (ψ • G) :=
  (J.isMarking_ξ ψ).map_div hF hG

/-- The generic point is equivariant for the deck transformations, the symmetries that fix the
coordinates `θ`. -/
theorem smul_ξ (deck : κ ∈ T.deckGroup) (F : T.formRing) : κ • J.ξ F = J.ξ (κ • F) :=
  -- Both sides are the value of `ξ F` at `ξ κ`, where `θ_(J 0)` still has the value one.
  have one : J.ξ.translate κ (T.coord (J 0)) = 1 := by
    simp [smul_coord_of_mem_deckGroup deck]
  evaluationGraph.unique (J.smul_mem_evaluationGraph κ _) (J.ξ_mem_evaluationGraph one F)

end Model.WronskianChart

namespace CongruenceTower

/-! ### Affine coordinates -/

variable {J : T.WronskianChart}

theorem chartCoord_eq (l) : chartCoord J l = J.ξ (T.coord (J l.succ)) :=
  (J.ξ_apply _).symm

/-- The translate of an affine coordinate is the quotient of the translated coordinates. -/
theorem smul_chartCoord (I : T.WronskianChart) (l) :
    ψ • chartCoord J l = I.ξ (ψ • T.coord (J l.succ)) / I.ξ (ψ • T.coord (J 0)) :=
  eq_div_of_mul_eq (I.translate_coord_ne_zero ψ _) <| by
    simpa [chartCoord_eq] using I.smul_ξ_mul J ψ (isHomogeneous_coord (J l.succ))

/-- The deck transformations fix the affine coordinates. -/
theorem smul_chartCoord_of_mem_deckGroup (deck : κ ∈ T.deckGroup) :
    κ • chartCoord J = chartCoord J := by
  ext l
  simp [chartCoord_eq, J.smul_ξ deck, smul_coord_of_mem_deckGroup deck]

variable (J)

/-- The Jacobian matrix of the symmetry `ψ` from the chart `J` to the chart `J'`: the derivatives of
the translated coordinates of `J'` with respect to those of `J`. -/
def jacobian (J' : T.WronskianChart) (ψ : T.Symmetry) :
    Matrix (Fin D.dim) (Fin D.dim) T.FunctionField :=
  Derivation.jacobian (gradient J) (ψ • chartCoord J')

/-- A symmetry that fixes the affine coordinates has the identity as its Jacobian matrix. -/
theorem jacobian_eq_one (fixes : ∀ l, ψ • chartCoord J l = chartCoord J l) : jacobian J J ψ = 1 :=
  Matrix.ext fun l k ↦ by simp [jacobian, fixes, gradient_chartCoord, Matrix.one_apply, eq_comm]

/-- The chain rule for the translate of a function. -/
theorem gradient_smul {J' : T.WronskianChart} (f b) :
    gradient J' b (ψ • f) = ∑ l, ψ • gradient J l f * jacobian J' J ψ l b :=
  derivation_apply_eq_sum J (MulSemiringAction.toRingHom _ _ ψ) (gradient J' b) f

/-- The Jacobian matrix of `ψ⁻¹` for the exchanged charts, translated by `ψ`, is the inverse of the
Jacobian matrix of `ψ`. -/
theorem jacobian_mul_map (J' : T.WronskianChart) :
    jacobian J J' ψ * (jacobian J' J ψ⁻¹).map (MulSemiringAction.toRingHom _ _ ψ) = 1 := by
  -- Differentiate `t = ψ (ψ⁻¹ t)`.
  rw [mul_eq_one_comm]
  exact Matrix.ext fun i k ↦ (gradient_smul J' _ k).symm.trans
    (by simp [gradient_chartCoord, Matrix.one_apply, eq_comm])

/-- **The Jacobian formula for symmetries.** Let the tower be canonical, `N` the dimension of the
domain and `k` the weight. Let `u` be the Jacobian matrix of `ψ` in the charts `J` and `J'`, let
`θ'` be the first coordinate of `J'`, and let `w`, `w'` be the monomials in the coordinates that
give the `k`-th powers of the Wronskians of the charts, up to one constant. At the generic point of
`J`,
`det u ^ k · (ψ θ') ^ ((N + 1) k) · w = ψ w'`. -/
theorem det_jacobian_pow_mul_monomial_eq (J' : T.WronskianChart) :
    (jacobian J J' ψ).det ^ T.weight *
      (J.ξ (ψ • T.coord (J' 0)) ^ ((D.dim + 1) * T.weight) * J.ξ (J.monomial T.coord)) =
        J.ξ (ψ • J'.monomial T.coord) := by
  -- On the coordinates `ψ` acts as a Hecke map `x`, for which the formula is known.
  let a := Derivation.wronskian (gradient J) fun i ↦ J.ξ (ψ • T.coord (J' i))
  have formula : a ^ T.weight * J.ξ (J.monomial T.coord) = J.ξ (ψ • J'.monomial T.coord) := by
    obtain ⟨x, coords : ∀ i, ψ • T.coord i = x • T.coord i, -⟩ := ψ.exists_coord_eq
    simpa only [a, J.ξ_apply, Finset.smul_prod', coords] using!
      wronskian_pow_mul_monomial_eq J x J'
  -- The Wronskian `a` is the Jacobian determinant, up to a power of the first entry.
  have det : a = J.ξ (ψ • T.coord (J' 0)) ^ (D.dim + 1) * (jacobian J J' ψ).det := by
    simpa only [jacobian, Pi.smul_def, smul_chartCoord J] using!
      Derivation.wronskian_eq_pow_mul_det _ (J.translate_coord_ne_zero ψ _)
  rw [← formula, det]
  ring

end CongruenceTower

end HermitianDatum





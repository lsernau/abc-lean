import Lib.Automorphic.Degree.Dimension
import Lib.Automorphic.Jet.Gradient
import Lib.Automorphic.Meromorphic.WronskianChart
import Lib.Automorphic.Tower.Galois
import Lib.Derivation.Jacobian
import Lib.Derivation.Generators
import Lib.Polynomial.Homogeneous.Homogenize

/-!
# The field of modular functions of all levels

This file constructs the function field of the tower of congruence quotients of a hermitian
symmetric domain `X` of dimension `N`. Let `R = D.formRing k` be the graded ring of cusp forms over
`ℚ̄` of all levels and constants; a form of degree `j` has weight `k j`. The *function field*
(`functionField`) consists of the meromorphic functions `F / G` on `X`, for forms `F`, `G` of equal
degree. For a ring map `t` on `R` with `t(G)` a unit, `F / G` has the *value* `t(F) / t(G)` at `t`
(`evaluationGraph`). The value is unique, because a homogeneous form is determined by its function
on `X`.

Let cusp forms `θ_i` over `ℚ̄` of weight `k` embed a principal congruence quotient in projective
space (`Model.IsPrincipal`). Let `J` pick `N + 1` of them whose ratios `θ_(J l) / θ_(J 0)` are étale
coordinates where `θ_(J 0) ≠ 0` (`Model.WronskianChart`). Main result: these ratios are a
transcendence basis of the function field (`isTranscendenceBasis_chartCoord`), for their Jacobian is
not zero and any `N + 1` functions are algebraically dependent (Siegel). This gives the partial
derivatives (`gradient`) and the chain rule that `Lib.Automorphic.Tower.Hecke` uses.
-/

open Matrix

noncomputable section

namespace HermitianDatum.CongruenceTower

open HermitianDatum.Meromorphic RiemannDomain.Meromorphic

variable {n : ℕ} {D : HermitianDatum n} {k j : ℕ} {F G : D.formRing k}
  {A B : Type} [CommRing A] [CommRing B] {t : D.formRing k →+* A} {a a' : A}

/-! ### Quotients of forms -/

variable (t) in
/-- The ring of the elements `t(F) / t(G)` of `A`, for forms `F`, `G` of equal degree with `t(G)` a
unit: the values at `t` of the modular functions that are regular there. -/
def homogeneousQuotients : Subring A where
  carrier := {a | ∃ j F G, IsHomogeneous j F ∧ IsHomogeneous j G ∧ IsUnit (t G) ∧ a * t G = t F}
  one_mem' := ⟨0, 1, 1, isHomogeneous_one, isHomogeneous_one, by simp⟩
  zero_mem' := ⟨0, 0, 1, zero_mem _, isHomogeneous_one, by simp⟩
  mul_mem' := by
    rintro a a' ⟨j, F, G, hF, hG, unit, eq⟩ ⟨j', F', G', hF', hG', unit', eq'⟩
    exact ⟨_, _, _, hF.mul hF', hG.mul hG', by simp [unit, unit', ← eq, ← eq', mul_mul_mul_comm]⟩
  add_mem' := by
    rintro a a' ⟨j, F, G, hF, hG, unit, eq⟩ ⟨j', F', G', hF', hG', unit', eq'⟩
    exact ⟨_, _, _, add_mem (hF.mul hG') (hG.mul hF'), hG.mul hG', by simp [unit, unit'], by grind⟩
  neg_mem' := by
    rintro a ⟨j, F, G, hF, hG, unit, eq⟩
    exact ⟨j, _, G, neg_mem hF, hG, unit, by simp [eq]⟩

/-- The inverse of a quotient `t(F) / t(G)`, if there is one, is the quotient `t(G) / t(F)`. -/
theorem mem_homogeneousQuotients_of_mul_eq_one (mem : a ∈ homogeneousQuotients t)
    (inverse : a * a' = 1) : a' ∈ homogeneousQuotients t :=
  have ⟨j, F, G, hF, hG, unit, eq⟩ := mem
  ⟨j, G, F, hG, hF, eq ▸ (IsUnit.of_mul_eq_one _ inverse).mul unit, by grind⟩

/-! ### Forms as functions on the domain -/

/-- The ring map that sends a form `∑ f_j X ^ j` to the function `∑ f_j`, as an element of the field
of meromorphic functions on the domain. It is injective on the forms of each degree. -/
def formToMeromorphic : D.formRing k →+* D.Meromorphic := toMeromorphic.comp formToHolomorphic

local notation "φ" => formToMeromorphic (D := D) (k := k)

/-- The homogeneous form `f X ^ j` gives the function `f`. -/
theorem HasValues.formToMeromorphic_eq {f} (eq : HasValues F j f) : φ F = D.meromorphicOfFun f :=
  (meromorphicOfFun_eq (by simp [formToHolomorphic_apply, eq _])).symm

/-- A constant form `a ∈ ℚ̄` gives the constant function `a`. -/
theorem formToMeromorphic_algebraMap (a : algebraicClosure ℚ ℂ) :
    φ (algebraMap _ _ a) = algebraMap ℂ _ a :=
  congrArg toMeromorphic Polynomial.eval_C

/-- Forms of equal degree with the same function on the domain are equal. -/
theorem IsHomogeneous.eq_of_formToMeromorphic_eq (hF : IsHomogeneous j F) (hG : IsHomogeneous j G)
    (eq : φ F = φ G) : F = G := by
  have same : formToHolomorphic F = formToHolomorphic G :=
    IsFractionRing.injective _ D.Meromorphic eq
  refine ext_evalForm fun ⟨y, s⟩ ↦ ?_
  rw [hF.evalForm_eq, hG.evalForm_eq, ← formToHolomorphic_apply, same, formToHolomorphic_apply]

/-- A nonzero homogeneous form is a nonzero function. -/
theorem IsHomogeneous.formToMeromorphic_ne_zero (hF : IsHomogeneous j F) (ne : F ≠ 0) :
    φ F ≠ 0 :=
  fun zero ↦ ne (hF.eq_of_formToMeromorphic_eq (zero_mem _) (by rwa [map_zero]))

/-- Let `F` be a form of degree `j` and `g` a rational automorphism. As a function on the domain,
the translate `g⁻¹ • F` is the image of `F` under the slash operator of `g` in weight `k j`. -/
theorem IsHomogeneous.formToHolomorphic_inv_smul (hF : IsHomogeneous j F) (g : D.rationalGroup) :
    formToHolomorphic (g⁻¹ • F) = IsRealAut.slashHom g.2 (k * j) (formToHolomorphic F) := by
  obtain ⟨f, eq⟩ := hF
  change (heckeHom _ g⁻¹ F.1).eval 1 = IsRealAut.slashHom _ _ (F.1.eval 1)
  simp [← eq, heckeHom_monomial]

/-! ### The function field -/

variable (D k) in
/-- The function field of the tower: the meromorphic functions `F / G` on the domain, for modular
forms of equal degree and any level. It is the analogue of the field of modular functions of all
levels. -/
def _root_.HermitianDatum.functionField : Type := homogeneousQuotients φ
deriving CommRing, Nontrivial

namespace FunctionField

/-- The function field is a field: the inverse of `F / G ≠ 0` is `G / F`. -/
instance : Field (D.functionField k) := .ofIsUnitOrEqZero fun ⟨f, mem⟩ ↦
  (ne_or_eq f 0).imp (fun ne ↦ Submonoid.isUnit_iff_and.2
    ⟨ne, mem_homogeneousQuotients_of_mul_eq_one mem (mul_inv_cancel₀ ne)⟩) (Subtype.ext ·)

/-- An element of the function field as a meromorphic function on the domain. -/
def val : D.functionField k →+* D.Meromorphic := (homogeneousQuotients φ).subtype

/-- Each element of the function field is a quotient of two forms of equal degree. -/
theorem val_mem (f : D.functionField k) : val f ∈ homogeneousQuotients φ := f.2

instance : CharZero (D.functionField k) := val.charZero

end FunctionField

/-! ### The evaluation graph -/

open CongruenceTower.FunctionField

variable (t) in
/-- The ring of the pairs `(F / G, t(F) / t(G))`, for forms `F`, `G ≠ 0` of equal degree with `t(G)`
a unit. It is the graph of evaluation at `t` on the local ring there, as for a rational function at
a point of a projective variety. -/
def evaluationGraph : Subring (D.functionField k × A) :=
  (homogeneousQuotients ((φ).prod t)).comap (val.prodMap (.id A))

namespace evaluationGraph

variable {f : D.functionField k}

/-- The function `f` has the value `a` at `t` if and only if `f = F / G` and `a = t(F) / t(G)` for
some forms `F`, `G` of equal degree, with `G` a nonzero function and `t(G)` a unit. -/
theorem mem_iff : (f, a) ∈ evaluationGraph t ↔ ∃ j F G, IsHomogeneous j F ∧ IsHomogeneous j G ∧
    (φ G ≠ 0 ∧ IsUnit (t G)) ∧ val f * φ G = φ F ∧ a * t G = t F :=
  exists₃_congr fun _ _ _ ↦ by simp [Prod.isUnit_iff]

/-- For maps `t`, `t'` to a field, a value at `t` is also the value at `t'`, if for some `c ≠ 0` the
map `t'` is `c ^ j t` on the forms of each degree `j`. -/
theorem of_isScalarMultiple {Ω : Type} [Field Ω] {t t' : D.formRing k →+* Ω} {a : Ω}
    (h : (f, a) ∈ evaluationGraph t) (multiple : IsScalarMultiple t t') :
    (f, a) ∈ evaluationGraph t' := by
  obtain ⟨j, F, G, hF, hG, unit, quotient, value⟩ := mem_iff.1 h
  obtain ⟨c, ne, scale⟩ := multiple
  exact mem_iff.2 ⟨j, F, G, hF, hG, by simpa [scale j G hG, ne] using unit, quotient,
    by simp [scale j F hF, scale j G hG, ← value, mul_left_comm]⟩

/-- If `f ≠ 0` has the value `a ≠ 0` in a field, then `f⁻¹` has the value `a⁻¹`. -/
theorem inv {Ω : Type} [Field Ω] {t : D.formRing k →+* Ω} {a : Ω} (h : (f, a) ∈ evaluationGraph t)
    (f_ne : f ≠ 0) (a_ne : a ≠ 0) : (f⁻¹, a⁻¹) ∈ evaluationGraph t :=
  mem_homogeneousQuotients_of_mul_eq_one h (by simp [Prod.ext_iff, f_ne, a_ne])

/-- If `f` has the value `a` at a point `y` of the domain, then it is regular at `y` with value
`a`. -/
theorem value_eq {y : D.domain} {a : ℂ} (h : (f, a) ∈ evaluationGraph (evalForm (y, 1))) :
    val f ∈ D.riemannDomain.regularAt y ∧ (val f).value y = a := by
  obtain ⟨j, F, G, -, -, ⟨ne, unit⟩, quotient, value : a * evalForm (y, 1) G = evalForm (y, 1) F⟩ :=
    mem_iff.1 h
  simp only [← formToHolomorphic_apply] at unit value
  rw [eq_div_of_mul_eq unit.ne_zero value, eq_div_of_mul_eq ne quotient]
  exact ⟨div_mem_regularAt unit.ne_zero, value_div unit.ne_zero⟩

variable (h : (f, a) ∈ evaluationGraph t)
include h

/-- The value agrees with every presentation as a quotient: if `f` has the value `a` at `t`, and
`f G = F` for forms of equal degree, then `a t(G) = t(F)`; here `t(G)` need not be a unit. -/
theorem mul_eq (hF : IsHomogeneous j F) (hG : IsHomogeneous j G) (eq : val f * φ G = φ F) :
    a * t G = t F := by
  obtain ⟨j', F', G', hF', hG', ⟨-, unit⟩, quotient, value⟩ := mem_iff.1 h
  have cross : F' * G = G' * F := (hF'.mul hG).eq_of_formToMeromorphic_eq (hG'.mul hF) <| by
    rw [map_mul, map_mul, ← quotient, ← eq]
    ring
  refine unit.mul_left_cancel ?_
  rw [← map_mul, ← cross, map_mul, ← value]
  ring

/-- The value is unique. -/
theorem unique (h' : (f, a') ∈ evaluationGraph t) : a = a' :=
  have ⟨_, _, _, hF, hG, ⟨_, unit⟩, quotient, value⟩ := mem_iff.1 h'
  unit.mul_right_cancel ((mul_eq h hF hG quotient).trans value.symm)

/-- If `f` has the value `a` at `t`, it has the value `π a` at `π ∘ t`. -/
theorem map (π : A →+* B) : (f, π a) ∈ evaluationGraph (π.comp t) :=
  have ⟨j, F, G, hF, hG, ⟨ne, unit⟩, quotient, value⟩ := mem_iff.1 h
  mem_iff.2 ⟨j, F, G, hF, hG, ⟨ne, unit.map π⟩, quotient, by simpa using congrArg π value⟩

omit h in
/-- If all functions `ι b` have a value at `t`, then taking the value is a ring homomorphism. -/
theorem exists_ringHom {ι : B →+* D.functionField k}
    (defined : ∀ b, ∃ a, (ι b, a) ∈ evaluationGraph t) :
    ∃ x : B →+* A, ∀ b, (ι b, x b) ∈ evaluationGraph t := by
  -- The graph is a ring and the value is unique, so the value of a sum or product is the sum or
  -- product of the values.
  choose x value using defined
  let hom : B →+* A :=
    { toFun := x
      map_one' := unique (value 1) (map_one ι ▸ one_mem _)
      map_zero' := unique (value 0) (map_zero ι ▸ zero_mem _)
      map_mul' a b := unique (value _) (map_mul ι a b ▸ mul_mem (value a) (value b))
      map_add' a b := unique (value _) (map_add ι a b ▸ add_mem (value a) (value b)) }
  exact ⟨hom, value⟩

omit h in
/-- Let `t` map the ring of forms to a field, with `t(G) ≠ 0` for each homogeneous form `G ≠ 0`.
Then each function has a value at `t`, and taking the value is a ring homomorphism on the function
field. -/
theorem exists_ringHom_of_ne_zero {Ω : Type} [Field Ω] {t : D.formRing k →+* Ω}
    (ne : ∀ {j G}, IsHomogeneous j G → G ≠ 0 → t G ≠ 0) :
    ∃ x : D.functionField k →+* Ω, ∀ f, (f, x f) ∈ evaluationGraph t :=
  exists_ringHom (ι := .id _) fun f ↦
    have ⟨j, F, G, hF, hG, unit, eq⟩ := val_mem f
    have G_ne := ne hG (ne_zero_of_map unit.ne_zero)
    ⟨t F / t G, mem_iff.2 ⟨j, F, G, hF, hG, ⟨unit.ne_zero, G_ne.isUnit⟩, eq,
      div_mul_cancel₀ _ G_ne⟩⟩

end evaluationGraph

/-! ### Charts -/

open MvPolynomial hiding IsHomogeneous

/-- **Siegel's theorem.** Let `N` be the dimension of the domain. Any `N + 1` elements of the
function field are algebraically dependent over `ℚ`. -/
theorem not_algebraicIndependent (u : Option (Fin D.dim) → D.functionField k) :
    ¬AlgebraicIndependent ℚ u := fun independent ↦ by
  -- Bring the `u i = F i / G i` to one denominator: they are ratios of `N + 2` forms `v` of one
  -- degree `j`.
  choose d F G hF hG unit eq using fun i ↦ val_mem (u i)
  let v : Option (Option (Fin D.dim)) → D.formRing k
    | none => ∏ l, G l
    | some i => F i * ∏ l ∈ {i}ᶜ, G l
  let j := ∑ l, d l
  have hv : ∀ o, IsHomogeneous j (v o)
    | none => SetLike.prod_mem_graded _ _ _ fun l _ ↦ hG l
    | some i => by
      simpa only [← Fintype.sum_eq_add_sum_compl] using!
        (hF i).mul (SetLike.prod_mem_graded _ _ _ (F := {i}ᶜ) fun l _ ↦ hG l)
  have ne : φ (v none) ≠ 0 := by simp [v, Finset.prod_eq_zero_iff, (unit _).ne_zero]
  have ratio (i) : φ (v (some i)) / φ (v none) = val (u i) :=
    div_eq_of_eq_mul ne (by simp [v, Fintype.prod_eq_mul_prod_compl i, ← eq, mul_assoc])
  -- These are forms for one group `Γ`, so they have a homogeneous relation `q` over `ℂ`.
  obtain ⟨Γ, _, f, form, values⟩ := exists_forall_mem_boundedForms hv
  obtain ⟨_, _, disc⟩ := D.exists_discrLE
  obtain ⟨q, q_ne, hq, relation : ∀ y ∈ D.domain, eval (f y) q = 0⟩ :=
    exists_isHomogeneous_eval_eq_zero disc (by simp) (boundedForms_le_automorphicForms <| form ·)
  -- So they have a homogeneous relation `p` over `ℚ̄`.
  obtain ⟨w, value_ne : eval w q ≠ 0⟩ := not_forall.1 (mt MvPolynomial.funext q_ne)
  obtain ⟨p, hp, root : aeval v p = 0, p_ne : aeval w p ≠ 0⟩ :=
    exists_aeval_eq_zero values hq relation value_ne
  -- Pass to functions on the domain: the ratios are independent, so the relation is zero.
  have image : aeval (φ ∘ v) p = 0 :=
    SpecializesOver.algHom_comp v ⟨φ, formToMeromorphic_algebraMap⟩ p root
  have free : AlgebraicIndependent ℚ fun i ↦ φ (v (some i)) / φ (v none) :=
    funext ratio ▸ independent.map' (f := val.toRatAlgHom) val.injective
  exact ne_zero_of_map p_ne
    ((algebraicIndependent_div_iff (y := φ ∘ v) ne).1 (free.extendScalars _) hp image)

variable {P : D.Model} {M : ℕ} [hP : P.IsPrincipal k M] {i : P.κ}

local notation "θ" => Model.coord P

/-- The `j`-th power of a coordinate is a form of degree `j`. -/
theorem isHomogeneous_coord_pow (i : P.κ) (j : ℕ) : IsHomogeneous j (θ i ^ j) := by
  simpa using (isHomogeneous_coord i).pow j

/-- The form `θ_i X` of degree one gives the function `θ_i`. -/
theorem formToMeromorphic_coord (i : P.κ) : φ (θ i) = D.meromorphicOfFun (P.θ · i) :=
  (hasValues_coord i).formToMeromorphic_eq

theorem formToMeromorphic_coord_ne_zero (i : P.κ) : φ (θ i) ≠ 0 :=
  (isHomogeneous_coord i).formToMeromorphic_ne_zero (coord_ne_zero i)

variable (k i) in
/-- The ring map that sends a form `F` of degree `j` to the function `F / θ_i ^ j`. It gives the
values at the generic point of the affine chart `θ_i = 1`. -/
def divCoord : D.formRing k →+* D.functionField k :=
  ((Polynomial.eval₂RingHom φ (φ (θ i))⁻¹).comp grading).codRestrict _ <|
    apply_mem_of_isHomogeneous fun (j : ℕ) F hF ↦ ⟨j, F, _, hF, isHomogeneous_coord_pow i j,
      by simp [hF.grading_eq, formToMeromorphic_coord_ne_zero]⟩

/-- On a form `F` of degree `j`, the map `divCoord k i` gives the meromorphic function
`F / θ_i ^ j`. -/
theorem val_divCoord (hF : IsHomogeneous j F) : val (divCoord k i F) = φ F / φ (θ i) ^ j := by
  change (grading F).eval₂ φ (φ (θ i))⁻¹ = _
  simp [hF.grading_eq, div_eq_mul_inv]

/-- An embedding `χ` of the ring of forms in a field gives an embedding of the function field that
sends `F / θ_i` to `χ(F) / χ(θ_i)` for each form `F` of degree one. -/
theorem exists_apply_divCoord_eq {Ω : Type} [Field Ω] {χ : D.formRing k →+* Ω}
    (injective : Function.Injective χ) (i : P.κ) : ∃ π : D.functionField k →+* Ω,
      ∀ {F}, IsHomogeneous 1 F → π (divCoord k i F) = χ F / χ (θ i) := by
  have ne {G} : G ≠ 0 → χ G ≠ 0 := (map_ne_zero_iff χ injective).2
  obtain ⟨π, value⟩ := evaluationGraph.exists_ringHom_of_ne_zero fun _ ↦ ne
  exact ⟨π, fun hF ↦ eq_div_of_mul_eq (ne (coord_ne_zero i)) <| evaluationGraph.mul_eq (value _) hF
    (isHomogeneous_coord i) (by simp [val_divCoord hF, formToMeromorphic_coord_ne_zero])⟩

variable {ω : ℂ} (J : P.WronskianChart k ω)

/-- The affine coordinates `θ_(J (l + 1)) / θ_(J 0)` of a Wronskian chart `J`, as elements of the
function field. -/
def chartCoord (l : Fin D.dim) : D.functionField k := divCoord k (J 0) (θ (J l.succ))

/-- As functions on the domain the affine coordinates are those of the model. -/
theorem val_comp_chartCoord : val ∘ chartCoord J = D.affineCoord (P.θ · ∘ J) := funext fun l ↦ by
  simpa [formToMeromorphic_coord] using!
    val_divCoord (i := J 0) (isHomogeneous_coord (J l.succ))

/-- The affine coordinates of a Wronskian chart are a transcendence basis of the function field over
`ℚ`. -/
theorem isTranscendenceBasis_chartCoord : IsTranscendenceBasis ℚ (chartCoord J) := by
  -- They are independent, even over `ℂ`.
  have complex : AlgebraicIndependent ℂ (val ∘ chartCoord J) := by
    simpa only [val_comp_chartCoord] using hP.algebraicIndependent_affineCoord J
  have independent : AlgebraicIndependent ℚ (chartCoord J) :=
    .of_comp val.toRatAlgHom (complex.restrictScalars (algebraMap ℚ ℂ).injective)
  -- By Siegel's theorem no function `f` is transcendental over them.
  exact independent.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f ↦ by_contra fun free ↦
    not_algebraicIndependent _ ((independent.option_iff_transcendental f).2 free)⟩

/-- The partial derivatives `∂/∂t_b` of the function field in the affine coordinates `t` of `J`. -/
abbrev gradient : Fin D.dim → Derivation ℚ (D.functionField k) (D.functionField k) :=
  FunctionField.partials ℚ (chartCoord J)

/-- The partial derivatives are dual to the affine coordinates. -/
theorem gradient_chartCoord (b l) : gradient J b (chartCoord J l) = if b = l then 1 else 0 :=
  (isTranscendenceBasis_chartCoord J).1.partials_apply b l

/-- **The chain rule.** Let `π` be a ring map from the function field to `A`, `δ` a derivation of
`A`, and `t_l` the affine coordinates of `J`. Then `δ(π f) = ∑ π(∂f/∂t_l) δ(π t_l)` for each
function `f`. -/
theorem derivation_apply_eq_sum {R : Type} [CommRing R] [Algebra R A] (π : D.functionField k →+* A)
    (δ : Derivation R A A) (f) : δ (π f) = ∑ l, π (gradient J l f) * δ (π (chartCoord J l)) :=
  (isTranscendenceBasis_chartCoord J).apply_eq_sum_map_smul π (δ := δ ∘ π) (by simp) (by simp)
    (δ.apply_ringHom_eq_zero (π.comp (algebraMap ℚ _))) f

end HermitianDatum.CongruenceTower

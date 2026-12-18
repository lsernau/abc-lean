import Lib.Pluricanonical.Curve
import Lib.Pluricanonical.Logarithmic
import Lib.Resolution.LogExtension

/-!
# Logarithmic forms on the plane from regular forms on a plane curve

This file lifts the regular differentials of a plane curve to 2-forms on the plane with at most a
simple pole along the curve, inverting the Poincaré residue. Let `F` be a field of characteristic
zero, `B = F(x)` the function field of the line, `L = B(y')` that of the curve `P(y') = 0`, and `M`
that of the plane, with the coordinates `z = (x, y)`. A form `f dz` is represented by `f`;
`pluriforms F z 1 Δ` is the space of the forms with at most simple poles along `Δ` and no others.

A regular form `h dx` on the curve gives `∑ σ h dx ∧ dlog (y - σ y')`, the sum over the embeddings
`σ` of `L` over `B` in an algebraic closure `Ω` of `M`; its coefficient is `partialFractions`. This
form has at most a simple pole along the curve and no other pole
(`exists_mem_pluriforms_eq_partialFractions`). To see this, evaluate it at a valuation ring `V` of
`Ω` on the *logarithmic* vector fields, those with `δ a / a ∈ V` for all `a`
(`IsTangentAt univ V δ`): it has no pole if the values *vanish* at `V`, that is, lie in its maximal
ideal. On these fields it is no larger than the `σ h dx`. At `y = ∞` its residue is, up to sign,
the trace of `h dx`, a regular form on the line, hence zero. The lift is linear and injective, so
there are at least as many such 2-forms as regular forms on the curve
(`rank_pluriforms_curve_le_plane`), as
`New.Corollaries.RationalValues.NoBijection` needs for the generic fibre of a polynomial.
-/

open IntermediateField Set Polynomial Curve

namespace FunctionField

variable {F B L M Ω : Type} [Field F] [CharZero F] [Field B] [Field L] [Field M] [Field Ω]
  [Algebra F M] [Algebra F Ω] {V : ValuationSubring Ω}

local notation "ι" => algebraMap M Ω

/-! ### Partial fractions -/

section PartialFractions

variable [Algebra B L] [FiniteDimensional B L] [Algebra B Ω] {y' : L} {y : Ω}

variable (B) in
/-- The sum `∑ σ g / (y - σ y')` over the embeddings `σ` of `L` in `Ω` over `B`. It is the rational
function of `y` that vanishes at infinity and has simple poles with the residues `σ g` at the
conjugates `σ y'`, if these are distinct. Then, if `Ω` is algebraically closed of characteristic
zero, for `g = 1` it is `P'(y) / P(y)`, where `P` is the minimal polynomial of `y'`. -/
@[simps]
noncomputable def partialFractions (y' : L) (y : Ω) : L →ₗ[B] Ω where
  toFun g := ∑ σ : L →ₐ[B] Ω, σ g / (y - σ y')
  map_add' := by simp [add_div, Finset.sum_add_distrib]
  map_smul' := by simp [smul_div_assoc, Finset.smul_sum]

variable [CharZero B] [IsAlgClosed Ω] (hy : Transcendental B y)

/-- **Clearing the denominators.** Let `P` be a polynomial over `B` with `P(y') = 0` and
`P(y) ≠ 0`. Then `∑ σ g / (y - σ y')` is `A(y) / P(y)` for a polynomial `A` over `B`. -/
theorem exists_partialFractions_eq_div {P : B[X]} (root : aeval y' P = 0)
    (ne : aeval y P ≠ 0) (g : L) :
    ∃ A : B[X], partialFractions B y' y g = aeval y A / aeval y P := by
  -- Let `P = (X - y') Q` over `L`. Then `σ g / (y - σ y') = σ(g Q)(y) / P(y)`.
  obtain ⟨Q, hQ⟩ : X - C y' ∣ P.map (algebraMap B L) := dvd_iff_isRoot.2 (by simpa using root)
  have term (σ : L →ₐ[B] Ω) : σ g / (y - σ y') = (C g * Q).eval₂ σ y / aeval y P := by
    have factor : aeval y P = (y - σ y') * Q.eval₂ σ y := by
      simpa [eval₂_map, aeval_def] using congr(eval₂ (σ : L →+* Ω) y $hQ)
    rw [factor] at ne ⊢
    simp [mul_div_mul_right _ _ (right_ne_zero_of_mul ne)]
  -- The coefficients of the numerator `∑ σ(g Q)` are traces.
  use (C g * Q).sum fun i c ↦ monomial i (Algebra.trace B L c)
  simp only [partialFractions_apply, term, ← Finset.sum_div, eval₂_eq_sum, sum_def, map_sum,
    aeval_monomial, trace_eq_sum_embeddings Ω, Finset.sum_mul, RingHom.coe_coe]
  rw [Finset.sum_comm]

include hy

/-- Multiplication by a transcendental `y` takes the partial fractions of `g` to those of `g y'`, up
to a constant, the trace of `g`. -/
theorem mul_partialFractions (g : L) : y * partialFractions B y' y g =
    partialFractions B y' y (g * y') + algebraMap B Ω (Algebra.trace B L g) := by
  rw [partialFractions_apply, partialFractions_apply, trace_eq_sum_embeddings, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun σ ↦ ?_
  have ne : y ≠ σ y' := by
    rintro rfl
    exact hy ((IsAlgebraic.of_finite B y').algHom σ)
  rw [map_mul]
  field [sub_ne_zero.2 ne]

/-- **Partial fractions determine their numerators.** If `L = B(y')` and `y` is transcendental over
`B`, the map `g ↦ ∑ σ g / (y - σ y')` is injective. -/
theorem partialFractions_injective (primitive : B⟮y'⟯ = ⊤) :
    Function.Injective (partialFractions B y' y) := by
  -- The conjugates of `y'` are distinct members of the algebraic closure `N` of `B`, so the
  -- fractions `1 / (y - σ y')` are linearly independent over `N`.
  let N := algebraicClosure B Ω
  let conjugates (g : L) (σ : L →ₐ[B] Ω) : N :=
    ⟨σ g, mem_algebraicClosure_iff.2 ((IsAlgebraic.of_finite B g).algHom σ)⟩
  have distinct : (conjugates y').Injective := .of_comp (f := Subtype.val) <|
    (Field.primitive_element_iff_algHom_eq_of_eval' B Ω (fun _ ↦ IsAlgClosed.splits _) y').1
      primitive
  have free : LinearIndependent N fun σ : L →ₐ[B] Ω ↦ (y - σ y')⁻¹ :=
    (hy.extendScalars _).linearIndependent_sub_inv.comp (conjugates y') distinct
  -- So equal sums have equal numerators.
  intro a b eq
  let σ : L →ₐ[B] Ω := IsAlgClosed.lift
  have same : conjugates a σ = conjugates b σ :=
    Fintype.linearIndependent_iffₛ.1 free _ _ (by simpa [div_eq_mul_inv] using! eq) σ
  exact σ.injective (congrArg Subtype.val same)

end PartialFractions

/-! ### Regular forms and logarithmic vector fields -/

section Residues

variable {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → M} [Algebra M Ω] [IsScalarTower F M Ω]
  [Algebra.IsAlgebraic M Ω]

/-- **A logarithmic form without residue is regular.** Let `Ω / M` be algebraic, and let `V` lie
above a prime divisor of `M`. If the values of `f dz` on all logarithmic vector fields vanish at
`V`, the form has no pole at this divisor. So it lies there in the stalk `formsAt` of the forms with
at most simple poles along `Δ`, for every set `Δ` of prime divisors. -/
theorem mem_formsAt_of_valuation_lt_one [fg : Algebra.EssFiniteType F M]
    (hz : IsTranscendenceBasis F z) (hO : IsDivisorial F (V.comap ι)) {f : M}
    {Δ : Set (ValuationSubring M)} (lt : ∀ D : σ → Derivation F Ω Ω,
      (∀ i, IsTangentAt univ V (D i)) → V.valuation (ι f * jacobian D (ι ∘ z)) < 1) :
    f ∈ formsAt F Δ (V.comap ι) z 1 := by
  -- Let `dlog u = J dz` have a simple pole at `O`, so that `ord J = -(ord dz + 1)`.
  set O := V.comap ι
  have := hO.isDiscreteValuationRing
  obtain ⟨u, hu, -, tangent, ord_J⟩ := hO.exists_forall_isTangentAt hz univ
  set J := logJacobian (partials F z) u
  replace ord_J : ord O J = -(canonicalOrder F z O + 1) := by simpa [logCanonicalOrder] using ord_J
  have J_ne := hz.logJacobian_ne_zero_of_isTranscendenceBasis hu
  -- The value `f / J` of `f dz` on the fields `u ∂/∂u`, extended to `Ω` as `D`, vanishes.
  obtain ⟨D, log, extension : jacobian D (ι ∘ z) = ι (jacobian (logPartials F u) z)⟩ :=
    exists_logarithmic_jacobian_eq hO.isOver.of_comap tangent
  have vanishes : O.valuation (f / J) < 1 := by
    rw [← pow_one J, hz.div_logJacobian_pow hu, V.valuation_comap_lt_one_iff]
    simpa [extension] using lt D log
  -- So the pole of `f` is at most the order of `dz`.
  refine (mem_formsAt_iff_neg_ord_le fg hz hO).2 fun f_ne ↦ ?_
  have ord_lt : ord O J < ord O f := (valuation_div_lt_one_iff J_ne).1 vanishes f_ne
  have regular : -ord O f ≤ canonicalOrder F z O := by omega
  grind [logCanonicalOrder]

end Residues

/-! ### The curve over the line -/

variable [Algebra F B] [Algebra F L] [Algebra B L] [IsScalarTower F B L] [Algebra B Ω]
  [IsScalarTower F B Ω] {x : B} {h y' : L}
  (hx : IsTranscendenceBasis F fun _ : Fin 1 ↦ algebraMap B L x)
include hx

variable (y') in
/-- **The values of `∑ σ g dx ∧ dlog (y - σ y')` are bounded by those of the `σ g dx`.** Let `V` be
a valuation ring of `Ω`, `x = w 0`, `y = w 1` and `g ∈ L`. Evaluate the form on two vector fields
`D i` that are logarithmic at `V`, that is, have `D i a / a ∈ V` for all `a`. The result lies in
each `V`-module `A` that contains the `σ g · D i x`, for instance in `V` or in its maximal ideal. -/
theorem partialFractions_mul_jacobian_mem [FiniteDimensional B L] {w : Fin 2 → Ω}
    (hw : w 0 = algebraMap B Ω x) {g : L} {D : Fin 2 → Derivation F Ω Ω}
    (log : ∀ i, IsTangentAt univ V (D i)) (A : Submodule V.valuation.integer Ω)
    (values : ∀ (σ : L →ₐ[B] Ω) i, σ g * D i (algebraMap B Ω x) ∈ A) :
    partialFractions B y' (w 1) g * jacobian D w ∈ A := by
  rw [partialFractions_apply, Finset.sum_mul]
  refine sum_mem fun σ _ ↦ ?_
  -- As `dx ∧ d(σ y') = 0`, we have `dx ∧ dy = dx ∧ du` for `u = y - σ y'`.
  set u := w 1 - σ y'
  obtain ⟨c, chain_rule⟩ : ∃ c, ∀ i, D i (σ y') = c * D i (algebraMap B Ω x) :=
    ⟨_, fun i ↦ by simpa using hx.apply_algHom_eq_sum (σ.restrictScalars F) (D i) y'⟩
  let value (i j) := D j u / u * (σ g * D i (algebraMap B Ω x))
  have term : σ g / u * jacobian D w = value 0 1 - value 1 0 := by
    simp [jacobian_fin_two, chain_rule, value, u, hw]
    ring
  have mem (i j) : value i j ∈ A :=
    A.smul_mem ⟨_, V.valuation_le_one ⟨_, (log j).logDeriv_mem u⟩⟩ (values σ i)
  exact term ▸ sub_mem (mem 0 1) (mem 1 0)

variable [fg : Algebra.EssFiniteType F L]
  (regular : h ∈ pluriforms F (fun _ : Fin 1 ↦ algebraMap B L x) 1)
include regular

/-- **A regular form has no residue.** Let `h dx` be a regular form on the curve with the function
field `L`, and `σ` an embedding of `L` in `Ω` over the subfield `B` that contains `x`. Let `V`
contain `F` but not `B`, so that it lies above a point of the curve. Then the value `σ h · D x` of
the form on a logarithmic vector field `D` vanishes at `V`. -/
theorem valuation_form_lt_one (σ : L →ₐ[B] Ω) (hV : V.IsOver F) (vertical : ¬ V.IsOver B)
    {D : Derivation F Ω Ω} (log : IsTangentAt univ V D) :
    V.valuation (σ h * D (algebraMap B Ω x)) < 1 := by
  -- At the point `h dx = b dlog u`, where `b` vanishes.
  let j := σ.restrictScalars F
  have point : IsDivisorial F (V.comap j.toRingHom) := .of_curve F ((V.isOver_comap_iff j).2 hV)
    (fun top ↦ vertical ((V.isOver_comap_iff σ).1 fun _ ↦ top.ge trivial))
    (by simp [hx.trdeg_eq_fintypeCard])
  obtain ⟨u, b, vanishes, rfl⟩ :=
    exists_eq_mul_logJacobian_pow fg hx point (regular _ point) one_pos
  have finite : logJacobian (fun _ ↦ D) (j ∘ u) ∈ V := logJacobian_mem fun _ _ ↦ log.logDeriv_mem _
  rw [V.valuation_comap_lt_one_iff] at vanishes
  rw [hx.logJacobian_map] at finite
  simpa [jacobian, j, mul_comm, mul_left_comm] using V.valuation_mul_lt_one finite vanishes

variable [CharZero B] [FiniteDimensional B L] (line : F⟮x⟯ = ⊤)

include line in
/-- **The trace of a regular form to the line vanishes.** If `h dx` is regular on the curve, then
the trace of `h` from `L` to `B = F(x)` is zero. -/
theorem trace_eq_zero_of_mem_pluriforms : Algebra.trace B L h = 0 := by
  -- The trace is regular, since it vanishes on logarithmic fields; and the line has genus zero.
  have free : Transcendental F x := mt IsAlgebraic.algebraMap (hx.1.transcendental 0)
  have : IsFunctionField F B := ⟨x, .of_adjoin_eq_top free line⟩
  have mem : Algebra.trace B L h ∈ pluriforms F (fun _ : Fin 1 ↦ x) 1 := fun O hO ↦ by
    obtain ⟨V, rfl⟩ := O.exists_liesOver (L := AlgebraicClosure B)
    refine mem_formsAt_of_valuation_lt_one
      (free.isTranscendenceBasis _ (IsFunctionField.trdeg_eq F B)) hO fun D log ↦ ?_
    rw [trace_eq_sum_embeddings, Finset.sum_mul]
    exact V.valuation.map_sum_lt one_ne_zero fun σ _ ↦ by
      simpa [jacobian] using valuation_form_lt_one hx regular σ hO.isOver.of_comap
        (mt V.comap_eq_top_iff.2 hO.ne_top) (log 0)
  have no_forms : pluricanonical F x 1 = ⊥ := by
    rw [← Submodule.finrank_eq_zero, finrank_pluricanonical_one free.diff_ne_zero,
      genus_eq_zero_of_adjoin_eq_top free line]
  rwa [← pluricanonical_eq_pluriforms free.diff_ne_zero, no_forms] at mem

/-! ### The plane -/

variable [IsAlgClosed Ω] [Algebra B M] [Algebra M Ω] [IsScalarTower B M Ω] {z : Fin 2 → M}
  (hz : algebraMap B M x = z 0) [Algebra.EssFiniteType F M] (basis : IsTranscendenceBasis F z)
  {P : B[X]} (root : aeval y' P = 0) (hy : Transcendental B (z 1)) (hP : P ≠ 0)
include line hz basis root hy hP

/-- **The form `∑ σ h dx ∧ dlog (y - σ y')` has poles only along the curve.** Let `h dx` be regular
on the curve `P(y') = 0` over the line. Then `R = ∑ σ h / (y - σ y')` is a function on the plane,
and `R dx ∧ dy` has at most simple poles at the prime divisors where `P(y)` vanishes, and no other
poles. -/
theorem exists_mem_pluriforms_eq_partialFractions [IsScalarTower F M Ω] [Algebra.IsAlgebraic M Ω] :
    ∃ R ∈ pluriforms F z 1 {O | (aeval (z 1) P)⁻¹ ∉ O},
      ι R = partialFractions B y' (ι (z 1)) h := by
  -- The sum is `R = A(y) / P(y)` for a polynomial `A` over `B`.
  set y := ι (z 1)
  have free : Transcendental B y := (transcendental_algebraMap_iff (RingHom.injective _)).2 hy
  have ne : aeval y P ≠ 0 := mt (transcendental_iff.1 free P) hP
  obtain ⟨A, fraction⟩ := exists_partialFractions_eq_div root ne h
  let R := aeval (z 1) A / aeval (z 1) P
  have eq : ι R = partialFractions B y' y h := by
    simp [fraction, R, y, ← aeval_algebraMap_apply]
  -- Extend a prime divisor to `V`, and evaluate the form on logarithmic vector fields `D`.
  refine ⟨R, fun O hO ↦ ?_, eq⟩
  obtain ⟨V, rfl⟩ := O.exists_liesOver (L := Ω)
  have hw : (ι ∘ z) 0 = algebraMap B Ω x := by simp [← hz, ← IsScalarTower.algebraMap_apply]
  obtain vertical | horizontal := (em (V.IsOver B)).symm
  · -- Above a point of the line the forms `σ h dx` vanish on these fields, so there is no pole.
    refine mem_formsAt_of_valuation_lt_one basis hO fun D log ↦ ?_
    exact eq ▸ partialFractions_mul_jacobian_mem y' hx hw log (V.valuation.ltSubmodule 1) fun σ i ↦
      valuation_form_lt_one hx regular σ hO.isOver.of_comap vertical (log i)
  -- Above the generic point of the line the form of any function `g` has at most a simple pole.
  have simple (g) {D : Fin 2 → Derivation F Ω Ω} (log : ∀ i, IsTangentAt univ V (D i)) :
      partialFractions B y' y g * jacobian D (ι ∘ z) ∈ V := by
    refine V.mem_of_valuation_le_one _ <|
      partialFractions_mul_jacobian_mem y' hx hw log (V.valuation.leSubmodule 1) fun σ i ↦ ?_
    have finite : σ g ∈ V := horizontal.mem_of_isIntegral ((IsIntegral.of_finite B g).map σ)
    have dx : D i (algebraMap B Ω x) ∈ V := (log i).apply_mem (horizontal x)
    exact V.valuation_le_one ⟨_, mul_mem finite dx⟩
  by_cases! y_mem : y ∉ V
  · -- At `y = ∞` there is no pole either. As the trace of `h` is zero, the form is `1 / y` times
    -- the form of `h y'`.
    have shift : ι R = partialFractions B y' y (h * y') * y⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ free.ne_zero, eq, mul_comm, mul_partialFractions free,
        trace_eq_zero_of_mem_pluriforms hx regular line, map_zero, add_zero]
    have vanishes : V.valuation y⁻¹ < 1 := V.inv_mem_nonunits_iff.2 (.inr y_mem)
    refine mem_formsAt_of_valuation_lt_one basis hO fun D log ↦ ?_
    rw [shift, mul_right_comm]
    exact V.valuation_mul_lt_one (simple _ log) vanishes
  -- There remain the divisors where `x` and `y` are finite.
  by_cases off_curve : ι (aeval (z 1) P)⁻¹ ∈ V
  · -- Off the curve the coefficient `R` is finite too.
    have A_mem : aeval y A ∈ V := horizontal.toSubalgebra.aeval_mem y_mem A
    have R_mem : R ∈ V.comap ι := by
      simpa [R, div_eq_inv_mul, ← aeval_algebraMap_apply] using mul_mem off_curve A_mem
    have x_mem : (ι ∘ z) 0 ∈ V := hw ▸ horizontal x
    exact mem_formsAt_of_mem R_mem (Fin.forall_fin_two.2 ⟨x_mem, y_mem⟩)
  · -- On the curve the tangent fields `δ` are logarithmic, and the pole is at most simple.
    intro δ tangent
    suffices ι R * ι (jacobian δ z) ∈ V by simpa
    obtain ⟨D, log, area⟩ := exists_logarithmic_jacobian_eq (z := z) hO.isOver.of_comap
      fun i ↦ (tangent i).mono (fun _ ↦ off_curve) subset_rfl
    rw [← area, eq]
    exact simple h log

omit regular in
/-- **The plane has at least as many logarithmic forms as the curve has regular ones.** Let
`B = F(x)` be the function field of the line, `M` that of the plane with the coordinates
`z = (x, y)`, and `L = B(y')` that of a plane curve, where `P(y') = 0` and `P ≠ 0`. The space of the
regular forms `h dx` on the curve has at most the dimension of the space of the forms `R dx ∧ dy`
with at most simple poles at the prime divisors where `P(y)` vanishes, and no other poles. -/
theorem rank_pluriforms_curve_le_plane [IsScalarTower F B M] (primitive : B⟮y'⟯ = ⊤) :
    Module.rank F (pluriforms F (fun _ : Fin 1 ↦ algebraMap B L x) 1) ≤
      Module.rank F (pluriforms F z 1 {O | (aeval (z 1) P)⁻¹ ∉ O}) := by
  -- The injective linear map `Φ` of partial fractions takes the first space into the image of the
  -- second under the inclusion `j : M → Ω`.
  let Ω := AlgebraicClosure M
  let Φ : L →ₗ[F] Ω := (partialFractions B y' (algebraMap M Ω (z 1))).restrictScalars F
  have injective : Function.Injective Φ := partialFractions_injective
    ((transcendental_algebraMap_iff (RingHom.injective _)).2 hy) primitive
  let j := (IsScalarTower.toAlgHom F M Ω).toLinearMap
  have lifts : (pluriforms F (fun _ : Fin 1 ↦ algebraMap B L x) 1).map Φ ≤
      (pluriforms F z 1 _).map j := Submodule.map_le_iff_le_comap.2 fun _ regular ↦
    exists_mem_pluriforms_eq_partialFractions hx regular line hz basis root hy hP
  grw [← rank_map_eq injective, Submodule.rank_mono lifts, rank_map_le]

end FunctionField

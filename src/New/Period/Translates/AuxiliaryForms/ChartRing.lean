import Lib.Automorphic.Meromorphic.WronskianChart
import New.Period.Translates.AuxiliaryForms.SchwarzAllPlaces
import New.Period.Translates.AuxiliaryForms.Translate

/-!
# The affine ring of a chart of a Shimura variety

This file applies Bernstein's inequality and Schwarz's lemma at all places (`SchwarzAllPlaces`) to
modular forms. Let forms `θ_i` of weight `k` embed a quotient of a domain of dimension `N`, and let
`J` be a chart (`Model.WronskianChart`): its first member `β` is a cusp form that decays fast, and
the `t_q = θ_(J (q + 1)) / β` are étale coordinates where `β ≠ 0`. A form of weight `k d` has the
*degree* `d`. For a subgroup `Λ`, the quotients `F / β ^ d` of its forms make up the ring of
functions on the part `β ≠ 0` of the quotient by `Λ`. On a modular curve, if `β` is a power of `Δ`,
this is the ring of modular functions without poles on the upper half-plane.

The `∂ / ∂t_q` preserve the ring, and it is of finite type if `Λ` has finite index. For the
principal congruence subgroup of level `M`, the invariants of a finite group of automorphisms are
polynomials in the `θ_i / β`. So at that level, in the group of a small model, the ring is a small
affine ring, with a denominator polynomial in `M` (`Model.IsSmall.exists_isSmallAffineRing`, in
`ExponentialHeight`). The last theorems say in terms of forms what follows: each covariant
derivative adds a fixed amount to the height (for `Jets`), and forms that are small against their
Wronskians have small height (for `ExponentialHeight`).
-/

open Matrix Size Function Derivation Set

noncomputable section

namespace HermitianDatum

open _root_.HermitianDatum.Meromorphic

variable {n k d e g j m r M : ℕ} {D : HermitianDatum n} {P : D.Model} {ω : ℂ}
  {J : P.WronskianChart k ω} {Λ : Subgroup D.aut} {F : D.holomorphic}

/-- The coordinates of the model, in the ring of holomorphic functions. -/
local notation "Θ" => holomorphicComponent D (Model.θ P)
/-- A holomorphic function as a meromorphic function. -/
local notation "φ" => toMeromorphic (p := HermitianDatum.riemannDomain D)
/-- The boundary form of the chart. -/
local notation "β" => φ (Θ (J 0))
/-- The étale coordinates of the chart. -/
local notation "𝓉" => affineCoord D (Model.θ P · ∘ J)
/-- All quotients `θ_i / β`. -/
local notation "𝓍" => fun i ↦ φ (Θ i) / β
/-- The partial derivatives in the étale coordinates. -/
local notation "∂" => Chart.partialDerivWrt (fixedChart D) 𝓉
/-- The number by which a covariant derivative raises the degree. -/
local notation "ℓ" => (dim D + 1) * k

variable (J) in
/-- The members `θ_(J i)` of a chart, times a constant. Their Wronskian `W` has `ω W ^ k = ∏ θ_u`
for a period `ω`, and a covariant derivative is homogeneous of degree `ℓ - 1 = (N + 1) k - 1` in the
coordinates. So with a root of `ω` of that order as the constant, covariant derivatives have
algebraic coefficients. -/
def Model.WronskianChart.frame : Fin (D.dim + 1) → D.holomorphic :=
  ω ^ ((ℓ - 1 : ℕ)⁻¹ : ℂ) • (Θ ∘ J)

/-- At each point the first member of some chart of the atlas is not zero. -/
theorem Model.IsAutomorphic.exists_atlas_apply_ne_zero (hP : P.IsAutomorphic k) (y : D.domain) :
    ∃ J : P.Atlas k, (Θ (J 0)).1 y ≠ 0 :=
  (hP.exists_wronskianChart y y.2).imp fun _ ↦
    (toHolomorphic_apply (P.isHolomorphic _) y).trans_ne

/-- **Bounds for functions give bounds for forms.** If the `F i / β ^ j`, times one algebraic
integer, are at most `2 ^ e ‖θ / β‖ ^ d` at all places and `d ≤ r + j`, then the `β ^ r F i` are at
most `2 ^ e ‖θ‖ ^ (r + j)` in the same sense. -/
theorem integrallyDominatesUpToDenominator_pow_mul (ne : β ≠ 0) {ι : Type} {F : ι → D.holomorphic}
    (hF : IntegrallyDominatesUpToDenominator e d 𝓍 fun i ↦ φ (F i) / β ^ j) (le : d ≤ r + j) :
    IntegrallyDominatesUpToDenominator e (r + j) Θ (Θ (J 0) ^ r * F ·) := by
  -- Raise the degree, keep the integer `q`, and scale by `β`.
  obtain ⟨q, q_ne, small, hF⟩ := hF.mono_degree ⟨_, div_self ne⟩ le
  refine ⟨q, q_ne, small, fun i ↦ .of_map (IsFractionRing.injective _ D.Meromorphic) ?_⟩
  have scaled : IntegrallyDominates e (r + j) (β * 𝓍 ·) (β ^ (r + j) * q • (φ (F i) / β ^ j)) :=
    (hF i).pow_mul_map (.id _) β
  simpa [algebraMap.smul, pow_add, mul_assoc, mul_div_cancel₀, ne, -map_eq_zero,
    -_root_.map_smul] using! scaled

/-- **Bounds at all places bound the heights of values.** Let the `F i / β ^ j`, times one algebraic
integer, be at most `2 ^ e ‖θ / β‖ ^ r` at all places. Let `b` be an automorphism of the domain and
`ψ` a point at which `β ∣ b` is not zero and the `θ_i ∣ b` have logarithmic height at most `g`. Then
the `F i ∣ b` have logarithmic height at most `e + (2 r + j) g` at `ψ`. -/
theorem IsRealAut.hasSmallDenominator_slashHom {b} (aut : D.IsRealAut b) (β_ne : β ≠ 0) {ι : Type}
    {F : ι → D.holomorphic} (hF : IntegrallyDominatesUpToDenominator e r 𝓍 fun i ↦ φ (F i) / β ^ j)
    {ψ : D.holomorphic →ₐ[ℂ] ℂ} (ne : ψ (aut.slashHom k (Θ (J 0))) ≠ 0)
    (point : HasSmallDenominator g fun i ↦ ψ (aut.slashHom k (Θ i))) :
    HasSmallDenominator (e + (r + j) * g + r * g) fun i ↦ ψ (aut.slashHom (k * j) (F i)) := by
  -- The `θ_i` dominate the `β ^ r F i`. Translate, evaluate, and divide by the power of `β ∣ b`.
  obtain ⟨q, q_ne, small, forms⟩ := integrallyDominatesUpToDenominator_pow_mul β_ne hF le_self_add
  have translates : IntegrallyDominatesUpToDenominator e (r + j) (aut.slashHom k <| Θ ·)
      fun i ↦ aut.slashHom k (Θ (J 0)) ^ r * aut.slashHom (k * j) (F i) := by
    refine ⟨q, q_ne, small, fun i ↦ ?_⟩
    convert aut.integrallyDominates_slashHom (forms i)
    simp only [D.fixedChart.slashHom_eq, _root_.map_smul, mul_smul_comm, map_mul, map_pow]
    ring_nf
  exact .of_smul (by simpa using! translates.hasSmallDenominator ψ point) (pow_ne_zero r ne)
    ((point.pow r).comp fun _ ↦ J 0)

/-- The setting of this file: `J` is a chart of a model `P` by cusp forms of weight `k`, and the
*level* `Λ` is a subgroup of the group of `P`, so that the quotient by `Λ` covers the model. The
functions of the chart (`IsChartOfLevel.ring`) are made of forms for `Λ`. In use `Λ` is a principal
congruence subgroup. -/
structure IsChartOfLevel (J : P.WronskianChart k ω) (Λ : Subgroup D.aut) : Prop where
  /-- The coordinates `θ_i` of the model are cusp forms of weight `k` that span all such forms. -/
  automorphic : P.IsAutomorphic k
  /-- The subgroup `Λ` lies in the group of the model. -/
  le : Λ ≤ P.Γ

namespace IsChartOfLevel

variable (h : IsChartOfLevel J Λ)
include h

theorem ne_zero : β ≠ 0 := h.automorphic.meromorphicOfFun_ne_zero _

theorem mem_formSpace (i) : Θ i ∈ D.formSpace Λ k :=
  formSpace_anti h.le (h.automorphic.mem_formSpace i)

theorem frame_mem_formSpace (i) : J.frame i ∈ D.formSpace Λ k :=
  Submodule.smul_mem _ _ (h.mem_formSpace _)

theorem pow_mul_mem (hF : F ∈ D.formSpace Λ (k * j)) (r) :
    Θ (J 0) ^ r * F ∈ D.formSpace Λ (k * (r + j)) := by
  simpa [mul_add, mul_comm r] using
    SetLike.mul_mem_graded (SetLike.pow_mem_graded r (h.mem_formSpace (J 0))) hF

theorem covariantDeriv_mem (hF : F ∈ D.formSpace Λ (k * d)) (x) :
    covariantDeriv k D.fixedChart.derivation J.frame d x F ∈ D.formSpace Λ (k * (d + ℓ)) := by
  simpa using! covariantDerivWord_mem_formSpace (l := [x])
    h.automorphic.pos h.frame_mem_formSpace hF

/-! ### The ring -/

/-- The ring of functions on the part `β ≠ 0` of the quotient by `Λ`: the `F / β ^ j` for the forms
`F` of degree `j`. -/
def ring : Subalgebra ℂ D.Meromorphic where
  carrier := {f | ∃ j : ℕ, ∃ F ∈ D.formSpace Λ (k * j), β ^ j * f = φ F}
  mul_mem' := fun ⟨i, F, hF, eq⟩ ⟨j, G, hG, eq'⟩ ↦
    ⟨i + j, F * G, mul_add k i j ▸ SetLike.mul_mem_graded hF hG, by
      rw [map_mul, ← eq, ← eq', pow_add, mul_mul_mul_comm]⟩
  add_mem' := fun ⟨i, F, hF, eq⟩ ⟨j, G, hG, eq'⟩ ↦
    ⟨i + j, _, add_mem (add_comm j i ▸ h.pow_mul_mem hF j) (h.pow_mul_mem hG i), by
      simp only [map_add, map_mul, map_pow, ← eq, ← eq']
      ring⟩
  algebraMap_mem' a := ⟨0, a • 1, Submodule.smul_mem _ a (SetLike.one_mem_graded (D.formSpace Λ)),
    by simp [← Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_apply]⟩

theorem exists_pow_mul_eq (hF : F ∈ D.formSpace Λ (k * j)) : ∃ f : h.ring, β ^ j * f = φ F :=
  have eq := mul_div_cancel₀ (φ F) (pow_ne_zero j h.ne_zero)
  ⟨⟨_, j, F, hF, eq⟩, eq⟩

theorem div_mem (hF : F ∈ D.formSpace Λ k) : φ F / β ∈ h.ring :=
  ⟨1, F, by simpa, by field [h.ne_zero]⟩

/-- The affine coordinates `θ_i / β` on the part `β ≠ 0` of the model, as members of the ring. -/
def coord (i : P.κ) : h.ring := ⟨𝓍 i, h.div_mem (h.mem_formSpace i)⟩

theorem coe_aeval_coord (Q : MvPolynomial P.κ ℂ) : (Q.aeval h.coord).1 = Q.aeval 𝓍 :=
  Q.comp_aeval_apply _ h.ring.val

theorem coord_zero : h.coord (J 0) = 1 := Subtype.ext (div_self h.ne_zero)

/-- The monomial `y = ω W ^ k / β ^ (ℓ + 1)` of the chart is a unit, as each factor is. -/
theorem isUnit_monomial : IsUnit (J.monomial h.coord) := by
  -- The factor `θ_u / β` has an inverse `θ_i / β`, where `θ_u θ_i = β ^ 2`.
  refine IsUnit.prod_univ_iff.2 fun l ↦ ?_
  obtain ⟨i, eq : φ (Θ _) * φ (Θ i) = β ^ 2⟩ := J.exists_meromorphicOfFun_mul_eq l
  refine .of_mul_eq_one (h.coord i) (Subtype.ext ?_)
  calc φ (Θ (J.factor l)) / β * (φ (Θ i) / β)
    _ = β ^ 2 / β ^ 2 := by rw [div_mul_div_comm, eq, ← sq]
    _ = 1 := div_self (pow_ne_zero 2 h.ne_zero)

theorem integrallyDominates_monomial : IntegrallyDominates 0 (ℓ + 1) h.coord (J.monomial h.coord) :=
  .of_mem_pow (mem_pow.2 ⟨fun _ ↦ ⟨_, _, rfl⟩, List.prod_ofFn⟩)

theorem eq_div {f} (eq : β ^ j * f = φ F) : f = φ F / β ^ j := by
  simp [← eq, h.ne_zero, -map_eq_zero]

/-- Bounds by the `θ_i / β` at all places can be tested in the ring or in the field of meromorphic
functions. So they do not depend on the level. -/
theorem integrallyDominatesUpToDenominator_iff {ι : Type} {f : ι → h.ring} {F : ι → D.holomorphic}
    (eq : ∀ i, β ^ j * f i = φ (F i)) : IntegrallyDominatesUpToDenominator e r h.coord f ↔
      IntegrallyDominatesUpToDenominator e r 𝓍 fun i ↦ φ (F i) / β ^ j := by
  rw [← funext fun i ↦ h.eq_div (eq i)]
  exact exists_congr fun q ↦ and_congr_right' <| and_congr_right' <| forall_congr' fun _ ↦
    IntegrallyDominates.coe_iff.symm

/-- For `Λ` of finite index the ring is a finitely generated `ℂ`-algebra. -/
theorem finiteType [Λ.FiniteIndex] : Algebra.FiniteType ℂ h.ring := by
  -- Its members are polynomials in the `η_i / β`, for a basis `η` of the cusp forms of weight `k`.
  obtain ⟨r, η, basis⟩ := exists_isFormBasis Λ k
  have hη : D.GeneratesForms Λ k η :=
    ⟨basis.1, h.automorphic.toIsLargeWeight, ‹_›, h.le.trans P.le_congruenceSubgroup⟩
  let x (i) : h.ring := ⟨_, h.div_mem (hη.mem_formSpace i)⟩
  refine .of_surjective (MvPolynomial.aeval x) fun ⟨f, j, F, hF, eq⟩ ↦ ?_
  obtain ⟨Q, -, rfl⟩ := hη.exists_aeval_div_eq J.isBoundaryForm h.ne_zero hF eq
  exact ⟨Q, Subtype.ext (Q.comp_aeval_apply x h.ring.val)⟩

/-- If `F` is a form of degree `j` for the group of the model, then `F / β ^ j` is a homogeneous
polynomial of degree `2 j + 1` in the `θ_i / β`. -/
theorem mem_span_pow {f : h.ring} (hF : F ∈ D.formSpace P.Γ (k * j)) (eq : β ^ j * f = φ F) :
    f ∈ Submodule.span ℂ (range h.coord) ^ (2 * j + 1) :=
  have ⟨Q, hQ, value⟩ := h.automorphic.exists_aeval_div_eq J.isBoundaryForm h.ne_zero hF eq
  Submodule.mem_span_range_pow_iff.2 ⟨Q, hQ, Subtype.ext ((h.coe_aeval_coord Q).trans value)⟩

/-- Conversely, a homogeneous polynomial of degree `d` in the `θ_i / β` is `F / β ^ d` for a form
`F` of degree `d` for the group of the model. -/
theorem exists_eq_pow_mul {f} (mem : f ∈ Submodule.span ℂ (range h.coord) ^ d) :
    ∃ F ∈ D.formSpace P.Γ (k * d), φ F = β ^ d * f := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_span_range_pow_iff.1 mem
  refine ⟨Q.aeval Θ,
    aeval_holomorphicComponent_mem_formSpace h.automorphic.mem_automorphicForms hQ, ?_⟩
  rw [h.coe_aeval_coord, hQ.aeval_div, mul_div_cancel₀ _ (pow_ne_zero d h.ne_zero)]
  exact (Q.aeval_algebraMap_apply ..).symm

theorem mem_adjoin {f : h.ring} (hF : F ∈ D.formSpace P.Γ (k * j)) (eq : β ^ j * f = φ F) :
    f ∈ Algebra.adjoin ℂ (range h.coord) :=
  (Algebra.adjoin_range_eq_range_aeval ..).ge <|
    (Submodule.mem_span_range_pow_iff.1 (h.mem_span_pow hF eq)).imp fun _ ↦ And.right

/-! ### Derivatives -/

/-- **Covariant derivatives in the coordinates of the chart.** Let `F = β ^ d f`. Then the covariant
derivative of `F` along the coordinate `q + 1` of `J.frame` is `β ^ (d + ℓ) y ∂f / ∂t_q`, where
`ℓ = (N + 1) k` and `y` is the monomial of the chart in the `θ_i / β`. Along the first coordinate
one gets `β ^ (d + ℓ) y (d f - ∑ t_q ∂f / ∂t_q)`. -/
theorem toMeromorphic_covariantDeriv {f} (eq : β ^ d * f = φ F) (x) :
    φ (covariantDeriv k D.fixedChart.derivation J.frame d x F) = β ^ (d + ℓ) *
      ((J.monomial h.coord).1 * (Fin.cons (d * f - ∑ q, ∂ q f * 𝓉 q) (∂ · f) : _ → _) x) := by
  -- The same formula gives the covariant derivative between meromorphic functions.
  set C : _ → D.Meromorphic := Fin.cons (d * f - ∑ q, ∂ q f * 𝓉 q) (∂ · f)
  have pos := h.automorphic.pos
  have meromorphic : φ (covariantDeriv k D.fixedChart.derivation J.frame d x F) =
      covariantDeriv k D.fixedChart.del (φ ∘ J.frame) d x (φ F) :=
    map_covariantDeriv (ψ := IsScalarTower.toAlgHom ℂ _ D.Meromorphic)
      (fun q _ ↦ D.fixedChart.del_toMeromorphic q _) (D.fixedChart.del_toMeromorphic · F)
  -- The frame is `c β` times the affine coordinates `a = (1, t)`, where `c ^ (ℓ - 1) = ω`.
  obtain ⟨L, hL, L_ne⟩ : ∃ L : ℕ, ℓ = L + 1 ∧ L ≠ 0 :=
    ⟨ℓ - 1, by grind [show 1 < ℓ by nlinarith [h.automorphic.le_weight]]⟩
  let c := ω ^ (L⁻¹ : ℂ)
  have root : c ^ L = ω := Complex.cpow_nat_inv_pow _ L_ne
  have c_ne : c ≠ 0 := by simp [c, h.automorphic.factor_ne_zero J]
  let a := 𝓍 ∘ J
  have frame : φ ∘ J.frame = (c • β * a ·) := funext fun l ↦ by
    simp [Model.WronskianChart.frame, hL, c, a, Algebra.smul_def, mul_assoc,
      ← IsScalarTower.algebraMap_apply, mul_div_cancel₀ _ h.ne_zero]
  have form : φ F = (c • β) ^ d * c⁻¹ ^ d • f := by simp [← eq, _root_.smul_pow, c_ne]
  -- In these the derivatives are the `C i` times `W ^ k`, for the Jacobian `W`, and
  -- `ω W ^ k = β y`.
  let W := (jacobian D.fixedChart.del 𝓉).det
  have in_chart : covariantDeriv k D.fixedChart.del a d x f = W ^ k * C x :=
    covariantDeriv_of_apply_eq_sum pos (div_self h.ne_zero) <|
      congrFun₂ (Chart.jacobian_del_eq_mul ![f] (h.automorphic.det_jacobian_ne_zero J)) 0
  have power : ω • W ^ k = β * (J.monomial h.coord).1 := by
    simpa [coord] using! h.automorphic.smul_det_jacobian_pow J
  -- The factor `c β` comes out of the covariant derivative with the exponent `d + ℓ - 1`.
  calc _ = covariantDeriv k D.fixedChart.del (c • β * a ·) d x ((c • β) ^ d * c⁻¹ ^ d • f) := by
        rw [meromorphic, frame, form]
    _ = (c • β) ^ (d + L) * c⁻¹ ^ d • (W ^ k * C x) := by
        rw [covariantDeriv_mul pos, _root_.map_smul, in_chart, hL, Nat.add_sub_cancel]
    _ = β ^ (d + L) * ω • W ^ k * C x := by
        simp [← root, _root_.smul_pow, pow_add c, smul_smul, c_ne, mul_assoc]
    _ = _ := by
        rw [power, hL]
        ring

/-- The partial derivatives `∂ / ∂t_q` preserve the ring. -/
theorem partialDerivWrt_mem (q) : ∀ f ∈ h.ring, ∂ q f ∈ h.ring := by
  -- A covariant derivative of a form is a form, so `y ∂f / ∂t_q` lies in the ring. Invert `y`.
  rintro f ⟨d, F, hF, eq⟩
  have product : (J.monomial h.coord).1 * ∂ q f ∈ h.ring :=
    ⟨_, _, h.covariantDeriv_mem hF _, (h.toMeromorphic_covariantDeriv eq q.succ).symm⟩
  obtain ⟨u, inverse⟩ := h.isUnit_monomial.exists_left_inv
  simpa only [← mul_assoc, ← Subalgebra.coe_mul, inverse, Subalgebra.coe_one, one_mul] using
    mul_mem u.2 product

/-- The partial derivatives `∂ / ∂t_q` as derivations of the ring. -/
def partialDeriv (q : Fin D.dim) : Derivation ℂ h.ring h.ring :=
  (∂ q).restrictSubalgebra _ (h.partialDerivWrt_mem q)

theorem partialDeriv_coord (q i : Fin D.dim) :
    h.partialDeriv q (h.coord (J i.succ)) = if q = i then 1 else 0 :=
  Subtype.ext <|
    (Chart.partialDerivWrt_coord_eq_ite (h.automorphic.det_jacobian_ne_zero J) q i).trans
    (apply_ite h.ring.val _ 1 0).symm

theorem isCommuting_partialDeriv : IsCommuting h.partialDeriv := fun p q f ↦
  Subtype.ext (Chart.isCommuting_partialDerivWrt (h.automorphic.det_jacobian_ne_zero J) p q f)

/-- The Wronskian of forms in terms of that of functions. Let `u_l = U_l / β`, for `0 ≤ l ≤ N`, lie
in the ring. Let `W` be the Wronskian of the `U_l` in the fixed chart of the domain, and `W'` that
of the `u_l` along the `∂ / ∂t_q`. Then `ω W ^ k = β ^ (ℓ + 1) y W' ^ k`. Here `ℓ = (N + 1) k`, the
constant `ω` is that of the chart, and `y` is the product of `ℓ + 1` quotients `θ_u / β` given by
`WronskianChart.monomial`. -/
theorem toMeromorphic_wronskianPow {U : _ → D.holomorphic} {u : _ → h.ring}
    (eq : ∀ l, β * u l = φ (U l)) : φ (ω • D.wronskianPow k U) =
      β ^ (ℓ + 1) * (J.monomial h.coord * wronskian h.partialDeriv u ^ k).1 := by
  have functions : (wronskian h.partialDeriv u).1 = wronskian ∂ (u ·) :=
    map_wronskian («φ» := h.ring.val) fun _ _ ↦ rfl
  have forms : φ (ω • D.wronskianPow k U) = β ^ (ℓ + 1) * (J.monomial 𝓍 * wronskian ∂ (u ·) ^ k) :=
    h.automorphic.toMeromorphic_smul_wronskian_pow J eq
      (Chart.wronskian_del_eq (h.automorphic.det_jacobian_ne_zero J) _)
  push_cast [forms, functions, coord]
  rfl

/-! ### Growth, and the group of the cover -/

/-- The homogeneous equations of the cone over the model hold for the quotients `θ_i / β`. -/
theorem aeval_coord_eq_zero {Q : MvPolynomial _ ℂ} (hQ : Q.IsHomogeneous d)
    (mem : Q ∈ MvPolynomial.vanishingIdeal ℂ (coneOver P.θ D.domain)) : Q.aeval h.coord = 0 := by
  -- They hold for the `θ_i`, point by point. Divide by `β ^ d`.
  have zero : Q.aeval (φ <| Θ ·) = 0 :=
    aeval_meromorphicOfFun_eq_zero P.isHolomorphic fun y hy ↦ mem _ ⟨y, hy, .rfl⟩
  exact Subtype.ext (by simp [h.coe_aeval_coord, hQ.aeval_div, zero])

omit h in
/-- The ring of level `M` has a group of at most `M ^ n ^ 2` automorphisms whose invariants are
polynomials in the `θ_i / β`. In the proof it is the deck group of the cover of level `M` over the
model. -/
theorem exists_subgroup_invariants_mem_adjoin (pos : 0 < M)
    (h : IsChartOfLevel J (D.congruenceSubgroup M)) :
    ∃ G : Subgroup (h.ring ≃ₐ[ℂ] h.ring), Finite G ∧ Nat.card G ≤ M ^ n ^ 2 ∧
      ∀ f, (∀ g : G, g • f = f) → f ∈ Algebra.adjoin ℂ (range h.coord) := by
  -- The group of the model acts by composition, as it keeps the level `M`.
  have form : Θ (J 0) ∈ D.formSpace P.Γ k := h.automorphic.mem_formSpace _
  let T (γ : P.Γ) := compAut D (D.realMatrix γ⁻¹.1)
  let ψ : P.Γ →* h.ring →ₐ[ℂ] h.ring :=
    { toFun γ := ((T γ).toAlgHom.comp h.ring.val).codRestrict _ fun ⟨_, j, _, hF, eq⟩ ↦
        ⟨j, _, slashHom_coe_mem_formSpace hF _, pow_mul_compAut form eq γ⁻¹.2⟩
      map_one' := AlgHom.ext fun f ↦ Subtype.ext (by simp [T, compAut_one])
      map_mul' γ δ := AlgHom.ext fun f ↦ Subtype.ext <| by
        simpa [T, realMatrix, map_mul_intCast, -coe_units_inv] using!
          congrFun (compAut_mul (isRealAut_coe δ⁻¹.1) (isRealAut_coe γ⁻¹.1)) f }
  let ρ := (AlgEquiv.algHomUnitsEquiv ℂ _).toMonoidHom.comp ψ.toHomUnits
  -- The subgroup of level `M` acts trivially, so the image is small.
  have trivial : (D.congruenceSubgroup M).subgroupOf P.Γ ≤ ρ.ker := fun γ hγ ↦
    AlgEquiv.ext fun ⟨f, j, F, hF, eq⟩ ↦ Subtype.ext <|
      ((mem_formSpace_iff_compAut_eq (h.mem_formSpace _) eq h.ne_zero).1 hF).2 _ (inv_mem hγ)
  have := D.finiteIndex_congruenceSubgroup pos
  have := Subgroup.finiteIndex_of_le trivial
  refine ⟨ρ.range, .of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv, ?_,
    fun ⟨f, j, F, hF, eq⟩ fixed ↦ ?_⟩
  · grw [← Subgroup.index_ker, Subgroup.index_antitone trivial, ← Subgroup.relIndex,
      Subgroup.relIndex_le_index, index_congruenceSubgroup_le_pow pos]
  -- The numerator of an invariant is a form for the whole group.
  have invariant (γ) (hγ : γ ∈ P.Γ) : compAut D (D.realMatrix γ) f = f := by
    simpa [T] using show T ⟨γ, hγ⟩⁻¹ f = f from congrArg Subtype.val (fixed ⟨_, _, rfl⟩)
  have numerator : F ∈ D.formSpace P.Γ (k * j) :=
    (mem_formSpace_iff_compAut_eq form eq h.ne_zero).2 ⟨(mem_formSpace_iff.1 hF).1, invariant⟩
  exact h.mem_adjoin numerator eq

/-! ### Values -/

/-- The value of a function of the ring at a point `y` with `β y ≠ 0`. -/
def evalAt {y : D.domain} (ne : (Θ (J 0)).1 y ≠ 0) : h.ring →ₐ[ℂ] ℂ :=
  (RiemannDomain.Meromorphic.evalAt y).comp <| Subalgebra.inclusion fun _ ⟨j, _, _, eq⟩ ↦ by
    rw [h.eq_div eq, ← map_pow]
    exact RiemannDomain.Meromorphic.div_mem_regularAt (pow_ne_zero j ne)

/-- The value of `F / β ^ j` is the quotient of the values. -/
theorem pow_mul_evalAt {y : D.domain} (ne : (Θ (J 0)).1 y ≠ 0) {f : h.ring}
    (eq : β ^ j * f = φ F) : (Θ (J 0)).1 y ^ j * h.evalAt ne f = F.1 y := by
  rw [show h.evalAt ne f = f.1.value y from rfl, h.eq_div eq, ← map_pow,
    RiemannDomain.Meromorphic.value_div (pow_ne_zero j ne)]
  exact mul_div_cancel₀ _ (pow_ne_zero j ne)

/-! ### Bounds at all places -/

variable {w : ℕ} (small : IsSmallAffineRing g m w h.coord h.partialDeriv)
include small

section Bernstein

variable {ι : Type} {F : ι → D.holomorphic} (forms : ∀ o, F o ∈ D.formSpace Λ (k * d))
include forms

/-- **Bernstein's inequality for a covariant derivative.** Let the ring, with the coordinates
`z = θ / β` and the derivations `∂ / ∂t_q`, be small with the bounds `g`, `m` (`IsSmallAffineRing`).
Let the `F o` be forms of degree `d` such that the `F o / β ^ d`, times one algebraic integer, are
at most `2 ^ e ‖z‖ ^ r` at all places, and let `r + d + m + N < 2 ^ g`. Then their covariant
derivatives along the coordinates `x o` of `J.frame`, of degree `d + ℓ`, have such a bound with
`e + 3 g + 5` and `r + m + ℓ + 2`. -/
theorem integrallyDominatesUpToDenominator_covariantDeriv
    (hF : IntegrallyDominatesUpToDenominator e r 𝓍 fun o ↦ φ (F o) / β ^ d)
    (size : r + d + m + D.dim < 2 ^ g) (x : ι → _) :
    IntegrallyDominatesUpToDenominator (e + (3 * g + 5)) (r + (m + ℓ + 2)) 𝓍 fun o ↦
      φ (covariantDeriv k D.fixedChart.derivation J.frame d (x o) (F o)) / β ^ (d + ℓ) := by
  -- Let `F = β ^ d f`. The quotient is `y` times one of the `∂_q f` or `d f - ∑ t_q ∂_q f`.
  choose f eq using fun o ↦ h.exists_pow_mul_eq (forms o)
  let C (o) : _ → h.ring := Fin.cons (d * f o - ∑ q, h.partialDeriv q (f o) * h.coord (J q.succ))
    (h.partialDeriv · (f o))
  have formula (o) : β ^ (d + ℓ) * (J.monomial h.coord * C o (x o)).1 =
      φ (covariantDeriv k D.fixedChart.derivation J.frame d (x o) (F o)) := by
    rw [h.toMeromorphic_covariantDeriv (eq o), Subalgebra.coe_mul]
    cases x o using Fin.cases <;> simp only [C, Fin.cons_zero, Fin.cons_succ] <;> push_cast <;> rfl
  rw [← h.integrallyDominatesUpToDenominator_iff eq] at hF
  rw [← h.integrallyDominatesUpToDenominator_iff formula]
  -- The denominator `c` of the first jets `(d f, ∂f)` serves.
  obtain ⟨c, ne, small_c, jets⟩ :=
    small.integrallyDominatesUpToDenominator_firstJet hF (by omega) (show d ≤ _ by omega)
  refine ⟨c, ne, small_c.mono (by omega), fun o ↦ ?_⟩
  have jet (q) : IntegrallyDominates (e + (2 * g + 4) + g) (r + m + 1) h.coord
      (c • firstJet h.partialDeriv d (f o) q) :=
    ((jets (o, q)).mono le_self_add).mono_degree small.one_mem le_self_add
  have bound : IntegrallyDominates (e + (2 * g + 4) + g + 1) (r + m + 1) h.coord
      (c • C o (x o)) := by
    cases x o using Fin.cases with
    | zero =>
      simp only [C, Fin.cons_zero, smul_sub, Finset.smul_sum, ← smul_mul_assoc _ _ (h.coord _)]
      exact (jet 0).sub (.sum (by simp; omega) fun q _ ↦ (jets (o, q.succ)).mul (.self ..))
    | succ q => exact (jet q.succ).mono le_self_add
  rw [← mul_smul_comm]
  convert h.integrallyDominates_monomial.mul bound using 1 <;> ring

/-- **The cost of `i` covariant derivatives is linear in `i`.** Let the ring be small with the
bounds `g`, `m` (`IsSmallAffineRing`). Let the `F o` be forms of degree `d` such that the
`F o / β ^ d`, times one algebraic integer, are at most `2 ^ e ‖z‖ ^ r` at all places. Their
derivatives along words of length `i`, of degree `d + i ℓ`, have such a bound with `e + i (3 g + 5)`
and `r + i (m + ℓ + 2)`, provided that `r + d + N + i (m + 2 ℓ + 2) ≤ 2 ^ g`. -/
theorem integrallyDominatesUpToDenominator_covariantDerivWord
    (hF : IntegrallyDominatesUpToDenominator e r 𝓍 fun o ↦ φ (F o) / β ^ d) {l : ι → List _} {i}
    (hl : ∀ o, (l o).length = i) (size : r + d + D.dim + i * (m + 2 * ℓ + 2) ≤ 2 ^ g) :
    IntegrallyDominatesUpToDenominator (e + i * (3 * g + 5)) (r + i * (m + ℓ + 2)) 𝓍 fun o ↦
      φ (covariantDerivWord k D.fixedChart.derivation J.frame d (l o) (F o)) / β ^ (d + i * ℓ) := by
  induction i generalizing d e r F l with
  | zero => simpa [List.length_eq_zero_iff.1 (hl _)] using! hF
  | succ i ih =>
    -- Bound the derivatives `G o` along the first letters, then theirs along the rest of the words.
    choose x l' cons using fun o ↦ List.exists_cons_of_length_eq_add_one (hl o)
    let G (o) := covariantDeriv k D.fixedChart.derivation J.frame d (x o) (F o)
    have first : IntegrallyDominatesUpToDenominator (e + (3 * g + 5)) (r + (m + ℓ + 2)) 𝓍
        fun o ↦ φ (G o) / β ^ (d + ℓ) :=
      h.integrallyDominatesUpToDenominator_covariantDeriv small forms hF (by lia) x
    simpa only [cons, add_one_mul i, add_comm (i * _), add_assoc] using!
      ih (fun o ↦ h.covariantDeriv_mem (forms o) (x o)) first
        (fun o ↦ by simpa [cons] using hl o) (by lia)

end Bernstein

/-- **Schwarz's lemma for forms**: forms bounded by their Wronskians are bounded by the coordinates
`θ`. Let `β` be the first member of the chart, `ω` its constant and `ℓ = (N + 1) k`.
For each index `o` let `U = U o` be a finite family of forms of weight `k` for `Λ`, with a chosen
member `U_j`, `j = j o`. Let `W` run through the Wronskians of `N + 1` members of `U`. Suppose that
for one integer `0 < q ≤ 2 ^ g` and all `o`, `i` one has
`|q U_i ^ (2 ℓ + 1) U_j| ≤ max |ω W ^ k| ^ 2` at all valuations, and up to the factor `2 ^ g` at
complex points. Then the `U_j / β`, times one algebraic integer for all `o`, are at most
`2 ^ ((4 ℓ + 1) g) ‖θ / β‖ ^ (ℓ (m + 2) + 1)` at all places. Here `g`, `m` are the bounds of
`IsSmallAffineRing` for the `∂ / ∂t_q`, with `2 (ℓ (m + 2) + 4) + m + N ≤ g`. In use the `U o` are
the Hecke translates of one family. -/
theorem integrallyDominatesUpToDenominator_of_wronskians {ι α : Type} [Finite ι]
    {U : α → ι → D.holomorphic}
    (hU : ∀ o i, U o i ∈ D.formSpace Λ k) {q : ℕ} (hq : q ∈ Ioc 0 (2 ^ g)) {j : α → ι}
    (contracts : ∀ o i, IntegrallyDominates g 2 (fun I ↦ ω • D.wronskianPow k (U o ∘ I))
      (q • (U o i ^ (2 * ℓ + 1) * U o (j o))))
    (size : 2 * (ℓ * (m + 2) + 4) + m + D.dim ≤ g) :
    IntegrallyDominatesUpToDenominator ((4 * ℓ + 1) * g) (ℓ * (m + 2) + 1) 𝓍
      fun o ↦ φ (U o (j o)) / β ^ 1 := by
  -- Let `u = U / β`, and let `y` be the monomial of the chart, a unit. Scale the hypothesis by
  -- `1 / β ^ (ℓ + 1)`.
  choose u eq using fun o i ↦ h.exists_pow_mul_eq (j := 1) (by simpa using hU o i)
  obtain ⟨y, hy⟩ := h.isUnit_monomial
  have divided (o i) : IntegrallyDominates g 2 (fun I ↦ y * wronskian h.partialDeriv (u o ∘ I) ^ k)
      (q * u o (j o) * u o i ^ (2 * ℓ + 1)) := by
    rw [← IntegrallyDominates.coe_iff]
    convert (contracts o i).pow_mul_map φ (β ^ (ℓ + 1))⁻¹ using 2 with I
    · rw [h.toMeromorphic_wronskianPow (u := u o ∘ I) (by simp [← eq]), hy,
        inv_mul_cancel_left₀ (pow_ne_zero _ h.ne_zero)]
    · simp [← eq]
      field [h.ne_zero]
  -- Schwarz's lemma bounds an integer times `u_j ^ 2 / y ^ 2`. Multiply by `y ^ 2`, and take square
  -- roots.
  let ν := w ^ ℓ
  have square (o) : IntegrallyDominates (2 * ((4 * ℓ + 1) * g)) (2 * (ℓ * (m + 2) + 1)) h.coord
      ((ν ^ 2 * q) • u o (j o) ^ 2) := by
    convert (h.integrallyDominates_monomial.pow 2).mul
      (small.integrallyDominates_of_wronskian rfl (divided o) size (j o)) using 1
    · ring
    · ring
    · simp [ν, ← hy, sq (u o _), ← mul_assoc, ← mul_pow]
  have factor_le : ν ^ 2 * q ≤ 2 ^ (2 * ((4 * ℓ + 1) * g)) := by
    grw [show ν = _ ^ _ from rfl, hq.2, small.den_mem.2, ← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by lia)
  rw [← h.integrallyDominatesUpToDenominator_iff fun o ↦ eq o (j o)]
  refine .of_pow two_pos
    ⟨_, by simp [ν, hq.1.ne', small.den_mem.1.ne'], .natCast factor_le, fun o ↦ ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul] using square o

end IsChartOfLevel

end HermitianDatum

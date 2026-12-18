import Lib.Automorphic.BailyBorel.EtaleLocus
import Lib.CommAlg.Localization.UnitIn
import Lib.Complex.RiemannDomain.Meromorphic
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.Automorphic.Holomorphic.Slash

/-!
# Meromorphic functions on a hermitian domain

This file sets up differential calculus in the field `D.Meromorphic` of quotients of holomorphic
functions on the hermitian symmetric domain of `D`. The domain lies in the real Lie algebra
`𝔤_ℝ = ℝⁿ`, and `c` is a global (Harish-Chandra) chart of it. A function is *regular* at `y` if it
is a quotient whose denominator is nonzero at `y`. The chart gives the partial derivatives
`∂_p` (`Chart.del`). Their combinations include the derivatives `∂/∂t_i` in any meromorphic
coordinates `t`.

The matrix `(∂u_l/∂t_i)` is the Jacobian matrix of `u` in the chart times the inverse of that of `t`
(`Chart.jacobian_partialDerivWrt`). This gives the chain rule for a change of coordinates
(`Chart.jacobian_mul`), and the `∂/∂t_i` commute (`Chart.isCommuting_partialDerivWrt`). The chain
rule under an automorphism `g` of the domain (`Chart.jacobian_compAut`) is checked on holomorphic
functions and extends by the quotient rule. It shows that `(∂x/∂t_i) ∘ g` is the derivative of
`x ∘ g` in the coordinates `t ∘ g` (`Chart.compAut_partialDerivWrt`). `Meromorphic.Modular` and
`Lib.Automorphic.Jet` build on this.
-/

open Matrix Filter RiemannDomain.Meromorphic Topology
open Derivation (jacobian)

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {f f' : (Fin n → ℝ) → ℂ}

variable (D) in
/-- The field of meromorphic functions on the domain. -/
abbrev Meromorphic : Type := D.riemannDomain.Meromorphic

export RiemannDomain (toMeromorphic)

variable (D) in
/-- A function on `ℝⁿ` that is holomorphic on the domain, as a meromorphic function. The result is
zero if `f` is not holomorphic. -/
def meromorphicOfFun (f : (Fin n → ℝ) → ℂ) : D.Meromorphic := toMeromorphic (D.toHolomorphic f)

variable {x x' : D.Meromorphic} {y : Fin n → ℝ} {g g' : Matrix (Fin n) (Fin n) ℝ}

/-- If `f` agrees on the domain with an element `F` of the ring of holomorphic functions, then
`meromorphicOfFun f` is the image of `F`. -/
theorem meromorphicOfFun_eq {F : D.holomorphic} (eq : ∀ y : D.domain, F.1 y = f y) :
    D.meromorphicOfFun f = toMeromorphic F :=
  congrArg _ (toHolomorphic_eq_of_forall_apply_eq eq)

/-- Functions that agree on the domain give the same meromorphic function. -/
theorem meromorphicOfFun_congr (eq : Set.EqOn f f' D.domain) :
    D.meromorphicOfFun f = D.meromorphicOfFun f' := by
  have same : D.restrict f = D.restrict f' := funext fun y => eq y.2
  unfold meromorphicOfFun toHolomorphic
  rw [same]

/-! ### The action of the automorphisms -/

namespace Meromorphic

variable {y : D.domain}

/-- Composition with an automorphism of the domain permutes the holomorphic functions. -/
theorem _root_.HermitianDatum.IsRealAut.pullback_bijective (hg : D.IsRealAut g) :
    Function.Bijective hg.pullback := by
  refine Function.bijective_iff_has_inverse.2 ⟨hg.inv.pullback, fun F => ?_, fun F => ?_⟩ <;>
    ext <;> simp [pullback_apply, hg.mul_inv_cancel, hg.inv_mul_cancel]

open Classical in
variable (D) in
/-- The field automorphism `x ↦ x ∘ g`, for an automorphism `g` of `𝔤_ℝ` that preserves the domain.
It is the identity for other matrices `g`. -/
def compAut (g : Matrix (Fin n) (Fin n) ℝ) : D.Meromorphic ≃ₐ[ℂ] D.Meromorphic :=
  if hg : D.IsRealAut g then
    IsFractionRing.algEquivOfAlgEquiv (.ofBijective _ hg.pullback_bijective)
  else .refl

theorem compAut_toMeromorphic (hg : D.IsRealAut g) (F : D.holomorphic) :
    compAut D g (toMeromorphic F) = toMeromorphic (hg.pullback F) := by
  simp [compAut, hg]

/-- `x ∘ g` is regular at `y` if and only if `x` is regular at `g y`. -/
theorem compAut_mem_regularAt_iff (hg : D.IsRealAut g) :
    compAut D g x ∈ D.riemannDomain.regularAt y ↔
      x ∈ D.riemannDomain.regularAt (hg.onDomain y) := by
  rw [mem_regularAt, mem_regularAt, hg.pullback_bijective.2.exists₂]
  simp only [← compAut_toMeromorphic hg, ← map_div₀, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- The value of `x ∘ g` at `y` is the value of `x` at `g y`, whether or not `x` is regular
there. -/
theorem value_compAut (hg : D.IsRealAut g) :
    (compAut D g x).value y = x.value (hg.onDomain y) := by
  by_cases regular : x ∈ D.riemannDomain.regularAt (hg.onDomain y)
  · -- Both values are `P (g y) / Q (g y)`.
    obtain ⟨P, Q, ne, rfl⟩ := mem_regularAt.1 regular
    rw [value_div ne, map_div₀, compAut_toMeromorphic hg, compAut_toMeromorphic hg]
    exact value_div (Q := hg.pullback Q) ne
  · rw [value_of_notMem regular, value_of_notMem (mt (compAut_mem_regularAt_iff hg).1 regular)]

theorem compAut_one : compAut D 1 = .refl :=
  AlgEquiv.ext fun _ ↦ ext_value fun _ ↦ by simp [value_compAut isRealAut_one]

/-- Composition is a right action: `x ∘ (g g') = (x ∘ g) ∘ g'`. -/
theorem compAut_mul (hg : D.IsRealAut g) (hg' : D.IsRealAut g') :
    ⇑(compAut D (g * g')) = compAut D g' ∘ compAut D g :=
  funext fun _ ↦ ext_value fun y ↦ by simp [value_compAut, hg, hg', hg.mul hg']

end Meromorphic

/-! ### Partial derivatives -/

namespace Chart

open HermitianDatum.Meromorphic

variable (c : D.Chart) {y : D.domain}

/-- The partial derivative `∂_p` along the `p`-th coordinate of the chart, extended from the
holomorphic functions to a derivation of the field of meromorphic functions. -/
def del (p : Fin D.dim) : Derivation ℂ D.Meromorphic D.Meromorphic :=
  (exists_derivation (c.derivation p)).choose

/-- On the ring of holomorphic functions `del` is the partial derivative of that ring. -/
theorem del_toMeromorphic (p : Fin D.dim) (F : D.holomorphic) :
    c.del p (toMeromorphic F) = toMeromorphic (c.derivation p F) :=
  (exists_derivation (c.derivation p)).choose_spec F

/-- The partial derivatives of a function regular at `y` are regular at `y`. -/
theorem del_mem_regularAt (p : Fin D.dim) (hx : x ∈ D.riemannDomain.regularAt y) :
    c.del p x ∈ D.riemannDomain.regularAt y := by
  obtain ⟨P, Q, hQ, rfl⟩ := mem_regularAt.1 hx
  have quotient_rule : c.del p (toMeromorphic P / toMeromorphic Q) =
      toMeromorphic (Q * c.derivation p P - P * c.derivation p Q) / toMeromorphic (Q ^ 2) := by
    simp [Derivation.leibniz_div, del_toMeromorphic, inv_mul_eq_div]
  exact quotient_rule ▸ div_mem_regularAt (Q := Q ^ 2) (pow_ne_zero 2 hQ)

/-! ### Derivatives along other coordinates -/

variable (t : Fin D.dim → D.Meromorphic)

/-- The derivation `∂/∂t_i` for meromorphic coordinates `t`, that is, functions whose Jacobian
determinant is not identically zero. It is the combination of the `∂_p` whose coefficients are the
`i`-th column of the inverse Jacobian matrix. -/
def partialDerivWrt (i : Fin D.dim) : Derivation ℂ D.Meromorphic D.Meromorphic :=
  ∑ p, (jacobian c.del t)⁻¹ p i • c.del p

/-- The meromorphic functions `t_i` are local holomorphic coordinates at `y`. -/
structure IsCoordAt (y : D.domain) : Prop where
  /-- Each `t_i` is regular at `y`. -/
  mem : ∀ i, t i ∈ D.riemannDomain.regularAt y
  /-- The Jacobian determinant has neither a zero nor a pole at `y`. -/
  isUnitIn_det : IsUnitIn (D.riemannDomain.regularAt y) (jacobian c.del t).det

variable {c t} {t' : Fin D.dim → D.Meromorphic} {ι : Type} (u : ι → D.Meromorphic)
  (ht : (jacobian c.del t).det ≠ 0)

/-- The matrix `(∂u_l/∂t_i)` is the Jacobian matrix of `u` in the chart times the inverse of that
of `t`. The chain rules below follow by cancelling Jacobian matrices. -/
theorem jacobian_partialDerivWrt :
    jacobian (c.partialDerivWrt t) u = jacobian c.del u * (jacobian c.del t)⁻¹ := by
  ext
  simp [partialDerivWrt, Matrix.mul_apply, mul_comm]

section

include ht

/-- The Jacobian matrix of `t` in the coordinates `t` is the identity. -/
theorem jacobian_self : jacobian (c.partialDerivWrt t) t = 1 := by
  rw [jacobian_partialDerivWrt, mul_nonsing_inv _ ht.isUnit]

/-- `∂t_j/∂t_i` is the Kronecker symbol. -/
theorem partialDerivWrt_coord_eq_ite (i j : Fin D.dim) :
    c.partialDerivWrt t i (t j) = if i = j then 1 else 0 := by
  simpa [Matrix.one_apply, eq_comm] using congrFun₂ (jacobian_self ht) j i

/-- **The chain rule**: the Jacobian matrix of `u` in the chart is `(∂u_l/∂t_i)` times the Jacobian
matrix of `t` in the chart. -/
theorem jacobian_del_eq_mul :
    jacobian c.del u = jacobian (c.partialDerivWrt t) u * jacobian c.del t := by
  rw [jacobian_partialDerivWrt, nonsing_inv_mul_cancel_right _ _ ht.isUnit]

/-- **The chain rule** for two systems of coordinates:
`(∂u_l/∂t_i) (∂t_i/∂t'_j) = (∂u_l/∂t'_j)`. -/
theorem jacobian_mul : jacobian (c.partialDerivWrt t) u * jacobian (c.partialDerivWrt t') t =
    jacobian (c.partialDerivWrt t') u := by
  rw [jacobian_partialDerivWrt t, ← Matrix.mul_assoc, ← jacobian_del_eq_mul u ht,
    jacobian_partialDerivWrt]

/-- **The inverse function rule**: `(∂t'_i/∂t_j)` and `(∂t_i/∂t'_j)` are inverse matrices. -/
theorem inv_jacobian_partialDerivWrt (ht' : (jacobian c.del t').det ≠ 0) :
    (jacobian (c.partialDerivWrt t) t')⁻¹ = jacobian (c.partialDerivWrt t') t :=
  inv_eq_left_inv ((jacobian_mul t ht').trans (jacobian_self ht))

/-- The chain rule for one function: `∂x/∂t'_j = ∑ (∂x/∂t_i) (∂t_i/∂t'_j)`. -/
theorem partialDerivWrt_eq_sum (j x) : c.partialDerivWrt t' j x =
    ∑ i, c.partialDerivWrt t i x * c.partialDerivWrt t' j (t i) :=
  congrFun₂ (jacobian_mul ![x] ht).symm 0 j

/-- **The derivations `∂/∂t_i` in meromorphic coordinates commute.** -/
theorem isCommuting_partialDerivWrt : Derivation.IsCommuting (c.partialDerivWrt t) := by
  -- On holomorphic functions the `∂_p` commute, so the commutator is a combination `∑ w_q ∂_q`.
  intro i j x
  have field (i) : c.partialDerivWrt t i ∈
      Derivation.lifts c.derivation (IsScalarTower.toAlgHom ℂ _ D.Meromorphic) :=
    ⟨((jacobian c.del t)⁻¹ · i), by simp [partialDerivWrt, del_toMeromorphic]⟩
  let δ := ⁅c.partialDerivWrt t i, c.partialDerivWrt t j⁆
  obtain ⟨w, holomorphic⟩ : ∃ w : _ → D.Meromorphic, ∀ F,
      δ (toMeromorphic F) = ∑ q, w q * toMeromorphic (c.derivation q F) :=
    Derivation.lie_mem_lifts c.isCommuting_derivation (field i) (field j)
  -- By the quotient rule this holds for all meromorphic functions.
  have commutator (x) : δ x = (∑ q, w q • c.del q) x := by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective D.holomorphic x
    simp only [Derivation.leibniz_div]
    simp [holomorphic, del_toMeromorphic]
  -- The commutator kills the coordinates, so `J w = 0` for the Jacobian matrix `J`, and `w = 0`.
  simp only [δ, Derivation.commutator_apply] at commutator
  have kills : jacobian c.del t *ᵥ w = 0 := funext fun l ↦ by
    simpa [partialDerivWrt_coord_eq_ite ht, apply_ite, mul_comm (w _)]
      using! (commutator (t l)).symm
  simpa [eq_zero_of_mulVec_eq_zero ht kills, sub_eq_zero] using commutator x

end

/-! ### The chain rule for automorphisms -/

variable {u} (hg : D.IsRealAut g)
include hg

/-- **The chain rule for an automorphism**: the Jacobian matrix of `u ∘ g` is that of `u`, composed
with `g`, times that of `g`. -/
theorem jacobian_compAut : jacobian c.del (compAut D g ∘ u) =
    (jacobian c.del u).map (compAut D g) * (c.autJacobian hg).map toMeromorphic := by
  ext l q
  -- The chain rule holds for holomorphic functions.
  have chain (F) : c.del q (compAut D g (toMeromorphic F)) =
      ∑ p, compAut D g (c.del p (toMeromorphic F)) * toMeromorphic (c.autJacobian hg p q) := by
    simpa [compAut_toMeromorphic hg, del_toMeromorphic] using!
      congrArg toMeromorphic (c.derivation_pullback _ c q F)
  -- Write `u_l = P / Q`. The quotient rule on both sides reduces the claim to `P` and `Q`.
  obtain ⟨P, Q, -, eq⟩ := IsFractionRing.div_surjective D.holomorphic (u l)
  simp [← eq, Derivation.leibniz_div, chain, Matrix.mul_apply, Finset.mul_sum, mul_sub, sub_mul,
    mul_assoc]

variable (c) in
theorem isUnit_det_map_autJacobian : IsUnit ((c.autJacobian hg).map toMeromorphic).det := by
  simpa only [RingHom.map_det] using!
    (c.isUnit_det_autJacobian hg).map D.riemannDomain.toMeromorphic

/-- If `t` has nonzero Jacobian determinant, so has `t ∘ g` for an automorphism `g`. -/
theorem det_jacobian_compAut_ne_zero (ht : (jacobian c.del t).det ≠ 0) :
    (jacobian c.del (compAut D g ∘ t)).det ≠ 0 := by
  rw [jacobian_compAut hg, det_mul, ← AlgEquiv.mapMatrix_apply, ← AlgEquiv.map_det]
  exact mul_ne_zero (by simpa) (c.isUnit_det_map_autJacobian hg).ne_zero

/-- Composition with `g` takes `∂x/∂t_i` to the `i`-th derivative of `x ∘ g` in the coordinates
`t ∘ g`. -/
theorem compAut_partialDerivWrt (i : Fin D.dim) (x : D.Meromorphic) :
    compAut D g (c.partialDerivWrt t i x) =
      c.partialDerivWrt (compAut D g ∘ t) i (compAut D g x) := by
  -- Let `X`, `T`, `A` be the Jacobian matrices of `x`, `t`, `g`. Composing with `g` multiplies
  -- `X ∘ g` and `T ∘ g` by `A`, which cancels in the quotient.
  let X := (jacobian c.del ![x]).map (compAut D g)
  let T := (jacobian c.del t).map (compAut D g)
  let A := (c.autJacobian hg).map toMeromorphic
  have inverse : (jacobian c.del t)⁻¹.map (compAut D g) = T⁻¹ :=
    map_nonsing_inv (compAut D g : D.Meromorphic →+* D.Meromorphic) _
  have row := calc (jacobian (c.partialDerivWrt t) ![x]).map (compAut D g)
    _ = X * T⁻¹ := by rw [jacobian_partialDerivWrt, Matrix.map_mul, inverse]
    _ = X * A * (T * A)⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc,
        mul_nonsing_inv_cancel_left _ _ (c.isUnit_det_map_autJacobian hg)]
    _ = jacobian (c.partialDerivWrt (compAut D g ∘ t)) (compAut D g ∘ ![x]) := by
      rw [jacobian_partialDerivWrt, jacobian_compAut hg, jacobian_compAut hg]
  exact congrFun₂ row 0 i

end Chart

end HermitianDatum

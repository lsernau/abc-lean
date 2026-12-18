import Lib.Automorphic.Jet.Gradient

/-!
# The grading element of coordinates

This file computes brackets and second derivatives of the gradients of coordinates on a hermitian
symmetric domain. Let `𝔤` be its complex Lie algebra with Killing form `B`, let `τ_i` be meromorphic
coordinates (their Jacobian determinant is not zero), and `∂_k = ∂/∂τ_k`. The *gradient* `ξ_i` is
the meromorphic function with values in `𝔤` that corresponds to `dτ_i` under `B` (`Jet.Gradient`).
The *grading element* is `H = 2 ∑ ∂_i ξ_i`.

The span of `H` and the `ξ_i` over the meromorphic functions does not depend on `τ`
(`gradingFrame_mul`), and modulo the `ξ_i` their first derivatives transform like a tensor
(`jetMatrix_inr_eq`). The grading `ν` of the chart has `ad ν = ∑ ∂_j ν ∧ ξ_j`, where `a ∧ b` is the
map `v ↦ B(a, v) b - B(b, v) a`; the same formula follows for `u = ξ_i` and `u = H`
(`ad_gradingFrame`). Modulo the `ξ_i`, a trace identifies `-H` with `ν`. So `[H, ξ_i] = -ξ_i`
(`lie_gradingFrame_gradient`), and the `-∂_k H` are dual to the `ξ_i`. Differentiating expresses the
second derivatives of `u` through the `ξ_j`, the first derivatives and their Killing products
(`second_deriv_dotProduct`). Used in `Jet.InvariantForm` and `New.Shimura.SmallForms.JetProducts`.

Reference: Ochiai, Geometry associated with semisimple flat homogeneous spaces, 1970, §3; Kobayashi,
Nagano, On filtered Lie algebras and geometric structures I, 1964.
-/

open Matrix Kronecker JetIndex Cocharacter
open Derivation (jacobian)

noncomputable section

namespace HermitianDatum.Chart

open HermitianDatum.Meromorphic

variable {n : ℕ} {D : HermitianDatum n} (c : D.Chart) (τ τ' τ'' : Fin D.dim → D.Meromorphic)

/-- The Killing form. -/
local notation "B(" x ", " y ")" => x ⬝ᵥ LieLattice.killing (toLieLattice D) (Meromorphic D) *ᵥ y

/-- The product `B((a ∧ b) v, w)`, which is alternating in `a`, `b` and in `v`, `w`. -/
local notation "Λ(" a ", " b ", " v ", " w ")" => B(a, v) * B(b, w) - B(b, v) * B(a, w)

/-- The map `a ∧ b : v ↦ B(a, v) b - B(b, v) a`. -/
def killingWedge : LinearMap.BilinMap D.Meromorphic (Fin n → D.Meromorphic)
    (Matrix (Fin n) (Fin n) D.Meromorphic) :=
  letI tensor := (vecMulVecBilin _ _).compl₂ (D.killing _).mulVecLin
  tensor.flip - tensor

local infixl:70 " ⋏ " => killingWedge
local notation "ξ" => Matrix.col (gradient c τ)
local notation "∂" => partialDerivWrt c τ
local notation "∂'" => partialDerivWrt c τ'
local notation "ι" => Option (Fin (dim D))

/-- The matrix whose columns `u` are the gradients `ξ_i` of the coordinates `τ_i` and, at the index
`none`, the grading element `H = 2 ∑ ∂ξ_i/∂τ_i`, so called as `[H, ξ_i] = -ξ_i`. The formulas below
for `ad u` and for a change of coordinates apply to all its columns. -/
def gradingFrame : Matrix (Fin n) ι D.Meromorphic :=
  (of (withDivergence (fun k v ↦ ∂ k ∘ v) ξ))ᵀ

local notation "u" => Matrix.col (gradingFrame c τ)
/-- The first derivatives `∂_k H` and `∂_k ξ_i`. -/
local notation "Y" p:max => gradientJet c τ (Sum.inr p)

/-- The matrix that takes the components and twice the divergence of a vector field
(`withDivergence`) from the coordinates `τ` to `τ'`. Its row `j` lists those of `∂/∂τ_j` in `τ'`. It
also expresses `H` and the gradients of `τ'` in those of `τ` (`gradingFrame_mul`). -/
def frameChange : Matrix ι ι D.Meromorphic :=
  of (Option.elim' (Pi.single none 1) fun j ↦ withDivergence (∂' ·) ((jacobian ∂ τ').col j))

/-- The change of basis from `τ` to `τ'` in `T ⊗ F`, where `T` is the space of vector fields and `F`
is the span of `H` and the `ξ_i`. Its column `(k, o)` lists the coefficients of `∂/∂τ'_k ⊗ u'_o` in
the basis `∂/∂τ_i ⊗ u_p`; the `u_p` and `u'_o` are the columns of `gradingFrame` for `τ` and
`τ'`. -/
def tensorChange := jacobian ∂' τ ⊗ₖ c.frameChange τ τ'

variable {c τ τ'} {g : Matrix (Fin n) (Fin n) ℝ}

/-- A row of `gradingFrame` is the row of `gradient`, extended by twice its divergence. -/
theorem gradingFrame_apply (a o) :
    c.gradingFrame τ a o = withDivergence (∂ ·) (c.gradient τ a) o :=
  map_withDivergence (V := Fin n → D.Meromorphic) (W := D.Meromorphic)
    (Pi.evalAddMonoidHom (fun _ ↦ D.Meromorphic) a) (fun _ _ ↦ rfl) o

/-- The entries `Y (k, o)` of `gradientJet` are the first derivatives of the columns of
`gradingFrame`. -/
theorem gradientJet_inr (k o) : Y (k, o) = ∂ k ∘ u o := rfl

/-- For an automorphism `g` of the domain, the change of basis from `τ ∘ g` to `τ' ∘ g` is that from
`τ` to `τ'`, composed with `g`. -/
theorem tensorChange_compAut (hg : D.IsRealAut g) :
    c.tensorChange (compAut D g ∘ τ) (compAut D g ∘ τ') =
      (c.tensorChange τ τ').map (compAut D g) := by
  ext ⟨_, _ | _⟩ ⟨_, _ | _⟩ <;>
    simp [tensorChange, frameChange, withDivergence, compAut_partialDerivWrt hg, map_ofNat]

theorem killingWedge_mulVec (a b v : Fin n → D.Meromorphic) :
    (a ⋏ b) *ᵥ v = B(a, v) • b - B(b, v) • a := by
  simp [killingWedge, sub_mulVec, vecMulVec_mulVec, dotProduct_comm _ v, D.killing_comm v]

/-- The product rule for `a ∧ b`. -/
theorem map_killingWedge (δ : Derivation ℂ D.Meromorphic D.Meromorphic) (a b : Fin D.dim → _) :
    (∑ j, a j ⋏ b j).map δ = ∑ j, δ ∘ a j ⋏ b j + ∑ j, a j ⋏ δ ∘ b j := by
  ext
  simp [killingWedge, ← D.map_killing (algebraMap ℂ D.Meromorphic), ← δ.comp_map_algebraMap_mulVec,
    vecMulVec_apply, Matrix.sum_apply, Finset.sum_add_distrib, mul_comm]
  ring

/-! ### Change of coordinates -/

variable (hτ : (jacobian c.del τ).det ≠ 0) (hτ' : (jacobian c.del τ').det ≠ 0)

section

include hτ'

/-- List twice the divergence and the components of a vector field in the coordinates `τ`. The
matrix `frameChange` takes this list to the one for the same field in the coordinates `τ'`. -/
theorem withDivergence_vecMul (v) :
    withDivergence (∂ ·) v ᵥ* c.frameChange τ τ' =
      withDivergence (∂' ·) (jacobian ∂ τ' *ᵥ v) := by
  -- The components in `τ'` are `∑ (∂τ'_i/∂τ_j) v_j`. Their divergence is, by the product rule and
  -- the chain rule, that of `v` in `τ` plus `∑ v_j` times the divergence of `∂/∂τ_j` in `τ'`.
  have divergence := calc ∑ i, ∂' i (∑ j, ∂ j (τ' i) * v j)
    _ = ∑ j, ∑ i, (∂' i (v j) * ∂ j (τ' i) + v j * ∂' i (∂ j (τ' i))) := by
      rw [Finset.sum_comm]
      simp [mul_comm, add_comm]
    _ = ∑ j, ∂ j (v j) + ∑ j, v j * ∑ i, ∂' i (∂ j (τ' i)) := by
      simp only [Finset.sum_add_distrib, ← partialDerivWrt_eq_sum hτ', Finset.mul_sum]
  ext (_ | i)
  · calc (withDivergence (∂ ·) v ᵥ* c.frameChange τ τ') none
      _ = 2 • ∑ j, ∂ j (v j) + ∑ j, v j * 2 • ∑ i, ∂' i (∂ j (τ' i)) := by
        simp [vecMul, dotProduct, withDivergence, frameChange]
      _ = 2 • ∑ i, ∂' i (∑ j, ∂ j (τ' i) * v j) := by
        simp only [divergence, smul_add, mul_smul_comm, Finset.sum_nsmul]
  · -- The component `i` is `∑ (∂τ'_i/∂τ_j) v_j` on both sides.
    simp [vecMul, mulVec, dotProduct, withDivergence, frameChange, mul_comm]

variable {τ''} in
/-- The changes of basis compose. -/
theorem tensorChange_mul (hτ'' : (jacobian c.del τ'').det ≠ 0) :
    c.tensorChange τ τ' * c.tensorChange τ' τ'' = c.tensorChange τ τ'' := by
  simp only [tensorChange, ← mul_kronecker_mul, jacobian_mul _ hτ']
  congr 1
  ext (_ | j) o
  · simp [frameChange, Matrix.mul_apply]
  · rw [frameChange.eq_1 c τ τ'', ← jacobian_mul τ'' hτ']
    exact congrFun (withDivergence_vecMul hτ'' ((jacobian ∂ τ').col j)) o

include hτ

/-- The matrix `frameChange τ τ'` expresses the grading element and the gradients of `τ'` as
combinations of those of `τ`. -/
theorem gradingFrame_mul : c.gradingFrame τ * c.frameChange τ τ' = c.gradingFrame τ' := by
  ext a o
  simp only [Matrix.mul_apply, gradingFrame_apply]
  rw [gradient_eq_mul_transpose_jacobian hτ τ']
  exact congrFun ((withDivergence_vecMul hτ' _).trans (congrArg _ (vecMul_transpose ..).symm)) _

/-- **Modulo gradients the first derivatives change like a tensor.** Let `u_p`, `u'_o` be the
columns of `gradingFrame` for `τ`, `τ'`, so `u'_o = ∑ C_(p,o) u_p` with `C = frameChange τ τ'`. By
the product rule `∂u'_o/∂τ'_k` is `∑ (∂C_(j,o)/∂τ'_k) ξ_j` plus the combination of the `∂u_p/∂τ_i`
that is given by `tensorChange`. -/
theorem jetMatrix_inr_eq : c.jetMatrix τ' .inr =
    c.gradient τ * (of fun j p ↦ ∂' p.1 (c.frameChange τ τ' (some j) p.2)) +
      c.jetMatrix τ .inr * c.tensorChange τ τ' := by
  -- Differentiate `gradingFrame_mul`. The coefficients of `H` are constant.
  ext a ⟨k, o⟩
  have constant : ∂' k (c.frameChange τ τ' none o) = 0 := by
    cases o <;> simp [frameChange]
  have leibniz : ∂' k (c.gradingFrame τ' a o) =
      (c.gradingFrame τ * (c.frameChange τ τ').map (∂' k) +
        (c.gradingFrame τ).map (∂' k) * c.frameChange τ τ') a o := by
    rw [add_comm, ← Derivation.matrix_map_mul, gradingFrame_mul hτ hτ', map_apply]
  simpa [Matrix.mul_apply, constant, partialDerivWrt_eq_sum hτ k (c.gradingFrame τ _ _),
    Finset.sum_mul, mul_assoc, Fintype.sum_prod_type_right, jetMatrix,
    gradientJet_inr] using! leibniz

end

include hτ

/-- The change of basis from `τ` to `τ` is the identity. -/
theorem tensorChange_self : c.tensorChange τ τ = 1 := by
  rw [tensorChange, frameChange, jacobian_self hτ, ← one_kronecker_one]
  congr 1
  ext (_ | _) (_ | _) <;> simp [withDivergence, Matrix.one_apply, apply_ite, eq_comm]

/-! ### Brackets

Degrees refer to the grading `ν` of the chart (`Holomorphic.DualBasis`). The `ξ_i` have the degree
`1`, and the `∂_k ν`, which stand for the tangent vectors `∂_k`, have the degree `-1`. -/

local notation "ν" => grading c (coordFun c)
local notation "W" => Matrix.map (basis c) (algebraMap ℂ (Meromorphic D))

omit hτ in
/-- The `∂_k ν` are the columns of `W J⁻¹`, for the basis `W` of the chart and the Jacobian matrix
`J` of the coordinates. -/
theorem jacobian_grading : jacobian ∂ ν = W * (jacobian c.del τ)⁻¹ := by
  have chart : jacobian c.del ν = W := Matrix.ext (by simp [grading, mulVec, dotProduct])
  rw [jacobian_partialDerivWrt, chart]

/-- The `ξ_i` are dual to the `∂_k ν`. -/
theorem col_gradient_dotProduct_grading (i k) : B(ξ i, (∂ k ∘ ν)) = if i = k then 1 else 0 := by
  let J := jacobian c.del τ
  have dual := calc (c.gradient τ)ᵀ * (D.killing D.Meromorphic * jacobian ∂ ν)
    _ = J * ((c.plusBasis c.coordFun)ᵀ * D.killing D.Meromorphic * W) * J⁻¹ := by
      simp [J, gradient, jacobian_grading, Matrix.mul_assoc]
    _ = 1 := by rw [transpose_plusBasis_mul_killing_mul_basis, mul_one, mul_nonsing_inv _ hτ.isUnit]
  exact congrFun₂ dual i k

/-- **The bracket with the grading of the chart.** Let `ν = -i y₀ + z` be the sum of the Hodge
cocharacter of the base point and the Harish-Chandra coordinate (`Chart.grading`), and `ξ_k` the
gradients of the coordinates. Then `ad ν = ∑ ∂_k ν ∧ ξ_k`, where `a ∧ b` is the map
`v ↦ B(a, v) b - B(b, v) a` for the Killing form `B`. -/
theorem ad_grading : D.ad _ ν = ∑ k, ∂ k ∘ ν ⋏ ξ k := by
  -- The map `ad ν` is the projection onto the degree `1` minus that onto the degree `-1`. The dual
  -- bases `E`, `W` of the chart give both, and so do `ξ = E Jᵀ` and `∂ν = W J⁻¹`: the Jacobian
  -- matrix `J` cancels.
  let V := jacobian ∂ ν
  have cancel : V * (c.gradient τ)ᵀ = W * (c.plusBasis c.coordFun)ᵀ := by
    simp [V, gradient, jacobian_grading, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ hτ.isUnit]
  calc _ = D.hodgeProj (-ν) - D.hodgeProj ν := by
        simp [LieLattice.hodgeProj, mul_sub]
        module
    _ = (V * (c.gradient τ)ᵀ)ᵀ * D.killing _ - V * (c.gradient τ)ᵀ * D.killing _ := by
        simp [hodgeProj_neg_grading, hodgeProj_grading, cancel]
    _ = ∑ k, V.col k ⋏ ξ k := ext_iff_mulVec.2 fun v ↦ by
        -- A product `A Bᵀ K` maps `v` to `∑ B(b_k, v) a_k`, for the columns `a_k`, `b_k`.
        simp [sum_mulVec, sub_mulVec, killingWedge_mulVec, ← mulVec_mulVec, mulVec_eq_sum (_ᵀ *ᵥ _)]
        rfl

/-- **The bracket with a gradient.** The gradients `ξ_i` of the coordinates, the columns of
`gradient`, satisfy `ad ξ_i = ∑ ∂_l ξ_i ∧ ξ_l`, where `a ∧ b` is `v ↦ B(a, v) b - B(b, v) a`. -/
theorem ad_col_gradient (i) : D.ad _ (ξ i) = ∑ l, ∂ l ∘ ξ i ⋏ ξ l := by
  have expand (v) : ⁅ν, v⁆ = ∑ k, (B(∂ k ∘ ν, v) • ξ k - B(ξ k, v) • (∂ k ∘ ν)) := by
    simp [← D.ad_mulVec, ad_grading hτ, sum_mulVec, killingWedge_mulVec]
  -- As `[ν, ξ_i] = ξ_i` and gradients commute, `ad ξ_i = [ad ν, ad ξ_i] = ∑ [∂_l ν, ξ_i] ∧ ξ_l`.
  have mem (l) : ξ l ∈ tangent (-ν) := col_gradient_mem_tangent l
  have one : ⁅ν, ξ i⁆ = ξ i := Cocharacter.mem_tangent_neg_iff.1 (mem i)
  have commute (k l) : ⁅ξ k, ξ l⁆ = 0 :=
    (c.isShort_grading c.coordFun).neg.lie_eq_zero_of_mem_tangent (mem k) (mem l)
  have brackets : D.ad _ (ξ i) = ∑ l, ⁅∂ l ∘ ν, ξ i⁆ ⋏ ξ l := ext_iff_mulVec.2 fun v ↦ calc
    ⁅ξ i, v⁆ = ⁅ν, ⁅ξ i, v⁆⁆ - ⁅ξ i, ⁅ν, v⁆⁆ := by rw [← lie_lie, one]
    _ = ∑ l, B(⁅∂ l ∘ ν, ξ i⁆, v) • ξ l + ∑ l, B(ξ l, v) • ⁅ξ i, ∂ l ∘ ν⁆ := by
      simp [expand, lie_sum, commute, ← D.killing_assoc]
    _ = _ := by
      simp [sum_mulVec, killingWedge_mulVec, ← lie_skew (ξ i), ← sub_eq_add_neg, -lie_skew]
  -- Differentiate the formula for `ad ν` and apply it to `ξ_i`, which is dual to the `∂_k ν` and
  -- orthogonal to the `ξ_k` and `∂_l ξ_k`.
  let Γ (k l) := B(ξ i, (∂ l ∘ ∂ k ∘ ν))
  have derivative (l) := calc ⁅∂ l ∘ ν, ξ i⁆
    _ = (∑ k, ∂ l ∘ ∂ k ∘ ν ⋏ ξ k + ∑ k, ∂ k ∘ ν ⋏ ∂ l ∘ ξ k) *ᵥ ξ i := by
      rw [← map_killingWedge, ← ad_grading hτ, D.map_derivation_ad, D.ad_mulVec]
    _ = ∑ k, Γ k l • ξ k + ∂ l ∘ ξ i := by
      simp [Γ, add_mulVec, sum_mulVec, killingWedge_mulVec, D.killing_comm _ (ξ i),
        col_gradient_dotProduct_grading hτ, c.dotProduct_killing_eq_zero _ (mem i) (mem _),
        c.dotProduct_killing_comp_eq_zero _ _ (mem i) (mem _)]
  -- As second derivatives are symmetric, the two halves of the wedge in `∑ Γ k l • ξ_k ∧ ξ_l`
  -- agree.
  have symmetric (k l) : Γ k l = Γ l k := by
    simp [Γ, Function.comp_def, isCommuting_partialDerivWrt hτ k]
  have cancel : ∑ l, (∑ k, Γ k l • ξ k) ⋏ ξ l = 0 := by
    clear_value Γ
    simpa [killingWedge, smul_sub, sub_eq_zero] using
      Finset.sum_comm.trans (by simp only [symmetric])
  simp only [brackets, derivative, map_add, LinearMap.add_apply, Finset.sum_add_distrib, cancel,
    zero_add]

/-- The formula for `ad ξ_i` in the products with `v` and `w`, where
`Λ(a, b, v, w) = B(a, v) B(b, w) - B(b, v) B(a, w)`. -/
theorem col_gradient_dotProduct_lie (i v w) :
    B(ξ i, ⁅v, w⁆) = ∑ l, Λ(∂ l ∘ ξ i, ξ l, v, w) := by
  simp only [← D.killing_assoc]
  simp [← D.ad_mulVec, ad_col_gradient hτ, sum_mulVec, killingWedge_mulVec, sum_dotProduct]

/-- **The bracket with a gradient or the grading element.** For `u = ξ_i` or `u = H = 2 ∑ ∂_i ξ_i`
we have `ad u = ∑ ∂_j u ∧ ξ_j`, where `a ∧ b` is the map `v ↦ B(a, v) b - B(b, v) a`,
`B` is the Killing form and `Y (j, o) = ∂_j u`. -/
theorem ad_gradingFrame (o) : D.ad _ (u o) = ∑ j, Y (j, o) ⋏ ξ j := by
  obtain _ | i := o
  · -- Differentiate the relation for `ξ_i` along `τ_i` and sum. The `∂_j ξ_i ∧ ∂_i ξ_j` cancel.
    have derivative (j) : Y (j, none) = 2 • ∑ i, ∂ i ∘ ∂ j ∘ ξ i := by
      ext
      simp [gradientJet, withDivergence, isCommuting_partialDerivWrt hτ j, -nsmul_eq_mul]
    have cancel : ∑ i, ∑ j, ∂ j ∘ ξ i ⋏ ∂ i ∘ ξ j = 0 := by
      simpa [killingWedge, sub_eq_zero] using Finset.sum_comm
    -- Both sides are `2 ∑ ∂_i ∂_j ξ_i ∧ ξ_j`.
    change D.ad _ (2 • ∑ i, ∂ i ∘ ξ i) = _
    simp [derivative, two_smul, ← D.map_derivation_ad,
      ad_col_gradient hτ, map_killingWedge, Finset.sum_add_distrib, cancel]
    rw [Finset.sum_comm]
  · exact ad_col_gradient hτ i

/-- The vector `H = 2 ∑ ∂_i ξ_i` (the column `none` of `gradingFrame`) differs from `-ν` by a vector
of degree `1`, where `ν` is the grading of the chart: `H + ν` lies in the eigenspace of `ad ν` for
`1`, which is `tangent (-ν)`. So `H` acts like `-ν` on the gradients. -/
theorem gradingFrame_add_grading_mem_tangent : u none + ν ∈ tangent (-ν) := by
  -- Take the trace of `ad x` times the formula for `ad ν`.
  have trace (x a b) : (D.ad _ x * (a ⋏ b)).trace = -(2 • B(x, ⁅a, b⁆)) := calc
    _ = B(⁅x, b⁆, a) - B(⁅x, a⁆, b) := by simp [killingWedge, mul_sub, mul_vecMulVec, D.ad_mulVec]
    _ = -(2 • B(x, ⁅a, b⁆)) := by
      rw [D.killing_assoc, D.killing_assoc, ← lie_skew b, mulVec_neg, dotProduct_neg]
      ring
  have sum : ν = -(2 • ∑ k, ⁅∂ k ∘ ν, ξ k⁆) :=
    D.eq_of_forall_killing_eq (D.isKilling.isUnit_killing _) fun x ↦ by
      rw [D.dotProduct_killing_mulVec_eq_trace, ad_grading hτ]
      simp [Finset.mul_sum, trace, mulVec_neg, mulVec_sum, mulVec_smul, dotProduct_sum,
        Finset.smul_sum, -nsmul_eq_mul]
  -- Modulo degree `1` these brackets are the `∂_k ξ_k`.
  have eq : u none + ν = 2 • ∑ k, (∂ k ∘ ξ k - ⁅∂ k ∘ ν, ξ k⁆) := by
    rw [Finset.sum_sub_distrib, smul_sub, sub_eq_add_neg, ← sum]
    rfl
  rw [eq]
  exact nsmul_mem (sum_mem fun k _ ↦ c.comp_sub_lie_mem_tangent _ _ (col_gradient_mem_tangent k)) 2

/-- **The grading element grades**: `[H, ξ_i] = -ξ_i`. -/
theorem lie_gradingFrame_gradient (i) : ⁅u none, ξ i⁆ = -ξ i := by
  have same : tangent (u none) = tangent (-ν) := by
    simpa using (c.isShort_grading _).neg.tangent_add (gradingFrame_add_grading_mem_tangent hτ)
  exact Cocharacter.mem_tangent_iff.1 (same.ge (col_gradient_mem_tangent i))

/-- The Killing products of a gradient with the jets `ξ_l`, `∂_k ξ_l` and `∂_k H` (`gradientJet`),
where `H = 2 ∑ ∂_l ξ_l`: `B(ξ_i, ∂_k H) = -δ_ik`, and `ξ_i` is orthogonal to the other jets. The jet
`∂_i H` has the index `.inr (i, none)`. -/
theorem gradient_dotProduct_gradientJet (i j) :
    B(ξ i, c.gradientJet τ j) = if j = .inr (i, none) then -1 else 0 := by
  -- The `ξ_j` and `H + ν` have the degree `1`, so their derivatives are orthogonal to `ξ_i`.
  have mem (j) : ξ j ∈ tangent (-ν) := col_gradient_mem_tangent j
  have orthogonal {a} (ha : a ∈ tangent (-ν)) (k) : B(ξ i, (∂ k ∘ a)) = 0 :=
    c.dotProduct_killing_comp_eq_zero _ _ (mem i) ha
  obtain j | ⟨k, _ | j⟩ := j
  · exact c.dotProduct_killing_eq_zero _ (mem i) (mem j)
  · calc B(ξ i, (∂ k ∘ u none)) = B(ξ i, (∂ k ∘ (u none + ν))) - B(ξ i, (∂ k ∘ ν)) := by
          simp [mulVec_add]
      _ = _ := by
          rw [orthogonal (gradingFrame_add_grading_mem_tangent hτ),
            col_gradient_dotProduct_grading hτ]
          simp [neg_ite, eq_comm]
  · exact (orthogonal (mem j) k).trans (by simp)

/-- The second derivatives of a column `u` of `gradingFrame` are symmetric:
`∂_i ∂_j u = ∂_j ∂_i u`. -/
theorem partialDerivWrt_comp_comm (i j o) : ∂ i ∘ Y (j, o) = ∂ j ∘ Y (i, o) := by
  simp [gradientJet_inr, funext_iff, isCommuting_partialDerivWrt hτ i]

/-- **The bracket with a first derivative**: `ad ∂_k u = ∑ ∂_j ∂_k u ∧ ξ_j + ∂_j u ∧ ∂_k ξ_j`, the
derivative of the formula for `ad u`. It is stated in the products with `v` and `w`, where
`Λ(a, b, v, w) = B(a, v) B(b, w) - B(b, v) B(a, w)`. -/
theorem gradientJet_dotProduct_lie (k o v w) : B(Y (k, o), ⁅v, w⁆) =
    ∑ j, Λ(∂ j ∘ Y (k, o), ξ j, v, w) + ∑ j, Λ(Y (j, o), Y (k, some j), v, w) := by
  simpa [D.map_derivation_ad, map_killingWedge, partialDerivWrt_comp_comm hτ k, add_mulVec,
    sum_mulVec, D.ad_mulVec, killingWedge_mulVec, sum_dotProduct,
    ← gradientJet_inr, D.killing_assoc]
    using! congr(B($(ad_gradingFrame hτ o).map (∂ k) *ᵥ v, w))

/-- **The first derivatives and their products determine the second derivatives**, as in the
equation of a flat connection. Let `u` be the column `o` of `gradingFrame`, `Y (k, o) = ∂_k u`, and
`e = 2` if `u` is the grading element `H` (the column `none`), `e = 1` if `u` is one of the
gradients `ξ_j`. Then `e ∂_k ∂_l u` is the sum over `j` of
`(∂_k ξ_j ∧ ∂_j u)(∂_l H) + (∂_l ξ_j ∧ ∂_j H)(∂_k u) - ∂_j B(∂_k u, ∂_l H) ξ_j`. It is stated after
pairing with `w` under the Killing form `B`, where `Λ(a, b, v, w) = B((a ∧ b) v, w)`. -/
theorem second_deriv_dotProduct (k l o w) : B(∂ k ∘ Y (l, o), w) =
    (∑ j, (Λ(Y (k, some j), Y (j, o), Y (l, none), w) + Λ(Y (l, some j), Y (j, none), Y (k, o), w)
      - ∂ j B(Y (k, o), Y (l, none)) * B(ξ j, w))) / if o = none then 2 else 1 := by
  -- Expand `[∂_k u, ∂_l H] + [∂_l H, ∂_k u] = 0` by `gradientJet_dotProduct_lie`.
  have skew : ∑ j, Λ(∂ j ∘ Y (k, o), ξ j, Y (l, none), w) +
      ∑ j, Λ(Y (j, o), Y (k, some j), Y (l, none), w) +
      (∑ j, Λ(∂ j ∘ Y (l, none), ξ j, Y (k, o), w) +
        ∑ j, Λ(Y (j, none), Y (l, some j), Y (k, o), w)) = 0 := by
    simp only [← gradientJet_dotProduct_lie hτ, ← D.killing_assoc]
    rw [← lie_skew, neg_dotProduct, neg_add_cancel]
  -- In the first and third sum the duality of the `ξ_j` and the `-∂_l H` picks out `e ∂_k ∂_l u`.
  have dual : ∑ j, B(ξ j, Y (l, none)) * B(∂ j ∘ Y (k, o), w) +
      ∑ j, B(ξ j, Y (k, o)) * B(∂ j ∘ Y (l, none), w) =
        -(B(∂ k ∘ Y (l, o), w) * if o = none then 2 else 1) := by
    cases o <;> simp [gradient_dotProduct_gradientJet hτ, partialDerivWrt_comp_comm hτ l k, mul_two]
  -- The factors of `B(ξ_j, w)` add up to a derivative, by the product rule.
  have leibniz : ∑ j, ∂ j B(Y (k, o), Y (l, none)) * B(ξ j, w) =
      ∑ j, B(∂ j ∘ Y (k, o), Y (l, none)) * B(ξ j, w) +
        ∑ j, B(∂ j ∘ Y (l, none), Y (k, o)) * B(ξ j, w) := by
    simp only [Derivation.leibniz_dotProduct_killing, D.killing_comm (Y (k, o)) (_ ∘ _), add_mul,
      Finset.sum_add_distrib]
  -- Now `skew` is the claim times `e`, with the terms of `dual` and `leibniz` not yet collected.
  rw [eq_div_iff (by cases o <;> simp)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at skew ⊢
  linear_combination skew + dual + leibniz

end HermitianDatum.Chart

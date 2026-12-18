import Lib.Analysis.Calculus.Matrix
import Lib.Complex.Plurisubharmonic.Basic
import Lib.LinearAlgebra.BlockMatrix.DirectSum
import Lib.LinearAlgebra.PositiveForm.Comparable

/-!
# Hodge metrics

This file isolates the differential equation of the metric of a polarised variation of Hodge
structure, written in a flat frame, and derives its curvature property. On a complex normed space
`E`, a Hodge metric (`IsHodgeMetricAt`) is a real analytic family `H` of positive definite real
matrices with `dH(w) = H dK(i w)`, where `K` is skew for `H` and `|K v|² ≤ k |v|²` for all `v`. In a
variation, `K` is twice the infinitesimal Weil operator: it acts on `H^{p,q}` by `i (p - q)`, and
the Weil operator is `exp (π K / 2)`. Direct sums, duals and tensor products of Hodge metrics are
Hodge metrics.

Let `N = vᵀ H v` be the squared length of a constant vector `v ≠ 0`. The second derivatives of `K`
cancel in the Levi form of `N`, which is a sum of two squares (`leviFormDiag_normSq_eq_sum_sq`). By
the Cauchy–Schwarz inequality `N ^ (-ε)` is then plurisuperharmonic for `0 ≤ ε ≤ 1 / k`
(`leviFormDiag_rpow_nonpos`). This is the input to the theorem of the fixed part and to its
version with bounds on a disc (`FixedPart` and `NearlyHodge` in this folder).

Reference: Sabbah, Schnell, Degenerating complex variations of Hodge structure, 2022, §53; cf.
Schmid, Variation of Hodge structure, 1973, Lemma 7.19.
-/

open Matrix Filter Topology Complex SeveralVariables
open scoped Matrix.Norms.Operator Kronecker

noncomputable section

variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [Fintype κ] {z : E}

/-- `H` is a Hodge metric at `z`, with operator `K` and bound `k`: it is positive definite near `z`
and satisfies `dH(w) = H dK(i w)` at `z`, where `K` is skew and bounded for `H`. The model is the
Hodge metric of a polarised variation in a flat frame, with `K` twice the infinitesimal Weil
operator; the simplest example is a constant `H` with `K = 0`. -/
structure IsHodgeMetricAt (k : ℕ) (K H : E → Matrix ι ι ℝ) (z : E) : Prop where
  /-- The operator `K` is real analytic at `z`. -/
  analyticAt_K : AnalyticAt ℝ K z
  /-- The metric `H` is real analytic at `z`. -/
  analyticAt_H : AnalyticAt ℝ H z
  /-- The metric is symmetric and positive definite near `z`. -/
  posDef : ∀ᶠ y in 𝓝 z, (H y).PosDef
  /-- The differential equation `dH(w) = H dK(i w)` holds at `z`. -/
  fderiv_eq : ∀ w, fderiv ℝ H z w = H z * fderiv ℝ K z (I • w)
  /-- The operator `K z` is skew-adjoint for `H z`. -/
  skew : (K z)ᵀ * H z = -(H z * K z)
  /-- `|K v|² ≤ k |v|²` for all `v`, in the metric `H z`. -/
  bounded : ((k : ℝ) • H z - (K z)ᵀ * H z * K z).PosSemidef

namespace IsHodgeMetricAt

variable {k k' : ℕ} {K H : E → Matrix ι ι ℝ} {K' H' : E → Matrix κ κ ℝ}

/-- A constant positive definite form is a Hodge metric. -/
theorem const {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    IsHodgeMetricAt k (fun _ => 0) (fun _ => H) z :=
  ⟨analyticAt_const, analyticAt_const, .of_forall fun _ => hH, by simp, by simp,
    by simpa using hH.posSemidef.smul k.cast_nonneg⟩

section

variable (h : IsHodgeMetricAt k K H z)
include h

/-- The bound `k` of a Hodge metric may be increased. -/
theorem mono (le : k ≤ k') : IsHodgeMetricAt k' K H z := by
  obtain ⟨l, rfl⟩ := exists_add_of_le le
  refine { h with bounded := ?_ }
  simpa [add_smul, add_sub_right_comm] using
    h.bounded.add (h.posDef.self_of_nhds.posSemidef.smul l.cast_nonneg)

/-- The directional derivatives of `K` are self-adjoint for the metric `H`. -/
theorem transpose_fderiv_mul (w : E) : (fderiv ℝ K z w)ᵀ * H z = H z * fderiv ℝ K z w := by
  have symm : (fun y => (H y)ᵀ) =ᶠ[𝓝 z] H := h.posDef.mono fun _ pos => pos.isHermitian
  have deriv := fderiv_transpose h.analyticAt_H (-I • w)
  rw [symm.fderiv_eq, h.fderiv_eq, transpose_mul, symm.eq_of_nhds] at deriv
  simpa [smul_smul] using deriv.symm

/-! ### Sums, tensor products and duals -/

/-- The direct sum of two Hodge metrics with bound `k` is a Hodge metric with bound `k`. -/
protected theorem fromBlocks (h' : IsHodgeMetricAt k K' H' z) :
    IsHodgeMetricAt k (fun y => fromBlocks (K y) 0 0 (K' y))
      (fun y => fromBlocks (H y) 0 0 (H' y)) z := by
  classical
  -- The linear map `L (A, A') = fromBlocks A 0 0 A'` commutes with derivatives.
  let L := (directSum (R := ℝ) (.refl (ι ⊕ κ))).toLinearMap
  have deriv {M : E → Matrix ι ι ℝ} {N : E → Matrix κ κ ℝ} (hM : AnalyticAt ℝ M z)
      (hN : AnalyticAt ℝ N z) (w : E) : fderiv ℝ (fun y => fromBlocks (M y) 0 0 (N y)) z w =
        fromBlocks (fderiv ℝ M z w) 0 0 (fderiv ℝ N z w) :=
    (L.fderiv_comp_apply (hM.prod hN) w).trans
      congr(L ($(hM.differentiableAt.fderiv_prodMk hN.differentiableAt) w))
  obtain ⟨⟨hK, hH, pos, dH, skew, bounded⟩, hK', hH', pos', dH', skew', bounded'⟩ := And.intro h h'
  refine ⟨L.analyticAt_comp (hK.prod hK'), L.analyticAt_comp (hH.prod hH'),
    (pos.and pos').mono fun _ => .elim .fromBlocks_zero, ?fderiv_eq, ?skew, ?bounded⟩
  -- The equations hold block by block.
  case fderiv_eq => simp [deriv hH hH', deriv hK hK', dH, dH', fromBlocks_multiply]
  case skew => simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, skew, skew']
  case bounded =>
    convert bounded.fromBlocks_zero bounded'
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul,
      fromBlocks_neg, fromBlocks_add,
      sub_eq_add_neg]

/-- The tensor product of two Hodge metrics with bound `k` is a Hodge metric with operator
`K ⊗ 1 + 1 ⊗ K'` and bound `4 k`. -/
protected theorem kronecker [DecidableEq ι] [DecidableEq κ] (h' : IsHodgeMetricAt k K' H' z) :
    IsHodgeMetricAt (4 * k) (fun y => K y ⊗ₖ (1 : Matrix κ κ ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ K' y)
      (fun y => H y ⊗ₖ H' y) z := by
  -- With `A = dK(i w)` and `A' = dK'(i w)` we have
  -- `d(H ⊗ H') = HA ⊗ H' + H ⊗ H'A' = (H ⊗ H') (A ⊗ 1 + 1 ⊗ A')`.
  obtain ⟨⟨hK, hH, pos, dH, skew, bounded⟩, hK', hH', pos', dH', skew', bounded'⟩ := And.intro h h'
  refine ⟨(hK.matrix_kronecker analyticAt_const).add (analyticAt_const.matrix_kronecker hK'),
    hH.matrix_kronecker hH', (pos.and pos').mono fun _ => .elim .kronecker,
    ?fderiv_eq, ?skew, ?bounded⟩
  case fderiv_eq =>
    simp (disch := fun_prop) only [fderiv_matrix_add, fderiv_kronecker]
    simp [dH, dH', mul_add, ← mul_kronecker_mul]
  case skew =>
    simp [← kroneckerMap_transpose, add_mul, mul_add, ← mul_kronecker_mul, skew, skew', ← ext_iff,
      add_comm]
  case bounded =>
    -- Use the law `|a + b|² + |a - b|² = 2 |a|² + 2 |b|²` for `a = K ⊗ 1` and `b = 1 ⊗ K'`.
    replace pos := pos.self_of_nhds.posSemidef
    replace pos' := pos'.self_of_nhds.posSemidef
    have difference := (pos.kronecker pos').conjTranspose_mul_mul_same
      (K z ⊗ₖ (1 : Matrix κ κ ℝ) - (1 : Matrix ι ι ℝ) ⊗ₖ K' z)
    have sum := (bounded.kronecker pos').add (pos.kronecker bounded')
    convert (sum.add sum).add difference using 1
    ext
    simp [← kroneckerMap_transpose, add_mul, mul_add, sub_mul, mul_sub, ← mul_kronecker_mul]
    ring

/-- The dual `H⁻¹` of a Hodge metric is a Hodge metric with operator `-Kᵀ` and the same bound. -/
protected theorem inv [DecidableEq ι] :
    IsHodgeMetricAt k (fun y => -(K y)ᵀ) (fun y => (H y)⁻¹) z := by
  -- With `A = dK(i w)` we have `d(H⁻¹) = -H⁻¹ (H A) H⁻¹ = H⁻¹ (-Aᵀ)`.
  have pos := h.posDef.self_of_nhds
  have := pos.isUnit.invertible
  have skew : (H z)⁻¹ * (K z)ᵀ = -(K z * (H z)⁻¹) := by
    simpa [mul_assoc] using congr((H z)⁻¹ * $h.skew * (H z)⁻¹)
  have dK (w) : fderiv ℝ (fun y => -(K y)ᵀ) z w = -(fderiv ℝ K z w)ᵀ :=
    (-(transposeLinearEquiv ι ι ℝ ℝ).toLinearMap).fderiv_comp_apply h.analyticAt_K w
  have dual : ((H z)⁻¹ᵀ * ((k : ℝ) • H z - (K z)ᵀ * H z * K z) * (H z)⁻¹).PosSemidef :=
    h.bounded.conjTranspose_mul_mul_same _
  refine ⟨h.analyticAt_K.matrix_transpose.neg, h.analyticAt_H.matrix_inv pos.isUnit,
    h.posDef.mono fun _ => .inv, fun w => ?_, by simp [skew], ?_⟩
  · rw [fderiv_matrix_inv h.analyticAt_H pos.isUnit, h.fderiv_eq, ← h.transpose_fderiv_mul, dK]
    simp [mul_assoc]
  · simpa [pos.inv.isHermitian.isSymm.eq, h.skew, mul_add, add_mul, mul_assoc, skew] using dual

/-- A constant change of basis `A`, with inverse `A'`, turns a Hodge metric `H` into the Hodge
metric `Aᵀ H A`, with operator `A' K A` and the same bound. -/
theorem changeBasis [DecidableEq ι] {A : Matrix ι κ ℝ} {A' : Matrix κ ι ℝ}
    (right : A * A' = 1) (basis : Function.Injective A.mulVec) :
    IsHodgeMetricAt k (fun y => A' * K y * A) (fun y => Aᵀ * H y * A) z := by
  have cancel (X : Matrix ι κ ℝ) : A * (A' * X) = X ∧ A'ᵀ * (Aᵀ * X) = X := by
    simp [← Matrix.mul_assoc, ← transpose_mul, right]
  obtain ⟨hK, hH, pos, dH, skew, bounded⟩ := h
  refine ⟨by fun_prop, by fun_prop, pos.mono fun _ pos => pos.conjTranspose_mul_mul_same basis,
    ?fderiv_eq, ?skew, ?bounded⟩
  -- Multiply each equation by `Aᵀ` and `A`.
  case fderiv_eq =>
    simp (disch := fun_prop) only [fderiv_matrix_mul]
    simp [dH, Matrix.mul_assoc, cancel]
  case skew => simpa [Matrix.mul_assoc, cancel] using congr(Aᵀ * $skew * A)
  case bounded =>
    simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, cancel] using
      bounded.conjTranspose_mul_mul_same A

end

/-- If `H` is a Hodge metric on a set with bound `k`, its `r`-th tensor power is a Hodge metric on
this set with bound `4 ^ r k`. -/
protected theorem tensorPower [DecidableEq ι] {s : Set E} (h : ∀ z ∈ s, IsHodgeMetricAt k K H z)
    (r : ℕ) :
    ∃ K', ∀ z ∈ s, IsHodgeMetricAt (4 ^ r * k) K' (fun y => (H y).tensorPower (Fin r)) z := by
  induction r with
  | zero => exact ⟨_, by simpa [piKronecker_zero] using fun _ _ => const .one⟩
  | succ r ih =>
    -- Up to a renumbering `A` the next power is a tensor product with `H`.
    obtain ⟨K', power⟩ := ih
    obtain ⟨A, right, basis, eq⟩ := exists_tensorPower_succ_eq_conj_kronecker ℝ ι r
    have le : k ≤ 4 ^ r * k := Nat.le_mul_of_pos_left k (by positivity)
    exact ⟨_, fun z hz => by
      simpa only [eq, pow_succ', mul_assoc] using
        (((h z hz).mono le).kronecker (power z hz)).changeBasis right basis⟩

/-! ### The length of a constant vector -/

variable (h : ∀ᶠ y in 𝓝 z, IsHodgeMetricAt k K H y)
include h

variable (v : ι → ℝ) (w : E)

omit h in
/-- If the matrix function `M` is real analytic, so is `vᵀ M v`, and its derivative is `vᵀ dM v`. -/
theorem _root_.AnalyticAt.fderiv_form {M : E → Matrix ι ι ℝ} (hM : AnalyticAt ℝ M z) :
    AnalyticAt ℝ (v ⬝ᵥ M · *ᵥ v) z ∧ ∀ w, fderiv ℝ (v ⬝ᵥ M · *ᵥ v) z w = v ⬝ᵥ fderiv ℝ M z w *ᵥ v :=
  let L := dotProductBilin ℝ ℝ v ∘ₗ (mulVecBilin ℝ ℝ).flip v
  ⟨L.analyticAt_comp hM, L.fderiv_comp_apply hM⟩

omit h in
/-- The product rule for a Hodge metric: the derivative of `⟨v, M v⟩` in the direction `w` is
`⟨dK(i w) v, M v⟩ + ⟨v, dM(w) v⟩`. -/
theorem fderiv_form_mul (h : IsHodgeMetricAt k K H z) {M : E → Matrix ι ι ℝ}
    (hM : AnalyticAt ℝ M z) : fderiv ℝ (fun y => v ⬝ᵥ (H y * M y) *ᵥ v) z w =
      fderiv ℝ K z (I • w) *ᵥ v ⬝ᵥ H z *ᵥ M z *ᵥ v + v ⬝ᵥ H z *ᵥ fderiv ℝ M z w *ᵥ v := by
  rw [((h.analyticAt_H.matrix_mul hM).fderiv_form v).2, fderiv_matrix_mul h.analyticAt_H hM,
    h.fderiv_eq, mulVec_dotProduct_of_adjoint (h.transpose_fderiv_mul _)]
  simp [add_mulVec, mul_assoc]

/-- **The Levi form of the squared length.** For a Hodge metric near `z` and a constant vector `v`,
four times the Levi form of `|v|²` in the direction `w` is `|a (i w)|² + |a w|²`, where
`a w = dK(w) v`. -/
theorem leviFormDiag_normSq_eq_sum_sq : let a (w : E) := fderiv ℝ K z w *ᵥ v
    4 * leviFormDiag (v ⬝ᵥ H · *ᵥ v) z w =
      a (I • w) ⬝ᵥ H z *ᵥ a (I • w) + a w ⬝ᵥ H z *ᵥ a w := by
  -- The second derivative `D` of `K` is symmetric, so its terms for `w` and for `i w` cancel.
  intro a
  let D := fderiv ℝ (fderiv ℝ K) z
  obtain ⟨hK, hH, -⟩ := h.self_of_nhds
  have second (w : E) := calc fderiv ℝ (fderiv ℝ (v ⬝ᵥ H · *ᵥ v)) z w w
    _ = fderiv ℝ (fun y => v ⬝ᵥ (H y * fderiv ℝ K y (I • w)) *ᵥ v) z w := by
        rw [← (hH.fderiv_form v).1.contDiffAt.fderiv_directional, EventuallyEq.fderiv_eq]
        filter_upwards [h] with y hy
        rw [(hy.analyticAt_H.fderiv_form v).2, hy.fderiv_eq]
    _ = a (I • w) ⬝ᵥ H z *ᵥ a (I • w) + v ⬝ᵥ H z *ᵥ D w (I • w) *ᵥ v :=
        hK.contDiffAt.fderiv_directional .. ▸
          h.self_of_nhds.fderiv_form_mul v w (hK.fderiv_apply _)
  have cancel : D (I • w) (I • I • w) = -D w (I • w) := by
    simpa [smul_smul] using! hK.contDiffAt.isSymmSndFDerivAt_of_omega.eq ..
  rw [leviFormDiag_apply, second, second, cancel]
  simp [a, smul_smul, neg_mulVec, mulVec_neg]
  ring

variable {v} (ne : v ≠ 0)
include ne

/-- Let `H` be a Hodge metric near `z` with bound `k`, let `N = |v|²` for a constant vector `v ≠ 0`,
and let `a = dK(i w) v`. If `0 ≤ ε` and `ε k ≤ 1`, then `dN(w)² + ε dN(i w)² ≤ N |a|²`. The term
with `ε` is what makes a negative power of `N` superharmonic. -/
theorem fderiv_normSq_sq_add_le {ε : ℝ} (hε : 0 ≤ ε) (small : ε * k ≤ 1) :
    let N (y) := v ⬝ᵥ H y *ᵥ v
    let a := fderiv ℝ K z (I • w) *ᵥ v
    fderiv ℝ N z w ^ 2 + ε * fderiv ℝ N z (I • w) ^ 2 ≤ N z * a ⬝ᵥ H z *ᵥ a := by
  -- Since `K` is skew, `v` and `K v` are orthogonal near `z`.
  intro N a
  have zero : (fun y => v ⬝ᵥ (H y * K y) *ᵥ v) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h] with y hy
    have symm : (H y * K y)ᵀ = -(H y * K y) := by
      rw [transpose_mul, hy.posDef.self_of_nhds.isHermitian.isSymm, hy.skew]
    simpa [symm, neg_mulVec, neg_eq_self] using dotProduct_transpose_mulVec (H y * K y) v v
  replace h := h.self_of_nhds
  have pos := h.posDef.self_of_nhds
  have N_pos : 0 < N z := pos.dotProduct_mulVec_pos ne
  -- We have `dN(w) = ⟨v, a⟩`. Let `b` be the component of `a` orthogonal to `v`.
  have deriv (u) : fderiv ℝ N z u = v ⬝ᵥ H z *ᵥ fderiv ℝ K z (I • u) *ᵥ v := by
    rw [(h.analyticAt_H.fderiv_form v).2, h.fderiv_eq, mulVec_mulVec]
  let b := a - (fderiv ℝ N z w / N z) • v
  have pythagoras : N z * a ⬝ᵥ H z *ᵥ a = fderiv ℝ N z w ^ 2 + b ⬝ᵥ H z *ᵥ b * N z := by
    rw [pos.isHermitian.isSymm.sub_dotProduct_mulVec_sub]
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, a, ← deriv]
    field
  -- The derivative of `⟨v, K v⟩ = 0` along `w` shows that `dN(i w) = ⟨a, K v⟩ = ⟨b, K v⟩`.
  have product : b ⬝ᵥ H z *ᵥ K z *ᵥ v = fderiv ℝ N z (I • w) := by
    simpa [b, deriv, zero.fderiv_eq, zero.eq_of_nhds, smul_smul, neg_mulVec, mulVec_neg,
      eq_neg_iff_add_eq_zero] using (h.fderiv_form_mul v w h.analyticAt_K).symm
  have short : K z *ᵥ v ⬝ᵥ H z *ᵥ K z *ᵥ v ≤ k * N z := by
    simpa [sub_mulVec, smul_mulVec, dotProduct_transpose_mul_mul_mulVec, -mulVec_mulVec] using
      h.bounded.dotProduct_mulVec_nonneg v
  -- Apply the Cauchy–Schwarz inequality, and `ε k ≤ 1`.
  have nonneg : 0 ≤ b ⬝ᵥ H z *ᵥ b := pos.posSemidef.dotProduct_mulVec_nonneg b
  calc _ ≤ fderiv ℝ N z w ^ 2 + ε * (b ⬝ᵥ H z *ᵥ b * (k * N z)) := by
        grw [← product, pos.posSemidef.dotProduct_mulVec_sq_le, short]
    _ ≤ _ := by grw [pythagoras, mul_left_comm, ← mul_assoc ε, small, one_mul]

omit h in
/-- Every real power of the squared length of a constant vector `v ≠ 0` is real analytic. -/
theorem analyticAt_rpow (h : IsHodgeMetricAt k K H z) (s : ℝ) :
    AnalyticAt ℝ (fun y => (v ⬝ᵥ H y *ᵥ v) ^ s) z :=
  ((h.analyticAt_H.fderiv_form v).1.contDiffAt.rpow_const_of_ne
    (h.posDef.self_of_nhds.dotProduct_mulVec_pos ne).ne').analyticAt

/-- Let `N = |v|²` for a constant vector `v ≠ 0` and a Hodge metric near `z` with bound `k`. If
`0 ≤ ε` and `ε k ≤ 1`, then `N ^ (-ε)` has a nonpositive Levi form at `z`: it is
plurisuperharmonic. -/
theorem leviFormDiag_rpow_nonpos {ε : ℝ} (hε : 0 ≤ ε) (small : ε * k ≤ 1) :
    leviFormDiag (fun y => (v ⬝ᵥ H y *ᵥ v) ^ (-ε)) z w ≤ 0 := by
  -- Add the inequalities for the directions `w` and `i w`. The Levi form of `N` appears.
  let N (y) := v ⬝ᵥ H y *ᵥ v
  let gradient := fderiv ℝ N z w ^ 2 + fderiv ℝ N z (I • w) ^ 2
  have le : (1 + ε) * gradient ≤ N z * (4 * leviFormDiag N z w) := by
    have sum := add_le_add (fderiv_normSq_sq_add_le h w ne hε small)
      (fderiv_normSq_sq_add_le h (I • w) ne hε small)
    rw [leviFormDiag_normSq_eq_sum_sq h]
    simp [smul_smul, neg_mulVec, mulVec_neg, -mulVec_mulVec] at sum
    linear_combination sum
  -- The chain rule reduces the claim to this bound.
  obtain ⟨-, hH, posDef, -⟩ := h.self_of_nhds
  have N_pos : 0 < N z := posDef.self_of_nhds.dotProduct_mulVec_pos ne
  calc leviFormDiag (N · ^ (-ε)) z w
    _ = ε * N z ^ (-ε - 1 - 1) / 4 * ((1 + ε) * gradient - N z * (4 * leviFormDiag N z w)) := by
        simp only [leviFormDiag_comp_left (Real.contDiffAt_rpow_const_of_ne N_pos.ne')
          (hH.fderiv_form v).1.contDiffAt, Real.deriv_rpow_const', deriv_const_mul_field',
          Real.rpow_sub_one N_pos.ne']
        field
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 le)

end IsHodgeMetricAt

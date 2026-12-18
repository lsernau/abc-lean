import Lib.Complex.Levi.Holomorphic
import Lib.InnerProduct.GramDet

/-!
# The Hermitian norm

On `ℂ^ι`, with `ι` finite, `‖v‖` is the supremum norm and `normSq v = ∑ |vᵢ|²` is the squared
Hermitian norm; `logNorm` is the potential of the Fubini–Study metric. This file compares the two
norms and computes the Levi form of `|f|²` for a holomorphic map `f` (`leviFormDiag_normSq`). It
also writes a real quadratic form that is invariant under `i` as the diagonal of a Hermitian form
(`QuadraticForm.exists_hermitian`). It is used in the files on curvature, on plurisubharmonic
functions, on holomorphic discs and on theta functions.
-/

open scoped Matrix ContDiff

namespace SeveralVariables

variable {ι : Type*} [Fintype ι] {y : ι → ℂ} {n : ℕ∞ω}

/-- The square of the Hermitian norm, `∑ |v_i|²`. -/
noncomputable def normSq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- The logarithm of the Hermitian norm, the potential of the Fubini–Study metric. -/
noncomputable def logNorm (v : ι → ℂ) : ℝ := Real.log (normSq v) / 2

theorem normSq_nonneg (v : ι → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem normSq_pos : 0 < normSq y ↔ y ≠ 0 := by
  simp [normSq, Finset.sum_pos_iff_of_nonneg, sq_pos_iff, Function.ne_iff]

theorem normSq_eq_norm_toLp (v : ι → ℂ) :
    normSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [normSq, EuclideanSpace.norm_sq_eq]

/-- The squared Hermitian norm is the Hermitian product of the vector with itself. -/
theorem ofReal_normSq (v : ι → ℂ) : (normSq v : ℂ) = star v ⬝ᵥ v := by
  simp [normSq, dotProduct, Complex.conj_mul']

theorem normSq_smul (c : ℂ) (v : ι → ℂ) : normSq (c • v) = ‖c‖ ^ 2 * normSq v := by
  simp [normSq, mul_pow, Finset.mul_sum]

theorem normSq_add (v w : ι → ℂ) : normSq (v + w) = normSq v + 2 * (star v ⬝ᵥ w).re + normSq w := by
  simpa [normSq_eq_norm_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm] using
    norm_add_sq (𝕜 := ℂ) (WithLp.toLp 2 v) (WithLp.toLp 2 w)

/-- The square of the supremum norm is at most the squared Hermitian norm. -/
theorem norm_sq_le_normSq (v : ι → ℂ) : ‖v‖ ^ 2 ≤ normSq v := by
  grw [normSq_eq_norm_toLp,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (WithLp.toLp 2 v))]

/-- The squared Hermitian norm is at most the dimension times the square of the supremum norm. -/
theorem normSq_le_card_mul (v : ι → ℂ) : normSq v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  grw [normSq, norm_le_pi_norm]
  simp

/-- The Hermitian form of the matrix `S* S` is `|S v|²`. -/
theorem normSq_mulVec_eq_re (S : Matrix ι ι ℂ) (v) :
    normSq (S *ᵥ v) = (star v ⬝ᵥ (star S * S) *ᵥ v).re := by
  rw [← Complex.ofReal_re (normSq _), ofReal_normSq, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose]

/-- A unitary matrix preserves the Hermitian norm. -/
theorem normSq_mulVec [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v) :
    normSq (U.mulVec v) = normSq v := by
  simp [normSq_mulVec_eq_re, hU.1, ← ofReal_normSq]

/-- A unitary factor does not change the sum of the squared norms of the rows. -/
theorem sum_normSq_unitary_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {U : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (A : Matrix κ ι ℂ) :
    ∑ a, normSq ((U * A) a) = ∑ a, normSq (A a) :=
  calc _ = ∑ j, normSq (U.mulVec (A · j)) := Finset.sum_comm
    _ = ∑ j, normSq (A · j) := by simp only [normSq_mulVec hU]
    _ = _ := Finset.sum_comm

@[fun_prop]
theorem contDiff_normSq : ContDiff ℝ n (normSq (ι := ι)) :=
  ContDiff.sum fun i _ ↦ ContDiff.norm_sq ℂ (by fun_prop)

@[fun_prop]
theorem continuous_normSq : Continuous (normSq (ι := ι)) :=
  (contDiff_normSq (n := 0)).continuous

theorem contDiffAt_logNorm (hy : y ≠ 0) : ContDiffAt ℝ n logNorm y :=
  (contDiff_normSq.contDiffAt.log (normSq_pos.2 hy).ne').div_const 2

theorem logNorm_smul {t : ℂ} (ht : t ≠ 0) (hy : y ≠ 0) :
    logNorm (t • y) = Real.log ‖t‖ + logNorm y := by
  simp [logNorm, normSq_smul, Real.log_mul, ht, (normSq_pos.2 hy).ne', add_div]

open Complex ComplexConjugate in
/-- A real quadratic form `Q` on `ℂ^ι` that is invariant under `i` is `v ↦ H(v, v)` for a Hermitian
form `H`. -/
theorem _root_.QuadraticForm.exists_hermitian {Q : QuadraticForm ℝ (ι → ℂ)}
    (hQ : ∀ v, Q (I • v) = Q v) : ∃ H : (ι → ℂ) →L[ℝ] _ →L[ℂ] ℂ,
      (∀ u v, H u v = conj (H v u)) ∧ ∀ v, (H v v).re = Q v := by
  -- Let `H` have the real part `S`, which is symmetric and invariant under `i`.
  let S := Q.associated.toContinuousBilinearMap
  have symm : ∀ u v, S u v = S v u := QuadraticMap.associated_isSymm ℝ Q
  have invariant (u v) : S (I • u) (I • v) = S u v := by
    simp [S, QuadraticMap.associated_apply, ← smul_add, hQ]
  have rotate (u v) : S (I • u) v = -S u (I • v) := by simp [← invariant u, smul_smul]
  let H := (StrongDual.extendRCLikeL (𝕜 := ℂ)).toContinuousLinearMap ∘L S
  have H_eq (u v) : H u v = S u v - I * S u (I • v) := rfl
  exact ⟨H, fun u v ↦ by simp [H_eq, symm v, rotate, sub_eq_add_neg],
    fun v ↦ by simp [H_eq, S, Q.associated_eq_self_apply ℝ]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ι → ℂ} {z : E}

theorem _root_.AnalyticAt.contDiffAt_normSq (hf : AnalyticAt ℂ f z) :
    ContDiffAt ℝ n (normSq <| f ·) z :=
  contDiff_normSq.contDiffAt.comp z (hf.contDiffAt.restrict_scalars ℝ)

/-- For a holomorphic map `f` to `ℂ^ι`, the Levi form of `|f|²` on `v` is `|df (v)|²`. -/
theorem leviFormDiag_normSq (hf : AnalyticAt ℂ f z) (v : E) :
    leviFormDiag (normSq <| f ·) z v = normSq (fderiv ℂ f z v) := by
  let L := (EuclideanSpace.equiv ι ℂ).symm
  simpa [normSq_eq_norm_toLp, L.comp_fderiv] using!
    leviFormDiag_norm_sq ((L.analyticAt _).comp hf) v

/-- The Levi form of the squared Hermitian distance from `z`, at any point `x` and in the direction
`v`, is the squared Hermitian norm of `v`. -/
theorem leviFormDiag_normSq_sub (z x v : ι → ℂ) :
    leviFormDiag (fun y ↦ normSq (y - z)) x v = normSq v := by
  simpa [fderiv_sub_const] using leviFormDiag_normSq (f := (· - z)) (by fun_prop) v

end SeveralVariables

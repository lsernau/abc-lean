import Lib.LinearAlgebra.Determinant.Pivoting

/-!
# Determinants of Taylor coefficients

This file computes determinants formed from the Taylor coefficients at `0` of holomorphic functions
of one variable. Let `s z` be a matrix of functions analytic at `0`, with `n` columns and `d` blocks
of `n` rows; the rows are indexed by pairs `(i, l)`, where `l < d` is the block. The Taylor
coefficients of order less than `d` of a row, its *jet*, are `d n` numbers, so the jets of all rows
form a square matrix (`jetMatrix`).

If the block `l` vanishes to the order `l`, this matrix is block triangular, and its determinant is
the product of the determinants of the coefficients of `z ^ l` in the blocks
(`det_jetMatrix_eq_prod`). The file shows too that Taylor coefficients depend holomorphically on a
parameter (`analyticAt_taylorCoeff`). These facts are used in `Lib.Complex.Disc.DirichletPeak`, and
for vector fields along holomorphic discs in `New.GeneralType.Hyperbolic`.
-/

open Filter Topology Matrix Nat

namespace SeveralVariables

variable {ι κ : Type*} {d l m : ℕ} {f g : ℂ → ℂ}

/-- The coefficient of `z ^ m` in the Taylor series of `f` at `0`. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (m : ℕ) : ℂ := iteratedDeriv m f 0 / m !

/-- If `f z = z ^ l * g z` near `0` with `g` analytic, then the `l`-th Taylor coefficient of `f` is
`g 0`, and the earlier ones vanish. -/
theorem taylorCoeff_pow_mul (hg : AnalyticAt ℂ g 0) (eq : ∀ᶠ z in 𝓝 0, f z = z ^ l * g z)
    (le : m ≤ l) : taylorCoeff f m = if m = l then g 0 else 0 := by
  -- In the Leibniz rule only the derivative of order `l` of `z ^ l` is not zero at `0`.
  rw [taylorCoeff, EventuallyEq.iteratedDeriv_eq m eq,
    iteratedDeriv_fun_mul (by fun_prop) hg.contDiffAt]
  obtain rfl | lt := le.eq_or_lt
  · simp [iteratedDeriv_fun_pow_zero, factorial_ne_zero, -iteratedDeriv_pow]
  · simp [iteratedDeriv_fun_pow_zero, lt.not_ge, lt.ne, -iteratedDeriv_pow]

/-- The Taylor coefficients in `z` of a holomorphic function of `(t, z)` are holomorphic in `t`. -/
theorem analyticAt_taylorCoeff {F : ℂ × ℂ → ℂ} {t : ℂ} (hF : AnalyticAt ℂ F (t, 0)) (m : ℕ) :
    AnalyticAt ℂ (fun t ↦ taylorCoeff (F.curry t) m) t := by
  suffices AnalyticAt ℂ (fun t ↦ iteratedDeriv m (F.curry t) 0) t from this.div_const
  induction m generalizing F with
  | zero => exact hF.curry_left
  | succ m ih =>
    -- Apply the claim to the derivative in `z`, which is holomorphic in `(t, z)` too.
    have partialDeriv : ContDiffAt ℂ ⊤ (fun q : ℂ × ℂ ↦ fderiv ℂ (F.curry q.1) q.2) (t, 0) :=
      .fderiv (hF.contDiffAt.comp ((t, 0), 0) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
        contDiffAt_snd le_top
    simpa only [iteratedDeriv_succ'] using!
      ih (partialDeriv.clm_apply (contDiffAt_const (c := 1))).analyticAt

variable (d) in
/-- The jets of order below `d` of the rows of a matrix of functions: the entry in the row `a` and
the column `(j, m)` is the coefficient of `z ^ m` in the entry `(a, j)`. -/
noncomputable def jetMatrix (s : ℂ → Matrix ι κ ℂ) : Matrix ι (κ × Fin d) ℂ :=
  of fun a q ↦ taylorCoeff (s · a q.1) q.2

/-- If `s z = U * τ z` near `0`, with `U` constant and `τ` analytic, then the matrix of jets of `s`
is `U` times that of `τ`. -/
theorem jetMatrix_eq_mul [Fintype ι] {s τ : ℂ → Matrix ι κ ℂ} {U : Matrix ι ι ℂ}
    (eq : ∀ᶠ z in 𝓝 0, s z = U * τ z) (hτ : ∀ a j, AnalyticAt ℂ (τ · a j) 0) :
    jetMatrix d s = U * jetMatrix d τ := by
  ext a ⟨j, m⟩
  have entry : (s · a j) =ᶠ[𝓝 0] fun z ↦ ∑ b, U a b * τ z b j := eq.mono fun z eq ↦ congr($eq a j)
  calc iteratedDeriv m (s · a j) 0 / m ! = (∑ b, iteratedDeriv m (U a b * τ · b j) 0) / m ! := by
        rw [entry.iteratedDeriv_eq,
          iteratedDeriv_fun_sum fun b _ ↦ contDiffAt_const.mul (hτ b j).contDiffAt]
    _ = ∑ b, U a b * taylorCoeff (τ · b j) m := by
        simp [taylorCoeff, Finset.sum_div, mul_div_assoc, iteratedDeriv_const_mul_field]

/-- Let the block `l` of rows of `s z` be `z ^ l` times a square matrix `σ l z` that is holomorphic
at `z = 0`. Then the determinant of the jets of `s` is the product of the determinants of the
`σ l 0`. -/
theorem det_jetMatrix_eq_prod [Fintype κ] [DecidableEq κ] {σ : Fin d → ℂ → Matrix κ κ ℂ}
    (hσ : ∀ (l : Fin d) i j, AnalyticAt ℂ (σ l · i j) 0) {s : ℂ → Matrix (κ × Fin d) κ ℂ}
    (eq : ∀ᶠ z in 𝓝 0, ∀ i (l : Fin d), s z (i, l) = z ^ l.val • σ l z i) :
    (jetMatrix d s).det = ∏ l, (σ l 0).det := by
  -- The matrix of jets is block triangular, with the diagonal blocks `σ l 0`.
  rw [← det_blockDiagonal]
  refine (blockTriangular_blockDiagonal _).det_congr fun (i, l) (j, m) le ↦ ?_
  refine (taylorCoeff_pow_mul (hσ l i j) (eq.mono fun z eq ↦ congrFun (eq i l) j) le).trans ?_
  simp [blockDiagonal_apply, Fin.val_inj, eq_comm]

end SeveralVariables

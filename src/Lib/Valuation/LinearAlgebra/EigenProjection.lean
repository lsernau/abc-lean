import Lib.LinearAlgebra.Spectrum.Diagonalizable
import Lib.Valuation.LinearAlgebra.MatrixNorm

/-!
# The norm of a spectral projection over a valued field

This file bounds the projections onto the eigenspaces of a diagonalisable matrix. Let `K` be a field
with a nonarchimedean absolute value `|·|`, and let the norm `‖A‖` of a square matrix `A` over `K`
be the largest absolute value of an entry (`matrixNorm`).

Let `A` be diagonalisable with its eigenvalues among finitely many numbers `μ`, and let `c` bound
`‖A‖` and the `|μ|`. The projection onto the eigenspace of `a` along the other eigenspaces
(`eigenProj`) has norm at most `∏ c / |a - μ|`, over the `μ ≠ a`
(`IsDiagonalizable.matrixNorm_eigenProj_le`): by Lagrange's interpolation formula it is the product
of the matrices `(A - μ) / (a - μ)`. For the diagonal entries `μ` of a diagonal form of `A` the
bound `‖A‖ ≤ c` suffices, as `|μ| ≤ ‖A‖` (`matrixNorm_eigenProj_conjDiagonal_le`).

This bounds the projections onto the graded pieces of a Lie algebra (`Lib.Lie.Norm.Grading`) and
onto the Lie algebra of a `p`-adic torus (`New.Period.ToralLift`).
-/

open AbsoluteValue

namespace Matrix

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
  [Fact (IsNonarchimedean v)] {A : Matrix ι ι K} {a : K} {c : ℝ}

/-- The absolute value of an eigenvalue of `A` is at most the largest absolute value of an entry. -/
theorem abs_le_matrixNorm_of_mem_spectrum (ha : a ∈ spectrum K A) : v a ≤ v.matrixNorm A := by
  obtain ⟨x, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  refine le_of_mul_le_mul_right ?_ (v.supNorm_pos ne)
  grw [← supNorm_smul, ← eigen, supNorm_mulVec_le]

/-- **Lagrange's formula, as a bound.** Let `A` be diagonalisable with its eigenvalues among the
numbers `μ i`, for `i ∈ s`. If `c` bounds the norm of `A` and all `|μ i|`, then the projection onto
the eigenspace of `a` has norm at most `∏ c / |a - μ i|`, over the `i` with `μ i ≠ a`. -/
theorem IsDiagonalizable.matrixNorm_eigenProj_le [DecidableEq K] {κ : Type} {s : Finset κ}
    {μ : κ → K} (hA : A.IsDiagonalizable (μ '' s)) (A_le : v.matrixNorm A ≤ c)
    (μ_le : ∀ i, v (μ i) ≤ c) (a : K) :
    v.matrixNorm (A.eigenProj a) ≤ ∏ i ∈ s with μ i ≠ a, c / v (a - μ i) := by
  -- The projection is the product of the matrices `(A - μ i) / (a - μ i)`. Check this on the
  -- eigenvalues: let `d` be those of `A`, and `f i` those of the `i`-th factor.
  obtain ⟨P, d, rfl⟩ := hA.exists_eq_conjDiagonal
  let f (i : κ) : ι → K := (a - μ i)⁻¹ • (d - μ i • 1)
  have product : Set.indicator {a} 1 ∘ d = ∏ i ∈ s with μ i ≠ a, f i := funext fun j ↦ by
    obtain eq | other := eq_or_ne (d j) a
    · -- At the eigenvalue `a` each factor is one.
      simp +contextual [f, eq, Finset.prod_eq_one, sub_eq_zero, eq_comm (a := a)]
    · -- At another eigenvalue `μ i` the `i`-th factor vanishes.
      obtain ⟨i, hi : i ∈ s, eq⟩ := hA.spectrum_subset (a := d j) (by simp)
      simp [f, other, Finset.prod_eq_zero (i := i), hi, eq]
  rw [eigenProj, applyFun_conjDiagonal, product]
  calc _ ≤ ∏ i ∈ s with μ i ≠ a, v.matrixNorm (conjDiagonal P (f i)) :=
        Finset.le_prod_of_submultiplicative_of_nonneg (fun d ↦ v.matrixNorm (conjDiagonal P d))
          (fun _ ↦ matrixNorm_nonneg) (by simp [matrixNorm_one_le])
          (by simp [matrixNorm_mul_le]) _ f
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ matrixNorm_nonneg) fun i _ ↦ by
        simp only [f, map_smul, map_sub, map_one, matrixNorm_smul, map_inv₀]
        grw [matrixNorm_sub_le_max, A_le, matrixNorm_smul, matrixNorm_one_le, mul_one, μ_le,
          max_self, inv_mul_eq_div]

/-- If `A = P diag(d) P⁻¹` has norm at most `c`, the projection onto the eigenspace of `a` has norm
at most the product of the `c / |a - d i|` over the indices `i` with `d i ≠ a`. -/
theorem matrixNorm_eigenProj_conjDiagonal_le [DecidableEq K] {P : GL ι K} {d : ι → K}
    (le : v.matrixNorm (conjDiagonal P d) ≤ c) (a : K) :
    v.matrixNorm ((conjDiagonal P d).eigenProj a) ≤ ∏ i with d i ≠ a, c / v (a - d i) :=
  (isDiagonalizable_conjDiagonal P d _).matrixNorm_eigenProj_le le
    (fun i ↦ (abs_le_matrixNorm_of_mem_spectrum (by simp)).trans le) a

/-- Let `c, r ≥ 1`, and let `A = P diag(d) P⁻¹` have norm at most `c`. If `a` is an eigenvalue, let
the other eigenvalues be at least `1 / r` away from `a`. Then the projection onto the eigenspace of
`a` has norm at most `(c r) ^ n`, where `n` is the size of `A`. -/
theorem matrixNorm_eigenProj_conjDiagonal_le_pow {P : GL ι K} {d : ι → K} {r : ℝ}
    (le : v.matrixNorm (conjDiagonal P d) ≤ c) (hc : 1 ≤ c) (hr : 1 ≤ r)
    (gap : a ∈ Set.range d → ∀ i, d i ≠ a → r⁻¹ ≤ v (d i - a)) :
    v.matrixNorm ((conjDiagonal P d).eigenProj a) ≤ (c * r) ^ Fintype.card ι := by
  classical
  by_cases! occurs : a ∉ Set.range d
  · -- The projection is zero.
    have zero : Set.indicator {a} 1 ∘ d = (0 : ι → K) :=
      funext fun i ↦ Set.indicator_of_notMem (fun eq ↦ occurs ⟨i, eq⟩) _
    rw [eigenProj, applyFun_conjDiagonal, zero, map_zero]
    exact (v.matrixNorm_le_iff (by positivity)).2 fun _ _ ↦ by simpa using by positivity
  calc _ ≤ ∏ i with d i ≠ a, c / v (a - d i) := matrixNorm_eigenProj_conjDiagonal_le le a
    _ ≤ ∏ i with d i ≠ a, c / r⁻¹ := by
        gcongr with i hi
        exact (gap occurs i (by simpa using hi)).trans_eq (v.map_sub ..)
    _ ≤ _ := by
        grw [div_inv_eq_mul, Finset.prod_const, Finset.card_le_univ]
        exact one_le_mul_of_one_le_of_one_le hc hr

end Matrix

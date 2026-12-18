import Lib.Valuation.AbsoluteValue.Basic

/-!
# The sup norm of vectors and matrices over a valued field

This file gives the basic estimates for the sup norm over a field `K` with a real absolute value
`v`. The norm `‖·‖` of a vector (`supNorm`) or of a matrix (`matrixNorm`) is the largest absolute
value of an entry. An invertible matrix `g` is bounded by `b` with its inverse
(`IsBoundedWithInverse`) if `‖g‖ ≤ b` and `‖g⁻¹‖ ≤ b`.

If `v` is nonarchimedean, no factor depending on the dimension appears: both norms are ultrametric,
the matrix norm is submultiplicative (`matrixNorm_mul_le`), and it is the operator norm
(`supNorm_mulVec_le`, `matrixNorm_le_of_forall_supNorm_mulVec_le`). The congruence subgroups of
`Lib.Valuation.LinearAlgebra.CongruenceSubgroup` are defined by this norm.
-/

open Function Matrix

noncomputable section

namespace AbsoluteValue

/-! ### The sup norm of a vector -/

section Vector

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type}

/-- The sup norm of a vector: the largest absolute value of a coordinate, and `0` if there is
none. -/
def supNorm (x : ι → K) : ℝ := ⨆ i, v (x i)

variable {v} {x : ι → K} {r : ℝ}

theorem supNorm_nonneg : 0 ≤ v.supNorm x := Real.iSup_nonneg fun i => v.nonneg (x i)

theorem supNorm_smul (c : K) : v.supNorm (c • x) = v c * v.supNorm x := by
  simp [supNorm, Real.mul_iSup_of_nonneg (v.nonneg c)]

theorem supNorm_neg : v.supNorm (-x) = v.supNorm x := by simp [supNorm]

variable [Fintype ι]

theorem le_supNorm (i : ι) : v (x i) ≤ v.supNorm x := Finite.le_ciSup (fun i => v (x i)) i

theorem supNorm_le_iff (hr : 0 ≤ r) : v.supNorm x ≤ r ↔ ∀ i, v (x i) ≤ r :=
  ⟨fun le i => (le_supNorm i).trans le, fun le => Real.iSup_le le hr⟩

theorem supNorm_eq_zero : v.supNorm x = 0 ↔ x = 0 := by
  rw [← supNorm_nonneg.ge_iff_eq', supNorm_le_iff le_rfl]
  simp [funext_iff]

theorem supNorm_pos (ne : x ≠ 0) : 0 < v.supNorm x :=
  supNorm_nonneg.lt_of_ne' (supNorm_eq_zero.not.2 ne)

/-- Some entry of a vector is as large as any positive lower bound for its norm. -/
theorem exists_le_of_le_supNorm (pos : 0 < r) (le : r ≤ v.supNorm x) : ∃ i, r ≤ v (x i) := by
  cases isEmpty_or_nonempty ι
  · simp [supNorm, pos.not_ge] at le
  · exact exists_eq_ciSup_of_finite.imp fun _ ↦ le.trans_eq ∘ .symm

end Vector

/-! ### The sup norm of a matrix -/

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι κ μ : Type}

/-- The sup norm of a matrix: the largest absolute value of an entry. It is the operator norm for
`supNorm` if `v` is nonarchimedean. -/
def matrixNorm (A : Matrix ι κ K) : ℝ := v.supNorm fun p : ι × κ => A p.1 p.2

/-- The invertible matrix `g` is bounded by `b` with its inverse: all entries of `g` and of `g⁻¹`
have absolute value at most `b`. For `b = 1` and nonarchimedean `v` this says that `g` is invertible
over the valuation ring. -/
structure IsBoundedWithInverse [Fintype ι] [DecidableEq ι] (b : ℝ) (g : GL ι K) : Prop where
  /-- The entries of `g` have absolute value at most `b`. -/
  le : v.matrixNorm g.1 ≤ b
  /-- The entries of `g⁻¹` have absolute value at most `b`. -/
  inv_le : v.matrixNorm g⁻¹.1 ≤ b

variable {v} {x y : ι → K} {A B : Matrix ι κ K} {r b b' : ℝ}

theorem matrixNorm_nonneg : 0 ≤ v.matrixNorm A := supNorm_nonneg

theorem matrixNorm_smul (c : K) : v.matrixNorm (c • A) = v c * v.matrixNorm A :=
  supNorm_smul (x := uncurry A) c

theorem matrixNorm_neg : v.matrixNorm (-A) = v.matrixNorm A :=
  supNorm_neg (x := uncurry A)

variable [Fintype ι] [Fintype κ] [Fintype μ]

theorem le_matrixNorm (i : ι) (j : κ) : v (A i j) ≤ v.matrixNorm A :=
  le_supNorm (x := uncurry A) (i, j)

theorem matrixNorm_le_iff (hr : 0 ≤ r) : v.matrixNorm A ≤ r ↔ ∀ i j, v (A i j) ≤ r := by
  rw [matrixNorm, supNorm_le_iff hr, Prod.forall]

theorem matrixNorm_one_le [DecidableEq ι] : v.matrixNorm (1 : Matrix ι ι K) ≤ 1 :=
  (matrixNorm_le_iff zero_le_one).2 fun i j => by
    by_cases eq : i = j <;> simp [Matrix.one_apply, eq]

theorem supNorm_single [DecidableEq ι] (i : ι) (c : K) : v.supNorm (Pi.single i c) = v c := by
  refine le_antisymm ((supNorm_le_iff (v.nonneg c)).2 fun j => ?_) ?_
  · by_cases eq : j = i <;> simp [eq]
  · simpa using le_supNorm (v := v) (x := Pi.single i c) i

/-- The sup norm of a matrix is at most its operator norm: if `r ≥ 0` and `‖A z‖ ≤ r ‖z‖` for all
`z`, then `‖A‖ ≤ r`. -/
theorem matrixNorm_le_of_forall_supNorm_mulVec_le (hr : 0 ≤ r)
    (le : ∀ z, v.supNorm (A *ᵥ z) ≤ r * v.supNorm z) :
    v.matrixNorm A ≤ r := by
  classical
  refine (matrixNorm_le_iff hr).2 fun i j => ?_
  calc v (A i j) ≤ v.supNorm (A.col j) := le_supNorm (x := A.col j) i
    _ ≤ r := by simpa [supNorm_single] using le (Pi.single j 1)

section

variable [DecidableEq ι] {g : GL ι K}

/-- A matrix is bounded by `b ≥ 0` with its inverse if and only if all entries of it and of its
inverse have absolute value at most `b`. -/
theorem isBoundedWithInverse_iff (nonneg : 0 ≤ b) :
    v.IsBoundedWithInverse b g ↔ ∀ i j, v (g.1 i j) ≤ b ∧ v (g⁻¹.1 i j) ≤ b := by
  simp only [forall_and, ← matrixNorm_le_iff nonneg]
  exact ⟨fun h => ⟨h.le, h.inv_le⟩, fun h => ⟨h.1, h.2⟩⟩

theorem IsBoundedWithInverse.inv (hg : v.IsBoundedWithInverse b g) :
    v.IsBoundedWithInverse b g⁻¹ := ⟨hg.inv_le, hg.le⟩

theorem IsBoundedWithInverse.mono (hg : v.IsBoundedWithInverse b g) (le : b ≤ b') :
    v.IsBoundedWithInverse b' g := ⟨hg.le.trans le, hg.inv_le.trans le⟩

end

variable [Fact (IsNonarchimedean v)]

/-! ### Ultrametric estimates for vectors -/

theorem apply_intCast_le_one (k : ℤ) : v k ≤ 1 := (v.toValuation Fact.out).map_intCast_le_one k

theorem matrixNorm_map_intCast_le_one (A : Matrix ι κ ℤ) : v.matrixNorm (A.map (↑)) ≤ 1 :=
  (matrixNorm_le_iff zero_le_one).2 fun _ _ ↦ apply_intCast_le_one _

theorem supNorm_add_le_max : v.supNorm (x + y) ≤ max (v.supNorm x) (v.supNorm y) :=
  (supNorm_le_iff (le_max_of_le_left supNorm_nonneg)).2 fun i =>
    ((Fact.out : IsNonarchimedean v) _ _).trans (max_le_max (le_supNorm i) (le_supNorm i))

theorem supNorm_sub_le_max : v.supNorm (x - y) ≤ max (v.supNorm x) (v.supNorm y) := by
  simpa only [sub_eq_add_neg, supNorm_neg] using v.supNorm_add_le_max (x := x) (y := -y)

theorem supNorm_sum_le_of_forall_le {α : Type*} {s : Finset α} {f : α → ι → K} (hr : 0 ≤ r)
    (le : ∀ a ∈ s, v.supNorm (f a) ≤ r) : v.supNorm (∑ a ∈ s, f a) ≤ r :=
  Finset.sum_induction f
    (v.supNorm · ≤ r) (fun _ _ hx hy => supNorm_add_le_max.trans (max_le hx hy))
    ((supNorm_eq_zero.2 rfl).trans_le hr) le

/-! ### Ultrametric estimates for matrices -/

/-- The operator norm of a matrix is at most its sup norm: `‖A z‖ ≤ ‖A‖ ‖z‖`. -/
theorem supNorm_mulVec_le (z : κ → K) : v.supNorm (A *ᵥ z) ≤ v.matrixNorm A * v.supNorm z :=
  (Fact.out : IsNonarchimedean v).iSup_abv_linearMap_apply_le (uncurry A) z

theorem supNorm_mulVec_le_of_le (le : v.matrixNorm A ≤ b) (z : κ → K) :
    v.supNorm (A *ᵥ z) ≤ b * v.supNorm z :=
  (supNorm_mulVec_le z).trans (mul_le_mul_of_nonneg_right le supNorm_nonneg)

/-- The sup norm of matrices is submultiplicative, as it is the operator norm. -/
theorem matrixNorm_mul_le (C : Matrix κ μ K) :
    v.matrixNorm (A * C) ≤ v.matrixNorm A * v.matrixNorm C := by
  refine matrixNorm_le_of_forall_supNorm_mulVec_le
    (mul_nonneg matrixNorm_nonneg matrixNorm_nonneg) fun z => ?_
  grw [← mulVec_mulVec, supNorm_mulVec_le, supNorm_mulVec_le, mul_assoc]
  exact matrixNorm_nonneg

theorem matrixNorm_mul_le_mul {C : Matrix κ μ K} (hA : v.matrixNorm A ≤ b)
    (hC : v.matrixNorm C ≤ b') : v.matrixNorm (A * C) ≤ b * b' :=
  (matrixNorm_mul_le C).trans (mul_le_mul hA hC matrixNorm_nonneg (matrixNorm_nonneg.trans hA))

theorem matrixNorm_pow_le [DecidableEq ι] {A : Matrix ι ι K} (le : v.matrixNorm A ≤ b) (m : ℕ) :
    v.matrixNorm (A ^ m) ≤ b ^ m := by
  induction m with
  | zero => simpa using matrixNorm_one_le
  | succ m ih => simpa only [pow_succ] using matrixNorm_mul_le_mul ih le

theorem matrixNorm_add_le_max : v.matrixNorm (A + B) ≤ max (v.matrixNorm A) (v.matrixNorm B) :=
  supNorm_add_le_max (x := uncurry A) (y := uncurry B)

theorem matrixNorm_sub_le_max : v.matrixNorm (A - B) ≤ max (v.matrixNorm A) (v.matrixNorm B) :=
  supNorm_sub_le_max (x := uncurry A) (y := uncurry B)

theorem matrixNorm_sum_le_of_forall_le {α : Type*} {s : Finset α} {f : α → Matrix ι κ K}
    (hr : 0 ≤ r) (le : ∀ a ∈ s, v.matrixNorm (f a) ≤ r) : v.matrixNorm (∑ a ∈ s, f a) ≤ r := by
  simpa [matrixNorm, Matrix.sum_apply, Finset.sum_fn] using supNorm_sum_le_of_forall_le hr le

theorem apply_trace_le_matrixNorm (A : Matrix ι ι K) : v A.trace ≤ v.matrixNorm A :=
  IsNonarchimedean.abs_sum_le_of_forall_le Fact.out matrixNorm_nonneg fun i _ => le_matrixNorm i i

variable [DecidableEq ι] {g g' : GL ι K}

/-- If `‖A - 1‖ ≤ b` and `1 ≤ b`, then `‖A‖ ≤ b`. -/
theorem matrixNorm_le_of_sub_one_le {A : Matrix ι ι K} (le : v.matrixNorm (A - 1) ≤ b)
    (one_le : 1 ≤ b) : v.matrixNorm A ≤ b := by
  simpa using v.matrixNorm_add_le_max.trans (max_le le (matrixNorm_one_le.trans one_le))

/-- A matrix `A` over `ℤ` satisfies `|det A| ‖x‖ ≤ ‖A x‖` for every vector `x`, by Cramer's rule. -/
theorem abs_det_mul_supNorm_le (A : Matrix ι ι ℤ) (x : ι → K) :
    v A.det * v.supNorm x ≤ v.supNorm (A.map (↑) *ᵥ x) := by
  have cramer : A.adjugate.map (↑) *ᵥ A.map (↑) *ᵥ x = (A.det : K) • x := by
    simp [← map_mul_intCast, adjugate_mul, Matrix.map_intCast]
  simpa only [cramer, supNorm_smul, one_mul] using
    supNorm_mulVec_le_of_le (v.matrixNorm_map_intCast_le_one A.adjugate) (A.map (↑) *ᵥ x)

theorem IsBoundedWithInverse.supNorm_mulVec_le (hg : v.IsBoundedWithInverse b g) :
    v.supNorm (g.1 *ᵥ x) ≤ b * v.supNorm x :=
  supNorm_mulVec_le_of_le hg.le x

/-- Conjugation by a matrix that is bounded by `b` with its inverse costs at most the factor
`b ^ 2`. -/
theorem IsBoundedWithInverse.matrixNorm_conj_le (hg : v.IsBoundedWithInverse b g)
    {A : Matrix ι ι K} (le : v.matrixNorm A ≤ b') : v.matrixNorm (g.1 * A * g⁻¹.1) ≤ b * b' * b :=
  matrixNorm_mul_le_mul (matrixNorm_mul_le_mul hg.le le) hg.inv_le

/-- A matrix that is bounded by `1` with its inverse is an isometry for the sup norm. -/
theorem IsBoundedWithInverse.supNorm_mulVec_eq (hg : v.IsBoundedWithInverse 1 g) :
    v.supNorm (g.1 *ᵥ x) = v.supNorm x :=
  le_antisymm (by simpa using hg.supNorm_mulVec_le)
    (by simpa using hg.inv.supNorm_mulVec_le (x := g.1 *ᵥ x))

theorem IsBoundedWithInverse.mul (hg : v.IsBoundedWithInverse b g)
    (hg' : v.IsBoundedWithInverse b' g') :
    v.IsBoundedWithInverse (b * b') (g * g') where
  le := matrixNorm_mul_le_mul hg.le hg'.le
  inv_le := mul_comm b' b ▸ matrixNorm_mul_le_mul hg'.inv_le hg.inv_le

end AbsoluteValue

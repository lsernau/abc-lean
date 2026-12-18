import Lib.Valuation.ZariskiRiemann.Chart
import Lib.Valuation.Extension.Basic
import Lib.Field.Transcendence.Derivation
import Lib.Growth.Scale
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.Valuation.LinearAlgebra.MatrixNorm

/-!
# Congruence subgroups over the `l`-adic numbers

This file defines the principal congruence subgroups of `GL ι ℚ_l`. The norm `‖g‖` of a matrix is
the largest absolute value of an entry; `g` is integral if `‖g‖ ≤ 1`, and bounded by `b` with its
inverse (`IsBoundedWithInverse`) if `‖g‖, ‖g⁻¹‖ ≤ b`. The congruence subgroup of level `M`
(`padicCongruenceSubgroup`) consists of the integral matrices `g` with integral inverse and
`‖g - 1‖ ≤ |M|`.

By the ultrametric inequality, if `N > 0` and `N g` and `N g⁻¹` are integral, conjugation by `g`
costs at most the factor `N ^ 2` in the level (`conj_mem_padicCongruenceSubgroup_of_mul_sq`). This
is used for adelic levels (`Lib.Hermitian.Adele.Level`, `Lib.Hermitian.Adele.Denominator`).
-/

open Matrix AbsoluteValue

noncomputable section

variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι]

/-- The absolute value of `ℚ_l`. -/
abbrev padicAbs (l : ℕ) [Fact l.Prime] : AbsoluteValue ℚ_[l] ℝ := NormedField.toAbsoluteValue _

instance (l : ℕ) [Fact l.Prime] : Fact (IsNonarchimedean (padicAbs l)) :=
  ⟨IsUltrametricDist.isNonarchimedean_norm⟩

theorem matrixNorm_padicAbs_le_iff {A : Matrix ι ι ℚ_[l]} {b : ℝ} (nonneg : 0 ≤ b) :
    (padicAbs l).matrixNorm A ≤ b ↔ ∀ i j, ‖A i j‖ ≤ b :=
  matrixNorm_le_iff nonneg

/-- Over `ℚ_l`, a denominator `l ^ N` is a bound `l ^ N` for the norms of the entries of the matrix
and of its inverse. -/
theorem _root_.Matrix.GeneralLinearGroup.isIntegralUpToPow_padicInt_iff {n N : ℕ}
    {g : GL (Fin n) ℚ_[l]} :
    g.IsIntegralUpToPow l N ℤ_[l] ↔ (padicAbs l).IsBoundedWithInverse (l ^ N) g := by
  have entry (a : ℚ_[l]) : l ^ N • a ∈ (algebraMap ℤ_[l] ℚ_[l]).range ↔ ‖a‖ ≤ l ^ N :=
    calc _ ↔ ‖l ^ N • a‖ ≤ 1 := ⟨fun ⟨z, eq⟩ ↦ eq ▸ z.2, fun le ↦ ⟨⟨_, le⟩, rfl⟩⟩
      _ ↔ _ := by simp [inv_mul_le_one₀, NeZero.pos]
  simp only [isBoundedWithInverse_iff (by positivity : 0 ≤ (l : ℝ) ^ N), forall_and]
  exact and_congr (forall₂_congr fun _ _ ↦ entry _) (forall₂_congr fun _ _ ↦ entry _)

open scoped Norms.Elementwise in
/-- The sup norm of a matrix for the `l`-adic absolute value is Mathlib's elementwise norm. -/
theorem matrixNorm_padicAbs {A : Matrix ι ι ℚ_[l]} : (padicAbs l).matrixNorm A = ‖A‖ :=
  ((matrixNorm_padicAbs_le_iff (norm_nonneg A)).2 fun _ _ ↦ norm_apply_le_norm _).antisymm
    ((norm_le_iff (padicAbs l).matrixNorm_nonneg).2 (padicAbs l).le_matrixNorm)

variable [DecidableEq ι]

/-- An `l`-adic matrix is integral with its inverse if and only if it comes from `GL ι ℤ_l`. -/
theorem isBoundedWithInverse_one_iff_exists_map {g : GL ι ℚ_[l]} :
    (padicAbs l).IsBoundedWithInverse 1 g ↔ ∃ a : GL ι ℤ_[l], a.map (algebraMap _ ℚ_[l]) = g :=
  .trans (by simpa only [forall_and] using! (padicAbs l).isBoundedWithInverse_iff zero_le_one)
    Subring.mem_generalLinear_iff_exists_map

variable (l) in
/-- The principal congruence subgroup of level `M` in `GL ι ℚ_l`: the matrices in `GL ι ℤ_l` that
are congruent to `1` modulo `M`. -/
def padicCongruenceSubgroup (M : ℕ) : Subgroup (GL ι ℚ_[l]) :=
  .ofDiv
    {g | (padicAbs l).IsBoundedWithInverse 1 g ∧ (padicAbs l).matrixNorm (g.1 - 1) ≤ ‖(M : ℚ_[l])‖}
    ⟨1, ⟨matrixNorm_one_le, matrixNorm_one_le⟩, by simp [matrixNorm_le_iff]⟩ <| by
      rintro g ⟨g_bounded, g_near⟩ h ⟨h_bounded, h_near⟩
      -- We have `g ≡ h` modulo `M`, and `g h⁻¹ - 1 = (g - h) h⁻¹`.
      have close : (padicAbs l).matrixNorm (g.1 - h.1) ≤ ‖(M : ℚ_[l])‖ := by
        simpa using matrixNorm_sub_le_max.trans (max_le g_near h_near)
      exact ⟨by simpa using g_bounded.mul h_bounded.inv,
        by simpa [sub_mul] using matrixNorm_mul_le_mul close h_bounded.inv_le⟩

variable {M N : ℕ} {g k : GL ι ℚ_[l]}

/-- A matrix that is congruent to `1` modulo `M` is integral. -/
theorem matrixNorm_le_one_of_sub_one_le {A : Matrix ι ι ℚ_[l]}
    (near : (padicAbs l).matrixNorm (A - 1) ≤ ‖(M : ℚ_[l])‖) : (padicAbs l).matrixNorm A ≤ 1 :=
  matrixNorm_le_of_sub_one_le (near.trans (IsUltrametricDist.norm_natCast_le_one _ M)) le_rfl

/-- If `g` and `k` are bounded by `b` with their inverses and `‖g - k‖ b ≤ |M|`, then `g k⁻¹` has
level `M`. -/
theorem mul_inv_mem_padicCongruenceSubgroup {b : ℝ} (hg : (padicAbs l).IsBoundedWithInverse b g)
    (hk : (padicAbs l).IsBoundedWithInverse b k)
    (close : (padicAbs l).matrixNorm (g.1 - k.1) * b ≤ ‖(M : ℚ_[l])‖) :
    g * k⁻¹ ∈ padicCongruenceSubgroup l M := by
  -- Both `g k⁻¹ - 1 = (g - k) k⁻¹` and `1 - k g⁻¹ = (g - k) g⁻¹` have norm at most `|M|`. So
  -- `g k⁻¹` and its inverse are integral.
  have near : (padicAbs l).matrixNorm ((g * k⁻¹).1 - 1) ≤ ‖(M : ℚ_[l])‖ := by
    simpa [sub_mul] using (matrixNorm_mul_le_mul le_rfl hk.inv_le).trans close
  have near_inv : (padicAbs l).matrixNorm ((g * k⁻¹)⁻¹.1 - 1) ≤ ‖(M : ℚ_[l])‖ := by
    rw [← matrixNorm_neg]
    simpa [sub_mul] using (matrixNorm_mul_le_mul le_rfl hg.inv_le).trans close
  exact ⟨⟨matrixNorm_le_one_of_sub_one_le near, matrixNorm_le_one_of_sub_one_le near_inv⟩, near⟩

/-- If `N g` and `N g⁻¹` have entries in `ℤ_l`, where `N > 0`, then conjugation by `g` maps the
congruence subgroup of level `M N ^ 2` into that of level `M`. -/
theorem conj_mem_padicCongruenceSubgroup_of_mul_sq (pos : 0 < N)
    (bounded : (padicAbs l).IsBoundedWithInverse ‖(N : ℚ_[l])‖⁻¹ g)
    (hk : k ∈ padicCongruenceSubgroup l (M * N ^ 2)) :
    g * k * g⁻¹ ∈ padicCongruenceSubgroup l M := by
  -- The matrix `g k` has the same bound as `g`, and is close to it: `g k - g = g (k - 1)`.
  refine mul_inv_mem_padicCongruenceSubgroup (by simpa using bounded.mul hk.1) bounded ?_
  grw [Units.val_mul, ← mul_sub_one, matrixNorm_mul_le_mul bounded.le hk.2]
  simp [sq, ← mul_assoc, mul_comm ‖(N : ℚ_[l])‖⁻¹, pos.ne']

/-- For `N > 0`, a matrix `g` over `ℚ_l` is bounded by `1 / |N|` with its inverse if and only if
`N g` and `N g⁻¹` have entries in `ℤ_l`. -/
theorem isBoundedWithInverse_inv_norm_natCast_iff (pos : 0 < N) :
    (padicAbs l).IsBoundedWithInverse ‖(N : ℚ_[l])‖⁻¹ g ↔
      ∀ i j, ‖N * g.1 i j‖ ≤ 1 ∧ ‖N * g⁻¹.1 i j‖ ≤ 1 := by
  have norm_pos : 0 < ‖(N : ℚ_[l])‖ := by simpa using pos.ne'
  simp only [norm_mul, ← le_inv_mul_iff₀ norm_pos, mul_one]
  exact (padicAbs l).isBoundedWithInverse_iff (inv_pos.2 norm_pos).le

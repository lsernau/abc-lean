import Lib.Lie.Norm.Basic

/-!
# Gradings over a valued field

This file bounds the projections onto the degrees of a grading. Let `𝔤 = Kⁿ` be the Lie algebra of a
Lie lattice over a nonarchimedean valued field of characteristic zero, with the sup norm.
A *grading* is an `h` with `ad h` diagonalisable and integer eigenvalues, the degrees; `c ^ h`
multiplies degree `k` by `c ^ k`. Let `b` bound the norm of `h` and that of the inverse of `(2 d)!`
times the Killing discriminant (`HasGoodReductionUpTo`), where the degrees lie in `[-d, d]`.

The projections onto the degrees are products of factors `(ad h - j) / (i - j)`, hence bounded by a
power of `b` (`HasGoodReductionUpTo.supNorm_degreeProj_le`). So a map that is bounded on the
vectors of each single degree is bounded (`HasGoodReductionUpTo.matrixNorm_le_of_homogeneous`). All
bounds concern a single grading; the rigidity named in the reference is not proved here. The main
users are in `New.Period.Denominator`.

Reference: rigidity of cocharacters, made explicit over a valued field; cf. Demazure, Grothendieck,
Schémas en groupes (SGA 3).
-/

open Matrix Submodule AbsoluteValue

namespace LieLattice

variable {n d : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ}
  [Fact (IsNonarchimedean v)] {h y : Fin n → K} {b r : ℝ} {c : ℕ}
  {A : Matrix (Fin n) (Fin n) K}

/-! ### Bounds for the projections -/

/-- If `A` maps every homogeneous component of `y` to a vector of norm at most `r`, then
`‖A y‖ ≤ r`. -/
theorem IsBoundedGrading.supNorm_mulVec_le (grading : L.IsBoundedGrading c h)
    (le : ∀ i : ℤ, |i| ≤ c → v.supNorm (A *ᵥ L.degreeProj h i *ᵥ y) ≤ r) :
    v.supNorm (A *ᵥ y) ≤ r := by
  rw [← grading.sum_degreeProj_mulVec y, mulVec_sum]
  exact supNorm_sum_le_of_forall_le
    (supNorm_nonneg.trans (le 0 (by simp))) fun i hi ↦ le i (by grind)

omit [CharZero K] in
/-- **Central gradings are bounded by duality.** Let `K` be algebraically closed, and let the
grading `h` lie in the centre of `V`, on which the Killing form is nondegenerate. Then
`|B(h, eᵢ)| ≤ ‖π‖` for all basis vectors `eᵢ`, where `B` is the Killing form and `‖π‖` is the
largest absolute value of an entry of the `B`-orthogonal projection `π` onto `V`. -/
theorem IsGradingElement.supNorm_killing_mulVec_le [IsAlgClosed K] {V}
    (grading : L.IsGradingElement h) (regular : (L.killing K).NondegenerateOn V)
    (mem : h ∈ V ⊓ V.centralizer) : v.supNorm (L.killing K *ᵥ h) ≤ v.matrixNorm (L.proj V) := by
  -- The pairing of `h` with `e` is that with the projection of `e`, which commutes with `h`. The
  -- eigenvalues of `ad h` are integers.
  refine supNorm_killing_mulVec_le_of_abs_le matrixNorm_nonneg fun e ↦ ?_
  have integral (c) (hc : c ∈ spectrum K (L.ad K h)) : v c ≤ 1 := by
    obtain ⟨k, -, rfl⟩ := grading.isDiagonalizable.spectrum_subset hc
    exact apply_intCast_le_one k
  have commute : ⁅h, L.proj V *ᵥ e⁆ = 0 := mem.2 _ (orthogonalProj_mem e)
  calc v (h ⬝ᵥ L.killing K *ᵥ e) = v (h ⬝ᵥ L.killing K *ᵥ L.proj V *ᵥ e) := by
        rw [regular.dotProduct_orthogonalProj mem.1]
    _ ≤ v.supNorm (L.proj V *ᵥ e) := by
        simpa using abs_killing_le_of_commute commute zero_le_one integral
    _ ≤ _ := supNorm_mulVec_le e

namespace HasGoodReductionUpTo

/-! The reduction is good up to `b`, and `h` is a grading with `‖h‖ ≤ b` and degrees in `[-c, c]`,
where `c ≤ d`. -/

variable (hL : L.HasGoodReductionUpTo v d b) (le : v.supNorm h ≤ b)
  (grading : L.IsBoundedGrading c h) (c_le : c ≤ d)
include hL le grading c_le

/-- The projections onto the degrees multiply norms by at most `b ^ (4 c)`: in Lagrange's formula
each of the `2 c` factors `(ad h - j) / (i - j)` contributes at most `b ^ 2`. -/
theorem supNorm_degreeProj_le (i : ℤ) (y : Fin n → K) :
    v.supNorm (L.degreeProj h i *ᵥ y) ≤ b ^ (4 * c) * v.supNorm y := by
  have one_le := hL.one_le_bound
  obtain large | i_le := lt_or_ge (c : ℤ) |i|
  · rw [degreeProj_mulVec_eq_zero (grading.ge trivial) (by grind), supNorm_eq_zero.2 rfl]
    exact mul_nonneg (by positivity) supNorm_nonneg
  refine supNorm_mulVec_le_of_le ?_ y
  -- The other eigenvalues are among the `2 c` integers `j ≠ i` in `[-c, c]`, and each `i - j` is
  -- nearly a unit.
  let others := (Finset.Icc (-c : ℤ) c).erase i
  have factor (j) (hj : j ∈ others) : b / v (i - j) ≤ b ^ 2 := by
    have inv_le : (v (i - j))⁻¹ ≤ b :=
      mod_cast hL.inv_abs_intCast_le (k := i - j) (by grind) (by grind)
    grw [div_eq_mul_inv, inv_le, sq]
  have diagonal := grading.isDiagonalizable
  rw [← Finset.coe_Icc] at diagonal
  classical
  calc _ ≤ ∏ j ∈ others, b / v (i - j) := by
        simpa [Finset.filter_ne'] using! diagonal.matrixNorm_eigenProj_le
          (matrixNorm_ad_le.trans le) (fun j ↦ (apply_intCast_le_one j).trans one_le) i
    _ ≤ ∏ _ ∈ others, b ^ 2 := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) factor
    _ = b ^ (4 * c) := by
        rw [Finset.prod_const, ← pow_mul, Finset.card_erase_of_mem (by grind), Int.card_Icc]
        grind

/-- If `‖A x‖ ≤ r ‖x‖` for the vectors `x` of each single degree in `S`, then
`‖A y‖ ≤ b ^ (4 c) r ‖y‖` for each `y` with degrees in `S`. -/
theorem supNorm_mulVec_le_of_homogeneous {S} (mem : y ∈ L.degrees h S) (nonneg : 0 ≤ r)
    (homogeneous : ∀ k ∈ S, ∀ x ∈ L.degreePart h k, v.supNorm (A *ᵥ x) ≤ r * v.supNorm x) :
    v.supNorm (A *ᵥ y) ≤ b ^ (4 * c) * r * v.supNorm y := by
  -- The components of the degrees outside `S` vanish.
  refine grading.supNorm_mulVec_le fun k _ ↦ ?_
  by_cases hk : k ∈ S
  · grw [homogeneous k hk _ (grading.degreeProj_mulVec_mem k y), mul_comm _ r, mul_assoc,
      hL.supNorm_degreeProj_le le grading c_le]
  · rw [degreeProj_mulVec_eq_zero mem hk, mulVec_zero, supNorm_eq_zero.2 rfl]
    exact mul_nonneg (by positivity [hL.bound_pos]) supNorm_nonneg

/-- **A map that is bounded on homogeneous vectors is bounded.** If `‖A x‖ ≤ r ‖x‖` for the vectors
`x` of each single degree, then `‖A‖ ≤ b ^ (4 c) r`. -/
theorem matrixNorm_le_of_homogeneous (nonneg : 0 ≤ r)
    (homogeneous : ∀ k ∈ Set.Icc (-c : ℤ) c, ∀ x ∈ L.degreePart h k,
      v.supNorm (A *ᵥ x) ≤ r * v.supNorm x) : v.matrixNorm A ≤ b ^ (4 * c) * r :=
  matrixNorm_le_of_forall_supNorm_mulVec_le (by positivity [hL.bound_pos]) fun _ ↦
    hL.supNorm_mulVec_le_of_homogeneous le grading c_le (grading.ge trivial) nonneg homogeneous

/-- If `r` bounds `|t|` and `1 / |t|`, then the map `t ^ h` that multiplies degree `k` by `t ^ k`
and its inverse have norm at most `b ^ (4 c) r ^ c`, as the degrees lie in `[-c, c]`. -/
theorem isBoundedWithInverse_gradingCocharacter {t : Kˣ} (upper : v t ≤ r) (lower : (v t)⁻¹ ≤ r) :
    v.IsBoundedWithInverse (b ^ (4 * c) * r ^ c) (L.gradingCocharacter h t) := by
  -- It multiplies degree `k` by `t ^ k`, and the inverse is the value at `1 / t`.
  have nonneg : 0 ≤ r := (v.nonneg _).trans upper
  have bound {t : Kˣ} (upper : v t ≤ r) (lower : (v t)⁻¹ ≤ r) :
      v.matrixNorm (L.gradingCocharacter h t).1 ≤ b ^ (4 * c) * r ^ c := by
    refine hL.matrixNorm_le_of_homogeneous le grading c_le (by positivity) fun k hk x hx ↦ ?_
    have power : v t ^ k ≤ r ^ c := by
      obtain small | large := le_total (v t) 1
      · grw [zpow_le_zpow_right_of_le_one₀ (v.pos t.ne_zero) small hk.1,
          _root_.zpow_neg, zpow_natCast, ← inv_pow, lower]
      · grw [hk.2, zpow_natCast, upper]
    grw [gradingCocharacter_mulVec grading hx, supNorm_smul, map_zpow₀, power]
    exact supNorm_nonneg
  exact ⟨bound upper lower, map_inv (L.gradingCocharacter h) t ▸ bound (by simpa) (by simpa)⟩

/-- If `|t| ≤ 1`, the map `t ^ h` that multiplies degree `k` by `t ^ k` shrinks the vectors `y` of
degrees `≥ i` by `|t| ^ i`, up to the bound `b ^ (4 c)` for the projections. -/
theorem supNorm_gradingCocharacter_le {t : Kˣ} (t_le : v t ≤ 1) {i : ℤ} (ge : y ∈ L.degreeGE h i) :
    v.supNorm ((L.gradingCocharacter h t).1 *ᵥ y) ≤ b ^ (4 * c) * (v t ^ i * v.supNorm y) := by
  -- It multiplies degree `k ≥ i` by `t ^ k`, and `|t| ^ k ≤ |t| ^ i`.
  rw [← mul_assoc]
  refine hL.supNorm_mulVec_le_of_homogeneous le grading c_le ge (by positivity) fun k hk x hx ↦ ?_
  grw [gradingCocharacter_mulVec grading hx, supNorm_smul, map_zpow₀,
    zpow_le_zpow_right_of_le_one₀ (v.pos t.ne_zero) t_le hk]
  exact supNorm_nonneg

end HasGoodReductionUpTo

end LieLattice

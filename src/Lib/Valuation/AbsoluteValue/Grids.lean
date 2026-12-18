import Lib.NumberField.Place.Basic

/-!
# The one-third trick at a place

In an ultrametric field the balls of radius `ρ` form a partition. This file gives a substitute that
holds at every place `w` of a number field `K` (`Place.exists_grids`): three grids of nested cells,
such that a cell of width `ρ` has diameter at most `24 ^ w.arch * ρ`, and any two elements share a
cell of width their distance in one of the grids.

At a prime the balls serve. At an infinite place the grids are three shifted grids of squares in
`ℂ`, and each of the two coordinates separates two points in at most one of them. The grids are used
for the sum-product estimates in `New.Corollaries.SumProduct`.

Reference: Conde, A note on dyadic coverings and nondoubling Calderón–Zygmund theory, 2013, Theorem
A; it credits the one-third trick to Christ and to Garnett and Jones.
-/

/-! ### Three grids on the line -/

namespace Real

variable {i i' : Fin 3} {r t t' : ℝ}

variable (i r t t') in
/-- The real numbers `t` and `t'` are in the same cell of the grid `i` and width `r`: no point
`4 ^ j (3 k + i)`, with integers `j`, `k` and `r < 4 ^ j`, separates them. For `r > 0` the cells are
half-open intervals. -/
def SameCell : Prop := ∀ j k : ℤ, r < 4 ^ j → (4 ^ j * (3 * k + i) ≤ t ↔ 4 ^ j * (3 * k + i) ≤ t')

/-- Let `r ≥ 0`. If no point `4 ^ j (3 k + i)` with `r < 4 ^ j` separates two numbers (`SameCell`),
they differ by at most `12 r`. The factor arises as the points with one exponent `j` are `3 * 4 ^ j`
apart, and the least power of four above `r > 0` is at most `4 r`. -/
theorem SameCell.abs_sub_le (h : SameCell i r t t') (hr : 0 ≤ r) : |t - t'| ≤ 12 * r := by
  -- Otherwise `r < w ≤ |t - t'| / 3` for a power `w` of four. But the numbers lie between the same
  -- two neighbouring points of the grid `w (3 k + i)`.
  by_contra! far
  obtain ⟨j, lower, upper⟩ :=
    exists_mem_Ico_zpow (by linarith : 0 < |t - t'| / 3) (by norm_num : (1 : ℝ) < 4)
  rw [zpow_add_one₀ four_ne_zero] at upper
  set w : ℝ := 4 ^ j
  have pos : 0 < w := by positivity
  have floor_eq : ⌊(t / w - i) / 3⌋ = ⌊(t' / w - i) / 3⌋ := Int.floor_congr fun k ↦ by
    simpa [le_div_iff₀', le_sub_iff_add_le, pos] using h j k (by linarith)
  have close : |t - t'| < 3 * w := by
    simpa [← sub_div, abs_div, abs_of_pos pos, div_lt_iff₀, pos] using
      Int.abs_sub_lt_one_of_floor_eq_floor floor_eq
  linarith

/-- Two numbers at distance at most `r` lie in different cells of width `r` for at most one
grid. -/
theorem eq_of_not_sameCell (le : |t - t'| ≤ r) (h : ¬SameCell i r t t') (h' : ¬SameCell i' r t t') :
    i = i' := by
  -- Two separating points are multiples of the smaller power of four and closer than it, so
  -- equal. Powers of four are `1` modulo three.
  simp only [SameCell, not_forall] at h h'
  obtain ⟨j, k, hj : r < 4 ^ j, h⟩ := h
  obtain ⟨j', k', hj', h'⟩ := h'
  wlog le_j : j ≤ j' generalizing i j k i' j' k'
  · exact (this j' k' hj' h' j k hj h (by omega)).symm
  obtain ⟨m, rfl⟩ := Int.le.dest le_j
  -- Both points lie between `t` and `t'`.
  have near : |(4 : ℝ) ^ j * (3 * k + i) - 4 ^ (j + m) * (3 * k' + i')| ≤ |t - t'| := by grind
  have close : (4 : ℝ) ^ j * |3 * k + i - 4 ^ m * (3 * k' + i')| < 4 ^ j := by
    simpa [zpow_add₀, mul_assoc, ← mul_sub, abs_mul] using (near.trans le).trans_lt hj
  rw [mul_lt_iff_lt_one_right (by positivity)] at close
  have eq : 3 * k + i - 4 ^ m * (3 * k' + i') = 0 := Int.abs_lt_one_iff.1 (mod_cast close)
  obtain ⟨c, power⟩ : ∃ c : ℤ, 4 ^ m - 1 = 3 * c := sub_one_dvd_pow_sub_one 4 m
  have difference : (i : ℤ) - i' = 3 * (k' - k + c * (3 * k' + i')) := by
    linear_combination eq + power * (3 * k' + i')
  omega

end Real

/-! ### The grids at a place -/

open Real in
/-- **The one-third trick.** A number field has three grids. Each grid gives for each width `ρ ≥ 0`
a partition into cells, which grow with `ρ` and have diameter at most `ρ` if the place `w` is a
prime and at most `24 ρ` if `w` is infinite. Any two elements share a cell in one of the grids, of
width their distance. The factor `24` is `12` for each of the two coordinates in `ℂ`. -/
theorem NumberField.Place.exists_grids {K : Type*} [Field K] [NumberField K] (w : Place K) :
    ∃ grid : Fin 3 → ℝ →o Setoid K,
      (∀ {i ρ a b}, 0 ≤ ρ → grid i ρ a b → w.abs (a - b) ≤ 24 ^ w.arch * ρ) ∧
      ∀ a b, ∃ i, grid i (w.abs (a - b)) a b := by
  obtain w | p := w
  · -- The cells are squares in `ℂ`.
    let φ := w.embedding
    let Same (i : Fin 3) (ρ : ℝ) (a b : K) :=
      SameCell i ρ (φ a).re (φ b).re ∧ SameCell i ρ (φ a).im (φ b).im
    let grid (i : Fin 3) : ℝ →o Setoid K :=
      { toFun ρ := ⟨Same i ρ, by constructor <;> simp +contextual [Same, SameCell]⟩
        monotone' ρ ρ' le a b : Same i ρ a b → Same i ρ' a b := by grind [SameCell] }
    have dist_eq (a b : K) : (infinite w).abs (a - b) = ‖φ a - φ b‖ := by
      rw [abs_infinite, ← w.norm_embedding_eq, map_sub]
    refine ⟨grid, fun hρ ⟨re, im⟩ ↦ ?_, fun a b ↦ ?_⟩
    · grw [dist_eq, Complex.norm_le_abs_re_add_abs_im, Complex.sub_re, Complex.sub_im,
        re.abs_sub_le hρ, im.abs_sub_le hρ, arch_infinite]
      linarith
    · -- Each of the two coordinates excludes at most one of the three grids.
      have re : |(φ a).re - (φ b).re| ≤ ‖φ a - φ b‖ := (φ a - φ b).abs_re_le_norm
      have im : |(φ a).im - (φ b).im| ≤ ‖φ a - φ b‖ := (φ a - φ b).abs_im_le_norm
      rw [dist_eq]
      by_contra! none : ∀ i, ¬Same i ‖φ a - φ b‖ a b
      grind [eq_of_not_sameCell re, eq_of_not_sameCell im, none 0, none 1, none 2]
  · -- At a prime the cells are balls, of radius `0` if the width is negative.
    have equivalence (ρ : ℝ) : Equivalence fun x y ↦ (finite p).abs (x - y) ≤ max ρ 0 :=
      ⟨by simp, by simp [(finite p).abs.map_sub], fun h h' ↦ by
        simpa using (isNonarchimedean_abs_finite p ..).trans (max_le h h')⟩
    let balls : ℝ →o Setoid K :=
      ⟨fun ρ ↦ ⟨_, equivalence ρ⟩, fun _ _ le _ _ h ↦ h.trans (max_le_max_right 0 le)⟩
    exact ⟨fun _ ↦ balls, fun hρ h ↦ le_trans h (by simp [hρ]), fun _ _ ↦ ⟨0, le_max_left ..⟩⟩

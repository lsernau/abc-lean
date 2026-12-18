import Lib.Combinatorics.CardBound

/-!
# Finite nets

A `ρ`-net of a set is a subset that comes within `ρ` of each of its points. One point from each cell
of a grid gives a `1 / m`-net with at most `(4 m + 1) ^ (2 d)` elements of any subset of the unit
ball of `ℂ ^ d` (`Set.exists_finset_net`). The nets are used for counting in
`New.Shimura.ZilberPink.Counting`.
-/

open Finset in
/-- Let `f` map `A` into the closed unit ball of `ℂ ^ ι` for the supremum norm. Then `A` has a
subset `S` of at most `(4 m + 1) ^ (2 #ι)` elements such that for each `a ∈ A` some `b ∈ S` has
`‖f a - f b‖ ≤ 1 / m`. -/
theorem Set.exists_finset_net {α ι : Type*} [Fintype ι] {A : Set α} {f : α → ι → ℂ} {m : ℕ}
    (pos : 0 < m) (bounded : ∀ a ∈ A, ‖f a‖ ≤ 1) :
    ∃ S : Finset α, ↑S ⊆ A ∧ #S ≤ (4 * m + 1) ^ (2 * Fintype.card ι) ∧
      ∀ a ∈ A, ∃ b ∈ S, ‖f a - f b‖ ≤ (m : ℝ)⁻¹ := by
  -- Cut the line into intervals of length `1 / (2 m)`. Sort the points of `A` by the intervals that
  -- contain the real and imaginary parts of their coordinates, and keep one point of each sort.
  classical
  let I : Finset ℤ := .Icc (-(2 * m)) (2 * m)
  let cell (x : ℝ) := ⌊2 * m * x⌋
  have cell_mem {x} (le : |x| ≤ 1) : cell x ∈ I := by
    simp only [cell, I, Finset.mem_Icc, Int.le_floor, Int.floor_le_iff]
    push_cast
    constructor <;> nlinarith [abs_le.1 le]
  have near {x y : ℝ} (eq : cell x = cell y) : |x - y| < 1 / m / 2 := by
    simpa [← mul_sub, lt_div_iff₀', pos, mul_left_comm, mul_assoc, -one_div] using
      Int.abs_sub_lt_one_of_floor_eq_floor eq
  let square (z : ℂ) := (cell z.re, cell z.im)
  have close {z w} (eq : square z = square w) : ‖z - w‖ ≤ (m : ℝ)⁻¹ := by
    grw [Complex.norm_le_abs_re_add_abs_im, Complex.sub_re, Complex.sub_im, near congr($(eq).1),
      near congr($(eq).2), add_halves, one_div]
  have sorts : Set.MapsTo (square ∘ f ·) A ↑(Fintype.piFinset fun _ : ι ↦ I ×ˢ I) := fun a ha ↦
    Fintype.mem_piFinset.2 fun i ↦
      have le := (norm_le_pi_norm (f a) i).trans (bounded a ha)
      mk_mem_product (cell_mem ((f a i).abs_re_le_norm.trans le))
        (cell_mem ((f a i).abs_im_le_norm.trans le))
  obtain ⟨S, subset, card_le, represents⟩ := sorts.exists_finset_representatives
  refine ⟨S, subset, ?_, fun a ha ↦ ?_⟩
  · have card_I : #I = 4 * m + 1 := by grind [Int.card_Icc]
    simpa [card_I, pow_mul, sq] using card_le
  · obtain ⟨b, hb, same⟩ := represents a ha
    exact ⟨b, hb, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ close (congrFun same i).symm⟩

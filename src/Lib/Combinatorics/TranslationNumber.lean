import Lib.Analysis.TensorPowerTrick

/-!
# Translation numbers

This file defines Poincaré's translation number for a group `G` that acts on the real line by lifts
of circle homeomorphisms, that is, by increasing bijections that commute with `t ↦ t + 1`. Only the
orbit `x g = g • 0` of the origin is recorded, with the property that the integer part of
`x i - x j` is unchanged when `i` and `j` are multiplied on the left by the same element
(`CircleLiftOrbit`). An element `g` has the translation number `r` if `x (g ^ n) - n * r` is
bounded (`HasTranslationNumber`). That of the identity is zero
(`HasTranslationNumber.eq_zero`), and `r` is at most the supremum of the displacements
(`HasTranslationNumber.le_of_sub_le`). These notions are used for the Milnor–Wood inequality
in `New.Curves.SharpMordell.MilnorWood`.

Reference: Poincaré, Sur les courbes définies par les équations différentielles, J. Math. Pures
Appl. (4) 1, 1885, last part; Ghys, Groups acting on the circle, Enseign. Math. 47, 2001, §5.
-/

/-- An orbit on the line: a map `x` from the group `G` to `ℝ` whose differences have left-invariant
integer parts. The model is the orbit of `0` under an action of `G` by lifts of
orientation-preserving circle homeomorphisms; the simplest example is a homomorphism to `ℝ`. -/
structure CircleLiftOrbit (G : Type*) [Group G] where
  /-- The point of the line to which a group element moves the origin. -/
  toFun : G → ℝ
  /-- The integer part of the difference of two points is invariant under left multiplication. -/
  floor_sub (g i j : G) : ⌊toFun (g * i) - toFun (g * j)⌋ = ⌊toFun i - toFun j⌋

namespace CircleLiftOrbit

variable {G : Type*} [Group G] (x : CircleLiftOrbit G) {g : G} {r : ℝ}

instance : CoeFun (CircleLiftOrbit G) fun _ ↦ G → ℝ := ⟨toFun⟩

/-- The element `g` has the translation number `r` for the orbit `x`: the difference
`x (g ^ n) - n * r` is bounded. So `r` is the mean displacement of `g` along the line. -/
def HasTranslationNumber (g : G) (r : ℝ) : Prop := ∃ C, ∀ n : ℕ, |x (g ^ n) - n * r| ≤ C

variable {x}

/-- The identity has the translation number zero. -/
theorem HasTranslationNumber.eq_zero (h : x.HasTranslationNumber 1 r) : r = 0 := by
  obtain ⟨C, near⟩ := h
  refine abs_nonpos_iff.1 (le_of_forall_nat_mul_le_add (c := |x 1| + C) fun (n : ℕ) ↦ ?_)
  calc n * |r| = |x 1 - (x (1 ^ n) - n * r)| := by simp
    _ ≤ |x 1| + C := by grw [abs_sub, near]
    _ = _ := by simp

/-- **The displacements bound the translation number.** Let `g` have the translation number `r` for
the orbit `x`, and let `s : G → ℝ` be at least `x - 1`. If all displacements `s (g k) - s k` are at
most `a`, then so is `r`. -/
theorem HasTranslationNumber.le_of_sub_le {s : G → ℝ} {a : ℝ} (h : x.HasTranslationNumber g r)
    (lower : ∀ k, x k - 1 ≤ s k) (step : ∀ k, s (g * k) - s k ≤ a) : r ≤ a := by
  -- The number `s (gⁿ)`, and with it `x (gⁿ)`, is at most `n a` plus a constant.
  obtain ⟨C, near⟩ := h
  refine le_of_forall_nat_mul_le_add (c := C + 1 + s 1) fun (n : ℕ) ↦ ?_
  have telescope : s (g ^ n) - s 1 ≤ n * a := by
    induction n with
    | zero => simp
    | succ n ih => grind [pow_succ', step (g ^ n)]
  linarith [neg_le_of_abs_le (near n), lower (g ^ n)]

end CircleLiftOrbit

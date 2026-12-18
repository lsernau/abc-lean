import New.Zeta.HeightUpperBound.Tree.Step
import New.Zeta.HeightUpperBound.Tree.OddPullback

/-!
# Four lines with the weights `q + 1, q, q, q + 1` are semistable

This file proves the semistability statement that `FourLines` uses to compute one step (`Step`) in
the upper bound for heights behind the Castelnuovo–Severi inequality for primes. The model is the
trivial bundle of rank two on `ℙ¹` with the lines `X, X + Y, X - Y, Y` at `0, 1, -1, ∞`, of
parabolic weights `a` at `0, ∞` and `b` at `± 1`. The proof works in the filtration cone of a number
field with `I = √-1` (a CAT(0) cone, `x ∔ y` twice the midpoint, any rank): lines become points
`y s` of one norm, any two of sum `m` (`IsLinePair`), the fibres of an analogue of `𝒪(-1)`.

Main result (`isSemistable_wall`): on the *wall* `a = b + 1`, `b ≥ 0` real, the Harder–Narasimhan
filtration is constant (`IsSemistable`). Idea: at odd `(a, b)` a rational map that fixes the four
points to these orders gives a line subbundle `ξ` that exceeds the slope by one (a *peak*,
`IsPeak`). The filtration
is 1-Lipschitz in the weights, so towards a peak it changes by a multiple of `ξ`. The wall passes
between the peaks `(1, 1), (3, 1), (3, 3), …`, and consecutive `ξ`, `ξ'` have the sum `m`, as their
maps take `I` to `I` and `-I`; this propagates semistability (`IsSemistable.add_of_isPeak`). For
rank two and integer weights compare the multiarrangements of type B₂ (Abe–Numata 2012).
-/

open CatZeroCone Finset NumberField ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightUpperBound

section Lines

variable {X : Type*} [CatZeroCone X] {m u u' : X} {ρ : ℝ}

local notation "σ" => ‖m‖ ^ 2 / 2

variable (m ρ u u') in
/-- Two points `u`, `u'` of equal norm `ρ` with the sum `m`. Example: in a plane let `u`, `u'` be
the filtrations with the jump one on two different lines and zero on the quotients; then `m` has the
jump one on the whole plane. We call `u`, `u'` *lines* and `m` the *plane*. -/
structure IsLinePair : Prop where
  /-- The norm of the first point. -/
  left : ‖u‖ = ρ
  /-- The norm of the second point. -/
  right : ‖u'‖ = ρ
  /-- The sum in the cone. -/
  sum : u ∔ u' = m

namespace IsLinePair

variable (h : IsLinePair m u u' ρ) (a b : ℝ≥0)
include h

theorem symm : IsLinePair m u' u ρ := ⟨h.right, h.left, (coneAdd_comm ..).trans h.sum⟩

/-- For lines `u`, `u'` of norm `ρ` and sum `m`, the inner product of `u'` with `a u ∔ b u'` is
`a (σ - ρ²) + b ρ²`, where `σ = ‖m‖² / 2`. In particular `⟪u', u⟫ = σ - ρ²`. -/
theorem inner_eq : ⟪u', a • u ∔ b • u'⟫ = a * (σ - ρ ^ 2) + b * ρ ^ 2 := by
  have splits : Splits u u' u' := by
    simp only [Splits, coneAdd_comm u, inner_self_coneAdd, inner_self, add_comm]
  rw [splits.smul_pair a b, CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right,
    inner_self, ← h.symm.sum, norm_coneAdd_sq, h.left, h.right]
  ring

/-- Equal multiples of the two lines make a multiple of the plane:
`(a + b) u ∔ b u' = a u ∔ b m`. -/
theorem add_smul_coneAdd : (a + b) • u ∔ b • u' = a • u ∔ b • m := by
  rw [← h.symm.sum, smul_coneAdd, coneAdd_comm (a • u), coneAdd_smul_coneAdd_smul, coneAdd_comm,
    add_comm]

/-- A line has the inner product `‖m‖² / 2` with the plane. -/
theorem inner_sum : ⟪u, m⟫ = σ := by simpa [h.symm.sum] using h.symm.inner_eq 1 1

/-- Add to both lines a point `n` whose inner product with each is half that with the plane. The two
sums add up to `m ∔ 2 n`, and the number `2 ρ² - ‖m‖² / 2`, half the squared distance of the lines,
is the same when computed from `u ∔ n` and `m ∔ 2 n`. This number is the degree bound in
`isSemistable_wall`, so that theorem can be applied after adding `n`. -/
theorem coneAdd {n : X} (left : ⟪m, n⟫ = 2 * ⟪u, n⟫) (right : ⟪m, n⟫ = 2 * ⟪u', n⟫) :
    u ∔ n ∔ (u' ∔ n) = m ∔ (2 : ℝ≥0) • n ∧
      2 * ‖u ∔ n‖ ^ 2 - ‖m ∔ (2 : ℝ≥0) • n‖ ^ 2 / 2 = 2 * ρ ^ 2 - σ := by
  have splits : Splits u u' n := by
    simp only [Splits, h.sum, inner_comm n]
    linarith
  constructor
  · simpa [h.sum, one_add_one_eq_two] using coneAdd_smul_coneAdd_coneAdd_smul splits 1 1
  · simp [norm_coneAdd_sq, CatZeroCone.inner_smul_right, CatZeroCone.norm_smul, left, h.left]
    ring

end IsLinePair

end Lines

section Weights

variable {K ι : Type} [Field K] [Infinite K] [Fintype ι] {M : RankModule K} {X : Type*}
  [CatZeroCone X] [WeightCone K M X] {m : X} {ρ : ℝ} {ν : ι ↪ OnePoint K} {x : ι → X}
  {w α β : ι → ℝ≥0} {t : ℝ≥0} {ξ ξ' : LimitBundleFiltration X}

-- The number `σ` is the inner product of a line with the plane, and `H w` is the Harder–Narasimhan
-- filtration of the lines `x v` with the weights `w v` at the points `ν v`.
local notation "σ" => ‖m‖ ^ 2 / 2
local notation "H" w:max => hnFiltration ν (w • x)

variable (m ν x w ξ) in
/-- The weights `w` are a *peak* of instability, witnessed by the filtration `ξ`: it has finite
degree, and its parabolic degree for the weights `w v • x v` at `ν v` is at least
`(c - 1) ‖m‖² / 2 + 2 ‖ξ‖²`, where `c = ∑ w v / 2` is the slope. In rank two (`‖ξ‖² = 1`,
`‖m‖² = 2`) `ξ` is a line subbundle whose parabolic degree exceeds `c` by at least one. The bound is
the value of `⟪ξ, (c - 1) m ∔ 2 ξ⟫` when `⟪ξ, m⟫ = ‖m‖² / 2`. -/
def IsPeak : Prop :=
  ξ.HasFiniteDegree ∧ ((∑ v, w v) / 2 - 1) * σ + 2 * ‖ξ‖ ^ 2 ≤ parabolicDegree ν (w • x) ξ

/-- At a peak of slope `c + 1` the parabolic degree is at least `c σ + 2 ‖ξ‖²`, `σ = ‖m‖² / 2`. -/
theorem IsPeak.le_parabolicDegree (peak : IsPeak m ν x w ξ) {c : ℝ≥0}
    (total : ∑ v, w v = c + 2 + c) : c * σ + 2 * ‖ξ‖ ^ 2 ≤ parabolicDegree ν (w • x) ξ := by
  grw [← peak.2, total]
  exact le_of_eq (by push_cast; ring)

section Climb

variable (norm : ∀ v, ‖x v‖ = ρ) (hα : ∑ v, α v = 2)
include hα

/-- Adding `t α`, where `α` has the sum two, raises the sum of the weights by `2 t`. -/
theorem sum_add_smul : ∑ v, (w + t • α) v = ∑ v, w v + 2 * t := by
  simp [sum_add_distrib, ← mul_sum, hα, mul_comm]

include norm

/-- Adding `t α` to the weights of points of norm `ρ`, where `α` has the sum two, moves the points
`w v • x v` by `2 t ρ` in all. -/
theorem sum_dist_add_smul : ∑ v, dist (((w + t • α) • x) v) ((w • x) v) = (2 * t :) * ρ := by
  simp [← smul_coneAdd_smul, dist_comm (_ ∔ _), dist_self_coneAdd, CatZeroCone.norm_smul, norm,
    ← hα, sum_mul, mul_comm (t : ℝ)]

variable (hξ : IsLinePair (const m) ξ' ξ ρ)
include hξ

/-- **The filtration on a segment that ends at a peak changes by multiples of `ξ`.** This computes
the filtration near the wall from a known starting point `w`. Let the points `x v` and the
filtrations `ξ`, `ξ'` have the norm `ρ`, and let `ξ' ∔ ξ` be the constant `m`. Let the weights `w`
have the sum `p + q` and the Harder–Narasimhan filtration `p ξ' ∔ q ξ`. Let the weights `α` have the
sum two, and let `w + T α` be a peak for `ξ` (`IsPeak`), where `q + 2 T = p + 2`. Then for `t ≤ T`
the weights `w + t α` have the filtration `p ξ' ∔ (q + 2 t) ξ`: all added weight goes to `ξ`. At
`t = T` this is `p m ∔ 2 ξ`. -/
theorem IsPeak.hnFiltration_add {T p q : ℝ≥0} (peak : IsPeak m ν x (w + T • α) ξ)
    (start : H w = p • ξ' ∔ q • ξ) (total : ∑ v, w v = p + q) (rise : q + 2 * T = p + 2)
    (le : t ≤ T) : H (w + t • α) = p • ξ' ∔ (q + 2 * t) • ξ := by
  -- The filtration moves at most as fast as the weighted lines. With `T = t + r`, its inner product
  -- with `ξ` rises by `2 T ‖ξ‖²` up to the peak and by at most `2 r ‖ξ‖²` after `t`, so by at least
  -- `2 t ‖ξ‖²` before. This is equality in Cauchy–Schwarz for a move of at most `2 t ‖ξ‖`.
  obtain rfl : ‖ξ‖ = ρ := hξ.right
  have top : ∑ v, (w + T • α) v = p + 2 + p := by
    rw [sum_add_smul hα, total, add_assoc, rise, add_comm]
  have gain := calc ⟪ξ, H w⟫ + 2 * T * ‖ξ‖ ^ 2
    _ = p * (σ - ‖ξ‖ ^ 2) + q * ‖ξ‖ ^ 2 + 2 * T * ‖ξ‖ ^ 2 := by
        rw [start, hξ.inner_eq, norm_const]
    _ = p * σ + 2 * ‖ξ‖ ^ 2 := by
        rify at rise
        linear_combination ‖ξ‖ ^ 2 * rise
    _ ≤ ⟪ξ, H (w + T • α)⟫ :=
        (peak.le_parabolicDegree top).trans (parabolicDegree_le_inner_hnFiltration _ _ peak.1)
  obtain ⟨r, rfl⟩ := exists_add_of_le le
  have rest : ⟪ξ, H (w + (t + r) • α)⟫ - ⟪ξ, H (w + t • α)⟫ ≤ ‖ξ‖ * ((2 * r :) * ‖ξ‖) := by
    grw [inner_sub_inner_le, dist_hnFiltration_le, add_smul, ← add_assoc, sum_dist_add_smul norm hα]
    exact dist_nonneg
  have first : ⟪ξ, H w⟫ + (2 * t :) * ‖ξ‖ ^ 2 ≤ ⟪ξ, H (w + t • α)⟫ := by
    push_cast at gain rest ⊢
    linarith
  have near : dist (H (w + t • α)) (H w) ≤ (2 * t :) * ‖ξ‖ := by
    grw [dist_hnFiltration_le, sum_dist_add_smul norm hα]
  rw [eq_coneAdd_smul_of_dist_le near first, start, coneAdd_smul_coneAdd_smul]

/-- **Semistability along a diagonal between two peaks.** Let the points `x v` have the norm `ρ` and
the inner product `‖m‖² / 2` with `m`. Let `α` and `β` have the sum two and disjoint supports, as
the indicators of two disjoint pairs of points do. Let `w` be semistable, and let `w + α` and
`w + α + 2 β` be peaks (`IsPeak`) for filtrations `ξ`, `ξ'` of norm `ρ` whose sum is the constant
`m`. Then `w + t α + t β` is semistable for `t ≤ 1`. -/
theorem IsSemistable.add_of_isPeak (half : ∀ v, ⟪x v, m⟫ = σ) (hβ : ∑ v, β v = 2)
    (apart : ∀ v, α v = 0 ∨ β v = 0) (start : IsSemistable m ν x w)
    (peak : IsPeak m ν x (w + α) ξ) (peak' : IsPeak m ν x (w + α + (2 : ℝ≥0) • β) ξ')
    (le : t ≤ 1) : IsSemistable m ν x (w + t • α + t • β) := by
  -- Add `α`, add `t β`, and remove `r α` for `r = 1 - t`. Let `c` be the slope of `w`.
  obtain rfl : ‖ξ‖ = ρ := hξ.right
  obtain ⟨r, eq⟩ := exists_add_of_le le
  set c := (∑ v, w v) / 2
  have total : ∑ v, w v = c + c := (add_halves _).symm
  have total' : ∑ v, (w + α) v = c + 2 + c := by simp [sum_add_distrib, total, hα, add_right_comm]
  have bottom : H w = c • ξ' ∔ c • ξ := by rw [← smul_coneAdd, hξ.sum, ← const_smul, ← start]
  -- Go up to the first peak, and across towards the second.
  have up {s : ℝ≥0} (le : s ≤ 1) : H (w + s • α) = c • ξ' ∔ (c + 2 * s) • ξ :=
    IsPeak.hnFiltration_add norm hα hξ (by rwa [one_smul]) bottom total (by ring) le
  have top : H (w + α) = (c + 2) • ξ ∔ c • ξ' := by simpa [coneAdd_comm] using up le_rfl
  set n := (c + 2 * t) • m
  have across := calc H (w + α + t • β)
    _ = (c + 2) • ξ ∔ (c + 2 * t) • ξ' :=
        peak'.hnFiltration_add norm hβ hξ.symm top total' (by ring) (le.trans one_le_two)
    _ = (2 * r + (c + 2 * t)) • ξ ∔ (c + 2 * t) • ξ' := by
        congr 2
        linear_combination 2 * eq
    _ = (2 * r) • ξ ∔ const n := by rw [hξ.symm.add_smul_coneAdd, const_smul]
  -- On the way down to `w'` the weighted lines move by `2 r ‖ξ‖`.
  set w' := w + t • α + t • β
  have down : w + α + t • β = w' + r • α := by
    rw [add_right_comm _ (t • β), add_assoc w (t • α), ← add_smul, ← eq, one_smul]
  have near : ∑ v, dist (((w + α + t • β) • x) v) ((w' • x) v) ≤ (2 * r :) * ‖ξ‖ := by
    rw [down, sum_dist_add_smul norm hα]
  -- The parabolic degree `P` of `ξ` falls by `2 r ‖ξ‖²`, as it rose on the way up.
  let P (w : ι → ℝ≥0) := parabolicDegree ν (w • x) ξ
  have before := calc P (w + t • α)
    _ ≤ ⟪ξ, H (w + t • α)⟫ := parabolicDegree_le_inner_hnFiltration _ _ peak.1
    _ = c * (σ - ‖ξ‖ ^ 2) + (c + 2 * t :) * ‖ξ‖ ^ 2 := by rw [up le, hξ.inner_eq, norm_const]
    _ = c * σ + 2 * t * ‖ξ‖ ^ 2 := by push_cast; ring
  have falls := calc ((2 * r :) * ‖ξ‖ ^ 2 : ℝ)
    _ = (c * σ + 2 * ‖ξ‖ ^ 2) - (c * σ + 2 * t * ‖ξ‖ ^ 2) := by
        rify at eq ⊢
        linear_combination -2 * ‖ξ‖ ^ 2 * eq
    _ ≤ P (w + α) - P (w + t • α) := sub_le_sub (peak.le_parabolicDegree total') before
    _ = P (w + α + t • β) - P w' := by
        -- The degrees cancel, and at each point only one of `α`, `β` changes the weight.
        simp only [P, parabolicDegree, sub_sub_sub_cancel_right, ← sum_sub_distrib]
        congr! 1 with v
        obtain zero | zero := apart v <;> simp [w', zero]
  -- So the summand `2 r ξ` is removed, and `n` is left. It is the constant that `w'` should have.
  have expected : ((∑ v, w' v) / 2) • m = n := by
    rw [sum_add_smul hβ, sum_add_smul hα, total, add_assoc, add_add_add_comm, add_self_div_two]
  have sees : ∑ v, ⟪(w' • x) v, n⟫ = ‖n‖ ^ 2 := by
    rw [← inner_self]
    exact expected ▸ sum_inner_eq half _
  rw [IsSemistable, expected]
  exact hnFiltration_eq_const_of_le_sub across near falls sees.ge

end Climb

variable {ν : Option (Fin 3) ↪ OnePoint K} {x : Option (Fin 3) → X}
  (hx : Pairwise fun v w => IsLinePair m (x v) (x w) ρ)
include hx

/-- Let any two of four points `x v` be lines of the plane `m` (`IsLinePair`), and let `u`, `u'` be
those with the indices `0` and `∞`. The weights `a u, b u', b u, a u'` at the marked points with the
indices `0, 1, -1, ∞` (`partner` chooses the line) are semistable wherever the points `ν` lie, as
both lines have the total weight `a + b`. -/
theorem isSemistable_partner (a b : ℝ≥0) : IsSemistable m ν (x <| partner ·) (onAxes a b) := by
  -- Each of the two lines has the total weight `a + b`, and their sum is `m`.
  have data (v) : onAxes a b v • x (partner v) =
      v.elim 0 ![a, 0, b] • x (some 0) ∔ v.elim a ![0, b, 0] • x none := by
    fin_cases v <;> simp [partner]
  rw [← (hx (Option.some_ne_none 0)).sum]
  refine isSemistable_of_eq_smul_coneAdd_smul data ?_ ?_ <;>
    simp [Fin.sum_univ_succ, ← add_assoc, add_div, ← two_mul]

/-- Let any two of the four points `x v` at `v = 0, 1, -1, ∞` be lines of the plane `m`
(`IsLinePair`), and let the weights `q + 1, q, q, q + 1` (the *wall*, `onAxes (q + 1) q`) be
semistable for all `q`. Give each line the weight `t`, which alone may be unstable, and add at `v`
half of `x (partner v)`, that is of `x 0, x ∞, x 0, x ∞`, and any multiple `c v` of the plane. These
weights of a step, `t x v ∔ x (partner v) / 2 ∔ c v m`, have the constant Harder–Narasimhan
filtration `(2 t + 1 + ∑ c v) m`. -/
theorem hnFiltration_eq_const_of_wall (wall : ∀ q, IsSemistable m ν x (onAxes (q + 1) q))
    (t : ℝ≥0) (c : Option (Fin 3) → ℝ≥0) :
    hnFiltration ν (fun v => t • x v ∔ (2⁻¹ : ℝ≥0) • x (partner v) ∔ c v • m) =
      const ((2 * t + 1 + ∑ v, c v) • m) := by
  -- At `± 1` equal multiples of the two lines make a multiple of the plane.
  have half (v) := (hx (exists_ne v).choose_spec.symm).inner_sum
  have join {v w} (ne : v ≠ w) := (hx ne).add_smul_coneAdd
  obtain large | small := le_total 2⁻¹ t
  · -- For `t = q + 1 / 2` the weights `q + 1, q, q, q + 1` remain beside `m / 2` at `± 1`.
    obtain ⟨q, rfl⟩ := le_iff_exists_add'.1 large
    have data (v) : (q + 2⁻¹) • x v ∔ (2⁻¹ : ℝ≥0) • x (partner v) ∔ c v • m =
        onAxes (q + 1) q v • x v ∔ (onAxes 0 2⁻¹ v + c v) • m := by
      fin_cases v <;>
        simp [partner, join, coneAdd_smul_coneAdd_smul, smul_coneAdd_smul, add_assoc, ← two_mul]
    rw [funext data, (wall q).coneAdd half]
    simp [Fin.sum_univ_succ]
    ring_nf
  · -- For `t = 1 / 2 - d` only multiples of two lines remain beside `t • m` at `± 1`.
    obtain ⟨d, eq⟩ := le_iff_exists_add'.1 small
    have data (v) : t • x v ∔ (2⁻¹ : ℝ≥0) • x (partner v) ∔ c v • m =
        onAxes (2⁻¹ + t) d v • x (partner v) ∔ (onAxes 0 t v + c v) • m := by
      fin_cases v <;>
        simp [partner, eq, coneAdd_comm (t • x _), join, coneAdd_smul_coneAdd_smul,
          smul_coneAdd_smul]
    rw [funext data, (isSemistable_partner hx _ d).coneAdd fun _ => half _]
    congr 2
    simp [Fin.sum_univ_succ]
    linear_combination eq.symm

/-- **Semistability from peaks.** Let any two of the four points `x v` be lines of norm `ρ` and sum
`m`. The weights `q + 1, q, q, q + 1` at `0, 1, -1, ∞` are semistable for real `q ≥ 0`, if for all
natural numbers `i`, `a` the odd weights `2 (i + a) + 1` at `0, ∞` and `2 i + 1` at `± 1` are peaks
(`IsPeak`) for filtrations `ξ i a`, and any `ξ i 0` and `ξ j 1` have the norm `ρ` and add up to the
constant `m`. -/
theorem isSemistable_wall_of_isPeak {ξ : ℕ → ℕ → LimitBundleFiltration X}
    (hξ : ∀ i j, IsLinePair (const m) (ξ i 0) (ξ j 1) ρ)
    (peak : ∀ i a : ℕ, IsPeak m ν x (onAxes (2 * (i + a) + 1) (2 * i + 1)) (ξ i a)) (q : ℝ≥0) :
    IsSemistable m ν x (onAxes (q + 1) q) := by
  -- All weights are combinations of the indicators `A` of `0, ∞` and `B` of `± 1`.
  let A : _ → ℝ≥0 := onAxes 1 0
  let B : _ → ℝ≥0 := onAxes 0 1
  have split (a b : ℝ≥0) : onAxes a b = a • A + b • B :=
    funext fun v => by fin_cases v <;> simp [A, B]
  have apart (v) : A v = 0 ∨ B v = 0 := by fin_cases v <;> simp [A, B]
  have sum_A : ∑ v, A v = 2 := by norm_num [A, Fin.sum_univ_succ]
  have sum_B : ∑ v, B v = 2 := by norm_num [B, Fin.sum_univ_succ]
  replace peak (i a : ℕ) {w} (odd : w = (2 * (i + a) + 1 : ℝ≥0) • A + (2 * i + 1 : ℝ≥0) • B) :
      IsPeak m ν x w (ξ i a) := by
    rw [odd, ← split]
    exact peak i a
  have norm (v) : ‖x v‖ = ρ := (hx (exists_ne v).choose_spec.symm).left
  have half (v) : ⟪x v, m⟫ = σ := (hx (exists_ne v).choose_spec.symm).inner_sum
  -- The wall consists of the weights `W q`. From `W k`, `k` an integer, raise the even weight by
  -- one to reach a peak, then the other by two.
  let W (q : ℝ≥0) := (q + 1) • A + q • B
  have climb (k : ℕ) (start : IsSemistable m ν x (W k)) {q : ℝ≥0} (low : k ≤ q) (high : q ≤ k + 1) :
      IsSemistable m ν x (W q) := by
    obtain ⟨t, rfl⟩ := exists_add_of_le low
    have le : t ≤ 1 := le_of_add_le_add_left high
    obtain ⟨i, even | odd⟩ := k.even_or_odd'
    · -- The peaks are `(2 i + 1, 2 i + 1)` and `(2 i + 3, 2 i + 1)`.
      have first : IsPeak m ν x (W k + B) (ξ i 0) := peak i 0 (by subst even; module)
      have second : IsPeak m ν x (W k + B + (2 : ℝ≥0) • A) (ξ i 1) :=
        peak i 1 (by subst even; module)
      rw [show W (k + t) = W k + t • B + t • A by module]
      exact start.add_of_isPeak norm sum_B (hξ i i).symm half sum_A (fun v => (apart v).symm)
        first second le
    · -- The peaks are `(2 i + 3, 2 i + 1)` and `(2 i + 3, 2 i + 3)`.
      have first : IsPeak m ν x (W k + A) (ξ i 1) := peak i 1 (by subst odd; module)
      have second : IsPeak m ν x (W k + A + (2 : ℝ≥0) • B) (ξ (i + 1) 0) :=
        peak (i + 1) 0 (by subst odd; module)
      rw [show W (k + t) = W k + t • A + t • B by module]
      exact start.add_of_isPeak norm sum_A (hξ (i + 1) i) half sum_B apart first second le
  have integer (k : ℕ) : IsSemistable m ν x (W k) := by
    induction k with
    | zero =>
      -- Only the lines at `0` and `∞` have a weight, and they are their own partners.
      have data : A • x = A • (x <| partner ·) :=
        funext fun v => by fin_cases v <;> simp [A, partner]
      simpa [W, IsSemistable, data] using! isSemistable_partner hx 1 0
    | succ k ih => exact_mod_cast climb k ih le_self_add le_rfl
  -- Climb from the integer part of `q`.
  rw [split]
  exact climb ⌊q⌋₊ (integer _) (Nat.floor_le zero_le) (Nat.lt_floor_add_one q).le

end Weights

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {m : X} {ρ : ℝ}

local notation "σ" => ‖m‖ ^ 2 / 2

/-- **The weights `q + 1, q, q, q + 1` at `0, 1, -1, ∞` (the *wall*) are semistable** for real
`q ≥ 0`, on the lines of a pencil. Let `I² = -1` in the integers `𝓞 L` of a number field. Take
points `y s`, `s ∈ 𝓞 L ∪ {∞}`, of norm `ρ`, any two of sum `m`, and put `σ = ‖m‖² / 2`. They are to
come from one `η`, which the conclusion does not mention: a limit of filtrations of the trivial
bundle by subbundles, with the fibre `y s` at each finite `s` and `⟪η, m⟫ ≥ σ`. It has finite
degree, and for triples `(s, y', b)` in a set `Test`, at distinct points `s`, its parabolic degree
for the weights `y'` is at least `∑ b - Δ` (`MeetsConditions`). Here `Test` contains all
`(s, y s, ρ²)`, and the degree bound has `Δ ≤ 2 ρ² - σ`. Example: the line subbundle spanned by
`X + s Y` at `s`, with `ρ² = 1`, `‖m‖² = 2` and `Δ = 1`. -/
theorem isSemistable_wall {η : LimitBundleFiltration X} {Test Δ} (meets : η.MeetsConditions Test Δ)
    {y : OnePoint (𝓞 L) → X} {I : 𝓞 L} (sq_eq : I ^ 2 = -1)
    (passes : ∀ s : 𝓞 L, η.fibre (s : L) = y s) (sees : σ ≤ ⟪η, const m⟫)
    (tests : ∀ s, Test s (y s) (ρ ^ 2)) (hy : Pairwise fun s s' => IsLinePair m (y s) (y s') ρ)
    (degree : Δ ≤ 2 * ρ ^ 2 - σ) (q : ℝ≥0) :
    IsSemistable m (fourMarkedPoints L) (y ∘ fourMarkedPoints _) (onAxes (q + 1) q) := by
  -- The odd weights `e i a` are peaks for pull-backs `ξ i a` of `η` by maps of degree `d i a` and
  -- orders `e i a`. These pass through `y (± I)` at `I`, obey the same bound for the product with
  -- `m`, and multiply the local degrees `ρ²` by the orders.
  let e (i a : ℕ) : _ → ℝ≥0 := onAxes (2 * (i + a) + 1) (2 * i + 1)
  let d (i a : ℕ) : ℝ := 4 * i + 2 * a + 1
  have pullback (i a : ℕ) : ∃ φ : RationalMap L,
      (η.pullback φ).fibre (I : L) = y ((-1) ^ a * I :) ∧
      ∑ v, e i a v * ρ ^ 2 - d i a * Δ ≤
        parabolicDegree (fourMarkedPoints L) (e i a • y ∘ fourMarkedPoints _) (η.pullback φ) := by
    obtain ⟨φ, fibre, tested⟩ := meets.exists_le_parabolicDegree sq_eq i a
    exact ⟨φ, fibre.trans (passes _), tested _ _ fun _ => tests _⟩
  choose φ fibre bound using pullback
  let ξ (i a) := η.pullback (φ i a)
  have finite (i a) : (ξ i a).HasFiniteDegree := meets.finite.pullback _
  have norm (i a) : ‖ξ i a‖ = ρ := by
    rw [← norm_fibre _ (I : L), fibre, (hy (OnePoint.coe_ne_infty _)).left]
  have half (i a) : σ ≤ ⟪ξ i a, const m⟫ := sees.trans (η.inner_const_le_inner_pullback ..)
  have sum (i j) : const m = ξ i 0 ∔ ξ j 1 := by
    -- The two filtrations are at least as far apart as two lines.
    have apart := calc ⟪ξ i 0, ξ j 1⟫
      _ ≤ ⟪(ξ i 0).fibre (I : L), (ξ j 1).fibre (I : L)⟫ :=
          inner_le_inner_fibre _ (fibre_eq_limitFibre ..).symm
      _ = ⟪y I, y (-I :)⟫ := by simp [ξ, fibre]
      _ = σ - ρ ^ 2 := by
          simpa using (hy (OnePoint.coe_injective.ne (by grind : -I ≠ I))).inner_eq 1 0
    refine eq_coneAdd_of_norm_sq_add_le_inner ?_
    simp only [norm_const, norm, inner_comm (const m)]
    -- `2 σ + 2 ρ² + 2 (σ - ρ²) ≤ 2 (σ + σ)`
    linarith [half i 0, half j 1]
  refine isSemistable_wall_of_isPeak (hy.comp_of_injective (fourMarkedPoints _).injective)
    (fun i j => ⟨norm i 0, norm j 1, (sum i j).symm⟩) (fun i a => ⟨finite i a, ?_⟩) q
  -- The parabolic degree is at least `d σ + 2 ρ²`, as the orders have the sum `2 d + 2`.
  have total : ∑ v, (e i a v : ℝ) = 2 * d i a + 2 := by
    simp [e, d, Fin.sum_univ_succ]
    ring
  calc ((∑ v, e i a v) / 2 - 1) * σ + 2 * ‖ξ i a‖ ^ 2
    _ = (2 * d i a + 2) * ρ ^ 2 - d i a * (2 * ρ ^ 2 - σ) := by
        rw [NNReal.coe_sum, total, norm]
        ring
    _ ≤ ∑ v, e i a v * ρ ^ 2 - d i a * Δ := by grw [← sum_mul, total, degree]
    _ ≤ _ := bound i a

end HeightUpperBound

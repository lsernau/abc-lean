import Lib.Analysis.Sequence.Summable

/-!
# The isoperimetric inequality for polygons

This file proves that a closed plane polygon of length `L`, possibly with infinitely many edges,
encloses a signed area `A` with `4 π A ≤ L²` (`lp.isoperimetric_inequality`). The edges are an
absolutely summable family of vectors `(x i, y i)` of sum zero. They are traversed in decreasing
order of given real numbers `a i`, and edges with the same number are replaced by their sum. Then
`2 A` is the antisymmetric part `orderForm a x y - orderForm a y x` of a discrete iterated integral.

The proof shows by induction that `4 A + cot θ * |chord|² ≤ ρ² θ` for a finite open polygon shorter
than `ρ θ`, where `θ < π` and `A` is the area between the polygon and its chord. This inequality is
preserved when two polygons are joined, and is an equality for the arcs of a circle of diameter `ρ`.
A limit gives the result, which is used in `Lib.Analysis.Sequence.ProbabilityDistribution`.

Reference: the classical isoperimetric inequality; for polygons, A. Siegel, An isoperimetric theorem
in plane geometry, 2003.
-/

open Finset Filter Topology
open Complex (I mul_im)
open Real (cot)
open scoped ComplexConjugate Real lp

/-! ### Open polygons with finitely many edges -/

/-- For `0 < θ < π` one has `cot θ ≤ 1 / θ`. -/
theorem Real.cot_le_inv {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < π) : cot θ ≤ θ⁻¹ := by
  -- The sine is concave on `[0, π]`, so `cos θ ≤ sin θ / θ`.
  have concave : cos θ ≤ slope sin 0 θ := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt
    (by simp [pi_nonneg]) ⟨hθ₀.le, hθ.le⟩ hθ₀ (hasDerivAt_sin θ)
  have sin_pos := sin_pos_of_pos_of_lt_pi hθ₀ hθ
  grw [cot_eq_cos_div_sin, concave]
  simp [slope, field]

/-- If `a, b > 0` and `a + b < π`, then
`2 im (z̄ w) + cot (a + b) |z + w|² ≤ cot a |z|² + cot b |w|²`. This is the induction step of
`isoperimetric_inequality_open_polygon`, which joins two polygons with chords `z` and `w`. -/
theorem Complex.cot_add_mul_norm_add_sq_le (z w : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < π) :
    2 * (conj z * w).im + Real.cot (a + b) * ‖z + w‖ ^ 2 ≤
      Real.cot a * ‖z‖ ^ 2 + Real.cot b * ‖w‖ ^ 2 := by
  -- By the addition formulas the difference is a square times a positive number.
  have sin_a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have sin_b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have sin_ab := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab
  rw [← sub_nonneg]
  calc 0 ≤ ‖(Real.cot a + I) * z - (Real.cot b - I) * w‖ ^ 2 *
        (Real.sin a * Real.sin b / Real.sin (a + b)) := by positivity
    _ = _ := by
      simp [Complex.sq_norm, normSq_apply, -ofReal_cot, Real.cot_eq_cos_div_sin,
        Real.cos_add, -ofReal_div, -ofReal_cos, -ofReal_sin]
      field_simp
      rw [Real.sin_add]
      ring

variable {ι : Type*} (a : ι → ℝ)

/-- Twice the signed area between an open polygon and its chord, by the shoelace formula. The edges
are the `v i` with `i ∈ s`, taken in decreasing order of the numbers `a i`; edges with the same
number count as their sum. -/
noncomputable def doubleArea (v : ι → ℂ) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if a j < a i then (conj (v i) * v j).im else 0

/-- **Isoperimetric inequality for open polygons.** A finite polygon shorter than `ρ θ`, where
`θ < π`, satisfies `4 A + cot θ * |chord|² ≤ ρ² θ`; here `A` is the signed area between the polygon
and its chord. An arc of length `ρ θ` on a circle of diameter `ρ` gives equality. -/
theorem isoperimetric_inequality_open_polygon (v : ι → ℂ) (s : Finset ι) {ρ θ : ℝ} (hρ : 0 < ρ)
    (short : ∑ i ∈ s, ‖v i‖ / ρ < θ) (hθ : θ < π) :
    2 * doubleArea a v s + cot θ * ‖∑ i ∈ s, v i‖ ^ 2 ≤ ρ ^ 2 * θ := by
  classical
  induction s using Finset.strongInduction generalizing θ with | H s ih =>
  by_cases order : ∀ i ∈ s, ∀ j ∈ s, ¬a j < a i
  · -- The edges are merged into one, and there is no area.
    have edge : ‖∑ i ∈ s, v i‖ ≤ ρ * θ := by grw [← div_le_iff₀' hρ, norm_sum_le, sum_div, short]
    have pos : 0 < θ := short.trans_le' (by positivity)
    calc _ = cot θ * ‖∑ i ∈ s, v i‖ ^ 2 := by simp +contextual [doubleArea, order]
      _ ≤ θ⁻¹ * (ρ * θ) ^ 2 := by grw [Real.cot_le_inv pos hθ, edge]
      _ = ρ ^ 2 * θ := by field
  -- Otherwise cut the polygon before `j` into two parts, with the chords `z` and `w`.
  obtain ⟨i, hi, j, hj, lt⟩ : ∃ i ∈ s, ∃ j ∈ s, a j < a i := by simpa using order
  let s₁ := {k ∈ s | a j < a k}
  let s₂ := {k ∈ s | ¬a j < a k}
  have split {M : Type} [AddCommMonoid M] (f : ι → M) : s.sum f = s₁.sum f + s₂.sum f :=
    (sum_filter_add_sum_filter_not ..).symm
  let z := ∑ k ∈ s₁, v k
  let w := ∑ k ∈ s₂, v k
  have before : ∀ k ∈ s₁, ∀ l ∈ s₂, a l < a k := by grind
  have after : ∀ l ∈ s₂, ∀ k ∈ s₁, ¬a k < a l := by grind
  have area : doubleArea a v s = doubleArea a v s₁ + doubleArea a v s₂ + (conj z * w).im := by
    simp +contextual [doubleArea, split, sum_add_distrib, before, after, z, w, sum_mul_sum, -mul_im]
    ring
  -- Divide the angle `θ` between the two parts.
  rw [split, ← lt_sub_iff_add_lt] at short
  obtain ⟨θ₁, short₁, short₂⟩ := exists_between short
  rw [lt_sub_comm] at short₂
  have pos₁ : 0 < θ₁ := short₁.trans_le' (by positivity)
  have pos₂ : 0 < θ - θ₁ := short₂.trans_le' (by positivity)
  have first := ih s₁ (filter_ssubset.2 ⟨j, hj, lt_irrefl _⟩) short₁ (by linarith)
  have second := ih s₂ (filter_ssubset.2 ⟨i, hi, not_not.2 lt⟩) short₂ (by linarith)
  have join := Complex.cot_add_mul_norm_add_sq_le z w pos₁ pos₂ (by linarith)
  rw [add_sub_cancel, ← split] at join
  linarith

/-! ### Closed polygons with a summable family of edges -/

namespace lp

/-- The sum of the terms `x j` of a summable family over the indices with `a j < a i`, as a
continuous linear form in `x`. For a probability it is the distribution function of `a`, taken from
the left, at `a i`. -/
noncomputable def massBelow (i : ι) : ℓ¹(ι, ℝ) →L[ℝ] ℝ :=
  integrate (fun j ↦ if a j < a i then 1 else 0) fun j ↦ by split_ifs <;> simp

/-- The number `massBelow a i x` is the sum of the `x j` with `a j < a i`. -/
theorem hasSum_massBelow (i : ι) (x : ℓ¹(ι, ℝ)) :
    HasSum (fun j ↦ x j * if a j < a i then 1 else 0) (massBelow a i x) :=
  hasSum_integrate _ x

theorem norm_massBelow_le (i : ι) : ‖massBelow a i‖ ≤ 1 := norm_integrate_le _

/-- The continuous bilinear form `∑ x i * y j` over the pairs with `a j < a i`, a discrete iterated
integral. The difference `orderForm a x y - orderForm a y x` is twice the signed area of the polygon
with edges `(x i, y i)`, taken in decreasing order of the `a i`. -/
noncomputable def orderForm : ℓ¹(ι, ℝ) →L[ℝ] ℓ¹(ι, ℝ) →L[ℝ] ℝ :=
  integrate (massBelow a) (norm_massBelow_le a)

/-- The number `orderForm a x y` is the sum of the `x i` times the mass of `y` below `i`. -/
theorem hasSum_orderForm (x y : ℓ¹(ι, ℝ)) :
    HasSum (fun i ↦ x i * massBelow a i y) (orderForm a x y) := by
  simpa using! (hasSum_integrate (norm_massBelow_le a) x).mapL (.apply ℝ ℝ y)

/-- The number `orderForm a x y` is the limit of the sums of `x i * y j` over the pairs with
`a j < a i` in a growing finite set of indices. -/
theorem tendsto_orderForm (x y : ℓ¹(ι, ℝ)) :
    Tendsto (fun s ↦ ∑ i ∈ s, ∑ j ∈ s, if a j < a i then x i * y j else 0) atTop
      (𝓝 (orderForm a x y)) := by
  -- The form is continuous, and these sums are its values on the truncations of `x` and `y`.
  classical
  have truncate (x : ℓ¹(ι, ℝ)) : HasSum (fun i ↦ lp.single 1 i (x i)) x :=
    lp.hasSum_single (by simp) x
  have limit := ((orderForm a).continuous₂.tendsto (x, y)).comp
    (Tendsto.prodMk_nhds (truncate x) (truncate y))
  refine limit.congr fun s ↦ ?_
  rw [sum_comm]
  simp [orderForm, massBelow]

/-- **Isoperimetric inequality.** The closed polygon with an absolutely summable family of edges
`v i = (x i, y i)`, taken in decreasing order of the `a i`, satisfies `4 π A ≤ L²`. Here `L` is the
sum of the lengths of the edges, and `2 A = orderForm a x y - orderForm a y x` is twice the signed
area. -/
theorem isoperimetric_inequality {x y : ℓ¹(ι, ℝ)} {v : ι → ℂ} (edges : ∀ i, x i + y i * I = v i)
    (closed : HasSum v 0) :
    2 * π * (orderForm a x y - orderForm a y x) ≤ (∑' i, ‖v i‖) ^ 2 := by
  set L := ∑' i, ‖v i‖
  -- Compare with a circle of any length `M > L`. The polygon is shorter than an arc of it.
  refine ge_of_tendsto ((continuous_pow 2).continuousWithinAt (s := Set.Ioi L))
    (eventually_nhdsWithin_of_forall fun M (lt : L < M) ↦ ?_)
  have pos : 0 < M := lt.trans_le' (by positivity)
  let ρ := M / π
  obtain ⟨θ, short, hθ⟩ : ∃ θ, L / ρ < θ ∧ θ < π := exists_between (by grw [lt]; simp [ρ, pos.ne'])
  have finite (s) : 2 * doubleArea a v s + cot θ * ‖∑ i ∈ s, v i‖ ^ 2 ≤ ρ ^ 2 * θ :=
    isoperimetric_inequality_open_polygon a v s (by positivity)
      (by grw [← sum_div, closed.summable.norm.sum_le_tsum s fun i _ ↦ norm_nonneg _, short]) hθ
  -- In the limit the areas tend to that of the whole polygon, and the chord vanishes.
  have area : Tendsto (doubleArea a v) atTop (𝓝 (orderForm a x y - orderForm a y x)) :=
    ((tendsto_orderForm a x y).sub (tendsto_orderForm a y x)).congr fun s ↦ by
      simp [doubleArea, ← edges, ← sum_sub_distrib, ite_sub_ite, ← sub_eq_add_neg]
  have chord := ((Tendsto.norm closed).pow 2).const_mul (cot θ)
  have limit : 2 * (orderForm a x y - orderForm a y x) ≤ ρ ^ 2 * θ := by
    simpa using le_of_tendsto' ((area.const_mul 2).add chord) finite
  calc _ ≤ π * (ρ ^ 2 * π) := by grw [mul_comm 2 π, mul_assoc, limit, hθ]
    _ = M ^ 2 := by field [ρ]

end lp

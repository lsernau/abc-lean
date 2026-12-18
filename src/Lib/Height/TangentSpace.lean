import Lib.Elimination.Derivation.Tangent
import Lib.Height.Absolute
import Lib.LinearAlgebra.Determinant.MaximalMinors

/-!
# Tangent vectors at points of projective space

Let `y` be a point of projective space over a field `F`, given by a vector of coordinates. Modulo
`y`, a tangent vector is determined by the values of the forms `y_l dy_m - y_m dy_l` (`wedge`). This
file writes these forms as `y_l y_m` times the logarithmic derivatives of the ratios `y_m / y_l`
(`wedge_eq_mul_div`), on vectors tangent to the small polynomial relations among the ratios
(`relationTangentSpace`). The minors of the forms on a tangent frame define a height for the
canonical class (`CanonicalClassHeightLE`). `New.Vojta.Inequality.Projective` bounds it from above,
and `Lib.Theta.Height.ArakelovInequality` from below.
-/

open MvPolynomial Matrix NumberField

namespace Size

variable {F κ : Type} [Field F] [Fintype κ] {y : κ → F}

/-- **The quotient rule** `y_l dy_m - y_m dy_l = y_l y_m dlog (y_m / y_l)`, in the chart `y a = 1`;
the left side is `wedge`. Here `u` is a vector at the tuple of all ratios `y_m / y_l`, tangent to
the equations of size `σ (s + 2)` of this tuple (`relationTangentSpace`), and `dy_l` is its
entry at `y_l / y_a`. Both sides are zero if `y_l` or `y_m` is zero. -/
theorem wedge_eq_mul_div {σ : GrowthScale} {s : ℕ} {S : Set F} {a : κ} (ha : y a = 1)
    {u : κ × κ → F} (tangent : u ∈ relationTangentSpace (σ (s + 2)) (fun p ↦ y p.2 / y p.1) S)
    (p : κ × κ) :
    wedge y (fun l ↦ u (a, l)) p = y p.1 * y p.2 * (u p / (y p.2 / y p.1)) := by
  -- A coordinate that is zero does not move.
  have fixed {l} (zero : y l = 0) : u (a, l) = 0 :=
    apply_eq_zero_of_eq_zero tangent (σ.one_le _) _ (by simp [zero])
  obtain ⟨l, m⟩ := p
  obtain hl | hl := eq_or_ne (y l) 0
  · simp [wedge_apply, hl, fixed hl]
  obtain hm | hm := eq_or_ne (y m) 0
  · simp [wedge_apply, hm, fixed hm]
  -- Differentiate the equation `y_m = (y_m / y_l) y_l`.
  have product_rule : u (a, m) = u (l, m) * y l + y m / y l * u (a, l) := by
    have kept := tangent (X (a, m) - X (l, m) * X (a, l)) (by small) (by simp [ha, hl])
    rw [map_sub, sub_eq_zero] at kept
    simpa [derivAlong_mul, ha] using kept
  rw [wedge_apply, product_rule]
  field

variable (y) in
/-- The height of `y` for the canonical class is at most `A`, on the variety with the parameters
`y ∘ e` that is defined by the equations of `y` over `S` of degree and logarithmic height at most
`n`. Precisely, there are vectors tangent to these equations and dual to the `m` parameters, on
which the `m × m` minors of the forms `y_l dy_k - y_k dy_l` have height at most `2 m h(y) + A`. -/
def CanonicalClassHeightLE [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι] (S : Set F) (n : ℕ)
    (A : ℝ) (e : ι → κ) : Prop :=
  ∃ v : ι → κ → F, (∀ b, v b ∈ relationTangentSpace n y S) ∧
    (∀ b i, v b (e i) = if b = i then 1 else 0) ∧
      absLogHeight (frameMinor y v) ≤ 2 * Fintype.card ι * absLogHeight y + A

end Size

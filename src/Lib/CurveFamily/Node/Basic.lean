import Lib.StableReduction.Stability.Existence
import Lib.Curve.CanonicalNorm.Basic

/-!
# Local coefficients of forms, and the depth of a place inside a node

This file defines how deep a point of a curve lies in the annulus above a node of a model. Let
`L / K` be a function field over an algebraically closed field and `M` a model over a valuation ring
`W` of `K`. A closed point of the special fibre is identified with its local ring, and `M.sp Q` is
the closed point to which a place `Q` of `L / K` specialises.

Against a differential `θ`, a form `a θⁿ` has at a place the value of `a` (`Place.formValue`). At a
closed point of a nodal model the dualising sheaf has a generator `θ`. It gives the form the local
coefficient `a` (`localCoeff`), with a value at each place above the point (`valueAt`). The
`dg / θ`, for `g` in the local ring, span the Jacobian ideal (`jacobianIdeal`). At a node
`x y = c` one has `θ = dx / x`, and this ideal is `(x, y)`. A place has depth at least `D` if the
ideal has absolute value at most `exp (-D)` there (`IsDeepAt`). So the depth is at most half the
thickness `-log |c|` of the node; `Lib.CurveFamily.Node.Depth` proves such a bound
(`IsNodal.boundsDepths`).

Reference: Deligne–Mumford, The irreducibility of the space of curves of given genus, 1969, §1 (the
dualising sheaf); Mumford, Stability of projective varieties, Enseign. Math. 1977, proof of Thm 5.10
(the image of `Ω` in `ω` is `(x, y) ω`).
-/

open IsLocalRing Module Pointwise WithZero

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]
  [IsFunctionField K L] (M : Model W L) {x φ : L} {n : ℕ}

/-! ### Values of forms and local coefficients -/

/-- Write the form `φ (dx)ⁿ` as `a θⁿ`, so `a = φ (dx / θ)ⁿ`. This is the value of `a` at the place
`Q`. It is linear in `φ`. -/
def Place.formValue (Q : Place K L) (θ : Ω[L⁄K]) (x : L) (n : ℕ) : L →ₗ[K] K :=
  Q.value ∘ₗ .mulRight K (formRatio (diff K x) θ ^ n)

/-- Change of the generator: if `a θⁿ = a' θ'ⁿ`, then `a = (θ' / θ)ⁿ a'`, and so for the values at a
place where `θ' / θ` and `a'` are regular. -/
theorem Place.formValue_eq_mul {Q : Place K L} {θ θ' : Ω[L⁄K]} (ne : θ' ≠ 0)
    (ratio : formRatio θ' θ ∈ Q.ring) (regular : φ * formRatio (diff K x) θ' ^ n ∈ Q.ring) :
    Q.formValue θ x n φ = Q.value (formRatio θ' θ) ^ n * Q.formValue θ' x n φ := by
  calc Q.formValue θ x n φ
      = Q.value (formRatio θ' θ ^ n * (φ * formRatio (diff K x) θ' ^ n)) := by
        rw [mul_left_comm, ← mul_pow, mul_comm (formRatio θ' θ), formRatio_mul_formRatio ne]
        rfl
    _ = _ := by
        rw [Q.value_mul Q.deg_eq_one (pow_mem ratio n) regular, Q.value_pow Q.deg_eq_one ratio]
        rfl

namespace Model

/-- The local coefficient `φ (dx / θ)ⁿ` of the form `φ (dx)ⁿ`, where `θ` is the chosen generator of
the dualising sheaf at the closed point `p`. -/
def localCoeff (p : Subalgebra W L) (x : L) (n : ℕ) (φ : L) : L :=
  φ * M.localDeriv p x ^ n

/-- The value of the form `φ (dx)ⁿ` at the place `Q`, against the chosen generator of the dualising
sheaf at the closed point below `Q`: the value at `Q` of the local coefficient. -/
def valueAt (Q : Place K L) (x : L) (n : ℕ) : L →ₗ[K] K :=
  Q.formValue (M.dualisingForm ∅ (M.sp Q)) x n

theorem valueAt_apply (Q : Place K L) :
    M.valueAt Q x n φ = Q.value (M.localCoeff (M.sp Q) x n φ) := rfl

/-! ### The Jacobian ideal and depths -/

/-- The Jacobian ideal of the local ring `p`, spanned by the `dg / θ` for `g ∈ p`, where `θ`
generates the dualising sheaf. It is `(x, y)` at a node `x y = c` and the unit ideal at a smooth
point. -/
def jacobianIdeal (p : Subalgebra W L) : Ideal p := .span ((↑) ⁻¹' (M.localDeriv p '' p))

variable {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v} (M : Model (v.valuationSubring hv) L)

/-- The place `Q` has depth at least `D`: one has `|dg / θ| ≤ exp (-D)` at `Q` for every `g` in the
local ring of the closed point below `Q`. Above a node `x y = c` this says that both `|x|` and `|y|`
are at most `exp (-D)` at `Q`. -/
def IsDeepAt (Q : Place K L) (D : ℝ) : Prop :=
  ∀ g ∈ M.sp Q, v (Q.value (M.localDeriv (M.sp Q) g)) ≤ Real.exp (-D)

/-- The number `δ` bounds the depths: `∑ 2 D i ≤ δ` whenever finitely many places above distinct
closed points have depths at least `D i > 0`. The total thickness `∑ -log |c|` of the nodes
`x y = c` is such a number. -/
def BoundsDepths (δ : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (Q : ι → Place K L) (D : ι → ℝ), (M.sp ∘ Q).Injective →
    (∀ i, 0 < D i ∧ M.IsDeepAt (Q i) (D i)) → ∑ i, 2 * D i ≤ δ

end Model

end Curve

import Lib.StableReduction.Defs
import Lib.Curve.Extension.Fibre
import Lib.Curve.Residue.Coefficient
import Lib.Valuation.AbsoluteValue.Basic
import Lib.NormedLattice.Wedge

/-!
# The canonical norm on pluricanonical forms

This file defines a norm on the pluricanonical forms of a curve over a nonarchimedean field, with no
choice of a model. Let `F` be a function field of one variable over an algebraically closed field
`Ω` with a nonarchimedean absolute value `v`, and let `x ∈ F` with `dx ≠ 0`. A form `φ (dx)ⁿ` of
weight `n` is represented by its coefficient `φ ∈ F`. A Gauss point (`ConstantReduction`) is an
extension of `v` to `F` whose residue field is transcendental over that of `v`.

At a Gauss point the norm of `dx` is `|dx / dz|`, for a function `z` whose residue has a nonzero
differential (`formNorm`). The canonical norm is the supremum of the sizes `|φ| |dx|ⁿ` (`size`) over
all Gauss points (`canonicalNorm`). On a nodal model its unit ball (`canonicalBall`) consists of the
sections of the `n`-th power of the dualising sheaf, so it serves to define the
Hodge bundles of a family of curves. `IsBranchSet` and `WeightedValuesLE` serve to compare it with
the values of `φ` at points.

Reference: Temkin, Metrization of differential pluriforms on Berkovich analytic spaces, 2016, arXiv
1410.3079, §8.1 (the Kähler seminorm; the weight norm of Mustață and Nicaise).
-/

open Real

noncomputable section

/-! ### The canonical norm -/

namespace Curve

variable {Ω F : Type*} [Field Ω] [Field F] [Algebra Ω F]

section

variable [IsAlgClosed Ω] [IsFunctionField Ω F]

namespace ConstantReduction

variable {v : AbsoluteValue Ω ℝ} {hv : IsNonarchimedean v}
  (V : ConstantReduction (v.valuationSubring hv) F)

/-- The size `|φ| |dx|ⁿ` of the form `φ (dx)ⁿ` at the Gauss point `V`, as a real number: the value
group of the valuation ring of `v` embeds in `ℝ≥0`. -/
def size (x : F) (n : ℕ) (φ : F) : NNReal :=
  (v.isEquiv_toValuation hv).valueGroupHom (V.norm φ * V.formNorm (diff Ω x) ^ n)

variable {x φ ψ : F} {m n : ℕ}

/-- A bound for the size by the absolute value of a constant, read in the value group. -/
theorem size_le_abs_iff {c : Ω} : (V.size x n φ : ℝ) ≤ v c ↔
    V.norm φ * V.formNorm (diff Ω x) ^ n ≤ (v.valuationSubring hv).valuation c := by
  simp [size, ← (v.isEquiv_toValuation hv).valueGroupHom_strictMono.le_iff_le, ← NNReal.coe_le_coe]

theorem size_smul (c : Ω) : (V.size x n (c • φ) : ℝ) = v c * V.size x n φ := by
  simp [size, V.norm_smul, mul_assoc]

theorem size_mul : V.size x (m + n) (φ * ψ) = V.size x m φ * V.size x n ψ := by
  simp [size, pow_add, mul_mul_mul_comm]

theorem size_pow : V.size x (n * m) (φ ^ m) = V.size x n φ ^ m := by
  simp [size, pow_mul, mul_pow]

end ConstantReduction

/-- The canonical norm of the form `φ (dx)ⁿ` at the absolute value `v`: the supremum of
`|φ| |dx|ⁿ` over all Gauss points over `v`. By convention it is zero if `v` is archimedean or if
these sizes are unbounded. -/
def canonicalNorm (v : AbsoluteValue Ω ℝ) (x : F) (n : ℕ) (φ : F) : ℝ :=
  ⨆ (hv : IsNonarchimedean v) (V : ConstantReduction (v.valuationSubring hv) F), V.size x n φ

/-- The lattice of integral forms over the valuation ring `W`: the regular forms `φ (dx)ⁿ` that have
norm at most one at every Gauss point over `W`. If `W` is the valuation ring of `v`, this is the
unit ball of the canonical norm at `v`. -/
def canonicalBall (W : ValuationSubring Ω) (x : F) (n : ℕ) : Submodule W F where
  carrier := {φ ∈ pluricanonical Ω x n
    | ∀ V : ConstantReduction W F, V.norm φ * V.formNorm (diff Ω x) ^ n ≤ 1}
  add_mem' hφ hψ :=
    ⟨add_mem hφ.1 hψ.1, fun V ↦ by grw [V.norm.map_add, max_mul, hφ.2, hψ.2, max_self]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' a φ hφ := ⟨Submodule.smul_mem _ a.1 hφ.1, fun V ↦ by
    grw [Subring.smul_def, V.norm_smul, W.valuation_le_one, one_mul, hφ.2]⟩

/-- The form `η (dx)ⁿ` has no pole of order `n` modulo the valuation ring `W`: on each branch `c` (a
Gauss point with a place of its residue field) the quotient `η (dx)ⁿ / θⁿ` vanishes, if the form `θ`
of norm one reduces to a form with a simple pole at `c`. For `n ≥ 1` a section of `ωⁿ` on a nodal
model has this property if it vanishes at the nodes. -/
def HasNoPoleOfOrder (W : ValuationSubring Ω) (x : F) (n : ℕ) (η : F) : Prop :=
  ∀ (c : Branch W F) θ, c.1.formNorm θ = 1 → c.2.ordForm (c.1.redForm θ) = -1 →
    c.ring.valuation (η * formRatio (diff Ω x) θ ^ n) < 1

end

/-! ### Branch values -/

/-- The `b i` are a branch set of `x`: the function `x` is nonconstant, and the `b i` are distinct
constants that include all its finite branch values. They may include other constants too. The
notion is meant for `dx ≠ 0`. -/
structure IsBranchSet (x : F) {σ : Type*} (b : σ → Ω) : Prop where
  transcendental : Transcendental Ω x
  injective : Function.Injective b
  /-- The form `dx` has order zero wherever `x` is finite and takes none of the values `b i`. -/
  ordForm_diff_eq_zero {P : Place Ω F} :
    P.1 x ≤ 1 → (∀ i, P ∉ fibre Ω x (b i)) → P.ordForm (diff Ω x) = 0

/-- The weighted values of `φ` with exponent `m` are at most `A`: at each place `Q` where `x` has a
value `z` other than the `b i`, the number `|φ(Q)|` times the `m`-th power of the distance from `z`
to the nearest `b i` is at most `A`. The absolute value `v` may be archimedean. -/
def WeightedValuesLE (v : AbsoluteValue Ω ℝ) (x : F) {σ : Type*} (b : σ → Ω) (m : ℕ) (φ : F)
    (A : ℝ) : Prop :=
  ∀ z ∉ Set.range b, ∀ Q ∈ fibre Ω x z, ∃ i, v (Q.value φ) * v (z - b i) ^ m ≤ A

end Curve

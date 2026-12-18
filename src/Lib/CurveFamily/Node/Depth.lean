import Lib.CurveFamily.HodgeBundle
import Lib.CurveFamily.Node.Equation
import Lib.CurveFamily.Node.Interpolation

/-!
# The depth of places above a node

This file bounds how far places of a curve can lie inside the nodes of a model, in terms of the
thicknesses of the nodes. Let `M` be a nodal model of a function field `F / Ω` in one variable at a
nonarchimedean absolute value `v` of the algebraically closed field `Ω`, and let `θ` be a local
generator of its dualising sheaf. A place `Q` of `F` has depth at least `D` (`IsDeepAt`) if
`|dg / θ| ≤ exp (-D)` at `Q` for all `g` regular at the point below `Q`. Above a node `x y = c`, of
thickness `-log |c|`, this says `|x|, |y| ≤ exp (-D)`. A place of positive depth lies above a node
(`IsDeepAt.mem_nodes`).

Twice the total depth of places above distinct nodes is at most the total thickness
(`IsNodal.boundsDepths`), as `c` lies in the square of the ideal of all `dg / θ`. In
characteristic zero the values of a section of `ωⁿ` at two places of depth `D` above one node agree
up to `exp (-D / 4)` (`IsNodal.abs_valueAt_sub_le`), as both are near one constant. Over the
algebraic closure of `ℂ(t)`, a function that bounds the depths in this way at every place is a
global depth bound (`IsGlobalDepthBound`); the boundary term of Noether's formula
(`Lib.CurveFamily.Mumford.Formula`) is one.
-/

open IsLocalRing Module GeometricField NormedLattice Real nonZeroDivisors

noncomputable section

namespace Curve

/-! ### One node -/

namespace Model

variable {Ω F : Type*} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsFunctionField Ω F]
  {v : AbsoluteValue Ω ℝ} {hv : IsNonarchimedean v} {M : Model (v.valuationSubring hv) F}
  {Q Q' : Place Ω F} {D : ℝ}

theorem IsDeepAt.mono (deep : M.IsDeepAt Q D) {D' : ℝ} (le : D' ≤ D) : M.IsDeepAt Q D' :=
  fun g hg ↦ (deep g hg).trans (exp_le_exp.2 (neg_le_neg le))

/-- At a place of depth at least `D`, every member of the Jacobian ideal (spanned by all `dg / θ`)
has absolute value at most `exp (-D)`. -/
theorem IsDeepAt.abs_le {p} (deep : M.IsDeepAt Q D) (hQ : M.sp Q = p) {g : p}
    (hg : g ∈ M.jacobianIdeal p) : v (evalAt hQ g) ≤ exp (-D) := by
  let I := (v.toValuation hv).leIdeal (.mk _ (exp_nonneg (-D)))
  have le : M.jacobianIdeal p ≤ I.comap (evalAt hQ) :=
    Ideal.span_le.2 fun g ⟨h, mem, eq⟩ ↦ by
    simpa only [hQ, eq] using! deep h (hQ.ge mem)
  exact le hg

/-- At a place of depth at least `D`, the members of the `n`-th power of the Jacobian ideal have
absolute value at most `exp (-D) ^ n`. -/
theorem IsDeepAt.abs_le_pow {p} (deep : M.IsDeepAt Q D) (hQ : M.sp Q = p) {n : ℕ} {g : p}
    (hg : g ∈ M.jacobianIdeal p ^ n) : v (evalAt hQ g) ≤ exp (-D) ^ n := by
  induction hg using Submodule.pow_induction_on_left' with
  | algebraMap g => exact pow_zero (exp (-D)) ▸ (evalAt hQ g).2
  | add _ _ _ _ _ le le' => simpa using hv.abs_add_le le le'
  | mem_mul f hf _ _ _ le =>
    grw [map_mul, MulMemClass.coe_mul, map_mul, deep.abs_le hQ hf, le, pow_succ']

/-- On a nodal model a place of positive depth lies above a node, since at a smooth point the
Jacobian ideal is the unit ideal. -/
theorem IsDeepAt.mem_nodes (deep : M.IsDeepAt Q D) (hM : M.IsNodal) (pos : 0 < D) :
    M.sp Q ∈ M.nodes := by
  obtain ⟨s, hs⟩ := hM.exists_isBranchUniformizer (M.sp Q)
  by_contra smooth
  have top : M.jacobianIdeal (M.sp Q) = ⊤ := Ideal.eq_top_of_isUnit_mem _ (hM.localDerivation_mem s)
    (hs.isUnit_localDerivation hM (M.exists_point_eq_sp Q) smooth)
  simpa [pos.not_ge] using deep.abs_le rfl (g := 1) (top.ge trivial)

variable (hM : M.IsNodal)
include hM

/-- **The thicknesses bound the depths.** At each node `p` let `c p` be a nonzero constant in the
square of the Jacobian ideal, as `c` is for `x y = c`; then `-log |c p|` stands for the thickness.
If places above distinct closed points have the depths `D i` (`IsDeepAt`: all `|dg / θ|` are at most
`exp (-D i)` there), then `∑ 2 D i ≤ ∑ -log |c p|`. -/
theorem IsNodal.boundsDepths {c : Subalgebra (v.valuationSubring hv) F → (v.valuationSubring hv)⁰}
    (hc : ∀ p ∈ M.nodes, algebraMap _ p (c p).1 ∈ M.jacobianIdeal p ^ 2) :
    M.BoundsDepths (∑ p ∈ M.finite_nodes.toFinset, -log (v (c p))) := by
  -- At a place of depth `D` the members of the square of the Jacobian ideal `J`, among them `c p`,
  -- have absolute value at most `exp (-2 D)`.
  classical
  intro ι _ Q D injective deep
  have node (i) : M.sp (Q i) ∈ M.nodes := (deep i).2.mem_nodes hM (deep i).1
  have term_le (i) : 2 * D i ≤ -log (v (c (M.sp (Q i)))) := by
    have size : v (c (M.sp (Q i))) ≤ exp (-D i) ^ 2 := by
      simpa only [AlgHom.commutes] using! (deep i).2.abs_le_pow rfl (hc _ (node i))
    rwa [le_neg, log_le_iff_le_exp (v.pos (by simp)), two_mul, neg_add, exp_add, ← sq]
  -- The places lie above distinct nodes, and the other nodes have nonnegative terms.
  exact Finset.sum_le_sum_of_injOn _ injective.injOn (by simpa [Set.range_subset_iff] using node)
    (fun i _ ↦ term_le i) fun p _ _ ↦ neg_nonneg.2 (log_nonpos (v.nonneg _) (c p).1.2)

/-- In characteristic zero, let two places lie above the same closed point, where `θ` generates `ω`,
and have depth at least `D > 0` (`IsDeepAt`: all `|dg / θ|` are at most `exp (-D)` there). Let
`φ (dx)ⁿ = a θⁿ` be an integral form (`canonicalBall`, the sections of `ωⁿ` on the model). Then the
values of `a` at the two places differ by at most `exp (-D / 4)` in absolute value. -/
theorem IsNodal.abs_valueAt_sub_le [CharZero Ω] (pos : 0 < D)
    (deep : M.IsDeepAt Q D) (deep' : M.IsDeepAt Q' D) (same : M.sp Q' = M.sp Q)
    {x φ : F} {n : ℕ} (hφ : φ ∈ canonicalBall (v.valuationSubring hv) x n) :
    v (M.valueAt Q x n φ - M.valueAt Q' x n φ) ≤ exp (-D / 4) := by
  -- The point is a node. Both values of the coefficient `a` are near a constant `c`, because
  -- `(a - c)⁴` lies in the Jacobian ideal.
  obtain ⟨c, mem⟩ := hM.exists_sub_pow_four_mem_jacobianIdeal (deep.mem_nodes hM pos)
    ⟨_, hM.localCoeff_mem hφ (M.exists_point_eq_sp Q)⟩
  have near {P} (deep : M.IsDeepAt P D) (hP : M.sp P = M.sp Q) :
      v (M.valueAt P x n φ - c) ≤ exp (-D / 4) :=
    le_of_pow_le_pow_left₀ four_ne_zero (exp_nonneg _) <| by
      simpa [valueAt_apply, hP, coe_evalAt, ← exp_nat_mul, mul_div_cancel₀]
        using deep.abs_le hP mem
  simpa using hv.abs_sub_le (near deep rfl) (near deep' same)

end Model

/-! ### The places of the algebraic closure of `ℂ(t)` -/

variable {F : Type*} [Field F] [Algebra Ω F] [IsFunctionField Ω F]

variable (F) in
/-- A global depth bound for a curve `F` over the algebraic closure `Ω` of `ℂ(t)`: a function `δ` on
the places of `Ω` such that, on some stable model at `v`, twice the sum of the depths of places
above distinct closed points is at most `δ v`. The example is the total thickness of the nodes, the
boundary term in Noether's formula. -/
def IsGlobalDepthBound (δ : GeometricField.Place → ℝ) : Prop :=
  ∀ v, ∃ M : Model v.ring F, M.IsStable ∅ ∧ M.BoundsDepths (δ v)

/-- A global depth bound is nonnegative, as it bounds the depths of the empty family. -/
theorem IsGlobalDepthBound.nonneg {δ} (h : IsGlobalDepthBound F δ) (v) : 0 ≤ δ v :=
  have ⟨_, _, bounds⟩ := h v
  by simpa using bounds (ι := Empty) nofun nofun nofun nofun

end Curve

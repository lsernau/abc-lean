import Lib.CurveFamily.Node.Depth

/-!
# Depth near the nodes of a stable model, read on pluricanonical forms

The folder `NodeValue` supplies the part of the bound for `ω²` that sees the nodes. At a singular
fibre the Kodaira–Spencer class has a pole, but this pole is a combination of values at the nodes.
This file defines what that means (`IsDeepPair`, `BoundedByDeepPairs`). `NodeValue.Scheme`, to be
read next, has the main theorem, the form of it over a number field (`exists_boundedByDeepPairs`).

Let `F` be a function field of one variable over an algebraically closed field `Ω` with a
nonarchimedean absolute value `v`, `M` a stable model over the valuation ring, and `θ` a local
generator of the dualising sheaf `ω`. The points above a node `X Y = c` form the annulus
`|c| < |X| < 1`, and a point has *depth* `D` if `|X|, |Y| ≤ exp (-D)`; so `D` is at most its
logarithmic distance from the nearer end, and `2 D` at most the *thickness* `-log |c|`. The
definition (`Model.IsDeepAt`) asks `|dg/θ| ≤ exp (-D)` for all functions `g` regular at the
specialisation. This is the same: for `θ = dX/X` the `dg/θ` generate the ideal `(X, Y)`, as
`dX/θ = X`, `dY/θ = -Y`. Above a smooth point some `dg/θ` is a unit, so no depth is positive.

The sections of `ω⁶` have all values and first derivatives at a place and separate points. So they
detect the depth (`IsStable.isDeepAt_of_forall`; a derivative at a zero is again the value of a
form, `IsNodal.valueAt_div_eq_value_localDeriv`) and whether two places lie above one point
(`IsStable.sp_eq_of_abs_valueAt_lt_one`). `CanonicalClass.ChangeOfField` needs this: the model is
not given by formulas in the constants of the curve, while forms, their zeros and their norms can be
copied.
-/

open IsLocalRing Module Real NormedLattice Set

namespace Curve

/-! ### Quotients by a form with a simple pole

A *branch* (`Branch`) is a branch of the special fibre at a point, and has nothing to do with the
branch values of `x`. It is a Gauss point, the valuation at a component of the special fibre of some
model, with a place of its residue field; two branches pass through a node, `X = 0` and `Y = 0` on
`X Y = 0`. Let `ω` have norm one, and a reduction with a simple pole there. -/

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsFunctionField Ω F]
  {W : ValuationSubring Ω} {b : Branch W F} {α ω : Ω[F⁄Ω]}
  (one : b.1.formNorm ω = 1) (pole : b.2.ordForm (b.1.redForm ω) = -1)
include one pole

/-- The quotient by `ω` of an integral form `α` is integral, and its reduction vanishes at the
branch to at least one order more than that of `α`. -/
theorem Branch.redValuation_formRatio_le (le : b.1.formNorm α ≤ 1) : formRatio α ω ∈ b.1.ring ∧
    b.redValuation (formRatio α ω) ≤ .exp (-1 - b.2.ordForm (b.1.redForm α)) := by
  refine ⟨b.1.norm_le_one_iff.1 ((b.1.norm_formRatio one α).trans_le le), ?_⟩
  rw [Branch.redValuation, b.1.red_formRatio one le, ← pole]
  exact b.2.valuation_formRatio_le (b.1.redForm_ne_zero_iff.2 one) _

/-- A logarithmic form has at most a simple pole, so its quotient by `ω` is regular. -/
theorem IsIntegralLogForm.formRatio_mem (hα : IsIntegralLogForm b.ring α) :
    formRatio α ω ∈ b.ring := by
  obtain ⟨mem, le⟩ := b.redValuation_formRatio_le one pole
    (IsIntegralLogForm.formNorm_le_one (hα.imp fun _ ↦ .imp_left And.left))
  exact ⟨mem, le.trans (WithZero.exp_le_exp.2 (by linarith [hα.neg_one_le_ordForm]))⟩

/-- The differential of a regular function has no pole, so its quotient by `ω` vanishes. -/
theorem Branch.valuation_formRatio_diff_lt_one {g : F} (hg : g ∈ b.ring) :
    b.ring.valuation (formRatio (diff Ω g) ω) < 1 := by
  obtain ⟨mem, le⟩ := b.redValuation_formRatio_le one pole (b.1.formNorm_diff_le_one hg.1)
  have regular : 0 ≤ b.2.ordForm (b.1.redForm (diff Ω g)) :=
    b.1.redForm_diff hg.1 ▸ b.2.ordForm_diff_nonneg hg.2
  exact b.valuation_lt_one_iff.2 ⟨mem, le.trans_lt (WithZero.exp_lt_exp.2 (by omega))⟩

end Curve

namespace Curve.Model

variable {Ω F ι : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsFunctionField Ω F]
  {v : AbsoluteValue Ω ℝ} {hv : IsNonarchimedean v} (M : Model (v.valuationSubring hv) F) {x : F}

/-! ### Pairs of deep places

For a fixed nonconstant `x`, a function `φ` stands for the form `φ (dx)ⁿ` of *weight* `n`. The form
is *integral* if it is regular and its canonical norm is at most one (`canonicalBall`). This does
not mention `M`, but on each nodal model it means being a section of `ωⁿ`
(`IsNodal.mul_mem_sections_iff`). Notation:
* `M.sp Q` is the closed point to which the place `Q` specialises, given by its local ring;
* `M.localDeriv` is the derivation `g ↦ dg/θ` at such a point;
* if `φ (dx)ⁿ = a θⁿ`, then `M.localCoeff` is `a` and `M.valueAt Q` is `a(Q)`;
* `M.IsStable ∅` says that `M` is stable, with no marked points. -/

/-- A deep pair: two places of depth `D` above one closed point, which on a nodal model is a node if
`D > 0`. The example is the pair of points `X = Y = ±γ` above a node `X Y = γ²`, with
`|γ| = exp (-D)`. -/
structure IsDeepPair (D : ℝ) (Q : Bool → Place Ω F) : Prop where
  isDeepAt (s) : M.IsDeepAt (Q s) D
  sp_eq : M.sp (Q true) = M.sp (Q false)

variable (x) in
/-- The linear forms `ξ i` on quadratic differentials are small, except for a contribution from some
nodes: there are deep pairs `Q j` of depths `D j` such that, for each `i` and each integral `η`,
  `|ξ i η| ≤ exp β`, or `|ξ i η| ≤ exp A · |η (Q)|` for a member `Q` of some pair.
In `LocalKodairaSpencerBound` the number `A` is `β + r`. Nothing is asked of a pair with `D j ≤ 0`;
this allows depths to be lowered by an error term when the curve is replaced by a close copy.

The example is the Kodaira–Spencer class of `d/dt` at a singular fibre `t = 0` of a stable family,
with `|t| = exp (-1)`. It has a simple pole, whose residue at `η` is a combination of the values of
`η` at the nodes `X Y = t ^ m`. So `β = 0` and `A = 1` serve, with the pairs `X = Y = ±t ^ (m / 2)`
of depths `m / 2`. -/
def BoundedByDeepPairs {κ : Type*} (ξ : κ → Dual Ω F) (β A : ℝ) (D : ι → ℝ) : Prop :=
  ∃ Q : ι → _, (∀ j, 0 < D j → M.IsDeepPair (D j) (Q j)) ∧
    ∀ i, ∀ η ∈ canonicalBall (v.valuationSubring hv) x 2,
      v (ξ i η) ≤ exp β ∨ ∃ j s, v (ξ i η) ≤ exp A * v (M.valueAt (Q j s) x 2 η)

variable {M} in
/-- The bounds `exp β` and `exp A` may be raised and the depths lowered; the same pairs serve. -/
theorem BoundedByDeepPairs.mono {κ : Type*} {ξ : κ → Dual Ω F} {β β' A A' : ℝ} {D D' : ι → ℝ}
    (h : M.BoundedByDeepPairs x ξ β A D) (β_le : β ≤ β') (A_le : A ≤ A')
    (D_le : ∀ j, 0 < D' j → D' j ≤ D j) : M.BoundedByDeepPairs x ξ β' A' D' := by
  obtain ⟨Q, pairs, bound⟩ := h
  refine ⟨Q, fun j pos ↦ ?_, fun i η hη ↦ ?_⟩
  · obtain ⟨deep, same⟩ := pairs j (pos.trans_le (D_le j pos))
    exact ⟨fun s ↦ (deep s).mono (D_le j pos), same⟩
  · grw [← β_le, ← A_le]
    exact bound i η hη

/-! ### Values, depths and points, read on forms -/

variable {M} {Q : Place Ω F} {n : ℕ} {φ : F} {D : ℝ} (hx : diff Ω x ≠ 0)
include hx

namespace IsNodal

variable (hM : M.IsNodal)
include hM

/-- As `θ` has no zero or pole at `Q`, the coefficient of a form has the order of the form. -/
theorem valuation_localCoeff (Q : Place Ω F) :
    Q.1 (M.localCoeff (M.sp Q) x n φ) = Q.1 φ / .exp ((n • divForm (diff Ω x)) Q) := by
  simp [localCoeff, hM.valuation_localDeriv hx, ← WithZero.exp_nsmul, div_eq_mul_inv]

/-- The coefficient of a form is regular at `Q` if and only if the form is. -/
theorem valuation_localCoeff_le_one_iff :
    Q.1 (M.localCoeff (M.sp Q) x n φ) ≤ 1 ↔ Q.1 φ ≤ .exp ((n • divForm (diff Ω x)) Q) := by
  rw [hM.valuation_localCoeff hx, div_le_one₀ WithZero.exp_pos]

section

variable (regular : Q.1 φ ≤ .exp ((n • divForm (diff Ω x)) Q))
include regular

/-- A form that is regular at `Q` has the value zero if and only if it vanishes there, which is a
condition on orders and does not mention the model. -/
theorem valueAt_eq_zero_iff :
    M.valueAt Q x n φ = 0 ↔ Q.1 φ < .exp ((n • divForm (diff Ω x)) Q) := by
  rw [valueAt_apply,
    Q.value_eq_zero_iff Q.deg_eq_one ((hM.valuation_localCoeff_le_one_iff hx).2 regular),
    hM.valuation_localCoeff hx, div_lt_one₀ WithZero.exp_pos]

/-- The value of a power of a form that is regular at `Q` is the power of its value. -/
theorem valueAt_pow (m : ℕ) :
    M.valueAt Q x (n * m) (φ ^ m) = M.valueAt Q x n φ ^ m := by
  rw [valueAt_apply, localCoeff, pow_mul, ← mul_pow]
  exact Q.value_pow Q.deg_eq_one ((hM.valuation_localCoeff_le_one_iff hx).2 regular) m

/-- **The derivative of a form at a zero is the value of a form of the next weight.** Write a
form regular at `Q` as `φ (dx)ⁿ = a θⁿ` with the local generator `θ` of `ω`, and let `a (Q) = 0`.
Let `(deg x)! ≠ 0` in `Ω` (`IsTame`), and let `y = x - c` have the order `e ≠ 0` at `Q`, so that
`dx / (e y)` has a simple pole of residue one. Then the product `φ (dx)ⁿ · dx / (e y)` is regular at
`Q`, with the value `(da / θ)(Q)`. -/
theorem valueAt_div_eq_value_localDeriv [IsTame Ω x] (zero : M.valueAt Q x n φ = 0)
    {c y} (hy : y = x - algebraMap Ω F c) (ne : Q.ord y ≠ 0) :
    let ψ := φ / (Q.ord y * y)
    Q.1 ψ ≤ .exp (((n + 1) • divForm (diff Ω x)) Q) ∧
      M.valueAt Q x (n + 1) ψ = Q.value (M.localDeriv (M.sp Q) (M.localCoeff (M.sp Q) x n φ)) := by
  -- The field `δ = d / θ` is regular at `Q`, and `e` is not zero in `Ω`.
  intro ψ
  set δ := M.localDeriv (M.sp Q)
  set a := M.localCoeff (M.sp Q) x n φ
  have keeps : Set.MapsTo δ Q.ring Q.ring :=
    (Q.mapsTo_ring_iff hx δ).2 (hM.valuation_localDeriv hx Q).le
  have vanishes : Q.1 a < 1 :=
    (Q.value_eq_zero_iff Q.deg_eq_one ((hM.valuation_localCoeff_le_one_iff hx).2 regular)).1 zero
  have tame : (Q.ord y : Ω) ≠ 0 :=
    IsTame.intCast_ne_zero ne (by simpa [hy] using Q.abs_ord_sub_algebraMap_le x c)
  -- The coefficient of the product is `a δ y / (e y)`.
  have coefficient : ψ * δ x ^ (n + 1) = (Q.ord y : Ω)⁻¹ • (a * δ y / y) := by
    rw [show δ y = δ x by simp [hy], Algebra.smul_def, map_inv₀, map_intCast]
    unfold ψ a localCoeff
    ring
  have derivative := Q.mem_fibre_value Q.deg_eq_one (keeps vanishes.le)
  have value : Q ∈ fibre Ω (ψ * δ x ^ (n + 1)) (Q.value (δ a)) := by
    simpa [coefficient, tame] using
      smul_mem_fibre (Q.mul_logDeriv_mem_fibre keeps vanishes derivative y) (Q.ord y : Ω)⁻¹
  exact ⟨(hM.valuation_localCoeff_le_one_iff hx).1 (fibre.valuation_le_one value),
    fibre.value_eq value⟩

end

omit hx in
/-- On a nodal model an integral form is an integral multiple of `θⁿ` at each place. -/
theorem abs_valueAt_le_one (Q : Place Ω F) (hφ : φ ∈ canonicalBall (v.valuationSubring hv) x n) :
    v (M.valueAt Q x n φ) ≤ 1 :=
  (evalAt rfl ⟨_, hM.localCoeff_mem hφ (M.exists_point_eq_sp Q)⟩).2

omit hx in
/-- **Forms that vanish at the nodes.** Let an integral form of weight `n > 0` have a value of size
below one at some place above each node of a nodal model. Then its reductions have no pole of order
`n` (`HasNoPoleOfOrder`). -/
theorem hasNoPoleOfOrder (hn : n ≠ 0) (hφ : φ ∈ canonicalBall (v.valuationSubring hv) x n)
    (small : ∀ p ∈ M.nodes, ∃ Q, M.sp Q = p ∧ v (M.valueAt Q x n φ) < 1) :
    HasNoPoleOfOrder (v.valuationSubring hv) x n φ := by
  -- At the point `p` below the branch `b` the quotient by `ωⁿ` is `a rⁿ`, where the coefficient `a`
  -- and `r = θ / ω` are regular at `b`.
  intro b ω one pole
  let p := M.point b
  have hp := M.branchesAt_nonempty b
  have hθ := hM.isDualisingGeneratorAt_dualisingForm b
  have subset := M.point_subset_ring b
  let a := M.localCoeff p x n φ
  let r := formRatio (M.dualisingForm ∅ p) ω
  have chain (g) : formRatio (diff Ω g) ω = M.localDeriv p g * r :=
    (formRatio_mul_formRatio hθ.ne_zero ..).symm
  rw [chain, mul_pow, ← mul_assoc]
  change b.ring.valuation (a * r ^ n) < 1
  have a_mem : a ∈ p := hM.localCoeff_mem hφ hp
  by_cases node : p ∈ M.nodes
  · -- At a node `a` has a small value at a place above, so it vanishes at `b`.
    obtain ⟨Q, hQ, lt⟩ := small p node
    rw [valueAt_apply, hQ] at lt
    have a_lt : b.ring.valuation a < 1 :=
      (evalAt_mem_maximalIdeal_iff hQ rfl (g := ⟨a, a_mem⟩)).1
        ((ValuationSubring.valuation_lt_one_iff ..).2 (v.valuation_lt_one_iff.2 lt))
    have r_mem : r ∈ b.ring := (hθ.isIntegralLogForm _ subset).formRatio_mem one pole
    exact mul_comm a _ ▸ b.ring.valuation_mul_lt_one (pow_mem r_mem n) a_lt
  · -- At a smooth point some `du / θ` is a unit, and `du / ω` vanishes. So does `r`.
    obtain ⟨u, hu⟩ := hM.exists_isBranchUniformizer p
    have unit : b.ring.valuation (M.localDeriv p u) = 1 :=
      (isUnitIn_iff_isUnit.2 (hu.isUnit_localDerivation hM hp node)).valuation_eq_one subset
    have r_lt : b.ring.valuation r < 1 := by
      simpa [chain, unit] using b.valuation_formRatio_diff_lt_one one pole (subset u.2)
    exact b.ring.valuation_mul_lt_one (subset a_mem) (by simpa using pow_lt_one' r_lt hn)

end IsNodal

namespace IsStable

variable (hM : M.IsStable ∅)
include hM

/-- **The depth is read on forms.** On a stable model a place `Q` has depth `D` if
`|da / θ| ≤ exp (-D)` at `Q` for the integral forms `a θ⁶` that vanish at `Q`. The weight 6 is large
enough for `a` to have the value and the first derivative of any regular function. -/
theorem isDeepAt_of_forall (small : ∀ φ ∈ canonicalBall (v.valuationSubring hv) x 6,
    let a := M.localCoeff (M.sp Q) x 6 φ
    Q.value a = 0 → v (Q.value (M.localDeriv (M.sp Q) a)) ≤ exp (-D)) : M.IsDeepAt Q D := by
  -- Take `a` with the value and the derivative of `g - g(Q)`.
  intro g hg
  have regular : g - algebraMap Ω F (Q.value g) ∈ M.sp Q :=
    sub_mem hg (algebraMap_mem _ (evalAt rfl ⟨g, hg⟩))
  obtain ⟨φ, hφ, value, -, derivative⟩ := hM.exists_valueAt_eq hx le_rfl Q Q regular
  simpa [derivative rfl] using small φ hφ (by simpa using! value)

/-- Two places lie above the same point of a stable model if the integral forms of weight 6 that
vanish at one have values of size below one at the other. -/
theorem sp_eq_of_abs_valueAt_lt_one {Q' : Place Ω F}
    (small : ∀ φ ∈ canonicalBall (v.valuationSubring hv) x 6,
      M.valueAt Q' x 6 φ = 0 → v (M.valueAt Q x 6 φ) < 1) : M.sp Q = M.sp Q' := by
  by_contra ne
  obtain ⟨φ, hφ, one, zero, -⟩ := hM.exists_valueAt_eq hx le_rfl Q Q' (one_mem _)
  simpa [one] using small φ hφ (zero (Ne.symm ne))

end IsStable

end Curve.Model

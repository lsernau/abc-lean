import Lib.CommAlg.Generators
import Lib.Curve.VectorField.Basic
import Lib.Curve.PlaneModel.Monic
import Lib.Curve.Extension.BranchSet
import Lib.Curve.Divisor.RiemannRoch

/-!
# Residues of a quadratic differential above the branch values

This file pairs quadratic differentials on a cover of the line with displacements of its branch
values; this imitates the Kodaira–Spencer pairing in branch coordinates (no comparison with it is
proved here).

Let `F/Ω` be a function field and `x ∈ F` non-constant. A repartition (an adele) `α` pairs with a
function `η` by `∑ res_P (η α_P dx)` (`residuePairing`). Let `b i` be distinct constants that
include the finite branch values of `x`. A displacement `u` gives each `b i` a velocity `u i ∈ Ω`.
Its pairing with `η (dx)²`, for `η ∈ F`, is the sum of the `u i` times the residues of `η dx` above
`b i` (`branchPairing`). If `Ω` is algebraically closed and `x` is tame (`IsTame`), the vector field
`(x - b i) d/dx` is regular above `b i`, and `d/dx` and `x d/dx` are regular at the places above
none of the `b i`. The pairing is estimated in `Lib.Curve.Residue.Cauchy` and
`New.Curves.CanonicalClass`.

Reference: Rauch, Weierstrass points, branch points, and moduli of Riemann surfaces, 1959.
-/

open WithZero

noncomputable section

namespace Curve

variable {Ω F : Type*} [Field Ω] [Field F] [Algebra Ω F]

variable {x η : F} {σ : Type*} {b u : σ → Ω} {P : Place Ω F}

variable [IsFunctionField Ω F]

variable (x) in
/-- The pairing of Serre duality between a repartition `α` and a function `η`: the sum over all
places `P` of the residue of `η α_P dx` at `P`. -/
def residuePairing : repartitions Ω F →ₗ[Ω] Module.Dual Ω F :=
  (LinearMap.id.smulRight (residueSum (diff Ω x))).flip

theorem residuePairing_smul (α : repartitions Ω F) (f η : F) :
    residuePairing x (f • α) η = residuePairing x α (f * η) := by
  simp [residuePairing, smul_smul, mul_comm]

variable (x) in
/-- The residue above the value `c`: the sum of the residues of `η dx` at the places where `x` takes
the value `c`, as a linear function of `η`. -/
def fibreResidue (c : Ω) : Module.Dual Ω F := residuePairing x (Repartition.oneOn (fibre Ω x c))

variable (x b) in
/-- The branch pairing of a displacement `u` of the constants `b i` with the quadratic differential
`η (dx)²`: the sum over `i` of `u i` times the residue of `η dx` above `b i`. It imitates the
pairing of `η (dx)²` with the Kodaira–Spencer class of the deformation that moves each `b i` with
velocity `u i`. -/
def branchPairing [Fintype σ] : (σ → Ω) →ₗ[Ω] F →ₗ[Ω] Ω :=
  Fintype.linearCombination Ω (fibreResidue x ∘ b)

theorem branchPairing_eq_sum [Fintype σ] : branchPairing x b u η =
    ∑ i, u i * fibreResidue x (b i) η := by
  simp [branchPairing, Fintype.linearCombination_apply]

namespace IsBranchSet

variable [IsTame Ω x] (hb : IsBranchSet x b)
include hb

/-- If `x` is nonconstant and tame, then `dx ≠ 0`. -/
theorem diff_ne_zero : diff Ω x ≠ 0 := hb.transcendental.diff_ne_zero

variable [IsAlgClosed Ω]

/-- Let `Ω` be algebraically closed and `x` tame. At a place where `x` takes none of the values
`b j` other than `c`, the order of `x - c` is at least that of `dx`; that is, the vector field
`(x - c) d/dx` is regular there. -/
theorem valuation_sub_le {c : Ω} (off : ∀ j, P ∈ fibre Ω x (b j) → b j = c) :
    P.1 (x - algebraMap Ω F c) ≤ exp (-P.ordForm (diff Ω x)) := by
  simpa using hb.valuation_sub_pow_le (m := 1) (n := 1) (by simp) off

/-- Let `Ω` be algebraically closed and `x` tame. At a place above none of the `b i`, the orders of
`1` and of `x` are at least that of `dx`; that is, the vector fields `d/dx` and `x d/dx` are regular
there. -/
theorem max_le (hP : ∀ i, P ∉ fibre Ω x (b i)) : max 1 (P.1 x) ≤ exp (-P.ordForm (diff Ω x)) := by
  -- Both are combinations of `x d/dx` and `(x - 1) d/dx`.
  have regular (c : Ω) := hb.valuation_sub_le (c := c) fun j above ↦ (hP j above).elim
  exact _root_.max_le (by simpa using P.1.map_sub_le (regular 0) (regular 1))
    (by simpa using regular 0)

end IsBranchSet

end Curve

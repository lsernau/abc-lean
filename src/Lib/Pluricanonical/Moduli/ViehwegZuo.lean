import Lib.Pluricanonical.Logarithmic
import Lib.Polynomial.Multivariate.TotalDegree
import Lib.LinearAlgebra.BlockMatrix.TensorPower

/-!
# Viehweg–Zuo sheaves as logarithmic tensors

This file defines the property that the theorem of Viehweg and Zuo gives to the moduli of a smooth
family. Let `K / k` be a function field, `τ` a finite family in `K`, and `Δ`, the boundary, a set of
valuation rings of `K`. A vector field, that is a derivation `δ`, is tangent to the boundary at a
valuation ring `O` if `δ u / u ∈ O` for all `u` when `O ∈ Δ`, and for all units `u` of `O`
otherwise.

The `τ` *have a Viehweg–Zuo sheaf* (`HasViehwegZuoSheaf`), or carry a *logarithmic tensor*, if, for
some nonzero multilinear form `π` in the `dτ i`, the tensor `π ⊗ (dτ)²` and its multiples by the
`τ i` have regular values on tangent fields at every prime divisor; here `dτ` is the wedge of the
`dτ i`. In characteristic zero and for algebraically independent `τ` these are sections of a
subsheaf `𝒜` of rank one of a tensor power of `Ω¹(log Δ)`, with the ratios `τ i`. So `𝒜` is a
Viehweg–Zuo sheaf: its Kodaira dimension is at least the number of the `τ i`. The source has
symmetric powers on a smooth model; here all is read in codimension one. The matrix
`Matrix.twistedPower` lists the values of such tensors on given vector fields.
`Lib.Cartier.Period.Descent` constructs logarithmic tensors, and
`New.GeneralType.BigPairs.LogTensorBound` bounds heights with them.

Reference: Viehweg, Zuo, Base spaces of non-isotrivial families of smooth minimal models, 2002, Thm
1.4; Jabbusch, Kebekus, Positive sheaves of differentials coming from coarse moduli spaces, arXiv
0904.2445, Thm 1.4.
-/

open Set IntermediateField Matrix

namespace FunctionField

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {Δ : Set (ValuationSubring K)}

/-! ### Logarithmic tensors -/

variable [Fintype σ] {m : ℕ} {τ : σ → K}

section Tensors

variable (q : ℕ) [DecidableEq σ]

variable (m) in
/-- The `q`-th tensor power of `A` times the `m`-th power of the maximal minor on the columns `j`.
If `A` is the matrix of derivatives of functions `τ` along some vector fields, its entries are
values of the tensors `dτ i₁ ⊗ ⋯ ⊗ dτ i_q ⊗ (dτ)^m` on these fields. -/
def _root_.Matrix.twistedPower {R κ : Type} [CommRing R] (A : Matrix σ κ R) (j : σ → κ) :
    Matrix (Fin q → σ) (Fin q → κ) R :=
  A.maximalMinor j ^ m • A.tensorPower (Fin q)

/-- The tensor power of an invertible matrix, times a power of its determinant, is invertible. -/
theorem _root_.Matrix.det_twistedPower_ne_zero {A : Matrix σ σ K} (ne : A.det ≠ 0) :
    (A.twistedPower m q id).det ≠ 0 :=
  det_ne_zero_of_right_inverse (B := A⁻¹.twistedPower m q id)
    (by simp [twistedPower, maximalMinor, ← piKronecker_mul, piKronecker_one, smul_smul, ne])

end Tensors

variable (k Δ τ) in
/-- The functions `τ` *have a Viehweg–Zuo sheaf*, or carry a *logarithmic tensor*: for some
multilinear form `π ≠ 0` in the `dτ i`, in `q` vectors, the tensor `π ⊗ (dτ)²` and its multiples by
the `τ i` have regular values on vector fields tangent to the boundary `Δ`, at every prime divisor
of `K`. That is, for such fields `η` the forms `a π(η) (dτ)²` have logarithmic poles (`formsAt`).
Here `dτ` is the wedge of the `dτ i`. In characteristic zero and for independent `τ` this is a
Viehweg–Zuo sheaf in codimension one: a subsheaf of rank one of a tensor power of `Ω¹(log Δ)` with
enough sections to define the rational map `τ`. -/
def HasViehwegZuoSheaf [DecidableEq σ] (q : ℕ) : Prop :=
  ∃ π ≠ (0 : (Fin q → σ) → K), ∀ a ∈ insert 1 (range τ), ∀ O, IsDivisorial k O →
    ∀ η : Fin q → Derivation k K K, (∀ r, IsTangentAt Δ O (η r)) →
      a * ∑ I, π I * ∏ r, η r (τ (I r)) ∈ formsAt k Δ O τ 2

end FunctionField

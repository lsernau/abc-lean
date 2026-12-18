import Lib.Curve.Differential.Basic
import Lib.LinearAlgebra.Determinant.MaximalMinors

/-!
# Bases of pluricanonical forms

This file names the bases of the regular pluricanonical forms of a curve and shows how they
transform. Let `K / k` be a function field of one variable and `x` a function with `dx ≠ 0`. A
function `φ` stands for the `n`-canonical form `φ (dx)ⁿ`, also called a form of weight `n`.

If `k` is perfect, multiplication by `(dx/dy)ⁿ` turns a basis of the regular forms of weight `n`
(`IsPluricanonicalBasis`) into a basis for another coordinate `y` with `dy ≠ 0`
(`IsPluricanonicalBasis.of_coordinate`), since the forms themselves do not change. Such bases are
used for Mumford's formula (`Lib.CurveFamily.Mumford.Trace`) and for the moduli of a curve
(`Lib.Curve.Determined.Moduli`).
-/

open Module Set Submodule

namespace Curve

variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] {x y : K} {n : ℕ} {q : κ → K}

variable (k) in
/-- The forms `q i (dx)ⁿ` are a basis over `k` of the regular `n`-canonical forms of the curve. -/
structure IsPluricanonicalBasis (x : K) (n : ℕ) (q : κ → K) : Prop where
  /-- The coefficients `q i` are linearly independent over `k`. -/
  linearIndependent : LinearIndependent k q
  /-- They span the space of functions `φ` for which `φ (dx)ⁿ` is regular. -/
  span_eq : span k (range q) = pluricanonical k x n

/-- The members of a basis of the space `pluricanonical k x n`, as functions. -/
theorem _root_.Module.Basis.isPluricanonicalBasis (e : Basis κ k (pluricanonical k x n)) :
    IsPluricanonicalBasis k x n (e · : κ → K) where
  linearIndependent := e.linearIndependent.map' _ (ker_subtype _)
  span_eq := (span_range_subtype_eq_top_iff _ fun i ↦ (e i).2).1 e.span_eq

variable (k x n) in
/-- The regular `n`-canonical forms of a curve have a finite basis. -/
theorem exists_isPluricanonicalBasis [IsFunctionField k K] :
    ∃ r, ∃ q : Fin r → K, IsPluricanonicalBasis k x n q :=
  ⟨_, _, (finBasis k (pluricanonical k x n)).isPluricanonicalBasis⟩

namespace IsPluricanonicalBasis

/-- The dimension of the space of regular `n`-canonical forms is the number of members of a
basis. -/
theorem finrank_eq {r : ℕ} {q : Fin r → K} (hq : IsPluricanonicalBasis k x n q) :
    finrank k (pluricanonical k x n) = r := by
  rw [← hq.span_eq, finrank_span_eq_card hq.linearIndependent, Fintype.card_fin]

variable (hq : IsPluricanonicalBasis k x n q)
include hq

/-- Each member of the basis is a regular `n`-canonical form. -/
theorem mem (i : κ) : q i ∈ pluricanonical k x n := hq.span_eq ▸ subset_span ⟨i, rfl⟩

open scoped Matrix.Module in
/-- Two bases of the regular `n`-canonical forms differ by an invertible matrix. -/
theorem exists_det_ne_zero [Fintype κ] [DecidableEq κ] {q' : κ → K}
    (hq' : IsPluricanonicalBasis k x n q') :
    ∃ g : Matrix κ κ k, g.det ≠ 0 ∧ q' = g • q := by
  obtain ⟨g, ne, eq⟩ :=
    hq'.linearIndependent.exists_det_ne_zero_of_mem_span fun i ↦ hq.span_eq.ge (hq'.mem i)
  exact ⟨g, ne, (funext eq).symm⟩

/-- In a function field over a perfect field, if `dx` and `dy` are nonzero and the `q i` are a basis
for the coordinate `x`, then the coefficients `q i (dx/dy)ⁿ` of the same forms are a basis for the
coordinate `y`. -/
theorem of_coordinate [PerfectField k] [IsFunctionField k K] (hx : diff k x ≠ 0)
    (hy : diff k y ≠ 0) :
    IsPluricanonicalBasis k y n (q · * derivation k y x ^ n) := by
  -- Multiplication by `(dx/dy)ⁿ` is an automorphism `μ` that matches the regular forms.
  let μ : K ≃ₗ[k] K :=
    (Units.mk0 _ (pow_ne_zero n (derivation_ne_zero hy hx))).mulRightLinearEquiv k
  refine ⟨hq.linearIndependent.map' _ μ.ker, ?_⟩
  ext ψ
  obtain ⟨φ, rfl⟩ := μ.surjective ψ
  calc μ φ ∈ span k (range (μ ∘ q)) ↔ φ ∈ pluricanonical k x n := by
        rw [range_comp, ← hq.span_eq]
        exact apply_mem_span_image_iff_mem_span μ.injective
    _ ↔ μ φ ∈ pluricanonical k y n := (mul_derivation_pow_mem_pluricanonical_iff hx hy).symm

end IsPluricanonicalBasis

end Curve

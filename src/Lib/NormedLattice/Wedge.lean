import Lib.LinearAlgebra.Determinant.Bounds
import Lib.LinearAlgebra.Determinant.MaximalMinors

/-!
# The norm of a wedge product

This file defines the norm that a norm `ν` on a vector space `V` over a field `Ω` with an absolute
value `v` induces on wedge products, and shows that it behaves like a volume. The wedge norm of a
finite family `f` (`wedgeNorm`) is the infimum of `∏ ν ((g • f) i)` over the matrices `g` of
determinant one, where `(g • f) i = ∑ j, g i j • f j` (the scope `Matrix.Module`). The definition
needs no inner product, so it serves at archimedean and nonarchimedean places alike.

For a homogeneous `ν`, an invertible matrix multiplies the wedge norm by the absolute value of its
determinant (`wedgeNorm_smul`). Lower bounds come from the Leibniz bound: the determinant of
linear forms bounded by `ν` is at most a constant times the wedge norm (`abs_det_le_mul_wedgeNorm`).
So it is positive for an independent family if there are enough such forms
(`wedgeNorm_pos_of_separates`), and at a nonarchimedean place an orthonormal family has wedge norm
one (`wedgeNorm_eq_one`). This is used for the volumes of bases of differentials in
`Lib.Curve.CanonicalNorm` and `Lib.Mass.Value`, and for the degrees of normed spaces in
`Lib.GeometricField.Degree`.
-/

open Module Real Set Submodule
open scoped Matrix.Module

namespace NormedLattice

variable {Ω V : Type*} [Field Ω] [AddCommGroup V] [Module Ω V]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {v : AbsoluteValue Ω ℝ} {ν : V → ℝ} {f : ι → V}

/-! ### The wedge norm of a nonnegative function -/

variable (Ω) in
/-- The norm of `e₁ ∧ ⋯ ∧ eᵣ` induced by `ν`: the infimum of `∏ ν (e'ᵢ)` over the families `e'`
obtained from `e` by a matrix of determinant one. For a Euclidean norm it is the volume of the
parallelepiped spanned by `e`. -/
noncomputable def wedgeNorm (ν : V → ℝ) (e : ι → V) : ℝ :=
  ⨅ g : Matrix.SpecialLinearGroup ι Ω, ∏ i, ν ((g.1 • e) i)

/-- The wedge norm does not depend on the numbering of the family. -/
theorem wedgeNorm_comp_equiv [DecidableEq κ] (σ : κ ≃ ι) :
    wedgeNorm Ω ν (f ∘ σ) = wedgeNorm Ω ν f :=
  (Matrix.SpecialLinearGroup.reindex Ω σ).toEquiv.iInf_congr fun g ↦ by
    simp [← σ.prod_comp, ← σ.sum_comp, Matrix.SpecialLinearGroup.reindex_apply_coe Ω σ g]

section Nonneg

variable (nonneg : ∀ x, 0 ≤ ν x)
include nonneg

/-- The wedge norm of `f` is at most the product of the norms of any family obtained from `f` by a
matrix of determinant one. -/
theorem wedgeNorm_le_of_det_eq_one {g : Matrix ι ι Ω} (det_eq : g.det = 1) :
    wedgeNorm Ω ν f ≤ ∏ i, ν ((g • f) i) :=
  ciInf_le (f := fun g : Matrix.SpecialLinearGroup ι Ω ↦ ∏ i, ν ((g.1 • f) i))
    ⟨0, forall_mem_range.2 fun _ ↦ Finset.prod_nonneg fun _ _ ↦ nonneg _⟩ ⟨g, det_eq⟩

/-- The wedge norm of a family is at most the product of the norms of its members. -/
theorem wedgeNorm_le_prod : wedgeNorm Ω ν f ≤ ∏ i, ν (f i) := by
  simpa only [one_smul] using wedgeNorm_le_of_det_eq_one nonneg (f := f)
    (Matrix.det_one (R := Ω))

end Nonneg

/-! ### The wedge norm of a homogeneous function -/

/-- **Change of basis.** Let `ν` be homogeneous: `ν (c • x) = |c| ν x`. Applying an invertible
matrix to a family multiplies its wedge norm by the absolute value of the determinant. -/
theorem wedgeNorm_smul (smul : ∀ {x} (c : Ω), ν (c • x) = v c * ν x) {g : Matrix ι ι Ω}
    (ne : g.det ≠ 0) : wedgeNorm Ω ν (g • f) = v g.det * wedgeNorm Ω ν f := by
  -- Let `d` be diagonal of the same determinant. Then `h ↦ d h g⁻¹` permutes the matrices of
  -- determinant one.
  obtain ⟨d, prod_eq⟩ : ∃ d : ι → Ω, ∏ i, d i = g.det := by
    obtain empty | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
    · exact ⟨1, by simp⟩
    · exact ⟨Pi.mulSingle i g.det, by simp⟩
  let e (h : Matrix.SpecialLinearGroup ι Ω) : Matrix.SpecialLinearGroup ι Ω :=
    ⟨.diagonal d * h * g⁻¹, by simp [prod_eq, ne]⟩
  have onto : e.Surjective := fun h ↦ ⟨⟨(Matrix.diagonal d)⁻¹ * h * g, by simp [prod_eq, ne]⟩,
    Subtype.ext (by simp [e, Matrix.mul_assoc, prod_eq, ne])⟩
  have row (h i) : ((e h).1 • g • f) i = d i • (h.1 • f) i := by
    rw [smul_smul, Matrix.nonsing_inv_mul_cancel_right _ _ ne.isUnit, mul_smul]
    simp [Matrix.diagonal_apply]
  rw [wedgeNorm, wedgeNorm, Real.mul_iInf_of_nonneg (v.nonneg _), ← onto.iInf_comp]
  simp only [row, smul, Finset.prod_mul_distrib, ← map_prod, prod_eq]

/-- **Change of basis over a subfield.** Let `a` embed a field `k` in `Ω`, and let `φ` map a field
extension `K` of `k` to one of `Ω`, semilinearly for `a`. If the families `e`, `e'` of `K` are
related by an invertible matrix over `k`, the wedge norms of their images for a homogeneous `ν`
differ by the absolute value of its determinant. -/
theorem wedgeNorm_comp {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k K] [Algebra Ω F]
    {a : k →+* Ω} {φ : K →+* F} (hφ : ∀ c x, φ (c • x) = a c • φ x) {ν : F → ℝ}
    (smul : ∀ {x} (c : Ω), ν (c • x) = v c * ν x) {e e' : ι → K} {g : Matrix ι ι k}
    (ne : g.det ≠ 0) (eq : e' = g • e) :
    wedgeNorm Ω ν (φ ∘ e') = v (a g.det) * wedgeNorm Ω ν (φ ∘ e) := by
  rw [RingHom.map_det, ← wedgeNorm_smul smul (by rwa [← RingHom.map_det, map_ne_zero])]
  congr with i
  simp [eq, hφ]

/-! ### Lower bounds -/

/-- **Bounded linear forms bound the volume from below.** Let each column of the matrix `M` define a
linear form that is bounded by `ν`: the norm of each combination `∑ a k • f k` is at least the
absolute value of each entry of `a M`. Then `|det M|` is at most the wedge norm of `f`, times the
factorial of the rank if `v` is archimedean. -/
theorem abs_det_le_mul_wedgeNorm {M : Matrix ι ι Ω}
    (entry_le : ∀ (a : ι → Ω) j, v (∑ k, a k * M k j) ≤ ν (∑ k, a k • f k)) :
    v M.det ≤ (Fintype.card ι).factorial ^ v.arch * wedgeNorm Ω ν f := by
  rw [wedgeNorm, Real.mul_iInf_of_nonneg (by positivity)]
  refine le_ciInf fun g ↦ ?_
  -- The matrix `g M` has the same determinant, and its rows are bounded by the norms of `g • f`.
  have rows (i j) : v ((g.1 * M) i j) ≤ ν ((g.1 • f) i) * 1 := by
    simpa using! entry_le (g.1 i) j
  simpa using v.apply_det_le rows

/-- **An orthonormal family has volume one.** Let `v` be nonarchimedean and `ν` nonnegative, and let
each `f i` have norm at most `1`. Let `M` be a matrix of determinant one such that the norm of each
combination `∑ a k • f k` is at least the absolute value of each entry of `a M`; for `M = 1` these
are the coefficients. Then `f` has wedge norm `1`. -/
theorem wedgeNorm_eq_one (hv : IsNonarchimedean v) (nonneg : ∀ x, 0 ≤ ν x)
    (le_one : ∀ i, ν (f i) ≤ 1) {M : Matrix ι ι Ω} (det_eq : M.det = 1)
    (entry_le : ∀ (a : ι → Ω) j, v (∑ k, a k * M k j) ≤ ν (∑ k, a k • f k)) :
    wedgeNorm Ω ν f = 1 :=
  le_antisymm
    ((wedgeNorm_le_prod nonneg).trans (Finset.prod_le_one₀ (fun _ _ ↦ nonneg _) fun i _ ↦ le_one i))
    (by simpa [det_eq, AbsoluteValue.arch, hv] using abs_det_le_mul_wedgeNorm entry_le)

/-- **Positive volume.** Let `f` be linearly independent in a subspace `E`. If no nonzero vector of
`E` is killed by all linear forms that are bounded by `ν` on `E`, then `f` has a positive wedge
norm. -/
theorem wedgeNorm_pos_of_separates {E : Submodule Ω V} (mem : ∀ i, f i ∈ E)
    (independent : LinearIndependent Ω f)
    (separates : ∀ x ∈ E, x ≠ 0 → ∃ ξ : V →ₗ[Ω] Ω, ξ x ≠ 0 ∧ ∀ y ∈ E, v (ξ y) ≤ ν y) :
    0 < wedgeNorm Ω ν f := by
  -- The values of the bounded forms on the `f i` are independent, so they have a nonzero minor.
  have span_le : span Ω (range f) ≤ E := span_le.2 (range_subset_iff.2 mem)
  let B := {ξ : V →ₗ[Ω] Ω // ∀ y ∈ E, v (ξ y) ≤ ν y}
  have values : LinearIndependent Ω fun i (ξ : B) ↦ ξ.1 (f i) := by
    refine independent.map (f := .pi fun ξ : B ↦ ξ.1) (disjoint_def.2 fun x hx zero ↦ ?_)
    by_contra ne
    obtain ⟨ξ, value_ne, bounded⟩ := separates x (span_le hx) ne
    exact value_ne (congrFun zero ⟨ξ, bounded⟩)
  obtain ⟨ξ, det_ne⟩ := linearIndependent_iff_exists_det_ne_zero.1 values
  -- This minor is at most a multiple of the wedge norm.
  have minor_le := abs_det_le_mul_wedgeNorm (v := v) (ν := ν) (f := f)
    (M := .of fun i j ↦ (ξ j).1 (f i))
    fun a j ↦ by simpa using (ξ j).2 _ (E.sum_smul_mem a fun k _ ↦ mem k)
  exact pos_of_mul_pos_right ((v.pos det_ne).trans_le minor_le) (by positivity)

end NormedLattice

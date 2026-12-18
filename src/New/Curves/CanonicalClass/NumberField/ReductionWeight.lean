import Lib.Curve.Scheme.BaseChange
import Lib.Curve.Reduction.AlmostAll
import Lib.NodalModel.Sections

/-!
# The weight `τ` of a curve at a prime

The folder `NumberField` proves the inequality of `FunctionField` over a number field. This file
treats the weight `τ` of a bad prime, and `LocalBound` shows that it gives the local term there.
`BelowKappa` defines the numbers that can be compared with `ω²` of families, `KappaBound`, the main
file, bounds them, and `DetDegree` translates the Arakelov degrees `detDegree`. Read them in this
order.

Let `C` be a curve of genus `g ≥ 2` over a number field `F`. A nodal model at a prime `l`
(`IsModel`: proper and flat, not necessarily regular or stable) has singularities that are étale
locally `X Y = π ^ m`, for a uniformiser `π`; the exponent `m` is the *thickness* of the node. The
weight `τ` (`reductionWeight`) is the infimum of `2 g - 2` and of the numbers
`fibreWeight g (∑ 1 / m)` over all nodal models, where `fibreWeight g s` is the minimum of
`(2 g - 2) (1 - α) + 3 α² s` for `0 < α ≤ 1`. Main results: `0 ≤ τ ≤ 2 g - 2`, `τ` is at most three
times the number of nodes of a model (`reductionWeight_le_three_mul_card`), and `τ = 0` at the
primes of good reduction (`reductionWeight_eq_zero`).

The formula for `τ` comes from families over a curve. At a singular fibre the Kodaira–Spencer class
of `d/dt` has a simple pole, which costs `2 g - 2` in the bound for `ω²`. A local Kodaira–Spencer
bound (`LocalKodairaSpencerBound.term` in `LogTangent`) may move a share `r = α` of the pole to the
nodes, at the price `3 r² / m` for a node of thickness `m`. Over function fields Miyaoka's
inequality gives such a term after a base change of ramification index `1 / α` (Tan, 1994). For one
node of thickness `m` one gets `τ ≤ 3 / m`; in genus two `fibreWeight 2 (1 / m)` is `5 / 3`, `4 / 3`
for `m = 1, 2` and `3 / m` for `m ≥ 3`. A geometric node `q : Node f _` has the thickness `q.1.2`.
-/

open CategoryTheory AlgebraicGeometry Module Real Set NumberField IsDedekindDomain IsLocalRing Curve
open NodalModel (reductionWeight fibreWeight IsModel)

namespace CanonicalClass

variable {F : Type} [Field F] [NumberField F] {C : SmoothCurve F} {l : HeightOneSpectrum (𝓞 F)}

/-- For `g ≥ 2` and real `s` (in use, the sum of the inverse thicknesses of the nodes) the number
`fibreWeight g s`, defined by cases, is the minimum of `(2 g - 2) (1 - α) + 3 α² s` for `0 < α ≤ 1`.
It is attained at `α = 1` if `3 s ≤ g - 1`, and at `α = (g - 1) / (3 s)` otherwise. -/
theorem isLeast_fibreWeight {g : ℕ} (hg : 2 ≤ g) (s : ℝ) :
    IsLeast ((fun α ↦ (2 * g - 2) * (1 - α) + 3 * α ^ 2 * s) '' Ioc (0 : ℝ) 1)
      (fibreWeight g s) := by
  have two_le : (2 : ℝ) ≤ g := mod_cast hg
  simp only [IsLeast, mem_lowerBounds, forall_mem_image, fibreWeight]
  split_ifs with hsg
  · refine ⟨⟨1, by simp, by ring⟩, fun α hα ↦ ?_⟩
    -- The excess over `3 s` is `(1 - α²) (g - 1 - 3 s) + (1 - α)² (g - 1)`.
    have sq_le : α ^ 2 ≤ 1 := pow_le_one₀ hα.1.le hα.2
    linear_combination mul_nonneg (sub_nonneg.2 sq_le) (sub_nonneg.2 hsg) +
      (1 - α) ^ 2 * two_le + sq_nonneg (1 - α)
  · have s_pos : 0 < s := by linarith
    refine ⟨⟨(g - 1) / (3 * s), ⟨by bound, by bound⟩, by field⟩, fun α _ ↦ ?_⟩
    have square : 0 ≤ (3 * s * α - (g - 1)) ^ 2 / (3 * s) := by positivity
    exact (le_add_of_nonneg_right square).trans_eq (by field)

variable (hg : 2 ≤ C.genus)
include hg

/-- For `g ≥ 2` the set whose infimum is `τ` consists of nonnegative numbers. -/
theorem zero_mem_lowerBounds (l : HeightOneSpectrum (𝓞 F)) :
    0 ∈ lowerBounds (insert (2 * C.genus - 2 : ℝ)
      {r | ∃ 𝒳 f i, IsModel C (𝒳 := 𝒳) f i ∧
        r = fibreWeight C.genus (∑ᶠ q : Node f (maximalIdeal l.valuationRing), 1 / q.1.2)}) := by
  have two_le : (2 : ℝ) ≤ C.genus := mod_cast hg
  rintro _ (rfl | ⟨𝒳, f, i, -, rfl⟩)
  · linarith
  · have hs : 0 ≤ ∑ᶠ q : Node f (maximalIdeal _), (1 / q.1.2 : ℝ) :=
      finsum_nonneg fun q ↦ by positivity
    obtain ⟨α, ⟨-, hα⟩, eq⟩ := (isLeast_fibreWeight hg _).1
    rw [← eq]
    bound

/-- The invariant `τ` is nonnegative in genus at least two. -/
theorem reductionWeight_nonneg (l : HeightOneSpectrum (𝓞 F)) : 0 ≤ reductionWeight C l :=
  sInf_nonneg (zero_mem_lowerBounds hg l)

/-- The bound `τ ≤ 2 g - 2` for `g ≥ 2`, which needs no nodal model. -/
theorem reductionWeight_le_two_mul_genus_sub_two (l : HeightOneSpectrum (𝓞 F)) :
    reductionWeight C l ≤ 2 * C.genus - 2 :=
  csInf_le ⟨0, zero_mem_lowerBounds hg l⟩ (mem_insert ..)

/-- For `g ≥ 2` the weight `τ` is at most three times the number `ν` of geometric nodes of a nodal
model: the thicknesses `m` of the nodes have `∑ 1 / m ≤ ν`. -/
theorem reductionWeight_le_three_mul_card {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of l.valuationRing)}
    {i : C.X ⟶ 𝒳} (model : IsModel C f i) :
    reductionWeight C l ≤ 3 * Nat.card (Node f (maximalIdeal _)) := by
  let nodes := Node f (maximalIdeal _)
  have := @Fintype.ofFinite nodes (model.finite_node_at _)
  calc reductionWeight C l
    _ ≤ fibreWeight C.genus (∑ᶠ q : nodes, (1 / q.1.2 : ℝ)) :=
      csInf_le ⟨0, zero_mem_lowerBounds hg l⟩ (.inr ⟨𝒳, f, i, model, rfl⟩)
    _ ≤ 3 * ∑ q : nodes, (1 / q.1.2 : ℝ) := by
      rw [finsum_eq_sum_of_fintype]
      exact (isLeast_fibreWeight hg _).2 ⟨1, by simp, by ring⟩
    _ ≤ 3 * ∑ _ : nodes, 1 := by
      gcongr with q
      simpa using Nat.cast_inv_le_one q.1.2
    _ = 3 * Nat.card nodes := by simp

/-- For `g ≥ 2` the weight `τ` vanishes at a prime of good reduction: a smooth model is nodal
without nodes. -/
theorem reductionWeight_eq_zero (good : C.HasGoodReduction l.valuationRing) :
    reductionWeight C l = 0 := by
  obtain ⟨𝒳, f, i, smooth, proper, fibre⟩ := good
  have model : IsModel C f i := .of_smooth fibre
  have := model.isEmpty_node_of_smooth (maximalIdeal _)
  exact le_antisymm (by simpa using reductionWeight_le_three_mul_card hg model)
    (reductionWeight_nonneg hg l)

/-- For `g ≥ 2` only finitely many primes have `τ ≠ 0`, as a curve has good reduction at almost all
primes. -/
theorem hasFiniteSupport_reductionWeight : (reductionWeight C).HasFiniteSupport :=
  (C.finite_setOf_not_hasGoodReduction (𝓞 F)).subset fun _ ↦ mt (reductionWeight_eq_zero hg)

end CanonicalClass


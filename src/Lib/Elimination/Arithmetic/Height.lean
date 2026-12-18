import Lib.Field.Adjoin
import Lib.Elimination.Tactic
import Lib.Height.Northcott
import Lib.Elimination.Arithmetic.HeightBound
import Lib.Elimination.Root.ChangeOfBasis

/-!
# Degrees and heights of roots of bounded size

This file compares the size of an algebraic element with its degree and its absolute logarithmic
height. A *root of size `g` over `S`* (`Size.smallPolyRoots g S`) is a root of a nonzero polynomial
obtained from an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` by
substituting elements of `S` for all variables but one. Bounds are taken from a growth scale `σ`
(`GrowthScale`), where `σ.dim s ≤ σ s` and `σ s ^ σ.dim s ≤ σ (s + 1)`.

A root of size `g` over a field has degree at most `g` over it
(`finrank_adjoin_simple_le_of_mem_smallPolyRoots`), and a root of size `g` over the empty set has
height at most `2 g` (`absLogHeight₁_le_of_mem_smallPolyRoots_empty`). A point whose coordinates are
roots of bounded size over those of `c` has height `O(h(c) + 1)`
(`affineAbsLogHeight_le_of_mem_smallPolyRoots`). Conversely an algebraic number of bounded degree
and height is a root of bounded size (`mem_smallPolyRoots_empty_of_absLogHeight₁_le`), since the
height bounds the coefficients of its minimal polynomial over `ℤ`. These facts let the rest of
`Lib.Elimination` pass between equations of bounded size and bounds for degrees and heights.

Reference: Bombieri, Gubler, Heights in Diophantine Geometry, 2006, §1.5 and Proposition 1.6.6.
-/

open Set Height NumberField MvPolynomial

namespace Size

variable {σ : GrowthScale} {s g : ℕ}

/-! ### Degrees -/

section Degree

open IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A root of size `g` over elements of a field `k` is algebraic of degree at most `g` over `k`. -/
theorem finrank_adjoin_simple_le_of_mem_smallPolyRoots {S : Set K} {a : K}
    (hS : S ⊆ range (algebraMap k K)) (ha : a ∈ smallPolyRoots g S) :
    IsIntegral k a ∧ Module.finrank k k⟮a⟯ ≤ g := by
  obtain ⟨S, rfl⟩ := subset_range_iff_exists_image_eq.1 hS
  obtain ⟨p, small, ne, root⟩ := exists_eval₂_eq_zero_of_mem_smallPolyRoots _ ha
  have integral : IsIntegral k a := IsAlgebraic.isIntegral ⟨p, ne, root⟩
  grw [adjoin.finrank integral, Polynomial.natDegree_le_of_dvd (minpoly.dvd k a root) ne]
  exact ⟨integral, natDegree_le_of_mem_smallPolyValues small⟩

/-- If `k` is algebraically closed in `K`, a root of size `g` over `k` lies in `k`. -/
theorem smallPolyRoots_range_subset [IsIntegrallyClosedIn k K] :
    smallPolyRoots g (range (algebraMap k K)) ⊆ range (algebraMap k K) :=
  fun _ ha ↦ IsIntegrallyClosedIn.isIntegral_iff.1
    (finrank_adjoin_simple_le_of_mem_smallPolyRoots subset_rfl ha).1

/-- Let each `x i` be a root of a nonzero polynomial of size (degree and logarithmic norm) at most
`σ s` over elements of a field `k`, and let their number be at most `σ.dim s`, the bound for
exponents of the growth scale `σ`. Then they generate a finite extension of `k` of degree at most
`σ (s + 1)`. -/
theorem finrank_adjoin_range_le {ι : Type*} [Fintype ι] {S : Set K} {x : ι → K}
    (hS : S ⊆ range (algebraMap k K)) (card : Fintype.card ι ≤ σ.dim s)
    (hx : ∀ i, x i ∈ smallPolyRoots (σ s) S) :
    FiniteDimensional k (adjoin k (range x)) ∧
      Module.finrank k (adjoin k (range x)) ≤ σ (s + 1) := by
  choose integral degree using fun i ↦ finrank_adjoin_simple_le_of_mem_smallPolyRoots hS (hx i)
  refine ⟨finiteDimensional_adjoin (forall_mem_range.2 integral), ?_⟩
  -- The field is the compositum of the `k(x i)`.
  rw [← iUnion_singleton_eq_range, adjoin_iUnion]
  exact (finrank_iSup_le_pow degree).trans (σ.pow_le_size_succ_of_le_dim le_rfl card)

/-- In a scale that absorbs exponentials, a set of roots of size `σ s` over at most `σ s` elements
has at most `σ (s + 7)` members. -/
theorem card_le_of_subset_smallPolyRoots (hσ : σ.Absorbs id) {C W : Set K} (finite : C.Finite)
    (few : C.ncard ≤ σ s) (subset : W ⊆ smallPolyRoots (σ s) C) :
    ∃ _ : Fintype W, Fintype.card W ≤ σ (s + 7) :=
  have ⟨finite, count⟩ := ncard_le_of_subset_smallPolyRoots hσ finite
    (hσ.le_dim_succ_of_le_size few) (subset.trans (by small))
  ⟨finite.fintype, (@Nat.card_eq_fintype_card _ (_)).ge.trans count⟩

/-- All equations of bounded size over boundedly many elements of `k` have a common splitting field
of bounded degree. Here `σ.dim s ≤ σ s` are two fast growing sequences of bounds, with
`σ t ≤ σ.dim (t + 1)` for all `t` (`hσ`), and `Y ⊆ k` has at most `σ.dim s` elements. Take, in the
algebraically closed field `K`, all roots of the nonzero polynomials over `ℤ[Y]` of total degree at
most `σ s` and `ℓ¹`-norm at most `2 ^ σ s`. They generate a finite normal extension of `k` of degree
at most `σ (s + 10)`. -/
theorem normal_and_finrank_le_adjoin_smallPolyRoots [IsAlgClosed K] (hσ : σ.Absorbs id) {Y : Set K}
    (finite : Y.Finite) (card : Y.ncard ≤ σ.dim s) (hY : Y ⊆ range (algebraMap k K)) :
    Normal k (adjoin k (smallPolyRoots (σ s) Y)) ∧
      FiniteDimensional k (adjoin k (smallPolyRoots (σ s) Y)) ∧
      Module.finrank k (adjoin k (smallPolyRoots (σ s) Y)) ≤ σ (s + 10) := by
  -- The number of these roots is bounded, and so is the degree: read the set as a tuple.
  obtain ⟨_, few⟩ :=
    card_le_of_subset_smallPolyRoots hσ finite (card.trans (σ.dim_le_size s)) subset_rfl
  have degree := finrank_adjoin_range_le (s := s + 9) (x := fun a : smallPolyRoots (σ s) Y ↦ a.1) hY
    (by small) fun a ↦ mem_smallPolyRoots_of_le a.2 le_self_add
  rw [Subtype.range_coe] at degree
  refine ⟨?_, degree⟩
  -- The field is the compositum of the splitting fields of polynomials over `k`.
  obtain ⟨S, rfl⟩ := subset_range_iff_exists_image_eq.1 hY
  have splitting (P : Polynomial k) : Normal k (adjoin k (P.rootSet K)) :=
    have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits (P.map (algebraMap k K)))
    .of_isSplittingField P
  rw [smallPolyRoots_image_eq_iUnion_rootSet, adjoin_iUnion]
  exact normal_iSup ..

end Degree

/-! ### Heights of roots -/

/-- A root of a nonzero integer polynomial of size `g` has height at most `2 g`. -/
theorem absLogHeight₁_le_of_mem_smallPolyRoots_empty {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : a ∈ smallPolyRoots g ∅) : absLogHeight₁ a ≤ 2 * g := by
  grw [absLogHeight₁_le_of_mem_smallPolyRoots (c := ![]) (by simpa using ha) (by simp),
    affineAbsLogHeight_le_sum]
  simp

/-- Let the coordinates of a point `a`, at most `σ s` in number, be roots of size `σ s` over the
coordinates of an algebraic point `c`. Then `h(a) ≤ σ (s + 2) (h(c) + 1)` for the affine heights. -/
theorem affineAbsLogHeight_le_of_mem_smallPolyRoots {K ι κ : Type*} [Field K] [CharZero K]
    [Finite ι] [Fintype κ] {c : ι → K} {a : κ → K} (card : Fintype.card κ ≤ σ s)
    (ha : ∀ j, a j ∈ smallPolyRoots (σ s) (range c))
    (hc : ∀ i, IsAlgebraic ℚ (c i) := by exact fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) :
    affineAbsLogHeight a ≤ σ (s + 2) * (affineAbsLogHeight c + 1) := by
  -- Each coordinate has height at most `2 σ s (h(c) + 1)`.
  have nonneg := affineAbsLogHeight_nonneg c
  grw [affineAbsLogHeight_le_mul card fun j ↦ absLogHeight₁_le_of_mem_smallPolyRoots (ha j) hc,
    ← mul_assoc]
  gcongr
  small

/-! ### From degree and height to size -/

/-- A number of height at most `σ s` in a number field of degree at most `σ s` is a root of a
nonzero integer polynomial of degree at most `σ (s + 2)` and `ℓ¹`-norm at most `2 ^ σ (s + 2)`. -/
theorem mem_smallPolyRoots_empty_of_absLogHeight₁_le {K : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] {a : K} (finrank_le : Module.finrank ℚ K ≤ σ s)
    (ha : absLogHeight₁ a ≤ σ s) : a ∈ smallPolyRoots (σ (s + 2)) ∅ := by
  obtain ⟨f, f_ne, root, degree, coeff⟩ := exists_aeval_eq_zero_natAbs_coeff_le finrank_le ha
  have size_le : 2 * (σ s * (σ s + 1)) + 2 * σ s ≤ σ (s + 2) :=
    calc _ ≤ (2 * 2) * (σ s * σ s) := by nlinarith [σ.two_le s]
      _ ≤ σ (s + 2) := by small
  have small : f ∈ smallUnivariatePolys (σ (s + 2)) ∅ := smallPolyValues_mono size_le le_rfl <|
    polynomial_mem_smallPolyValues_of_coeff degree fun i ↦ intCast_mem_smallPolyValues (coeff i)
  rw [← image_empty (algebraMap ℤ K), smallPolyRoots_image_eq_iUnion_rootSet]
  exact mem_iUnion_of_mem ⟨f, small⟩ ((Polynomial.mem_rootSet_of_ne f_ne).2 root)

/-- The elements of the field `F` whose absolute logarithmic Weil height is at most `H`. They serve
as a set of constants. -/
abbrev _root_.NumberField.numbersOfHeightLE (F : Type*) [Field F] [CharZero F] (H : ℝ) : Set F :=
  {a | NumberField.absLogHeight₁ a ≤ H}

/-- An algebraic number `a` satisfies a short equation over a subfield, whose coefficients have
height `O(h(a) + 1)`; this lets height bounds descend to the subfield. Let `L / K` be number fields
with `[L : K] ≤ σ s`, for a fast growing sequence of bounds `σ`, and let `a ∈ L`. Let `Y` be the set
of elements of `K` of height at most `H ≥ σ s * (h(a) + 1)`. Then `a` is a root of a nonzero
polynomial over `ℤ[Y]` of total degree at most `σ (s + 2)` and `ℓ¹`-norm at most `2 ^ σ (s + 2)`. -/
theorem mem_smallPolyRoots_numbersOfHeightLE {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (size : Module.finrank K L ≤ σ s) {a : L} {H : ℝ}
    (le : σ s * (absLogHeight₁ a + 1) ≤ H) :
    a ∈ smallPolyRoots (σ (s + 2)) (algebraMap K L '' numbersOfHeightLE K H) := by
  -- The coefficients of the minimal polynomial `μ` lie in `Y`.
  set Y := numbersOfHeightLE K H
  let μ := minpoly K a
  have degree : μ.natDegree ≤ σ s := (minpoly.natDegree_le a).trans size
  have nonneg := absLogHeight₁_nonneg a
  have low (j) : μ.coeff j ∈ Y :=
    calc _ ≤ affineAbsLogHeight fun i : Fin (j + 1) ↦ μ.coeff i :=
          absLogHeight₁_le_affineAbsLogHeight (fun i : Fin (j + 1) ↦ μ.coeff i) (.last j)
      _ ≤ H := by grw [affineAbsLogHeight_coeff_minpoly_le, size, le]
  have small : μ ∈ smallUnivariatePolys (σ (s + 2)) Y := smallPolyValues_mono (by small) le_rfl <|
    polynomial_mem_smallPolyValues_of_coeff degree fun j ↦
      mem_smallPolyValues_of_mem (s := s) (low j)
  rw [smallPolyRoots_image_eq_iUnion_rootSet]
  exact mem_iUnion_of_mem ⟨μ, small⟩
    (by simp [μ, Polynomial.mem_rootSet, minpoly.ne_zero_of_finite])

end Size

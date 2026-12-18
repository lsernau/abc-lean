import Lib.Combinatorics.MonomialsOfDegree
import Lib.CommAlg.Submodule.Pow
import Lib.Elimination.Variety.Noether
import Lib.Polynomial.Homogeneous.Homogenize
import Lib.Polynomial.Multivariate.TotalDegree

/-!
# The degree filtration: polynomials of bounded degree in given elements

This file writes the degree filtration of an algebra as the powers of one subspace. Let `L` be a
commutative algebra over a field `κ` and `x` a subset of `L`. The space of *affine forms*
`affineForms κ x` is the span of `1` and `x`. Its `n`-th power as a submodule consists of the values
at `x` of the polynomials of total degree at most `n`
(`affineForms_pow_range_eq_map`), as one sees by dehomogenising the forms of degree
`n` in `1` and `x`.

These spaces serve to count dimensions for Hilbert functions and degrees in
`Lib.BDivisor.HilbertFunction`, `Lib.Birational.BaseLocus` and `Lib.Cartier.Degree`.
-/

namespace Cartier

open Module Set Submodule

variable {κ L : Type} [Field κ] [CommRing L] [Algebra κ L]

variable (κ) in
/-- The `κ`-linear span of `1` and the elements of `x`, that is, the polynomials of degree at most
one in them. Its `n`-th power consists of the polynomials of degree at most `n`. -/
def affineForms (x : Set L) : Submodule κ L := span κ (insert 1 x)

variable {x y : Set L} {a b : L} {m n k : ℕ}

theorem one_mem_affineForms : 1 ∈ affineForms κ x :=
  subset_span (mem_insert _ _)

theorem mem_affineForms (ha : a ∈ x) : a ∈ affineForms κ x :=
  subset_span (mem_insert_of_mem _ ha)

/-- A polynomial of degree at most `m` in `x` is one of degree at most `n ≥ m` in any `y ⊇ x`. -/
theorem affineForms_pow_mono (subset : x ⊆ y) (le : m ≤ n) :
    affineForms κ x ^ m ≤ affineForms κ y ^ n :=
  pow_le_pow (span_mono (insert_subset_insert subset)) (one_le.2 one_mem_affineForms) le

/-- A product of polynomials in `x` of degrees at most `m` and `n` has degree at most any
`k ≥ m + n`. -/
theorem mul_mem_affineForms_pow (ha : a ∈ affineForms κ x ^ m) (hb : b ∈ affineForms κ x ^ n)
    (le : m + n ≤ k) : a * b ∈ affineForms κ x ^ k :=
  affineForms_pow_mono subset_rfl le (pow_add (affineForms κ x) m n ▸ mul_mem_mul ha hb)

theorem pow_mem_affineForms_pow (ha : a ∈ x) (n : ℕ) : a ^ n ∈ affineForms κ x ^ n :=
  pow_mem_pow _ (mem_affineForms ha) n

/-- A monomial in elements of `x` whose exponents add up to at most `n` has degree at most `n`. -/
theorem prod_pow_mem_affineForms_pow {ι : Type} {I : Finset ι} {z : ι → L} {d : ι → ℕ}
    (hz : ∀ i, z i ∈ x) (le : ∑ i ∈ I, d i ≤ n) :
    ∏ i ∈ I, z i ^ d i ∈ affineForms κ x ^ n :=
  affineForms_pow_mono subset_rfl le <|
    SetLike.prod_mem_graded (affineForms κ x ^ ·) d _ fun i _ ↦ pow_mem_affineForms_pow (hz i) _

/-- A monomial of degree at most `n` in each of the elements `z i ∈ x` has total degree at most
`n` times the number of the `z i`. -/
theorem prod_pow_mem_affineForms_pow_card_mul {ι : Type} [Fintype ι] {z : ι → L} {d : ι → ℕ}
    (hz : ∀ i, z i ∈ x) (le : ∀ i, d i ≤ n) :
    ∏ i, z i ^ d i ∈ affineForms κ x ^ (Fintype.card ι * n) :=
  prod_pow_mem_affineForms_pow hz (Finset.sum_le_card_nsmul _ _ n fun i _ ↦ le i)

open MvPolynomial in
/-- The `n`-th power of the span of `1` and the `z i` is the image of the polynomials of total
degree at most `n` under evaluation at `z`. -/
theorem affineForms_pow_range_eq_map {ι : Type} (z : ι → L) (n : ℕ) :
    affineForms κ (range z) ^ n = (restrictTotalDegree ι κ n).map (aeval z).toLinearMap := by
  -- These polynomials come from the forms of degree `n` in one more variable by setting it to one.
  have factors : aeval (Option.elim · 1 z) = (aeval (R := κ) z).comp dehomogenize :=
    AlgHom.ext fun F ↦ (aeval_dehomogenize (x := (Option.elim · 1 z)) rfl F).symm
  rw [affineForms, ← Option.range_elim, ← map_homogeneousSubmodule_aeval, factors,
    AlgHom.comp_toLinearMap, map_comp, map_dehomogenize_homogeneousSubmodule]

/-- An element lies in the `n`-th power of the span of `1` and the `z i` if and only if it is the
value at `z` of a polynomial of total degree at most `n`. -/
theorem mem_affineForms_pow_range_iff_exists_aeval {ι : Type} {z : ι → L} :
    a ∈ affineForms κ (range z) ^ n ↔
      ∃ P : MvPolynomial ι κ, P.totalDegree ≤ n ∧ P.aeval z = a := by
  simp [affineForms_pow_range_eq_map, MvPolynomial.mem_restrictTotalDegree]

theorem _root_.Submodule.rank_mul_le (V W : Submodule κ L) :
    Module.rank κ ↥(V * W) ≤ Module.rank κ V * Module.rank κ W := by
  rw [← mulMap_range, ← rank_tensorProduct']
  exact rank_range_le _

open MvPolynomial in
/-- The polynomials of degree at most `m` in `n` elements `z` form a space of dimension at most
`(m + 1) ^ n`. -/
theorem rank_affineForms_pow_le {ι : Type} [Fintype ι] (z : ι → L) (m : ℕ) :
    Module.rank κ ↥(affineForms κ (range z) ^ m) ≤ ((m + 1) ^ Fintype.card ι : ℕ) := by
  grw [affineForms_pow_range_eq_map, rank_map_le, ← finrank_eq_rank,
    finrank_restrictTotalDegree_le]

/-- The polynomials of degree at most `m` in the values of a linear map on a space of dimension `n`
form a space of dimension at most `(m + 1) ^ n`, as the values at a basis suffice. -/
theorem rank_affineForms_range_pow_le {S : Type} [AddCommGroup S] [Module κ S]
    [FiniteDimensional κ S] (T : S →ₗ[κ] L) (m : ℕ) :
    Module.rank κ ↥(affineForms κ (range T) ^ m) ≤ ((m + 1) ^ finrank κ S : ℕ) := by
  have basis : affineForms κ (range T) = affineForms κ (range (T ∘ finBasis κ S)) := by
    simp [affineForms, span_insert, range_comp, ← LinearMap.coe_range]
  grw [basis, rank_affineForms_pow_le, Fintype.card_fin]

/-- An element of `κ[x]` has degree at most `n` in `x` for all large `n`. -/
theorem eventually_mem_affineForms_pow (ha : a ∈ Algebra.adjoin κ x) :
    ∀ᶠ n : ℕ in Filter.atTop, a ∈ affineForms κ x ^ n := by
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_eq_range κ x).le ha
  filter_upwards [Filter.eventually_ge_atTop P.totalDegree] with n le
  simpa using (mem_affineForms_pow_range_iff_exists_aeval (z := Subtype.val)).2 ⟨P, le, rfl⟩

end Cartier

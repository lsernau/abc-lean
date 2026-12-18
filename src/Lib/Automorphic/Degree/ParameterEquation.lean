import Lib.Automorphic.BailyBorel.EtaleLocus
import Lib.Automorphic.Degree.Embedding
import Lib.Automorphic.FormRing.Generation
import Lib.Automorphic.Meromorphic.Modular

/-!
# Bounds at all places from equations over parameters

This file bounds an automorphic form in terms of given forms `b_i` at all places at once, starting
from algebraic equations of known degree and height. The argument is algebraic: in a `ℂ`-algebra
inside a field, `a` is given the degree `j` and is integral over elements `b_i` of degree one. The
bounds are taken from a fast growing sequence `σ` (`GrowthScale`), and *small* means at most
`σ (s + c)` for an absolute constant `c`, where `σ s` bounds `j` and the given degrees and
logarithmic heights, and the exponent `σ.dim s` bounds the numbers of the `b_i`, of the elements `a`
and of the parameters `t` below.

Suppose that, for one `v ≠ 0`, the `b_i / v` and `a / v ^ j` are roots of nonzero polynomials over
`ℤ[t]` of small degree and logarithmic height, with `t` algebraically independent. Then
`|d a| ≤ C ‖b‖ ^ j` for an integer `d > 0`, with `C = 1` at non-archimedean places and with `log d`,
`log C` small (`Size.exists_integrallyDominates_of_isIntegral`). The idea is to record degrees by a
variable `X` and to take `v X` as one more parameter. The results are applied to forms in
`New.Shimura.SmallForms` and `New.Period.Translates.AuxiliaryForms`.

Reference: cf. D'Andrea, Krick, Sombra, Heights of varieties in multiprojective spaces and
arithmetic Nullstellensätze, 2013, Thm 0.4 (arXiv numbering).
-/

open Polynomial Set Size

/-- Equations for ratios give equations for homogeneous elements, with one more parameter. Let `t`
be algebraically independent in `L` and `v ≠ 0`. Then `L(X)` contains an algebraically independent
family `x`, namely `v X` and `t`, with the following property. If `i ≤ σ s` and `g / v ^ i` is a
root of a nonzero polynomial over `ℤ[t]` of size (degree and logarithmic height) at most `σ s`, then
`g X ^ i` is a root of one over `ℤ[x]` of size at most `σ (s + 30)`. The 30 steps pay for a power
and a product of algebraic elements. -/
theorem Size.exists_forall_monomial_mem_smallPolyRoots {L μ : Type} [Field L] [Algebra ℂ L]
    (σ : GrowthScale) (s : ℕ) {t : μ → L} (independent : AlgebraicIndependent ℂ t)
    {v : L} (ne : v ≠ 0) :
    ∃ x : Unit ⊕ μ → RatFunc L, AlgebraicIndependent ℂ x ∧ ∀ {i g}, i ≤ σ s →
      g / v ^ i ∈ smallPolyRoots (σ s) (range t) →
        algebraMap _ _ (monomial i g) ∈ smallPolyRoots (σ (s + 30)) (range x) := by
  let K := RatFunc L
  let x := Sum.elim (fun _ : Unit => v • (RatFunc.X : K)) (algebraMap _ K ∘ t)
  have transcendental : Transcendental L (v • (RatFunc.X : K)) := fun algebraic =>
    RatFunc.transcendental_X (by simpa [ne] using algebraic.smul v⁻¹)
  refine ⟨x, independent.sumElim_comp (algebraicIndependent_unique_type_iff.2 transcendental),
    fun {i g} hi small => ?_⟩
  -- The monomial is `(g / v ^ i) (v X) ^ i`.
  have eq : algebraMap _ K (monomial i g) = algebraMap _ K (g / v ^ i) * x (.inl ()) ^ i := by
    simp [K, x, Algebra.smul_def, mul_pow, ← mul_assoc, ne]
  have quotient : algebraMap _ K (g / v ^ i) ∈ smallPolyRoots (σ s) (range x) :=
    map_mem_smallPolyRoots (algebraMap L K).injective (by simp [range_subset_iff, x]) small
  rw [eq]
  small

/-- **One denominator for a family.** In a field `K` over `ℂ` let all `B i` and `A p` be roots of
nonzero polynomials over `ℤ[x]` of degree and logarithmic height at most `σ s`, with `x`
algebraically independent, and let the three families have at most `σ.dim s` members. Let all
`A p` be integral over `ℂ[B]`, and put `e = σ (s + 210)`. For some positive integer `d ≤ 2 ^ e` all
multiples `d A p` are integral over `ℤ[B]` and at most `2 ^ e max (1, ‖B‖) ^ e`. -/
theorem Size.exists_isIntegralOfGrowth_of_isIntegral {K κ ι μ : Type} [Field K] [CharZero K]
    [Algebra ℂ K] [Fintype κ] [Fintype ι] [Fintype μ] {σ : GrowthScale} {s : ℕ} {B : κ → K}
    {A : ι → K} (dim_le : Fintype.card μ ≤ σ.dim s) (card_le : Fintype.card κ ≤ σ.dim s)
    (few : Fintype.card ι ≤ σ.dim s) {x : μ → K} (free : AlgebraicIndependent ℂ x)
    (small_B : ∀ i, B i ∈ smallPolyRoots (σ s) (range x))
    (small_A : ∀ p, A p ∈ smallPolyRoots (σ s) (range x))
    (integral : ∀ p, IsIntegral (Algebra.adjoin ℂ (range B)) (A p)) :
    ∃ d ∈ Ioc (0 : ℕ) (2 ^ σ (s + 210)), ∀ p,
      IsIntegralOfGrowth (σ (s + 210)) (σ (s + 210)) B (d * A p) := by
  have family : IsSmallFamily σ (s + 5) (∅ : Set ℂ) (range A ∪ range B) := by
    refine .of_algebraicIndependent free (by small) (toFinite _) (by small) ?_
    rw [image_empty, empty_union, union_subset_iff, range_subset_iff, range_subset_iff]
    exact ⟨fun p ↦ mem_smallPolyRoots_of_le (small_A p) le_self_add,
      fun i ↦ mem_smallPolyRoots_of_le (small_B i) le_self_add⟩
  -- Each `A p` has a small denominator `N p`. Take their product.
  choose N pos N_le growth using fun p ↦ family.exists_isIntegralOfGrowth_natCast_mul
    (insert_subset (.inl ⟨p, rfl⟩) subset_union_right) (integral p)
  have d_le : ∏ p, N p ≤ 2 ^ σ (s + 200) := by
    grw [Finset.prod_le_pow_card _ _ _ fun p _ ↦ N_le p, ← pow_mul]
    small
  refine ⟨∏ p, N p, ⟨Finset.prod_pos fun p _ ↦ pos p, d_le.trans (by small)⟩, fun p ↦ ?_⟩
  exact ((growth p).natCast_mul_of_dvd (Finset.dvd_prod_of_mem N (Finset.mem_univ p)) d_le).mono
    (by small) (by small)

/-- **Domination from small equations.** Let `R` be a `ℂ`-algebra inside a field `L`. Suppose that,
for one `v ≠ 0`, all `b i / v` and `a p / v ^ j` are roots of nonzero polynomials over `ℤ[t]` of
degree and logarithmic height at most `σ s`, with `t` algebraically independent. Suppose also that
`j ≤ σ s`, and that the families `t`, `b` and `a` each have at most `σ.dim s` members (the bound of
the scale for numbers of variables). Let all `a p X ^ j` be integral over the `b i X` in `R[X]`.

Put `e = σ (s + 240)`; the offset is 30 for the parameter `v X` and 210 for the denominator. For
some positive integer `d ≤ 2 ^ e` and all `p` one has `|d a p| ≤ ‖b‖ ^ j` for all valuations and
`|d a p| ≤ 2 ^ e ‖b‖ ^ j` for all complex specialisations (`IntegrallyDominates`). -/
theorem Size.exists_integrallyDominates_of_isIntegral {R L κ ι μ : Type} [CommRing R] [Field L]
    [CharZero L] [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [FaithfulSMul R L]
    [Fintype κ] [Fintype ι] [Fintype μ] {σ : GrowthScale} {s j : ℕ} {b : κ → R} {a : ι → R}
    (dim_le : Fintype.card μ ≤ σ.dim s) (card_le : Fintype.card κ ≤ σ.dim s)
    (few : Fintype.card ι ≤ σ.dim s) (hj : j ≤ σ s)
    {t : μ → L} (independent : AlgebraicIndependent ℂ t) {v : L} (ne : v ≠ 0)
    (small_b : ∀ i, algebraMap R L (b i) / v ∈ smallPolyRoots (σ s) (range t))
    (small : ∀ p, algebraMap R L (a p) / v ^ j ∈ smallPolyRoots (σ s) (range t))
    (integral : ∀ p, IsIntegral (Algebra.adjoin ℂ (range (monomial 1 ∘ b))) (monomial j (a p))) :
    ∃ d ∈ Ioc (0 : ℕ) (2 ^ σ (s + 240)), ∀ p,
      IntegrallyDominates (σ (s + 240)) j b (d * a p) := by
  -- Embed `R[X]` in the field `L(X)` by `ψ`. The images `B` of the `b X` and `A` of the `a X ^ j`
  -- are small roots over an algebraically independent family.
  let ψ := (IsScalarTower.toAlgHom ℂ L[X] (RatFunc L)).comp
    (mapAlgHom (IsScalarTower.toAlgHom ℂ R L))
  have injective : Function.Injective ψ := (RatFunc.algebraMap_injective L).comp
    (map_injective _ (FaithfulSMul.algebraMap_injective R L))
  obtain ⟨x, free, root⟩ := exists_forall_monomial_mem_smallPolyRoots σ s independent ne
  let B := ψ ∘ monomial 1 ∘ b
  let A := ψ ∘ monomial j ∘ a
  have small_A (p) : A p ∈ smallPolyRoots (σ (s + 30)) (range x) := by
    simpa [A, ψ] using root hj (small p)
  have small_B (i) : B i ∈ smallPolyRoots (σ (s + 30)) (range x) := by
    simpa [B, ψ] using root (σ.one_le s) (by simpa using small_b i)
  obtain ⟨d, hd, growth⟩ :=
    exists_isIntegralOfGrowth_of_isIntegral (by small) (by small) (by small) free small_B small_A
      fun p ↦ (isIntegral_adjoin_range_comp_iff ψ injective).2 (integral p)
  -- This growth pulls back to `R[X]`, where it gives domination.
  refine ⟨d, hd, fun p ↦ IsIntegralOfGrowth.integrallyDominates (d := σ (s + 240)) ?_⟩
  refine .of_map (f := ψ.toRingHom) injective ?_
  simpa only [← nsmul_eq_mul, map_nsmul] using! growth p

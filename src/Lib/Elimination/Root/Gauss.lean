import Lib.Elimination.Root.Family
import Lib.Valuation.Gauss.Family
import Lib.Valuation.ZariskiRiemann.Compact

/-!
# Integrality of algebraic functions at a Gauss point

This file gives a criterion for algebraic functions of bounded size to be integral for a valuation
ring `U` of a field `K ⊇ k`, at a point that generalises the Gauss norm on `k(z)`. A *Gauss family*
`z` in `K` (`Valuation.IsGaussFamily`) consists of integral elements at which every polynomial over
`k` has the value of its largest coefficient. The *roots of size* `g` over a set `S` of *constants*
(`smallPolyRoots g S`) are the roots of the nonzero one-variable polynomials that arise, by
substituting constants, from integer polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^
g`. The letter `σ` denotes an increasing sequence of such bounds `g` (`GrowthScale`).

Let `C ⊆ k`. If the roots of size `σ (s + 3)` over `C` in `k` are integral, so are the roots of size
`σ s` over `C` and `z` in `K` (`Valuation.IsGaussFamily.smallPolyRoots_subset_valuationSubring`).
Indeed a coefficient of the equation of such a root is a polynomial in `z`, so it has the value of
one of its own coefficients, which is zero or a unit. This is used in
`New.Faltings.Shafarevich.GeneralType.GaloisDescent`.
-/

open Set Size MvPolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s : ℕ}
    {U : ValuationSubring K}

/-- **Integrality of small roots at a Gauss family.** Let `z` be a Gauss family over `k` for the
valuation ring `U`. If `U` contains the roots of size `σ (s + 3)` over `C` in `k`, then it contains
the roots of size `σ s` over `C` and `z` in `K`. -/
theorem Valuation.IsGaussFamily.smallPolyRoots_subset_valuationSubring {ι : Type} {z : ι → K}
    (gauss : U.valuation.IsGaussFamily k z)
    {C : Set k} (constants : ∀ c ∈ smallPolyRoots (σ (s + 3)) C, algebraMap k K c ∈ U) :
    smallPolyRoots (σ s) (algebraMap k K '' C ∪ range z) ⊆ U := by
  -- It suffices that each small polynomial `Q(z) ≠ 0` is a unit. It has the value of one of its
  -- coefficients `c`, which is a unit since `c` and `c⁻¹` are small roots.
  refine Size.smallPolyRoots_subset_valuationSubring fun b hb ne ↦ ?_
  obtain ⟨Q, small, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 hb
  obtain ⟨d, value : U.valuation (aeval z Q) = U.valuation (algebraMap k K (Q.coeff d))⟩ :=
    gauss.exists_valuation_aeval_eq_valuation_coeff Q
  set c := Q.coeff d
  have root : c ∈ smallPolyRoots (σ (s + 1)) C :=
    mem_smallPolyRoots_of_mem_smallPolyValues (coeff_mem_smallPolyValues small d)
  have unit : IsUnitIn U (algebraMap k K c) :=
    ⟨fun zero ↦ ne (by simpa [zero] using value), constants c (by small),
      by simpa using constants c⁻¹ (inv_mem_smallPolyRoots root)⟩
  exact value.trans (U.valuation_eq_one_iff_isUnitIn.2 unit)

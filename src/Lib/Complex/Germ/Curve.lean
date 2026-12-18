import Lib.Birational.Adjunction
import Lib.Complex.Variety.Generic
import Lib.Valuation.Divisorial.BranchGerm

/-!
# Curve selection

This file joins a generic point of a complex variety to a special point by an analytic arc. Let `k`
be a countable subfield of `ℂ` and `z` a point with coordinates in an extension `L` of `k`. Let `z`
*specialize* to a point `a ≠ z` with coordinates in `k`: every polynomial over `k` that vanishes at
`z` vanishes at `a`. Then there is a germ of an analytic arc through `a` along which exactly those
polynomials over `k` vanish that vanish at `z` (`SpecializesOver.exists_analyticAt`).

The idea is to blow up `a` on the variety with the generic point `z`, and to take an arc that
crosses a component of the exceptional divisor at a generic point. Such an arc is an embedding of
`k(z)` in the field `meromorphicGerms` of germs at `0` of meromorphic functions.
`Lib.Elimination.Specialization.Moved` uses the result to deform a point while preserving its
equations of bounded degree and height.
-/

open Filter FunctionField IntermediateField LaurentSeries MvPolynomial Set Topology

namespace meromorphicGerms

variable {k L μ : Type} [Field k] [Countable k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype μ]

/-- Let `L` be a finitely generated extension of a countable subfield `k` of `ℂ`. Let finitely many
elements `w j`, not all zero, lie in the maximal ideal of a valuation ring `U` of `L` that contains
`k`. Then some `k`-embedding of `L` in the field of meromorphic germs sends each `w j` to a germ
that vanishes at `0`. -/
theorem exists_algHom_one_le_orderTop [Algebra.EssFiniteType k L] {w : μ → L} (ne : w ≠ 0)
    {U : ValuationSubring L} (hU : U.IsOver k) (lt : ∀ j, U.valuation (w j) < 1) :
    ∃ φ : L →ₐ[k] meromorphicGerms, ∀ j, (1 : ℤ) ≤ (φ (w j)).val.orderTop := by
  -- Let `w l` be largest. Then `1 / w l` has a pole at `U`.
  obtain ⟨l, ne, largest⟩ := exists_ne_zero_forall_map_le U.valuation ne
  have pole : (w l)⁻¹ ∉ U := by simpa [ne] using U.mem_nonunits_iff_or.1 (lt l)
  -- Blow up: `1 / w l` has a pole at a prime divisor `O` at which the `w j / w l` are regular.
  obtain ⟨O, hO, regular : range (w · / w l) ⊆ O, pole : (w l)⁻¹ ∉ O⟩ :=
    exists_isDivisorial_notMem hU pole (finite_range _)
      (range_subset_iff.2 fun j ↦ U.div_mem_of_valuation_le (largest j))
  -- The valuation `O` is the order of vanishing along an arc, on which `w l` vanishes at `0`.
  obtain ⟨φ, rfl : holomorphic.comap _ = O, -⟩ := exists_comap_holomorphic_eq_of_isDivisorial hO
  have vanishes : place.1 (φ (w l)) < 1 := by
    simpa [place.mem_ring_iff, one_lt_inv_iff₀, zero_lt_iff, ne] using pole
  refine ⟨φ, fun j ↦ (isExpansionAlong_val.valuation_lt_exp_iff (N := 0)).1 ?_⟩
  have holomorphic : place.1 (φ (w j / w l)) ≤ 1 := regular ⟨j, rfl⟩
  simpa [ne] using (mul_le_of_le_one_left' holomorphic).trans_lt vanishes

/-- **Curve selection.** Let `k` be a countable subfield of `ℂ`, and let the point `z` specialize
over `k` to a different point `a` with coordinates in `k`. Then there is an arc `γ`, analytic at `0`
and with `γ 0 = a`, such that a polynomial over `k` vanishes at `z` if and only if it vanishes at
`γ s` for all `s` near `0`. -/
theorem _root_.SpecializesOver.exists_analyticAt {z : μ → L} {a : μ → k}
    (below : SpecializesOver k z a) (ne : z ≠ algebraMap k L ∘ a) :
    ∃ γ : ℂ → μ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = algebraMap k ℂ ∘ a ∧
      ∀ Q : MvPolynomial μ k, aeval z Q = 0 ↔ ∀ᶠ s in 𝓝 0, aeval (γ s) Q = 0 := by
  -- Regard `z` as a point `x` over `K = k(z)`. The `x j - a j` vanish at a valuation ring `U`.
  let K := adjoin k (range z)
  let x (j) : K := ⟨z j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have same (Q : MvPolynomial μ k) : aeval z Q = 0 ↔ aeval x Q = 0 :=
    aeval_algebraMap_eq_zero_iff_of_injective L (x := x) Subtype.val_injective
  have := RingHom.ker_isPrime (eval a)
  obtain ⟨U, centre : ∀ Q, aeval x Q ∈ U ∧ (U.valuation (aeval x Q) < 1 ↔ eval a Q = 0)⟩ :=
    (RingHom.ker (eval a)).exists_valuationSubring_lt_one_iff (aeval x).toRingHom
      fun Q root ↦ below Q ((same Q).2 root)
  -- So they become germs `η j` that vanish at `0`. Let `γ` be `a` plus their sum.
  let w (j) := aeval x (X j - C (a j))
  obtain ⟨φ, vanishes⟩ := exists_algHom_one_le_orderTop (w := w)
    (by simpa [w, funext_iff, sub_eq_zero, Subtype.ext_iff] using! ne)
    (fun c : k ↦ by simpa using (centre (C c)).1)
    fun j ↦ (centre _).2.mpr (by simp)
  let η (j) := φ (w j)
  let γ (s j) := algebraMap k ℂ (a j) + (η j).val.eval s
  have arc (j) : (φ (x j)).val.HasSumNearZero (γ · j) := by
    simpa [γ, η, w, IsScalarTower.algebraMap_apply k ℂ meromorphicGerms] using
      (hasSumNearZero_const (algebraMap k ℂ (a j))).add (hasSumNearZero_val (η j))
  have analytic (j) : AnalyticAt ℂ (γ · j) 0 := analyticAt_const.add
    ((hasSumNearZero_val (η j)).analyticAt_eval (zero_le_one.trans (vanishes j)))
  have start : γ 0 = algebraMap k ℂ ∘ a :=
    funext fun j ↦ by simp [γ, η, le_orderTop_iff.1 (vanishes j)]
  -- An embedding preserves the equations, and these hold at `a` too.
  refine ⟨γ, .pi analytic, start, fun Q ↦ ?_⟩
  have value : (φ (aeval x Q)).val.HasSumNearZero fun s ↦ aeval (γ s) Q := by
    simpa only [← comp_aeval_apply] using hasSumNearZero_aeval arc Q
  have punctured : (∀ᶠ s in 𝓝[≠] 0, aeval (γ s) Q = 0) ↔ aeval z Q = 0 := by
    rw [← value.eq_zero_iff, ZeroMemClass.coe_eq_zero, map_eq_zero φ, same]
  rw [← nhdsNE_sup_pure, eventually_sup, punctured]
  simpa [start, aeval_algebraMap_apply] using below Q

end meromorphicGerms

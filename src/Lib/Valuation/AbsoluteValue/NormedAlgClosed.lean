import Lib.Padic.TwoAdicCongruence
import Lib.LinearAlgebra.Spectrum.Semisimple
import Lib.Valuation.AbsoluteValue.Basic

/-!
# The values of an absolute value on an algebraically closed field

This file shows that radii in an algebraically closed valued field can be approximated by absolute
values of elements. Let `v` be a nontrivial absolute value on an algebraically closed field `K`. Its
values are dense in the positive reals (`AbsoluteValue.IsNontrivial.exists_mem_Ioo`), since `K` has
roots of all orders and so each rational power of a value is a value. This is used
in estimates for norms of differentials on curves. The file also records that an element of an
extension of `K` is transcendental if and only if it lies outside `K`.
-/

open Polynomial Real

/-- An element of an extension of an algebraically closed field `K` is transcendental over `K` if
and only if it does not lie in `K`. -/
theorem IsAlgClosed.transcendental_iff_notMem_range {K L : Type*} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] {x : L} : Transcendental K x ↔ x ∉ Set.range (algebraMap K L) :=
  not_congr ⟨fun algebraic ↦ algebraic.isIntegral.mem_range_algebraMap_of_minpoly_splits (splits _),
    fun ⟨a, eq⟩ ↦ eq ▸ isAlgebraic_algebraMap a⟩

namespace AbsoluteValue.IsNontrivial

variable {K : Type*} [Field K] [IsAlgClosed K] {v : AbsoluteValue K ℝ} (nontrivial : v.IsNontrivial)
include nontrivial

/-- **Density of the values.** A nontrivial absolute value on an algebraically closed field takes a
value in every open interval `(x, y)` with `x < y` and `0 < y`. -/
theorem exists_mem_Ioo {x y : ℝ} (pos : 0 < y) (lt : x < y) : ∃ c, v c ∈ Set.Ioo x y := by
  -- Take a value `v b > 1` and a positive `z` in the interval. If `r` is a rational number between
  -- the logarithms of `z` and `y` to the base `v b`, then `v b ^ r` is a value between `z` and `y`.
  obtain ⟨b, large⟩ := nontrivial.exists_abv_gt_one
  obtain ⟨z, ⟨above, z_pos⟩, below⟩ : ∃ z, (x < z ∧ 0 < z) ∧ z < y := by
    simpa using exists_between (max_lt lt pos)
  obtain ⟨r, lower, upper⟩ := exists_rat_btwn (logb_lt_logb large z_pos below)
  rw [logb_lt_iff_lt_rpow large z_pos] at lower
  rw [lt_logb_iff_rpow_lt large pos] at upper
  obtain ⟨c, eq⟩ := IsAlgClosed.exists_apply_eq_rpow b r
  exact ⟨c, by simp [eq, above.trans lower, upper]⟩

end AbsoluteValue.IsNontrivial

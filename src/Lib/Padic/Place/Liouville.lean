import Lib.Height.Growth
import Lib.Height.House
import Lib.Elimination.Integral.Dominates
import Lib.Height.Ratio
import Lib.NumberField.Place.Degree
import Lib.Padic.Place.Basic

/-!
# Height bounds and Liouville's inequality at a place

This file gives an upper and a lower bound for the absolute logarithmic height `h` of an algebraic
number; the two are compared in `New.Period.Translates.Determinant`. Let `y` be a point of
affine space with algebraic coordinates. A complex number `z` has growth `(e, m)` over `y`
(`IsIntegralOfGrowth e m y z`) if, for the sup norm, `|z| ≤ max (1, ‖y‖) ^ m` at all finite places
and `|z| ≤ 2 ^ e max (1, ‖y‖) ^ m` at all infinite ones. Summing over the places gives
`h(z) ≤ m h(y) + e log 2` (`IsIntegralOfGrowth.isAlgebraic_and_absLogHeight₁_le`).

Let `v` be a place of `ℂ` over `p` (an isomorphism `ℂ ≃ ℂ_p`) and `k ⊆ ℂ` a number field. If `p ^ t`
divides at `v` all conjugates over `k` of a nonzero algebraic number `z`, then
`t log p ≤ [k : ℚ] h(z)` (`PadicPlace.liouville_inequality`), by the contribution of these
conjugates to `h(z⁻¹) = h(z)`. A nonzero algebraic integer with small complex conjugates divides a
small natural number (`IsIntegral.exists_isIntegral_natCast_div`).

Reference: Bombieri, Gubler, Heights in Diophantine Geometry, 2006, §1.5.
-/

open Module NumberField Real

/-- Bounds at all places give a bound for the height. Let the point `y` of affine space have
coordinates in a field of algebraic numbers. Let `z` be bounded like an integer polynomial of degree
`m` in `y`: `|z| ≤ max (1, ‖y‖) ^ m` at all finite places and `|z| ≤ 2 ^ e max (1, ‖y‖) ^ m` at all
infinite ones, for the sup norm (`IsIntegralOfGrowth`). Then `z` is algebraic, and its absolute
logarithmic height is at most `m h(y) + e log 2`. -/
theorem Size.IsIntegralOfGrowth.isAlgebraic_and_absLogHeight₁_le {κ : Type} [Finite κ] {e m : ℕ}
    {y : κ → ℂ} {z : ℂ} (h : IsIntegralOfGrowth e m y z) {k : IntermediateField ℚ ℂ}
    [Algebra.IsAlgebraic ℚ k] (mem : ∀ j, y j ∈ k) :
    IsAlgebraic ℚ z ∧ absLogHeight₁ z ≤ m * affineAbsLogHeight y + e * log 2 := by
  refine NumberField.isAlgebraic_and_absLogHeight₁_le
    (fun j ↦ mem_algebraicClosure_iff.1 (le_algebraicClosure ℚ ℂ k (mem j))) (by positivity)
    (fun O s hs clears ↦ ?finite) fun τ l nonneg le ↦ ?infinite
  case finite =>
    -- The vector `s (1, y)` dominates `s ^ m z`.
    rw [← O.valuation_le_one_iff]
    exact (h.pow_mul_map (.id ℂ) s).valuation_le_one (by simp [Option.forall, -map_mul, hs, clears])
  case infinite =>
    rw [add_comm, exp_add, exp_nat_mul, exp_nat_mul, exp_log two_pos]
    exact h.norm_map_le τ (one_le_exp nonneg) fun j ↦ (le_exp_posLog _).trans (exp_le_exp.2 (le j))

open AbsoluteValue in
/-- **Liouville's inequality.** Let `z` be a nonzero algebraic number and `k` a number field. If all
conjugates of `z` over `k` are divisible by `p ^ t` in the valuation ring of the place, then
`t log p ≤ [k : ℚ] h(z)`, where `h` is the absolute logarithmic height. -/
theorem PadicPlace.liouville_inequality {p t : ℕ} [Fact p.Prime] (v : PadicPlace p)
    (k : IntermediateField ℚ ℂ) [NumberField k] {z : ℂ} (algebraic : IsAlgebraic ℚ z) (ne : z ≠ 0)
    (mem : ∀ φ : Gal(ℂ/k), φ z / p ^ t ∈ v.ring) : t * log p ≤ finrank ℚ k * absLogHeight₁ z := by
  -- At the conjugates of `v` over `k` the local height of `z⁻¹` is at least `t log p`.
  have large (φ : Gal(ℂ/k)) : t * log p ≤ log⁺ (v.abs (φ z⁻¹)) := by
    have log_eq : log (v.abs (φ z / p ^ t)) = t * log p - log (v.abs (φ z⁻¹)) := by
      simp [log_mul, ne, NeZero.ne, v.isPadic_abs.apply_prime, add_comm]
    exact le_max_of_le_right (by linarith [log_nonpos (v.abs.nonneg _) (mem φ)])
  have degree : arithmeticPlaces.DegreeLE (fun w ↦ log⁺ (w z⁻¹)) (absLogHeight₁ z) := by
    simpa using (hasDegree_posLog algebraic.inv).upper
  exact degree.liouville_inequality k Gal(ℂ/k) (fun _ ↦ posLog_nonneg) (.finite v.isPadic_abs) large

/-- **A small natural multiple.** Let the algebraic integer `ξ ≠ 0` of `K` have complex
conjugates of absolute value at most `R`. Then `ξ` divides some natural number `N` between `1` and
`R ^ [K : ℚ]`; the proof takes its absolute norm. -/
theorem IsIntegral.exists_isIntegral_natCast_div {K : IntermediateField ℚ ℂ} [NumberField K] {ξ : ℂ}
    {R : ℝ} (integral : IsIntegral ℤ ξ) (mem : ξ ∈ K) (ne : ξ ≠ 0)
    (norm_le : ∀ φ : ℂ ≃+* ℂ, ‖φ ξ‖ ≤ R) :
    ∃ N : ℕ, 0 < N ∧ N ≤ R ^ finrank ℚ K ∧ IsIntegral ℤ (N / ξ) := by
  lift ξ to K using mem
  let z : 𝓞 K := ⟨ξ, isIntegral_algebraMap_iff.1 integral⟩
  have house_le : house ξ ≤ R := house_le_iff_forall_embedding.2
    ((Complex.surjective_comp (algebraMap K ℂ)).forall.2 norm_le)
  have z_ne : z ≠ 0 := fun zero ↦ ne congr((($zero : K) : ℂ))
  obtain ⟨N, pos, ⟨c, eq⟩, N_le⟩ := exists_dvd_natCast_le_pow z_ne house_le
  have quotient : N / (ξ : ℂ) = (c : K) :=
    EuclideanDomain.eq_div_of_mul_eq_right ne congr((($eq.symm : K) : ℂ)) |>.symm
  exact ⟨N, pos, N_le, by simpa [quotient] using c.isIntegral_coe.map K.val⟩

import Mathlib

/-!
# Interpolation: bounding one coefficient of a sum of characters

This file bounds a single coefficient of a linear combination of characters from a bound for its
values. It is a quantitative form of Dedekind's theorem on the independence of characters.

Let `R` be a commutative ring with a valuation `|·|`, written multiplicatively, and let the `χ i` be
finitely many multiplicative maps from a monoid `A` to the elements of `R` with `|x| ≤ 1`. Suppose
that `|∑ c i * χ i a| ≤ r` for all `a`, and fix an index `i₀` and `x ∈ A`. Call `χ i` *congruent* to
`χ i₀` if `|χ i a - χ i₀ a| < 1` for all `a`. Then `|c i₀| ∏ |y| ≤ r`, where `y` runs over the
distinct differences `χ i₀ x - χ i x` for the congruent `χ i` with `i ≠ i₀`
(`Valuation.exists_map_mul_prod_sub_le`). As in Lagrange interpolation, one multiplies the
coefficients by a product that vanishes at every index but `i₀`.

In `New.Corollaries.Serre.Conjugates` this isolates one point in a linear congruence between the
values of modular functions.
-/

open Finset

variable {R A Γ ι κ : Type*} [CommRing R] [Monoid A] [LinearOrderedCommGroupWithZero Γ] [Fintype ι]

/-- **Interpolation.** Let the `χ i` be multiplicative maps from a monoid `A` to the elements of
valuation at most one, and let `|∑ c i * χ i a| ≤ r` for all `a`. Think of `χ i` as the evaluation
of functions `a ∈ A` at a point `i`. Fix a function `x`, and suppose that each point `i ≠ i₀` that
is congruent to `i₀`, that is `|χ i a - χ i₀ a| < 1` for all `a`, has `χ i₀ x - χ i x = y k` for
some `k ∈ T`. Then `|c i₀| ∏ |y k| ≤ r`, where `k` runs over some finite subset of `T`. -/
theorem Valuation.exists_map_mul_prod_sub_le (v : Valuation R Γ) {χ : ι → A →* R}
    (integral : ∀ i a, v (χ i a) ≤ 1) {c : ι → R} {r : Γ}
    (sum_le : ∀ a, v (∑ i, c i * χ i a) ≤ r) (i₀ : ι) {T : Set κ} {x : A} {y : κ → R}
    (covers : ∀ i ≠ i₀, (∀ a, v (χ i a - χ i₀ a) < 1) → ∃ k ∈ T, χ i₀ x - χ i x = y k) :
    ∃ s : Finset κ, ↑s ⊆ T ∧ v (c i₀) * ∏ k ∈ s, v (y k) ≤ r := by
  -- The functions `i ↦ χ i a` form a monoid. So their span over the integers of `v` is an algebra
  -- `B`, and the bound holds on `B`. It contains `i ↦ χ i x - y` if `|y| ≤ 1`.
  classical
  let B := Algebra.adjoin v.integer (MonoidHom.mrange (MonoidHom.pi χ) : Set (ι → R))
  have bound {φ} (hφ : φ ∈ B) : v (c ⬝ᵥ φ) ≤ r := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hφ
    let bounded := (v.leSubmodule r).comap (dotProductBilin R v.integer c)
    exact (Submodule.span_le (p := bounded)).2 (Set.range_subset_iff.2 sum_le) hφ
  have factor (x) {y} (hy : v y ≤ 1) : (χ · x - y) ∈ B :=
    sub_mem (Algebra.subset_adjoin ⟨x, rfl⟩) (B.algebraMap_mem ⟨y, hy⟩)
  -- If `χ j` is not congruent to `χ i₀`, some `z j` has `1 ≤ |χ j (z j) - χ i₀ (z j)|`. This gives
  -- a function `Ψ ∈ B` that vanishes at all such `j` and has `1 ≤ |Ψ i₀|`.
  let far : Finset ι := {j | ∃ a, 1 ≤ v (χ j a - χ i₀ a)}
  choose! z separates using fun j (hj : j ∈ far) ↦ (mem_filter.1 hj).2
  let Ψ := ∏ j ∈ far, (χ · (z j) - χ j (z j))
  have Ψ_mem : Ψ ∈ B := prod_mem fun j _ ↦ factor (z j) (integral j (z j))
  have Ψ_large : 1 ≤ v (Ψ i₀) := by
    simpa [Ψ, v.map_sub_swap (χ i₀ (z _))] using one_le_prod separates
  -- At each other `j ≠ i₀` some `χ j x - (χ i₀ x - y k)` vanishes. These factors make up `Φ`.
  have covered : ∀ j : {j // j ≠ i₀ ∧ j ∉ far}, ∃ k ∈ T, χ i₀ x - χ j x = y k :=
    fun ⟨j, ne, near⟩ ↦ covers j ne (by simpa [far] using near)
  choose k mem eq using covered
  let s := univ.image k
  let Φ := ∏ l ∈ s, (χ · x - (χ i₀ x - y l))
  have Φ_mem : Φ ∈ B :=
    prod_mem (forall_mem_image.2 fun j _ ↦ factor x (by grw [← eq, sub_sub_cancel, integral]))
  -- Only the term of `i₀` survives the multiplication by `Φ Ψ`.
  have vanishes (i) (ne : i ≠ i₀) : c i * (Φ i * Ψ i) = 0 := by
    by_cases hi : i ∈ far
    · simp [Ψ, prod_eq_zero hi]
    · simp [Φ, s, prod_eq_zero (mem_image_of_mem k (mem_univ ⟨i, ne, hi⟩)), ← eq]
  refine ⟨s, by grind, ?_⟩
  calc v (c i₀) * ∏ l ∈ s, v (y l)
    _ = v (c i₀ * Φ i₀) := by simp [Φ]
    _ ≤ v (c i₀ * Φ i₀) * v (Ψ i₀) := le_mul_of_one_le_right' Ψ_large
    _ = v (∑ i, c i * (Φ i * Ψ i)) := by simp [Fintype.sum_eq_single i₀ vanishes, mul_assoc]
    _ ≤ r := bound (mul_mem Φ_mem Ψ_mem)

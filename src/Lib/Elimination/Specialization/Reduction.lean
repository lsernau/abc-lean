import Lib.Elimination.Alike
import Lib.Elimination.Arithmetic.HeightBound
import Lib.Padic.Ramification.Unramified

/-!
# Reduction of small equations modulo a large prime

This file compares algebraic geometry of bounded complexity over `ℂ` and modulo a large prime. A
polynomial or algebraic number has *size* `g` if its degree and logarithmic height are at most `g`;
*small* means of size at most a term of a fast growing sequence `σ`, which throughout absorbs
exponentials (`σ.Absorbs id`). A place of `ℂ` over a large prime creates no small relation between
small algebraic numbers. They are integral there (`PadicPlace.mem_ring_of_mem_smallPolyRoots`), so
those in a field `E ⊆ ℂ` are zero or units in the valuation ring `Λ` of `E`. A small polynomial
in them is zero exactly if its image under a map from `Λ` to a field is; effective quantifier
elimination does the rest.

For a small number of variables `X`, a map from `Λ[X]` to a field kills a small polynomial exactly
if it vanishes at one suitable complex point (`exists_complex_point_map_eq_zero_iff`). This is used
for the models of Shimura varieties in `New.Period.IntegralModel`.

Reference: D'Andrea, Ostafe, Shparlinski, Sombra, Reductions modulo primes of systems of polynomial
equations and algebraic dynamical systems, 2015, Theorem 2.1 (dimension zero).
-/

open MvPolynomial Set IsLocalRing

theorem Size.smallPolys_mono {R τ : Type} [CommRing R] {σ : GrowthScale} {s t : ℕ} (le : s ≤ t) :
    smallPolys (R := R) (σ s) τ ⊆ smallPolys (σ t) τ :=
  smallPolysOver_mono (σ.mono le) (smallPolyRoots_mono (σ.mono le) subset_rfl)

/-! ### The integers at a large prime -/

namespace PadicPlace

open Size FunctionField

variable {E F τ : Type} [Field E] [Algebra E ℂ] [Field F]
  {p : ℕ} [Fact p.Prime] (v : PadicPlace p) {σ : GrowthScale}
  {s t u g : ℕ} (hσ : σ.Absorbs id) (large : σ u < p)
include hσ large

local notation "Λ" => v.integers E
local notation "j" => algebraMap Λ ℂ

section

variable {a : ℂ} (ha : a ∈ smallPolyRoots (σ s) ∅)
include ha

/-- An algebraic number of size `σ s` (degree and logarithmic height) is integral at every place
over a prime `p > σ (s + 2)`. -/
theorem mem_ring_of_mem_smallPolyRoots (le : s + 2 ≤ u := by omega) : a ∈ v.ring := by
  -- A multiple `N a` is an algebraic integer, where `0 < N < p` is a unit at the place.
  obtain ⟨N, pos, N_le, integral⟩ := exists_le_two_pow_isIntegral_natCast_mul ha
  have lt : N < p := N_le.trans_lt (large.trans_le' (le_trans (by small) (σ.mono le)))
  have unit : v.abs N = 1 :=
    v.isPadic_abs.apply_natCast_eq_one_iff.2 (Nat.not_dvd_of_pos_of_lt pos lt)
  simpa [v.mem_ring_iff, unit] using v.abs_le_one_of_isIntegral integral

/-- At a place over a prime `p > σ (s + 14)`, inertia fixes the algebraic numbers of size `σ s`. -/
theorem mem_inertiaField_of_mem_smallPolyRoots
    (le : s + 14 ≤ u := by omega) : a ∈ v.inertiaField := by
  -- The difference of `a` and a conjugate under inertia is no unit, but its inverse is small.
  intro φ
  have conjugate : φ • a ∈ smallPolyRoots (σ s) ∅ :=
    map_mem_smallPolyRoots φ.1.toRingHom.injective (by simp) ha
  have divisible : v.abs (φ • a - a) < 1 := by
    simpa using! φ.2.abs_sub_lt a (v.mem_ring_of_mem_smallPolyRoots hσ large ha)
  have inverse : (φ • a - a)⁻¹ ∈ v.ring := v.mem_ring_of_mem_smallPolyRoots hσ large
    (inv_mem_smallPolyRoots (sub_mem_smallPolyRoots conjugate ha))
  simpa [v.mem_ring_iff, inv_le_one_iff₀, divisible.not_ge, sub_eq_zero] using inverse

end

/-- Let `p > σ (s + 2)`, and let the field `E` contain the algebraic numbers of size `σ s`. A
complex polynomial of size `σ s` is the image of a polynomial of that size over the integers of
`E`. -/
theorem smallPolys_subset_image (rational : smallPolyRoots (σ s) ∅ ⊆ range (algebraMap E ℂ))
    (le : s + 2 ≤ u := by omega) :
    smallPolys (σ s) τ ⊆ map j '' smallPolys (σ s) τ := by
  have integral : smallPolyRoots (σ s) ∅ ⊆ j '' smallPolyRoots (σ s) ∅ := fun a ha ↦ by
    obtain ⟨b, rfl⟩ := rational ha
    exact ⟨⟨b, v.mem_ring_of_mem_smallPolyRoots hσ large ha⟩,
      (map_mem_smallPolyRoots_iff integers.injective).1 (by simpa using! ha), rfl⟩
  exact (smallPolysOver_mono le_rfl integral).trans_eq (image_map_smallPolysOver j).symm

/-- Let `s ≤ t` and `p > σ (t + 24)`. The integers of `E` of size `σ s` satisfy the same integer
equations of size `σ t` as their images under any homomorphism `ρ` to a field. -/
theorem sameSmallRelationsAt (hs : s ≤ t) (ρ : Λ →+* F) (le : t + 24 ≤ u := by omega) :
    SameSmallRelationsAt σ ((j).prod ρ '' smallPolyRoots (σ s) ∅) t := by
  -- A small nonzero polynomial in these integers is a unit, so neither `j` nor `ρ` kills it.
  suffices unit : ∀ a ∈ smallPolyValues (σ t) (smallPolyRoots (σ s) (∅ : Set Λ)),
      a ≠ 0 → IsUnit a from
    ⟨hσ, (finite_smallPolyRoots finite_empty).image _, sameSmallRelations_image_of_isUnit j ρ unit⟩
  -- Its inverse is a root `a` of size `σ (t + 1)` over them. Such a root is a small algebraic
  -- number, so it lies in `Λ`.
  refine Subring.isUnit_of_smallPolyRoots_subset fun a ha ↦ ?_
  have root : a ∈ smallPolyRoots (σ (t + 20)) ∅ := mem_smallPolyRoots_of_subset_smallPolyRoots hσ ha
    (image_subset_iff.2 fun _ ↦ algebraMap_mem_smallPolyRoots)
  exact v.mem_ring_of_mem_smallPolyRoots hσ large (algebraMap_mem_smallPolyRoots root)

/-- Let `Λ` be the integers of `E` at a prime `p > σ (s + 50)`, with the inclusion `j` in `ℂ`. Let
`φ` map a polynomial ring over `Λ` in at most `σ s` variables to a field. Then there is a complex
point `z` such that `φ` kills a polynomial of size `σ s` if and only if it vanishes at `z`. -/
theorem exists_complex_point_map_eq_zero_iff [Fintype τ] (vars : Fintype.card τ ≤ σ s)
    (φ : MvPolynomial τ Λ →+* F) (le : s + 50 ≤ u := by omega) :
    ∃ z : τ → ℂ, ∀ P ∈ smallPolys (σ s) τ,
      φ P = 0 ↔ eval z (map j P) = 0 := by
  -- Take a complex point `z` with the same small equations as the point `φ ∘ X`, over the small
  -- constants and their images.
  have constants :
      SameSmallRelationsAt σ ((j).prod (φ.comp C) '' smallPolyRoots (σ s) ∅) (s + 11) :=
    v.sameSmallRelationsAt hσ large le_self_add _
  obtain ⟨z, partner⟩ := constants.exists_union_pairs_left vars (φ ∘ X)
  refine ⟨z, fun P small ↦ ?_⟩
  have same : eval₂Hom j z P = 0 ↔ eval₂Hom (φ.comp C) (φ ∘ X) P = 0 :=
    (sameSmallRelations_image_union_pairs_iff ..).1 partner.sameSmallRelations P small
  simpa [eval_map, ← eval₂_comp_left] using same.symm

end PadicPlace

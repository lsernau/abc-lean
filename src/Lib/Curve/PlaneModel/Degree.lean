import Lib.Combinatorics.CardBound
import Lib.Curve.Divisor.LinearSystem
import Lib.Curve.PlaneModel.Basic
import Lib.Elimination.Ideal.Relation
import Lib.Elimination.Root.PrimitiveElement
import Lib.Valuation.Polynomial.Basic

/-!
# The degree of plane models

This file bounds the degree of a plane curve by those of its coordinates. Let `K` be a function
field over `k` and `G(x, y) = 0` an irreducible equation, with `x` transcendental. For a constant
`y` the infinite degree `[K : k(y)]` is read as `0`.

The degree `[K : k(y)]` is the degree of `G` in `X` times `[K : k(x, y)]`
(`IsIrreducibleEquation.degreeOf_zero_mul_finrank`). The sum of the partial degrees, and with it the
total degree of `G`, is at most `[K : k(x)] + [K : k(y)]`
(`IsIrreducibleEquation.totalDegree_le_finrank_add`). A quotient of polynomials of degree at most
`w` in `x`, `y` has degree at most `w ([K : k(x)] + [K : k(y)])` (`finrank_le_of_aeval_mul_eq`).

Conversely, if `K = k(x, y)`, then `y` has degree at most `deg G`. These bounds are used in
`PlaneModel.Small` and `PlaneModel.SmallRelation`, among others.
-/

open IntermediateField Module MvPolynomial

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {D : Divisor k K}
  {G : MvPolynomial (Fin 2) k} {x y : K}

/-- For an effective divisor `D`, a polynomial of total degree at most `n` in elements of `L(D)`
lies in `L(nD)`. -/
theorem Divisor.aeval_mem_sections_nsmul {σ : Type*} (hD : 0 ≤ D) {z : σ → K}
    (hz : ∀ i, z i ∈ D.sections) {H : MvPolynomial σ k} {n : ℕ} (hH : H.totalDegree ≤ n) :
    aeval z H ∈ (n • D).sections := fun P ↦ by
  simpa [← WithZero.exp_nsmul] using P.1.map_aeval_le_mul_pow (M := 1)
    (fun _ ↦ P.algebraMap_mem_ring _) (WithZero.exp_le_exp.2 (hD P)) (fun i ↦ hz i P) hH

variable [IsFunctionField k K]

/-- For `i ≤ n` the power `f ^ i` lies in the Riemann–Roch space of `n` times the pole divisor of
`f`. -/
theorem pow_mem_sections_poles (f : K) {i n : ℕ} (le : i ≤ n) :
    f ^ i ∈ (n • poles k f).sections :=
  Divisor.sections_mono (nsmul_le_nsmul_left (poles_nonneg f) le)
    (Divisor.pow_mem_sections (mem_sections_poles f) i)

/-- Let `G(x, y) = 0` be the irreducible equation of two functions on a curve, `x` nonconstant. The
degree of `y` is the degree of `G` in `X` times `[K : k(x, y)]`. -/
theorem IsIrreducibleEquation.degreeOf_zero_mul_finrank (hG : IsIrreducibleEquation G x y) :
    G.degreeOf 0 * finrank k⟮x, y⟯ K = finrank k⟮y⟯ K := by
  by_cases hy : IsAlgebraic k y
  · -- A constant `y` has degree zero, and `G` does not involve `X`, as `y` would be transcendental.
    have constant : G.degreeOf 0 = 0 := by
      by_contra involves
      have free : AlgebraicIndependent k (![x, y] ∘ (finSuccEquiv 1).symm ∘ some) :=
        .of_degreeOf_ne_zero (fun H ↦ (hG.aeval_eq_zero_iff_dvd H).1) _ involves
      exact free.transcendental 0 hy
    simp [finrank_adjoin_eq_zero hy, constant]
  · -- Otherwise exchange the two functions.
    rw [← (hG.swap hy).degreeOf_mul_finrank, Set.pair_comm y,
      ← degreeOf_rename_of_injective (Equiv.swap 0 1).injective 0, Equiv.swap_apply_left]

/-- The partial degrees of the irreducible equation of `x` and `y` have sum at most
`deg x + deg y`. -/
theorem IsIrreducibleEquation.degreeOf_add_le_finrank_add (hG : IsIrreducibleEquation G x y) :
    G.degreeOf 1 + G.degreeOf 0 ≤ finrank k⟮x⟯ K + finrank k⟮y⟯ K := by
  have := finiteDimensional_adjoin hG.transcendental
  have pos : 0 < finrank k⟮x, y⟯ K :=
    pos_of_mul_pos_right (finrank_pos.trans_eq hG.degreeOf_mul_finrank.symm) zero_le
  rw [← hG.degreeOf_mul_finrank, ← hG.degreeOf_zero_mul_finrank, ← add_mul]
  exact Nat.le_mul_of_pos_right _ pos

/-- The total degree of the irreducible equation of `x` and `y` is at most `deg x + deg y`. -/
theorem IsIrreducibleEquation.totalDegree_le_finrank_add (hG : IsIrreducibleEquation G x y) :
    G.totalDegree ≤ finrank k⟮x⟯ K + finrank k⟮y⟯ K :=
  totalDegree_le_iff_fin_two.2 fun e he ↦ by
    linarith [monomial_le_degreeOf 0 he, monomial_le_degreeOf 1 he, hG.degreeOf_add_le_finrank_add]

/-- A quotient `u` of two polynomials of degree at most `w` in `x` and `y` has degree at most
`w (deg x + deg y)`. -/
theorem finrank_le_of_aeval_mul_eq {u : K} {w : ℕ} {A B : MvPolynomial (Fin 2) k}
    (hA : A.totalDegree ≤ w) (hB : B.totalDegree ≤ w) (ne : aeval ![x, y] A ≠ 0)
    (eq : aeval ![x, y] A * u = aeval ![x, y] B) :
    finrank k⟮u⟯ K ≤ w * (finrank k⟮x⟯ K + finrank k⟮y⟯ K) := by
  -- Both `x` and `y` lie in `L(E)`, so numerator and denominator lie in `L(w E)`.
  let E := poles k x + poles k y
  have coordinate : ∀ i, ![x, y] i ∈ E.sections := Fin.forall_fin_two.2
    ⟨Divisor.sections_mono (le_add_of_nonneg_right (poles_nonneg y)) (mem_sections_poles x),
      Divisor.sections_mono (le_add_of_nonneg_left (poles_nonneg x)) (mem_sections_poles y)⟩
  have mem {Q : MvPolynomial (Fin 2) k} (hQ : Q.totalDegree ≤ w) :
      aeval ![x, y] Q ∈ (w • E).sections :=
    Divisor.aeval_mem_sections_nsmul (add_nonneg (poles_nonneg x) (poles_nonneg y)) coordinate hQ
  zify
  simpa [E, deg_poles_eq_finrank, mul_add] using
    Divisor.finrank_le_deg_of_mul_mem ne (mem hA) (eq ▸ mem hB)

/-! ### Plane models -/

namespace IsPlaneModel

variable (h : IsPlaneModel G x y)
include h

/-- The degree of `K` over `k(y)`, read as `0` for a constant `y`, is the degree of `G` in `X`. -/
theorem finrank_snd_eq_degreeOf : finrank k⟮y⟯ K = G.degreeOf 0 := by
  rw [← h.degreeOf_zero_mul_finrank, h.adjoin_eq_top, IntermediateField.finrank_top, mul_one]

/-- The degree `[K : k(y)]`, read as `0` for a constant `y`, is at most the total degree of the
equation. -/
theorem finrank_snd_le_totalDegree : finrank k⟮y⟯ K ≤ G.totalDegree :=
  h.finrank_snd_eq_degreeOf.trans_le (degreeOf_le_totalDegree G 0)

end IsPlaneModel

end Curve

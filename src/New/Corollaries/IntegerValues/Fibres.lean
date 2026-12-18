import Lib.Arithmetic.BinaryValues
import New.Corollaries.IntegerValues.Derivations

/-!
# A point with typical value is smooth on its fibre

This file supplies a step of `Jacobian`. There a derivation that vanishes at `s = f(z)` is
`c Jac (·, f)`, and `c` must be shown to have no poles; so `z` has to be a smooth point of its
fibre. As in `Derivations`, we work in `Hyperrat L`. The numbers with a small denominator, one of
height `o(L)`, form a ring `R`, which imitates `k[T]`. Let `s ∈ R` be *typical*
(`IsTypical`): its terms leave every set with `O(N / √(log N))` elements in `[-N, N]`.

For a separable `P ∈ ℚ[X]` the number `P(s)` is squarefree in `R` (`IsTypical.squarefree_aeval`), an
analogue of the conjecture on squarefree values. Main result (`IsTypical.mem_of_mul_pderiv_mem`): if
`s = f(z)` and `z` is a point over `R`, then `f_x(z)` and `f_y(z)` are coprime in `R`. Idea: if both
lie in the maximal ideal `𝔪` of a valuation ring above `R`, then `s` is a critical value of `f`
modulo `𝔪`. So its residue is algebraic, and for the minimal polynomial `r` of the residue the
number `r(s)` lies in `𝔪²` (`IsLocalRing.exists_separable_aeval_mem_sq`).
-/

open MvPolynomial Hyperrat IsLocalRing
open scoped Polynomial

/-- **A critical value is taken to second order.** Let `A` be a local algebra over a field `k` of
characteristic zero, and let all partial derivatives of `f` at the point `x` lie in the maximal
ideal `𝔪`. Then `r(f(x)) ∈ 𝔪²` for some separable polynomial `r` over `k`. -/
theorem IsLocalRing.exists_separable_aeval_mem_sq {k A σ : Type} [Field k] [CharZero k]
    [CommRing A] [IsLocalRing A] [Algebra k A] [Fintype σ] {f : MvPolynomial σ k} {x : σ → A}
    (critical : ∀ l, aeval x (pderiv l f) ∈ maximalIdeal A) :
    ∃ r : k[X], r.Separable ∧ r.aeval (aeval x f) ∈ maximalIdeal A ^ 2 := by
  -- By the chain rule every derivation to the residue field vanishes on `s = f(x)`.
  set s := aeval x f
  have kills (D : Derivation k A (ResidueField A)) : D s = 0 := by
    simp [s, D.map_aeval_eq_sum_pderiv, Algebra.smul_def, (residue_eq_zero_iff _).2 (critical _)]
  -- So the residue of `s` is algebraic. Let `r` be its minimal polynomial.
  let π := algebraMap A (ResidueField A)
  have integral : IsIntegral k (π s) :=
    (Derivation.isAlgebraic_of_forall_apply_eq_zero fun D ↦ kills (D.compAlgebraMap A)).isIntegral
  let r := minpoly k (π s)
  have zero : r.aeval s ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_algebraMap_apply, minpoly.aeval]
  -- If `r(s)` had a simple zero, some derivation would move it, and so `s`.
  refine ⟨r, (minpoly.irreducible integral).separable, by_contra fun simple ↦ ?_⟩
  obtain ⟨D, moves⟩ := Derivation.exists_apply_eq_one_of_notMem_ker_sq k residue_surjective zero
    (by rwa [← ker_residue] at simple)
  simp [kills] at moves

/-- In a valuation ring a squarefree element does not lie in the square of the maximal ideal. -/
theorem Squarefree.notMem_maximalIdeal_sq {A : Type} [CommRing A] [IsDomain A] [ValuationRing A]
    {a : A} (ha : Squarefree a) : a ∉ maximalIdeal A ^ 2 := fun mem ↦ by
  -- No member of `𝔪²` divides `a`. In each step one of `g` and `h` divides the other.
  refine Submodule.mul_induction_on (C := (¬ · ∣ a)) (by rwa [sq] at mem) ?_ ?_ dvd_rfl
  · -- If `g h` divides `a`, so does `g²` or `h²`.
    intro g hg h hh (dvd : g * h ∣ a)
    obtain le | le := ValuationRing.dvd_total g h
    · exact hg (ha g ((mul_dvd_mul_left g le).trans dvd))
    · exact hh (ha h ((mul_dvd_mul_right le h).trans dvd))
  · -- If `g + h` divides `a`, so does `g` or `h`.
    intro g h hg hh (dvd : g + h ∣ a)
    obtain le | le := ValuationRing.dvd_total g h
    · exact hg ((dvd_add dvd_rfl le).trans dvd)
    · exact hh ((dvd_add le dvd_rfl).trans dvd)

namespace BinaryValues.IsTypical

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}

/-- **Typical numbers give squarefree values.** Let `s` have a small denominator and leave every
set with `O(N / √(log N))` elements in `[-N, N]` (`IsTypical`), and let `P ∈ ℚ[X]` be separable.
Then `P(s)` is squarefree up to factors of height `o(L)`: it is squarefree in every ring `A` that
contains the numbers with a denominator of height `o(L)`. A square `s = t ^ 2` of larger height
fails this for `P = X`. -/
theorem squarefree_aeval {A : Subalgebra ℚ (Hyperrat L)} (le : smallDenominatorRing L ≤ A) {s : A}
    (typical : IsTypical (s : Hyperrat L)) {P : ℚ[X]} (separable : P.Separable) :
    Squarefree (P.aeval s) := by
  have P_ne : (P.aeval s).1 ≠ 0 := by
    simpa using mt (transcendental_iff.1 typical.transcendental P) separable.ne_zero
  -- If `s` is low, so is `P(s)`, and it is a unit.
  obtain low | large := le_or_gt (growthRate s.1) 1
  · have value_low : (P.aeval s).1 ∈ smallHeightField L := by
      simpa using (smallHeightField L).aeval_mem ⟨typical.mem, low⟩ P
    exact IsUnit.squarefree (Submonoid.isUnit_iff_and.2 ⟨P_ne, le (inv_mem value_low).1⟩)
  -- Otherwise Minkowski's theorem at the point `y = (s, P(s))`, with the weights `growthRate s` and
  -- one, gives a derivation `δ` that is not zero on `y`, respects square divisors of the
  -- coordinates, and has `growthRate (δ s) ≤ 1`.
  let y : Fin 2 → Hyperrat L := ![s, P.aeval s]
  obtain ⟨δ, moves : ∃ l, δ (y l) ≠ 0, keeps⟩ :=
    exists_derivation_mul_growthRate_le (y := y) (o := 0)
    typical large (θ := ![growthRate s.1, 1]) (by simp [large.le]) (by simp [y])
  have divisible (l) : IsDivisibleLikeDeriv (y l) (δ (y l)) := (keeps l).1
  have slow : growthRate s.1 * growthRate (δ s) ≤ growthRate s.1 := (keeps 0).2
  -- Then `δ s` is low and not zero, so it is a unit of `A`.
  have low : δ s ∈ smallHeightField L :=
    ⟨(divisible 0).mem integers_le_smallDenominatorRing typical.mem,
      (mul_le_iff_le_one_right large.pos).1 slow⟩
  have chain : δ (P.aeval s) = P.derivative.aeval s * δ s := by
    simpa using (δ.restrictScalars ℚ).map_aeval P s
  have ne : δ s ≠ 0 := fun still ↦ by simp [y, chain, still] at moves
  -- If `n²` divides `P(s)`, then `n` divides `δ P(s) = P′(s) δ s`, hence `P′(s)`, which is prime
  -- to `P(s)`.
  rintro n ⟨c, eq⟩
  have n_ne : n.1 ≠ 0 := fun zero ↦ P_ne (by simp [eq, zero])
  have quotient : δ (P.aeval s) / n ∈ A := divisible 1 A.toSubring
    (integers_le_smallDenominatorRing.trans le) n n.2 c c.2 (by simp [y, eq, sq])
  have dvd : n ∣ P.derivative.aeval s :=
    ⟨⟨_, mul_mem quotient (le (inv_mem low).1)⟩, Subtype.ext (by simp [chain, field])⟩
  have coprime : IsCoprime (P.aeval s) (P.derivative.aeval s) :=
    IsCoprime.map separable (Polynomial.aeval s).toRingHom
  exact coprime.isUnit_of_dvd' (dvd_of_mul_left_dvd ⟨c, eq⟩) dvd

/-- **Smoothness.** Let `R` be the ring of the numbers with a denominator of height `o(L)`, let `z`
be a point over `R`, and let `f(z)` be in general position (`IsTypical`). Then the
partial derivatives of `f` at `z` are coprime in `R`: a number `c` lies in `R` if its products with
both do. -/
theorem mem_of_mul_pderiv_mem {f : Poly} {z : Fin 2 → Hyperrat L}
    (typical : IsTypical (aeval z f)) (mem : ∀ l, z l ∈ smallDenominatorRing L) {c : Hyperrat L}
    (products : ∀ l, c * aeval z (pderiv l f) ∈ smallDenominatorRing L) :
    c ∈ smallDenominatorRing L := by
  -- It is enough that `c` lies in each valuation ring `O` above `R`. Read `O` as a `ℚ`-algebra `A`.
  refine mem_of_forall_valuationSubring integers_le_smallDenominatorRing fun O le ↦
    by_contra fun pole ↦ ?_
  let A := ((IsPlace.isOver (.inr le)).of_tower ℚ).toSubalgebra
  have : ValuationRing A := inferInstanceAs (ValuationRing O)
  have := ValuationRing.isLocalRing A
  -- If `c` has a pole at `O`, both partial derivatives lie in the maximal ideal `𝔪`.
  let x (l) : A := ⟨z l, le (mem l)⟩
  have value (P : Poly) : ↑(aeval x P) = aeval z P := (Subalgebra.mvPolynomial_aeval_coe _ x P).symm
  have critical (l) : aeval x (pderiv l f) ∈ maximalIdeal A := fun unit ↦ pole <| by
    simpa [← value, unit.ne_zero] using
      mul_mem (le (products l)) (Submonoid.inv_mem_of_isUnit unit)
  -- So some `r(f(z))` lies in `𝔪²`, though it is squarefree.
  obtain ⟨r, separable, double⟩ := exists_separable_aeval_mem_sq critical
  have squarefree : Squarefree (r.aeval (aeval x f)) :=
    squarefree_aeval le (value f ▸ typical) separable
  exact squarefree.notMem_maximalIdeal_sq double

end BinaryValues.IsTypical

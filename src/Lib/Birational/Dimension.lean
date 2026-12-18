import Lib.Curve.FunctionField
import Lib.Field.Transcendence.Dimension

/-!
# The dimension of a function field

This file defines the class `HasDimension k K n`, which says that `K / k` is a finitely generated
field extension of transcendence degree `n`, that is, the function field of an `n`-dimensional
variety.

The dimension is the size of a transcendence basis (`IsTranscendenceBasis.hasDimension`), so finite
extensions of `K` have the same dimension (`HasDimension.of_finite`). Adjoining `r` algebraically
independent functions to the constants lowers the dimension by `r`
(`AlgebraicIndependent.hasDimension_adjoin`), by the additivity of the transcendence degree in
towers. The class is used for b-divisors and for prime divisors on projective models.
-/

open IntermediateField

namespace FunctionField

section

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- `K / k` is a finitely generated field extension of transcendence degree `n`: the function field
of an `n`-dimensional variety over `k`. -/
class HasDimension (n : outParam ℕ) : Prop extends Algebra.EssFiniteType k K where
  trdeg_eq : Algebra.trdeg k K = n

variable {k K} {n : ℕ}

variable (k K) in
/-- A finitely generated field extension has finite transcendence degree. -/
theorem exists_hasDimension [Algebra.EssFiniteType k K] : ∃ n, HasDimension k K n := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)
  exact ⟨n, ⟨hn⟩⟩

variable (k K) in
/-- A function field of dimension `n` has a transcendence basis indexed by `Fin n`. -/
theorem HasDimension.exists_isTranscendenceBasis [HasDimension k K n] :
    ∃ t : Fin n → K, IsTranscendenceBasis k t :=
  exists_isTranscendenceBasis_of_trdeg_eq HasDimension.trdeg_eq

/-- A finitely generated field with a transcendence basis of `n` members has dimension `n`. -/
theorem _root_.IsTranscendenceBasis.hasDimension {z : Fin n → K} (hz : IsTranscendenceBasis k z)
    (fg : Algebra.EssFiniteType k K) : HasDimension k K n :=
  ⟨by simpa using hz.lift_cardinalMk_eq_trdeg.symm⟩

variable (K) in
/-- A finite extension of a function field of dimension `n` has dimension `n`. -/
theorem HasDimension.of_finite [HasDimension k K n] (E : Type*) [Field E] [Algebra K E]
    [Algebra k E] [IsScalarTower k K E] [FiniteDimensional K E] : HasDimension k E n :=
  have ⟨_, ht⟩ := exists_isTranscendenceBasis k K
  ht.algebraMap_comp.hasDimension (.comp k K E)

variable (k K) in
/-- A function field of dimension zero is a finite extension of the constants. -/
theorem HasDimension.finite [HasDimension k K 0] : Module.Finite k K :=
  have : Algebra.IsAlgebraic k K := trdeg_eq_zero_iff.1 (by simpa using trdeg_eq (k := k) (K := K))
  Algebra.finite_of_essFiniteType_of_isAlgebraic

end

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

/-- **The dimension over `k(u)`.** If `K / k` has dimension `n + r` and the `r` functions `u` are
algebraically independent over `k`, then `K / k(u)` has dimension `n`. -/
theorem _root_.AlgebraicIndependent.hasDimension_adjoin {r N : ℕ} [HasDimension k K N]
    {u : Fin r → K} (indep : AlgebraicIndependent k u) (sum : n + r = N) :
    HasDimension (adjoin k (Set.range u)) K n where
  __ := Algebra.EssFiniteType.of_comp k _ K
  trdeg_eq := by
    -- Cancel `r` in the tower formula.
    have tower : Algebra.trdeg (adjoin k (Set.range u)) K + r = n + r := by
      simpa [HasDimension.trdeg_eq, ← sum] using indep.trdeg_adjoin_add_card
    exact Cardinal.eq_of_add_eq_add_right tower Cardinal.natCast_lt_aleph0

/-- If `K / k` has dimension `r + 1` and `y` is transcendental over `k`, then `K / k(y)` has
dimension `r`. -/
theorem _root_.Transcendental.hasDimension {r : ℕ} [HasDimension k K (r + 1)] {y : K}
    (hy : Transcendental k y) : HasDimension k⟮y⟯ K r := by
  rw [← Matrix.range_cons_empty y ![]]
  exact (algebraicIndependent_iff_transcendental.2 hy).hasDimension_adjoin rfl

end FunctionField

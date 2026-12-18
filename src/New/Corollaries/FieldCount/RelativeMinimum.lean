import Lib.NumberField.Discriminant.Bounds
import Lib.NumberField.House.SmallGenerator
import New.Corollaries.FieldCount.RigidPoints
import New.Vojta.RootVelocity.Main

/-!
# A relative minimum gives a rigid point

This file attaches to a number field `K`, unramified outside a squarefree `m`, a rational point `z`
of height `O(log m + h(α) + 1)` without small first-order deformations (`rigidPoints`), so that
counting such points counts fields.
Here `α ∈ K` is a *relative minimum* (`IsRelativeMinimum`): a nonzero
algebraic integer such that no other nonzero one is smaller at every infinite place. Let
`μ = ∑ aᵢ Xⁱ` be its minimal polynomial. The point `z` lists `m`, the `aᵢ` and the values `ξ(a)` of
finitely many integer polynomials `ξ`, determinants built from the derivatives of `μ`
(`genericDerivativeMinors`). A tangent vector `u` at `z` gives derivatives `δaᵢ`, hence
`δα = -N (∑ δaᵢ αⁱ) / μ'(α)` with an integer `N > 0` that depends only on a bound for `[K : ℚ]`
(`arithmeticDerivation`). The `ξ(a)` play the part of the discriminant of a quadratic: if
`α = b + √Δ`, then `δα / N = δb + √Δ δΔ / (2 Δ)` is bounded by `δb` and `δΔ / Δ`, even where
`μ'(α) = 2 √Δ` is small. In any degree Taylor's formula at `α` gives a relation with bounded
coefficients that is linear in the products of `X`, `μ` and their derivatives. The `ξ` are sums of
maximal minors of the coefficient matrix of these products, like Sylvester's determinant. If the
minors move slowly, so does the row space of the matrix, by Cramer's rule, and then the relation can
be differentiated without dividing by `μ'(α)` (`New.Vojta.RootVelocity.Main`).

Main result (`derivativeMinorPoint_mem_rigidPoints`): `z` is rigid when `m` is held constant. Let
`u` be a slow log tangent vector. At a prime `p` write `u / z = c ordₚ z + integral` with `p c`
integral. If `p ∣ m`, then `u` is zero at `m`, of order one, so `c` is integral; elsewhere `K` is
unramified. So `c` has at most a simple pole at each `w ∣ p`, and `δα / α = c' ord_w α + integral`
with `|c'|_w ≤ |c|_w`. If `α` is a unit at `w` the first term is zero, and otherwise `α c'` is
integral. So `δα` is an algebraic integer (`isIntegral_arithmeticDerivation`), smaller than `α` at
infinity, hence zero. As `μ` is minimal, all `δaᵢ` vanish, and `u` vanishes by the relations
`X_ξ - ξ(a)` among the coordinates. Read by `UnramifiedOutside`.
-/

open MvPolynomial NumberField IsDedekindDomain Module Size Vojta Vojta.TangentLift LogTangent
  Abc.Relative
open IntermediateField
open scoped Nat Polynomial

namespace FieldCount

variable {m d : ℕ}

variable (m d) in
/-- The point of derivative minors of an algebraic number `α`, meant to have degree at most `d`: its
coordinates are `m` (at `none`) and the numbers `derivativeMinor ℚ α`. These are the coefficients of
the minimal polynomial `μ` of `α`, so that the point determines `μ`, and some sums of minors of
the coefficient matrix of products of its derivatives. They are added as coordinates so that a bound
for the logarithmic derivatives of all coordinates bounds that of `α` at every place. -/
noncomputable def derivativeMinorPoint {K : Type} [Field K] [CharZero K] (α : K)
    (o : Option (genericDerivativeMinors d)) : ℚ :=
  o.elim m (derivativeMinor ℚ α)

/-- The loss at infinity `2 ^ (2 g)` is at least the size `g` of the derivative minors. -/
theorem derivativeMinorBound_le_velocityLoss : derivativeMinorBound d ≤ velocityLoss d :=
  Nat.lt_two_pow_self.le.trans' (by omega)

variable {K : Type} [Field K] [NumberField K] {α : K} (hd : finrank ℚ K ≤ d)
  (squarefree : Squarefree m) (unramified : IsUnramifiedOutside ℚ K (primesDividing ℚ m))
include hd squarefree unramified

/-- **The derivative of an algebraic integer is an algebraic integer.** Let `K` have degree at most
`d` and be unramified outside the squarefree `m`, and let `z` list `m` and the derivative minors of
`α ∈ 𝓞 K`. Let `u / z` be integral at each prime up to a simple pole along the orders of `z`. Let
`u` vanish at `m` and be tangent to the integer relations of `z` of size `derivativeMinorBound d`.
Then `δα`, the derivative of `α` along `u` times the factor `d! ^ 2` (`arithmeticDerivation`), lies
in `𝓞 K`. For example `√m` has the derivative `δm / (2 √m)`, which has poles above `m` for `δm = 1`,
and is zero if `m` is held fixed. -/
theorem isIntegral_arithmeticDerivation {u}
    (tangent : u ∘ some ∈ relationTangentSpace (derivativeMinorBound d) (derivativeMinor ℚ α))
    (mem : u / derivativeMinorPoint m d α ∈ (logTangentNorm (derivativeMinorPoint m d α)).lattice)
    (rests : u none = 0) (hα : IsIntegral ℤ α) :
    IsIntegral ℤ (arithmeticDerivation α (u ∘ some)) := by
  set z := derivativeMinorPoint m d α
  -- At the prime `q` below `w`, the vector `u / z` is integral up to a term `c ord z`.
  refine Place.isIntegral_iff_abs_finite_le_one.2 fun 𝔭 ↦ ?_
  set w := Place.finite 𝔭
  set q := w.under ℚ
  obtain ⟨c, c_le : q.abs c ≤ Real.exp q.valueGroupStep * 1,
      near : ∀ l, q.abs ((u / z) l - c * q.ord (z l)) ≤ 1⟩ :=
    (logTangentNorm_le_iff (w := q)).1 (mem _)
  -- The pole `c` is simple also at `w`, since `w` is unramified unless it divides `m`.
  have simple : q.abs c ≤ Real.exp w.valueGroupStep * 1 := by
    by_cases! dvd : ¬𝔭.p ∣ m
    · simpa [q, w, Place.valueGroupStep_under, unramified 𝔭 (by simpa),
        -Place.under_finite] using c_le
    -- The prime divides `m` exactly once. As `u` vanishes at `m`, there is no pole.
    have prime := 𝔭.prime_p
    have ord_eq : q.ord (z none) = 1 := by
      simpa [q, w, z, derivativeMinorPoint, Place.ord, HeightOneSpectrum.ord_eq_padicValRat,
        Nat.multiplicity_eq_factorization prime]
        using Nat.factorization_eq_one_of_squarefree squarefree prime dvd
    have no_pole : q.abs c ≤ 1 := by simpa [rests, ord_eq] using near none
    grw [no_pole, mul_one, ← Real.one_le_exp w.valueGroupStep_nonneg]
  -- So `α + ε δα` is slow with the bound `1` and some pole `c'`, and `α` is integral.
  obtain ⟨c', -, follows⟩ := exists_isSlow_arithmeticDerivation hd simple
  have slow : IsSlow w c' 1 {.inl α + .inr (arithmeticDerivation α (u ∘ some))} := by
    simpa [show w.arch = 0 from Place.arch_finite 𝔭] using
      follows rfl tangent (near <| some ·) 0
  simpa using slow.abs_snd_le (by simpa using Place.abs_finite_le_one_of_isIntegral 𝔭 hα) rfl

/-- **The minimal polynomial of a relative minimum gives a rigid point.** Let `K` have degree at
most `d` and be unramified outside the squarefree `m`, and let `α` be a relative minimum of `K`. Let
`z` list `m` and the derivative minors of the minimal polynomial of `α`. Let `R` exceed
`velocityLoss d`, the logarithmic loss in passing from `u / z` to `δα / α` at infinity, which also
bounds the number and the sizes of the polynomials `ξ` that give these numbers. Let `H` be at least
`log m` and this loss times `(2 d + 1) (h(α) + 1)`. Then the coordinates of `z` have height at most
`H`, and `z` is rigid with `m` held constant (`rigidPoints`). The one number `R` is the size of the
relations, which include the `X_ξ - ξ(a)`, and gives the box `|u l| ≤ |z l| / exp R`. -/
theorem derivativeMinorPoint_mem_rigidPoints {R : ℕ} (loss : velocityLoss d < R)
    (hα : IsRelativeMinimum α) {H : ℝ} (m_le : Real.log m ≤ H)
    (α_le : velocityLoss d * (2 * d + 1 : ℕ) * (absLogHeight₁ α + 1) ≤ H) :
    derivativeMinorPoint m d α ∈ rigidPoints R {(m : ℚ)} (fun _ ↦ R) H := by
  have hg : derivativeMinorBound d < R := derivativeMinorBound_le_velocityLoss.trans_lt loss
  set z := derivativeMinorPoint m d α
  have low : ∀ o, absLogHeight₁ (z o) ≤ H
    | none => by simpa [z, derivativeMinorPoint]
    | some P => α_le.trans' <| absLogHeight₁_derivativeMinor_le hd
        derivativeMinorBound_le_velocityLoss (le_add_of_nonneg_left (absLogHeight₁_nonneg α))
        (by simp) P
  refine ⟨Set.singleton_subset_iff.2 ⟨none, rfl⟩, low, fun u motion ↦ ?_⟩
  -- Let `u` be a slow log tangent vector at `z`. It vanishes at `m`, and at all derivative minors
  -- too if its derivative `δ` of `α` is zero.
  have rests : u none = 0 :=
    apply_eq_zero_of_mem_smallPolyValues motion.tangent hg
      (mem_smallPolyValues_self derivativeMinorBound_pos rfl)
  have tangent : u ∘ some ∈ relationTangentSpace (derivativeMinorBound d) (derivativeMinor ℚ α) :=
    relationTangentSpace_anti hg.le (Set.empty_subset _)
      (comp_mem_relationTangentSpace motion.tangent some)
  let δ := arithmeticDerivation α (u ∘ some)
  suffices zero : δ = 0 from funext <| Option.rec rests <|
    congrFun (eq_zero_of_arithmeticDerivation_eq_zero tangent zero)
  -- It is an algebraic integer.
  have integral : IsIntegral ℤ δ := isIntegral_arithmeticDerivation hd squarefree unramified
    tangent motion.mem_lattice rests hα.isIntegral
  -- It is smaller than `α` at infinity, as the side `R` of the box exceeds the loss.
  refine hα.eq_zero δ integral fun w ↦ ?_
  have slow (o) : ((Place.infinite w).under ℚ).abs ((u / z) o) ≤ Real.exp (-R) := by
    simpa [abs_div] using! motion.abs_div_le o
  calc w δ ≤ Real.exp (velocityLoss d) * Real.exp (-R) * w α := by
        simpa [δ, div_le_iff₀ (w.pos_iff.2 hα.ne_zero)] using
          abs_arithmeticDerivation_le hd rfl tangent (by positivity) (fun s ↦ slow (some s)) 0
    _ < w α := by simpa [w.pos_iff.2 hα.ne_zero, ← Real.exp_add]

end FieldCount

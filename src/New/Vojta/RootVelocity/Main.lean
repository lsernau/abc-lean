import Lib.Elimination.Arithmetic.HeightBound
import Lib.Elimination.Derivation.Tangent
import Lib.Elimination.Root.Derivative
import Lib.NumberField.Place.ValuationRing
import New.Vojta.TangentLifting.OneVariable
import New.Vojta.TangentLifting.ScalingFactors
import New.Vojta.RootVelocity.ShortOverSubfield

/-!
# The velocity of a root of a minimal polynomial

This is the main file of the folder, the local part of step 11 of the overview. It constructs the
derivative that serves the arithmetic derivations theorem (`New.Vojta.Derivations`) and relative abc
(`RelativeAbc`, after Mason), and shows that a root moves no faster than the coefficients of its
minimal polynomial and a few determinants in them, up to a factor that depends on the degree. Let
`F / k` be number fields and `d ≥ [F : k]`. Give the coefficients `a₀, …, a_d` of the minimal
polynomial `μ` of `x ∈ F` formal derivatives, or *velocities*, `aᵢ'`; the list ends with `1` and
zeros, so that it has the same length for all `x`. Differentiating `μ(x) = 0` gives
`x' = -(∑ aᵢ' xⁱ) / μ'(x)` (`rootVelocity`; on a polynomial the prime is `d / dX`, on a number the
velocity). This formula loses at the primes that divide `μ'(x)`; the loss is avoided by asking more
numbers to move slowly. For `μ = X ^ 2 - 2 b X + a` we have `x = b + √Δ` with `Δ = b ^ 2 - a`, and
`x' = b' + √Δ · Δ' / (2 Δ)` is bounded once `b'` and `Δ' / Δ` are. For `x ^ 2 = y` this is
`x' / x = y' / (2 y)`. The namespace `Abc.Relative` is shared with `RelativeAbc`; no abc inequality
is used here. Read first `ShortOverSubfield`, which defines "no faster", and
`TangentLifting.OneVariable`; the definitions `rootVelocity` and `arithmeticDerivation` come after
the first two sections.

Main result (`Vojta.isShortOver_arithmeticDerivation`, at the end). Let `z` list the `aᵢ` and a few
chosen polynomials in them, sums of determinants in the proof, which take the place of `Δ`
(`derivativeMinor`). Let the velocity `u` of `z` be short (`IsShort`: `u / z` is integral up to a
simple pole along `ord z`, and at most `exp ℓ` at infinity) and tangent to the integer relations of
`z` of bounded size (`relationTangentSpace`). Then `d! ^ 2 x'` (`arithmeticDerivation`) is short
over `k` (`IsShortOver`), with `ℓ + velocityLoss d` for `ℓ`, both at `x` and at `x - 1`; abc needs
both, the arithmetic derivations theorem only `x`. Bounds have the form `|s' / s - c ord(s)| ≤ r`
with *pole* `c` and *error* `r` (`IsSlow` for one number), as in `ds / s = ord(s) dπ / π + regular`.
The route: `x + ε x'` is a root of `μ` with moving coefficients `aᵢ + ε aᵢ'`
(`eval_ofFn_inl_add_inr`); the determinants in these move as `z` does, by the chain rule, and they
bound `x'`, by the local step of the tangent lifting theorem that compares `X` or `X - 1` with `μ`
(`isSlow_rootVelocity`); `exists_isSlow_arithmeticDerivation` passes from a place of `k` to a place
of `F`.
-/

open Polynomial TrivSqZeroExt DualNumber Size Vojta Vojta.TangentLift NumberField IsDedekindDomain
open Real LogTangent Module
open scoped Nat Classical

namespace Abc.Relative

variable {k F : Type} [Field k] [Field F] {d g : ℕ}

/-! ### The generic derivative minors -/

/-- A polynomial of degree at most `d` has size `1 + 2 d` in the variable and its coefficients; size
`g` means degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. -/
theorem ofFn_mem_smallPolyValues {R : Type} [CommRing R] [DecidableEq R] (a : Fin (d + 1) → R) :
    ofFn (d + 1) a ∈ smallUnivariatePolys (1 + 2 * d) (.range a) := by
  refine polynomial_mem_smallPolyValues_of_coeff
    (Nat.le_of_lt_succ (ofFn_natDegree_lt d.succ_pos a)) fun i ↦ ?_
  obtain lt | le := lt_or_ge i (d + 1) <;>
    simp [*, mem_smallPolyValues_self, zero_mem_smallPolyValues]

/-- The bound `g = (2 d + 4) ^ (4 (d + 2))` for the number, the degrees and the binary logarithms of
the `ℓ¹`-norms of the polynomials `genericDerivativeMinors d`, which the proof takes as sums of
minors of a matrix. It is `((2 d + 4) ^ 2) ^ (2 d + 1)` for the multidegrees of the minors, times
`(2 d + 4) ^ 5` for the sums of one multidegree, times `2 d + 4` for a union of three sets
(`card_genericDerivativeMinors_le`). The degrees and norms stay strictly below it, so the relations
of size `g` include those that express a minor by the coefficients. -/
@[irreducible] def derivativeMinorBound (d : ℕ) : ℕ := (2 * d + 4) ^ (4 * (d + 2))

theorem pow_six_lt_derivativeMinorBound (d : ℕ) : (2 * d + 4) ^ 6 < derivativeMinorBound d := by
  rw [derivativeMinorBound]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem derivativeMinorBound_pos : 0 < derivativeMinorBound d := by simp [derivativeMinorBound]

/-- For `d > 0` both `X - j` and the polynomial with the coefficients `a₀, …, a_d` have degree at
most `d`. -/
theorem natDegree_pair_le {R : Type} [CommRing R] [DecidableEq R] (pos : 0 < d) (j : ℕ)
    (a : Fin (d + 1) → R) : ∀ i, (![X - (j : R[X]), ofFn _ a] i).natDegree ≤ d
  | 0 => (natDegree_X_sub_C_le _).trans pos
  | 1 => Nat.le_of_lt_succ (ofFn_natDegree_lt d.succ_pos _)

/-- Let `j ∈ {0, 1}` and `b = (2 d + 4) ^ 5`, a bound for the size of the minors in the proof. There
is a set `S` of at most `(2 d + 4) ^ (4 d + 7)` integer polynomials in `a₀, …, a_d`, of degree at
most `2 b` and `ℓ¹`-norm at most `2 ^ (2 b)`, with this property at every place `w` of a number
field `F`. Let the `aᵢ` be dual numbers over `F` at which the value `s + ε s'` of each member of `S`
is slow (`IsSlow`; the model is `|s' / s - c ord(s)| ≤ r`). Then the derivatives of orders below `d`
of `X - j` and `∑ aᵢ Xⁱ` have a slow evaluation at each `y ∈ F` (`HasSlowEvaluation`): evaluation at
`y` can be changed by a multiple of `ε` so that products of distinct ones among them, scaled to be
at most one at `y`, have `ε`-parts at most `r`, times `exp (2 ^ (4 b))` at infinity. -/
theorem exists_hasSlowEvaluation_pair {b} (hb : b = (2 * d + 4) ^ 5) (j : Fin 2) :
    ∃ S : Finset (MvPolynomial (Fin (d + 1)) ℤ), S.card ≤ (2 * d + 4) ^ (4 * d + 7) ∧
      (∀ s ∈ S, PolySizeLE (2 * b) s) ∧
      ∀ ⦃F : Type⦄ [Field F] [NumberField F] (w : Place F) c r (a : _ → F[ε]) y,
        (∀ s ∈ S, IsSlow w c r {s.aeval a}) →
        HasSlowEvaluation w c (exp (2 ^ (4 * b) * w.arch) * r) y
          fun l : Fin 2 × Fin d ↦ derivative^[l.2] (![X - Nat.cast j.val, ofFn _ a] l.1) := by
  -- The generic pair `G` has `2 d` such derivatives `P l` (none unless `d > 0`), of size `g`.
  let G : _ → (MvPolynomial _ ℤ)[X] := ![X - Nat.cast j.val, ofFn (d + 1) .X]
  have size (pos : 0 < d) : ∀ i, G i ∈ smallUnivariatePolys (1 + 2 * d) (.range .X)
    | 0 => smallPolyValues_mono (by omega) le_rfl
        (sub_mem_smallPolyValues_succ_of_mem (.inl rfl) (natCast_mem_smallPolyValues j.is_le))
    | 1 => ofFn_mem_smallPolyValues _
  let P (l : Fin 2 × Fin d) := derivative^[l.2] (G l.1)
  let g := (1 + 2 * d) * (1 + 2 * d + 1)
  have P_size (l) : P l ∈ smallUnivariatePolys g (.range .X) :=
    iterate_derivative_mem_smallPolyValues (size l.2.pos l.1) _
  have P_degree (l) : (P l).natDegree ≤ d := by
    grw [natDegree_iterate_derivative, Nat.sub_le]
    exact natDegree_pair_le l.2.pos ..
  -- The minors of the coefficients of their products have size at most `b`, and `b` is large
  -- against the number `d + 1` of variables. So `b` sums of minors of each multidegree suffice.
  have minors : (2 * d * d + 1) * (2 * d * (g + 1) + (2 * d * d + 1)) ≤ b := by lia
  have large : 200 * (Fintype.card (Fin (d + 1)) + 1) ^ 2 ≤ b := by
    rw [Fintype.card_fin]
    lia
  obtain ⟨S, card, small, slow⟩ :=
    exists_hasSlowEvaluation_of_card (u := 2 * d) (by simp) P_size P_degree large minors
  refine ⟨S, ?_, small, fun F _ _ w c r a y base ↦ ?_⟩
  · calc S.card ≤ (2 * d * d + 2) ^ (2 * d + 1) * b := card
      _ ≤ ((2 * d + 4) ^ 2) ^ (2 * d + 1) * b := by
          grw [show 2 * d * d + 2 ≤ (2 * d + 4) ^ 2 by lia]
      _ = _ := by rw [hb, ← pow_mul, ← pow_add, show 2 * (2 * d + 1) + 5 = 4 * d + 7 by ring]
  -- Substitute `a` for the variables; this commutes with derivatives.
  let ψ := (MvPolynomial.aeval (R := ℤ) a).toRingHom
  have evaluation : HasSlowEvaluation w c (exp (2 ^ (4 * b) * w.arch) * r) y (map ψ ∘ P) :=
    slow w c r ψ base y
  have special : ∀ i, ![X - Nat.cast j.val, ofFn _ a] i = (G i).map ψ := by
    simp [G, ψ, ofFn_eq_sum_monomial, Polynomial.map_sum]
  simpa only [special, iterate_derivative_map] using! evaluation

variable (d) in
/-- The *derivative minors* up to degree `d`: a finite set of integer polynomials in the
coefficients `aᵢ` of the generic polynomial `μ = ∑ aᵢ Xⁱ`, whose logarithmic derivatives bound those
of `x` and `x - 1` at a simple root `x` (`isSlow_sub_of_eval_eq_zero`). It generalises the
discriminant of a quadratic. The members are the `aᵢ` and, for `j = 0, 1`, those of a set chosen
from `exists_hasSlowEvaluation_pair`; of these only the number, the size and the property stated
there are known. The name comes from the proof of that theorem, which takes a few sums of maximal
minors of a matrix. Its columns list the coefficients of the powers of `X` and of the products of
distinct polynomials among `X - j`, `μ` and their derivatives. For `μ = X ^ 2 + a₁ X + a₀` complete
three columns by the powers above `X ^ 2`. Then the columns `μ`, `∂μ`, `(X - j) ∂μ`
give Sylvester's determinant `4 a₀ - a₁ ^ 2`, and `μ`, `X - j`, `(X - j) ∂μ` give `2 μ(j)`, where
`∂ = d / dX`. For `x ^ 2 = y` these minors are `-4 y`, `-2 y` and `2 (1 - y)`. -/
noncomputable def genericDerivativeMinors : Finset (MvPolynomial (Fin (d + 1)) ℤ) :=
  Finset.univ.image .X ∪ Finset.univ.biUnion fun j ↦ (exists_hasSlowEvaluation_pair rfl j).choose

/-- The coefficient `aᵢ` as a member of the set of derivative minors. -/
noncomputable def coeffIndex (i : Fin (d + 1)) : genericDerivativeMinors d :=
  ⟨.X i, by simp [genericDerivativeMinors]⟩

/-- There are at most `derivativeMinorBound d` derivative minors. -/
theorem card_genericDerivativeMinors_le :
    (genericDerivativeMinors d).card ≤ derivativeMinorBound d := by
  -- The coefficients and the sums `S j` for `j = 0, 1` are three sets of at most `n` members each.
  let n := (2 * d + 4) ^ (4 * d + 7)
  let S (j) := (exists_hasSlowEvaluation_pair (d := d) rfl j).choose
  have sums (j) : (S j).card ≤ n := (exists_hasSlowEvaluation_pair rfl j).choose_spec.1
  have coefficients : d + 1 ≤ n := le_trans (by omega) (Nat.le_self_pow (by omega) _)
  calc _ ≤ (Finset.univ.image .X).card + (Finset.univ.biUnion S).card := Finset.card_union_le ..
    _ ≤ n + 2 * n := by
        grw [Finset.card_image_le, Finset.card_fin, coefficients,
          Finset.card_biUnion_le_card_mul _ _ n fun j _ ↦ sums j, Finset.card_fin]
    _ ≤ n * (2 * d + 4) := by lia
    _ = derivativeMinorBound d := by rw [← pow_succ, derivativeMinorBound, mul_add 4]

/-- The degrees of the derivative minors and the binary logarithms of their `ℓ¹`-norms are at most
`(2 d + 4) ^ 6`, which is below `derivativeMinorBound d`. -/
theorem polySizeLE_genericDerivativeMinors (s : genericDerivativeMinors d) :
    PolySizeLE ((2 * d + 4) ^ 6) s.1 := by
  -- A member is a coefficient, of size one, or one of the sums `S j`, of size `2 (2 d + 4) ^ 5`.
  let S (j) := (exists_hasSlowEvaluation_pair (d := d) rfl j).choose
  have sums (j) : ∀ s ∈ S j, PolySizeLE (2 * (2 * d + 4) ^ 5) s :=
    (exists_hasSlowEvaluation_pair rfl j).choose_spec.2.1
  obtain ⟨i, coefficient⟩ | ⟨j, sum⟩ : (∃ i, .X i = s.1) ∨ ∃ j, s.1 ∈ S j := by
    simpa [genericDerivativeMinors, S] using s.2
  · exact mem_smallPolyValues_range_X.1
      (mem_smallPolyValues_self (Nat.pow_pos (by omega)) ⟨i, coefficient⟩)
  · exact (sums j _ sum).mono (by lia)

/-- **Few polynomials in the coefficients bound the velocity of a root.** Give the coefficients
values `a` in the dual numbers `F[ε]`, and let the values `s + ε s'` of the derivative minors be
slow at the place `w` (`IsSlow`; the model is `|s' / s - c ord_w(s)|_w ≤ r`). If `t = x + ε x'` is a
root that is simple modulo `ε`, then `t` and `t - 1` are slow with the bound `r / |d!|_w`, times
`exp (2 ^ g)` at infinity. Here `g = derivativeMinorBound d`. -/
theorem isSlow_sub_of_eval_eq_zero [NumberField F] {w : Place F} {c : F} {r : ℝ}
    {a : Fin (d + 1) → F[ε]} {t : F[ε]}
    (base : ∀ s : genericDerivativeMinors d, IsSlow w c r {s.1.aeval a})
    (root : (ofFn _ a).eval t = 0) (simple : ((ofFn _ a).derivative.eval t).fst ≠ 0) (j : Fin 2) :
    IsSlow w c (exp (2 ^ derivativeMinorBound d * w.arch) / w.abs d ! * r) {t - j.val} := by
  -- Compare `X - j` with the polynomial. At the simple root `t` its value is zero, so has error
  -- zero and the shorter Newton step. Hence `t - j` is slow, up to the loss in Taylor's relation.
  -- Constants have no simple root.
  have pos : 0 < d := d.pos_of_ne_zero <| by
    rintro rfl
    simp [ofFn_eq_sum_monomial] at simple
  let A : Fin 2 → F[ε][X] := ![X - Nat.cast j.val, ofFn _ a]
  let b := (2 * d + 4) ^ 5
  let L := exp (2 ^ (4 * b) * w.arch)
  -- The sums of minors chosen for `j` are slow, so the derivatives of both have a slow evaluation.
  have evaluation : HasSlowEvaluation w c (L * r) t.fst
      fun l : Fin 2 × Fin d ↦ derivative^[l.2] (A l.1) :=
    (exists_hasSlowEvaluation_pair rfl j).choose_spec.2.2 w c r a _ fun s hs ↦
      base ⟨s, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hs⟩)⟩
  have exact : (A 1).eval t = withLogDeriv w c 0 := root.trans (by ext <;> simp)
  have value : (A 0).eval t = t - j.val := by simp [A]
  have rate : IsSlow w c (L / w.abs d ! * (L * r)) {(A 0).eval t} :=
    isSlow_of_newtonStep_le (natDegree_pair_le pos j a) (large := by lia) evaluation
      exact simple (shorter := by simp [exact, mul_nonneg])
  -- At infinity the relation and the evaluation each lose `2 ^ (4 b)`, together at most `2 ^ g`.
  have b_lt : 4 * b + 1 ≤ derivativeMinorBound d :=
    (pow_six_lt_derivativeMinorBound d).trans_le' (by lia)
  have loss : L * L ≤ exp (2 ^ derivativeMinorBound d * w.arch) := by
    grw [← exp_add, ← add_mul, ← two_mul, ← pow_succ', b_lt]
    exact one_le_two
  have hr : 0 ≤ r := (base (coeffIndex 0)).nonneg rfl
  exact value ▸ rate.mono (by grw [← mul_assoc, div_mul_eq_mul_div, loss])

/-- The number `G = 2 ^ (2 g)` for `g = derivativeMinorBound d`. At an infinite place, bounds for
the logarithmic derivatives of the derivative minors give bounds `exp G` times as large for that of
a root of degree at most `d`, scaled as in `arithmeticDerivation`. It is a round bound for
`2 ^ g + log d!`. -/
def velocityLoss (d : ℕ) : ℕ := 2 ^ (2 * derivativeMinorBound d)

variable [NumberField k] [NumberField F] [Algebra k F] {v : genericDerivativeMinors d → F} {x : F}
  {w : Place F} {c : F} {r : ℝ}

/-- At infinity, where `w.arch = 1`, the passage to a root loses the factor `exp (2 ^ g)`, for
`g = derivativeMinorBound d`, and clearing the index of ramification loses `d!`. Their product is at
most `exp (velocityLoss d)`. At a prime both sides are `1`. -/
theorem exp_mul_factorial_pow_arch_le (w : Place F) :
    exp (2 ^ derivativeMinorBound d * w.arch) * d ! ^ w.arch ≤ exp (w.arch * velocityLoss d) := by
  set g := derivativeMinorBound d
  have lt_g : (2 * d + 4) ^ 6 < g := pow_six_lt_derivativeMinorBound d
  have sum_le := calc d ! + 2 ^ g
    _ ≤ 2 ^ (d * d) + 2 ^ g := by grw [d.factorial_le_pow, d.pow_le_two_pow_mul]
    _ ≤ 2 ^ (g + 1) := by grw [show d * d ≤ g by lia, pow_succ, mul_two]
    _ ≤ velocityLoss d := Nat.pow_le_pow_right two_pos (by lia)
  calc _ ≤ exp ((d ! + 2 ^ g : ℕ) * w.arch) := by
        grw [w.natCast_pow_arch_le, mul_comm, ← exp_add, ← add_mul]
        norm_cast
    _ ≤ _ := by grw [sum_le, mul_comm]

/-! ### The derivative minors of a number -/

variable (k x) in
/-- The derivative minors of `x`: the values of the polynomials `genericDerivativeMinors` at the
coefficients of the minimal polynomial of `x` over `k`; these coefficients are among them if
`d ≥ [F : k]`. Their velocities determine and bound the velocity of `x`. -/
noncomputable def derivativeMinor (s : genericDerivativeMinors d) : k :=
  s.1.aeval fun i ↦ (minpoly k x).coeff i.val

omit [NumberField k] [NumberField F] in
@[simp] theorem derivativeMinor_coeffIndex (i : Fin (d + 1)) :
    derivativeMinor k x (coeffIndex i) = (minpoly k x).coeff i :=
  MvPolynomial.aeval_X ..

/-- If `x` has height at most `H ≥ 1`, then its derivative minors have height at most
`g (2 d + 1) H`, where `d ≥ [F : k]` and `g ≥ derivativeMinorBound d`, a bound for the size of the
minors. -/
theorem absLogHeight₁_derivativeMinor_le (hd : finrank k F ≤ d) (hg : derivativeMinorBound d ≤ g)
    {H : ℝ} (one_le : 1 ≤ H) (hx : absLogHeight₁ x ≤ H) (s : genericDerivativeMinors d) :
    absLogHeight₁ (derivativeMinor k x s) ≤ g * (2 * d + 1 : ℕ) * H := by
  -- The minor is a polynomial of size `g` in the coefficients of the minimal polynomial, and these
  -- have height at most `[F : k] (h(x) + 1)`.
  have size_le : (2 * d + 4) ^ 6 ≤ g := (pow_six_lt_derivativeMinorBound d).le.trans hg
  have small : derivativeMinor k x s ∈ smallPolyValues g _ :=
    ((polySizeLE_genericDerivativeMinors s).mono size_le).aeval_mem _
  calc _ ≤ g * (finrank k F * (absLogHeight₁ x + 1) + 1) := by
        grw [absLogHeight₁_eq_affineAbsLogHeight,
          affineAbsLogHeight_le_of_mem_smallPolyValues fun _ ↦
          small, affineAbsLogHeight_coeff_minpoly_le]
    _ ≤ g * (d * (H + H) + H) := by grw [hx, one_le, hd]
    _ = _ := by
        push_cast
        ring

/-- If `L ≥ 1`, `d ≥ [F : k]` and `h(x) > (2 d + 1) L`, then some derivative minor of `x` has height
above `L`, as the coefficients of the minimal polynomial are among them. -/
theorem exists_lt_absLogHeight₁_derivativeMinor (hd : finrank k F ≤ d) {L : ℝ} (one_le : 1 ≤ L)
    (high : (2 * d + 1) * L < absLogHeight₁ x) :
    ∃ s : genericDerivativeMinors d, L < absLogHeight₁ (derivativeMinor k x s) := by
  -- The height of a root is bounded by the heights of the coefficients.
  contrapose! high
  let P := (minpoly k x).map (algebraMap k F)
  have ne : P ≠ 0 := by simp [P, minpoly.ne_zero_of_finite]
  have root : P.IsRoot x := by simp [P]
  have degree_le : P.natDegree ≤ d := by grw [natDegree_map, minpoly.natDegree_le, hd]
  have coeff_le (i : Fin (d + 1)) : absLogHeight₁ (P.coeff i) ≤ L := by
    simpa [P] using high (coeffIndex i)
  calc _ ≤ (d + 1) * L + d := by
        grw [absLogHeight₁_le_of_isRoot ne root degree_le, log_le_self (by positivity),
          affineAbsLogHeight_le_mul (Fintype.card_fin _).le coeff_le, Nat.cast_succ]
    _ ≤ _ := by linarith [le_mul_of_one_le_right d.cast_nonneg one_le]

/-! ### Numbers move with their minimal polynomials -/

variable (k x) in
/-- The velocity of a root. A vector `v` assigns derivatives to the derivative minors of `x ∈ F`,
among them `aᵢ'` to the coefficients of its minimal polynomial `μ = ∑ aᵢ Xⁱ` over `k`. Then `x` gets
the derivative `-(∑ aᵢ' xⁱ) / μ'(x)`, found by differentiating `μ(x) = 0`. -/
noncomputable def rootVelocity : (genericDerivativeMinors d → F) →ₗ[F] F :=
  -((minpoly k x).derivative.aeval x)⁻¹ • ∑ i, x ^ i.val • .proj (coeffIndex i)

theorem aeval_derivative_ne_zero : (minpoly k x).derivative.aeval x ≠ 0 :=
  (Algebra.IsSeparable.isSeparable k x).aeval_derivative_ne_zero (minpoly.aeval k x)

variable (hd : finrank k F ≤ d)
include hd

/-- Let `d ≥ [F : k]`, and let the tuple `y` of derivative minors of `x` move to `y + ε v`. The
coordinates `aᵢ + ε aᵢ'` are the coefficients of the *moving minimal polynomial*, whose value at
`x + ε x'` is `ε μ'(x) (x' - rootVelocity k x v)`. So the velocity is the one derivative of `x` with
which `x` stays a root. -/
theorem eval_ofFn_inl_add_inr {y} (hy : y = algebraMap k F ∘ derivativeMinor k x) (x' : F) :
    (ofFn _ fun i ↦ inl (y (coeffIndex i)) + inr (v (coeffIndex i))).eval (inl x + inr x' : F[ε]) =
      inr ((minpoly k x).derivative.aeval x * (x' - rootVelocity k x v)) := by
  -- The moving polynomial is `μ + ε ∑ aᵢ' Xⁱ`. Apply Taylor's formula to `μ`.
  let μ := minpoly k x
  have split (t : F[ε]) : (ofFn _ fun i ↦ inl (y (coeffIndex i)) + inr (v (coeffIndex i))).eval t =
      μ.aeval t + ∑ i, inr (v (coeffIndex i)) * t ^ i.val := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le ((minpoly.natDegree_le x).trans hd))]
    simp [ofFn_eq_sum_monomial, hy, eval_finsetSum, Finset.sum_range, Finset.sum_add_distrib,
      Algebra.smul_def, algebraMap_eq_inl', -inr_eq_smul_eps]
  have taylor : μ.aeval (inl x + inr x' : F[ε]) = inr (μ.derivative.aeval x * x') := by
    rw [aeval_add_of_sq_eq_zero _ _ _ (by rw [sq, inr_mul_inr]), ← algebraMap_eq_inl,
      aeval_algebraMap_apply, aeval_algebraMap_apply]
    ext <;> simp [μ, algebraMap_eq_inl, -inr_eq_smul_eps]
  rw [split, taylor]
  ext <;> simp [μ, fst_sum, snd_sum, rootVelocity, aeval_derivative_ne_zero, mul_add, mul_comm,
    -inr_eq_smul_eps]

/-- **A root moves no faster than the derivative minors.** Let `d ≥ [F : k]`, and let `v` be tangent
at the tuple `y` of derivative minors of `x` to the integer relations of size
`g = derivativeMinorBound d`. Let the coordinates of `y + ε v` be slow at `w` with the pole `c` and
the bound `r`. Then `a + ε x'` is slow with the same pole and the bound `L r`, so
`|x' / a - c ord(a)|_w ≤ L r`, for the velocity `x'` and `a = x - j`, `j = 0, 1`. Here `L` is
`|d!|_w⁻¹`, times `exp (2 ^ g)` at infinity. -/
theorem isSlow_rootVelocity {y} (hy : y = algebraMap k F ∘ derivativeMinor k x)
    (hv : v ∈ relationTangentSpace (derivativeMinorBound d) y)
    (slow : ∀ s, IsSlow w c r {inl (y s) + inr (v s)}) (j : Fin 2) :
    IsSlow w c (exp (2 ^ derivativeMinorBound d * w.arch) / w.abs d ! * r)
      {inl (x - j.val) + inr (rootVelocity k x v)} := by
  -- By the chain rule the minors of the moving coefficients `a` are the coordinates of `y + ε v`.
  let a (i) : F[ε] := inl (y (coeffIndex i)) + inr (v (coeffIndex i))
  have moves (s : genericDerivativeMinors d) : s.1.aeval a = inl (y s) + inr (v s) := by
    have value : y s = s.1.aeval (y ∘ coeffIndex) := by
      simp only [hy, Function.comp_def, derivativeMinor_coeffIndex]
      exact (s.1.aeval_algebraMap_apply F _).symm
    rw [value, apply_eq_derivAlong_of_lt hv (polySizeLE_genericDerivativeMinors s)
      (pow_six_lt_derivativeMinorBound d) value]
    exact s.1.aeval_inl_add_inr ..
  -- The number `t = x + ε x'` is a root of the moving minimal polynomial `p`. It is simple, as
  -- `p(t + ε) = ε μ'(x)` is `ε p'(t)` by Taylor's formula.
  let p := ofFn _ a
  let t : F[ε] := inl x + inr (rootVelocity k x v)
  have root : p.eval t = 0 := (eval_ofFn_inl_add_inr hd hy _).trans (by simp)
  have slope : (p.derivative.eval t).fst = (minpoly k x).derivative.aeval x := by
    have taylor : p.eval (t + inr 1) = p.eval t + p.derivative.eval t * inr 1 := p.eval_add_inr t 1
    rw [root, add_assoc, ← inr_add, eval_ofFn_inl_add_inr hd hy] at taylor
    simpa using congrArg snd taylor.symm
  simpa [t, inl_sub, sub_add_eq_add_sub] using isSlow_sub_of_eval_eq_zero
    (fun s ↦ moves s ▸ slow s) root (slope.trans_ne aeval_derivative_ne_zero) j

/-- Let `d ≥ [F : k]`. Let the coordinates `y ∘ e` of a point be the derivative minors of its
coordinate `y l`. A vector `v` tangent at `y` to the integer relations of size `g ≥ 1 + 2 d` (degree
at most `g`, `ℓ¹`-norm at most `2 ^ g`) moves `y l` as a root: `v l` is its velocity along `v ∘ e`.
-/
theorem rootVelocity_comp {ι : Type} [Fintype ι] {y v : ι → F} (hg : 1 + 2 * d ≤ g)
    (hv : v ∈ relationTangentSpace g y) {e : genericDerivativeMinors d → ι} {l}
    (he : y ∘ e = algebraMap k F ∘ derivativeMinor k (y l)) :
      rootVelocity k (y l) (v ∘ e) = v l := by
  -- The value `b` of the moving minimal polynomial at the moving root is a polynomial of bounded
  -- size in the moving point `p`, and it is zero modulo `ε`. So it is zero.
  let p (i) : F[ε] := inl (y i) + inr (v i)
  let b := (ofFn _ (p ∘ e ∘ coeffIndex)).eval (p l)
  have value : b = inr ((minpoly k (y l)).derivative.aeval (y l) *
      (v l - rootVelocity k (y l) (v ∘ e))) := eval_ofFn_inl_add_inr (v := v ∘ e) hd he (v l)
  have small : b ∈ smallPolyValues (1 + 2 * d) (.range p) :=
    map_mem_smallPolyValues (evalRingHom (p l)) (by simp [Set.MapsTo]) (ofFn_mem_smallPolyValues _)
  have stays : b = 0 := mem_relationTangentSpace_iff_smallPolyValues.1 hv b
    (smallPolyValues_mono hg Set.subset_union_right small) (by simp [value])
  symm
  simpa [value, aeval_derivative_ne_zero, sub_eq_zero] using congrArg snd stays

end Abc.Relative

/-! ### Arithmetic derivations -/

namespace Vojta

open Abc.Relative

variable {k F : Type} [Field k] [Field F] [Algebra k F] {d : ℕ} {u : genericDerivativeMinors d → k}
  {x : F}

variable (x) in
/-- The substitute for the value at `x` of a derivation of `F` that is defined by derivatives
`u s ∈ k` of the derivative minors of `x`. It is the derivative of `x` as a root of its minimal
polynomial over `k` (`rootVelocity`), times `d! ^ 2`: one `d!` clears the index of ramification, the
other the denominators of Taylor's formula. It is linear in `u`. -/
noncomputable def arithmeticDerivation : (genericDerivativeMinors d → k) →ₗ[k] F :=
  (d ! ^ 2 : F) • (rootVelocity k x).restrictScalars k ∘ₗ (Algebra.linearMap k F).compLeft _

/-! Let `d ≥ [F : k]` and `G = velocityLoss d`. The vectors `u` obey the chain rule for the *small*
relations among the derivative minors: the integer relations of degree at most `g` and `ℓ¹`-norm at
most `2 ^ g`, for `g = derivativeMinorBound d`. The place `w` of `F` lies above the place `q` of
`k`, and `π_w`, `π_q` are uniformisers (`1` at infinity). -/

variable [NumberField k] [NumberField F] {w : Place F} {r : ℝ}

/-- **If a root does not move, neither do its derivative minors.** Let `u` be tangent at the tuple
of derivative minors of `x` (`derivativeMinor`) to the integer relations of size
`derivativeMinorBound d`. If `arithmeticDerivation x u = 0`, then `u = 0`. -/
theorem eq_zero_of_arithmeticDerivation_eq_zero
    (hu : u ∈ relationTangentSpace (derivativeMinorBound d) (derivativeMinor k x))
    (zero : arithmeticDerivation x u = 0) : u = 0 := by
  -- The numerator `ν(x)` of the velocity vanishes. The upper coefficients `1, 0, …` of the minimal
  -- polynomial rest, so `ν` has smaller degree and is zero.
  let ν := ofFn _ (u ∘ coeffIndex)
  have root : ν.aeval x = 0 := by
    simpa [ν, ofFn_eq_sum_monomial, aeval_monomial, arithmeticDerivation, rootVelocity, mul_comm,
      Nat.factorial_ne_zero, aeval_derivative_ne_zero] using zero
  have upper (i : Fin (d + 1)) (le : (minpoly k x).natDegree ≤ i) : u (coeffIndex i) = 0 := by
    refine apply_eq_zero_of_mem_smallPolyValues hu derivativeMinorBound_pos ?_
    obtain eq | lt := le.eq_or_lt
    · simp [← eq, minpoly.monic (.of_finite k x), one_mem_smallPolyValues]
    · simp [coeff_eq_zero_of_natDegree_lt lt, zero_mem_smallPolyValues]
  have degree_lt : ν.degree < (minpoly k x).degree := by
    rw [degree_eq_natDegree (minpoly.ne_zero_of_finite k x), degree_lt_iff_coeff_zero]
    intro i le
    obtain lt | ge := lt_or_ge i (d + 1) <;> simp [ν, *]
  have rests : u ∘ coeffIndex = 0 := (map_eq_zero_iff _ (injective_ofFn _)).1
    (eq_zero_of_dvd_of_degree_lt (minpoly.dvd k x root) degree_lt)
  -- So all coefficients rest, and by the chain rule so do the minors.
  ext s
  rw [apply_eq_derivAlong_of_lt (e := coeffIndex) hu (polySizeLE_genericDerivativeMinors s)
    (pow_six_lt_derivativeMinorBound d) (by simp [Function.comp_def, derivativeMinor.eq_1 k x s]),
    rests]
  simp

variable (hd : finrank k F ≤ d)
include hd

/-- **Bounds for logarithmic derivatives pass from the derivative minors to the roots.** Let
`d ≥ [F : k]`, let the place `w` of `F`, with uniformiser `π`, lie above the place `q` of `k`, and
let `|c π|_w ≤ r`. There is `c'` with `|c'|_w ≤ |c|_q` such that the following holds for all
`x ∈ F`. Let `u` be tangent at the tuple `z` of derivative minors of `x` to the integer relations of
size `derivativeMinorBound d`, and let `|u s / z s - c ord_q(z s)|_q ≤ r` for all `s`. Then
`|δ / a - c' ord_w(a)|_w ≤ r` for `δ = arithmeticDerivation x u` and `a = x`, `a = x - 1`, and
`δ = 0` if `a = 0` (`IsSlow`). At an infinite place the bounds are `exp (velocityLoss d)` times as
large. -/
theorem exists_isSlow_arithmeticDerivation {c : k}
    (hc : (w.under k).abs c ≤ exp w.valueGroupStep * r) :
    ∃ c', w.abs c' ≤ exp (w.arch * velocityLoss d) * (w.under k).abs c ∧
      ∀ {x : F} {z u : genericDerivativeMinors d → k}, z = derivativeMinor k x →
        u ∈ relationTangentSpace (derivativeMinorBound d) z →
        (∀ s, (w.under k).abs ((u / z) s - c * (w.under k).ord (z s)) ≤ r) → ∀ j : Fin 2,
        IsSlow w c' (exp (w.arch * velocityLoss d) * r)
          {inl (x - j.val) + inr (arithmeticDerivation x u)} := by
  -- The derivation is the velocity along `v = d! ^ 2 u`. As `d!` is a multiple of the index of
  -- ramification, `v` has a pole `c'` along the orders at `w`. This factor raises the error to `ρ`.
  -- Passing to a root multiplies errors by `L / |d!|`, and the second factor pays for the division.
  set q := w.under k
  obtain ⟨m, m_le : w.abs m ≤ 1, orders : ∀ a, m * w.ord (algebraMap k F a) = d ! * q.ord a⟩ :=
    w.exists_mul_ord_algebraMap_eq hd
  let c' := m * d ! * algebraMap k F c
  have nonneg : 0 ≤ r := nonneg_of_mul_nonneg_right ((q.abs.nonneg c).trans hc) (exp_pos _)
  have pole_le : w.abs c' ≤ w.abs d ! * q.abs c :=
    calc _ = w.abs m * w.abs d ! * q.abs c := by rw [map_mul, map_mul, w.abs_algebraMap]
      _ ≤ _ := by grw [m_le, one_mul]
  let L := exp (2 ^ derivativeMinorBound d * w.arch)
  have loss : L * d ! ^ w.arch ≤ exp (w.arch * velocityLoss d) := exp_mul_factorial_pow_arch_le w
  refine ⟨c', ?_, fun {x z u} hz hu near j ↦ ?_⟩
  · calc _ ≤ 1 * d ! ^ w.arch * q.abs c := by grw [pole_le, w.abs.natCast_le_pow_arch, one_mul]
      _ ≤ L * d ! ^ w.arch * q.abs c := by grw [← show 1 ≤ L from one_le_exp (by bound)]
      _ ≤ _ := by grw [loss]
  -- The coordinates of `z + ε v` are slow for the pole `c'`, with the error `|d!| ρ`.
  let ρ := d ! ^ w.arch * r
  have le_ρ : r ≤ ρ := le_mul_of_one_le_left nonneg (one_le_pow₀ (mod_cast d.factorial_pos))
  let v := (d ! ^ 2 : F) • algebraMap k F ∘ u
  have error_le (l) :
      w.abs (v l / algebraMap k F (z l) - c' * w.ord (algebraMap k F (z l))) ≤ w.abs d ! * ρ :=
    calc _ = w.abs (d ! * (d ! * algebraMap k F ((u / z) l - c * q.ord (z l)))) := by
          simp only [v, c', Pi.div_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_sub,
            map_mul (algebraMap k F), map_div₀ (algebraMap k F), map_intCast]
          congr 1
          linear_combination -d ! * algebraMap k F c * orders (z l)
      _ ≤ w.abs d ! * (w.abs d ! * r) := by grw [map_mul, map_mul, w.abs_algebraMap, near]
      _ ≤ w.abs d ! * (d ! ^ w.arch * r) := by grw [← w.abs.natCast_le_pow_arch]
  have tangent : v ∈ relationTangentSpace (derivativeMinorBound d) (algebraMap k F ∘ z) :=
    Submodule.smul_mem _ _ ((map_mem_relationTangentSpace _).2 hu)
  have simple : w.abs c' ≤ exp w.valueGroupStep * (w.abs d ! * ρ) := by
    grw [pole_le, hc, mul_left_comm, ← le_ρ]
  have slow (l) : IsSlow w c' (w.abs d ! * ρ) {inl (algebraMap k F (z l)) + inr (v l)} :=
    (isSlow_singleton_iff simple).2
      ⟨apply_eq_zero_of_eq_zero tangent derivativeMinorBound_pos l, error_le l⟩
  -- So is the root, and the factors `|d!|` cancel.
  have cancel : L / w.abs d ! * (w.abs d ! * ρ) = L * ρ := by
    simp [← mul_assoc, d.factorial_ne_zero]
  have root : IsSlow w c' (L * ρ) {inl (x - j.val) + inr (rootVelocity k x v)} :=
    cancel ▸ isSlow_rootVelocity hd (by rw [hz]) tangent slow j
  have scaled : arithmeticDerivation x u = rootVelocity k x v :=
    (map_smul (rootVelocity k x) ..).symm
  rw [scaled]
  exact root.mono (by grw [← mul_assoc L, loss])

/-- **A vector without a pole gives a derivation without a pole.** Let `d ≥ [F : k]`, and let `u`
obey the chain rule for the small relations among the derivative minors `z s` of `x`
(`derivativeMinor`). If all `|u s / z s|_q ≤ r`, then the derivative `δ` of `x` along `u` has
`|δ / (x - j)|_w ≤ r` for `j = 0, 1` at a prime `w`, with `exp G * r` for `r` at infinity. -/
theorem abs_arithmeticDerivation_le {z} (hz : z = derivativeMinor k x)
    (hu : u ∈ relationTangentSpace (derivativeMinorBound d) z) (hr : 0 ≤ r)
    (slow : ∀ s, (w.under k).abs ((u / z) s) ≤ r) (j : Fin 2) :
    w.abs (arithmeticDerivation x u / (x - j.val)) ≤ exp (w.arch * velocityLoss d) * r := by
  obtain ⟨c, c_le, follows⟩ := exists_isSlow_arithmeticDerivation (w := w) (r := r) hd
    (c := 0) (by simpa using by positivity)
  obtain rfl : c = 0 := by simpa using c_le
  simpa using (follows hz hu (by simpa using slow) j).abs_div_sub_le

/-- **The derivations of short vectors are short.** Let `[F : k] ≤ d` and
`g = derivativeMinorBound d`. Let the coordinates `z ∘ e l` of a point `z` over `k` be the
derivative minors of `x l` (`derivativeMinor`), and let `a l = x l - j l` with `j l ∈ {0, 1}`. Let
finitely many vectors `u b` be tangent at `z` to its integer relations of degree at most `g` and
`ℓ¹`-norm at most `2 ^ g` (`relationTangentSpace`), with `u b / z` integral up to a simple pole
along `ord z` at primes and at most `exp ℓ` at infinity (`IsShort`). Then the derivatives `δ b l` of
the `x l` along them (`arithmeticDerivation`) are short at `a` over `k` (`IsShortOver`): at a prime
`w` of `F` above `q` the `δ b / a` have `logTangentNorm` at most `|π_w / π_q|_w` (uniformisers) and
are multiples of one vector modulo integral vectors, and at infinity they are at most
`exp (ℓ + velocityLoss d)`. -/
theorem isShortOver_arithmeticDerivation {ι κ τ : Type} [Fintype ι] [Fintype κ] [Finite τ]
    {x : ι → F} {z : κ → k} {e : ι → genericDerivativeMinors d → κ}
    (hz : ∀ l, z ∘ e l = derivativeMinor k (x l)) (j : ι → Fin 2) {u : τ → κ → k}
    (hu : ∀ b, u b ∈ relationTangentSpace (derivativeMinorBound d) z) {ℓ : ℝ}
    (short : ∀ b, IsShort z ℓ (u b)) :
    IsShortOver k (fun _ ↦ ℓ + velocityLoss d) (fun l ↦ x l - (j l).val)
      fun b l ↦ arithmeticDerivation (x l) (u b ∘ e l) where
  logTangentNorm_le w b := by
    -- The pole of `u b` may be as deep as `1 / π_q`. It counts as a simple pole at `w` once the
    -- error is enlarged to `r`.
    set q := w.under k
    let r := exp (q.valueGroupStep - w.valueGroupStep + w.arch * ℓ)
    obtain ⟨c, c_le, near⟩ : ∃ c, q.abs c ≤ exp q.valueGroupStep * exp (w.arch * ℓ) ∧
        ∀ i, q.abs ((u b / z) i - c * q.ord (z i)) ≤ exp (w.arch * ℓ) :=
      logTangentNorm_le_iff.1 (Place.arch_under w (K := k) ▸ short b q)
    have simple : q.abs c ≤ exp w.valueGroupStep * r :=
      c_le.trans_eq (by simp [r, ← exp_add, ← add_assoc])
    have le_r : exp (w.arch * ℓ) ≤ r := by
      simp [r, q, w.valueGroupStep_le_valueGroupStep_under k]
    -- At `w` the derivations have one pole `c'` and the error `r'`.
    let r' := exp (w.arch * velocityLoss d) * r
    obtain ⟨c', c'_le, follows⟩ := exists_isSlow_arithmeticDerivation hd simple
    have pole_le : w.abs c' ≤ exp w.valueGroupStep * r' := by
      grw [c'_le, simple, mul_left_comm]
    have slow (l) :
        IsSlow w c' r' {inl (x l - (j l).val) + inr (arithmeticDerivation (x l) (u b ∘ e l))} :=
      follows (hz l) (comp_mem_relationTangentSpace (hu b) (e l))
        (fun s ↦ (near (e l s)).trans le_r) (j l)
    calc _ ≤ r' :=
          logTangentNorm_le_iff.2 ⟨c', pole_le, fun l ↦ (slow l).abs_div_sub_le⟩
      _ = exp (q.valueGroupStep - w.valueGroupStep + w.arch * (ℓ + velocityLoss d)) := by
          simp only [r, r', ← exp_add]
          ring_nf
  rank_one p := by
    -- The poles of the `u b / z` are multiples `c b • ξ` of one vector. So suitable differences
    -- `u b - μ b • u b₀` have no pole at `w`, and neither have their derivations.
    obtain empty | nonempty := isEmpty_or_nonempty τ
    · simp
    set w := Place.finite p
    let a (l) := x l - (j l).val
    let δ (u : κ → k) (l) := arithmeticDerivation (x l) (u ∘ e l)
    obtain ⟨c, ξ, near : ∀ b i, (w.under k).abs (u b i / z i - c b * ξ i) ≤ 1⟩ :=
      (isShortOver_self short).rank_one (p.under (𝓞 k))
    obtain ⟨b₀, μ, no_pole : ∀ b i, (w.under k).abs (u b i / z i - μ b * (u b₀ i / z i)) ≤ 1⟩ :=
      (Place.isNonarchimedean_abs_finite _).exists_apply_sub_mul_le near
    refine ⟨algebraMap k F ∘ μ, δ (u b₀) / a, fun b l ↦ ?_⟩
    let u' := u b - μ b • u b₀
    have tangent : u' ∈ relationTangentSpace (derivativeMinorBound d) z :=
      sub_mem (hu b) (Submodule.smul_mem _ (μ b) (hu b₀))
    have slow (i) : (w.under k).abs (u' i / z i) ≤ 1 := by
      simpa [u', sub_div, mul_div_assoc] using no_pole b i
    have linear : δ u' l = δ (u b) l - algebraMap k F (μ b) * δ (u b₀) l := by
      simp only [δ, u', ← Algebra.smul_def, Pi.sub_comp, Pi.smul_comp, map_sub, map_smul]
    calc w.abs (δ (u b) l / a l - algebraMap k F (μ b) * (δ (u b₀) l / a l))
      _ = w.abs (δ u' l / a l) := by rw [linear, sub_div, mul_div_assoc]
      _ ≤ exp (w.arch * velocityLoss d) * 1 :=
          abs_arithmeticDerivation_le hd (hz l) (comp_mem_relationTangentSpace tangent (e l))
            zero_le_one (fun s ↦ slow (e l s)) (j l)
      _ = 1 := by simp [w]

end Vojta

import Lib.Height.Linear
import Lib.NumberField.Approximation.Scale
import Lib.NumberField.House.BallSize
import New.Vojta.TangentVectors.Parameters
import New.Vojta.TangentVectors.Defs

/-!
# Tangent vectors from a congruence modulo `q`

This file supplies the step of the short tangent theorem that makes short vectors tangent. The box
of `Box` lives in the whole affine space and can force the tangent equations only modulo a large
integer `q`; here `q` is chosen so that exact tangency follows. Let `F` be a number field and
`x ∈ F ^ ι` a common zero of polynomials `f i` over `𝓞 F`, one for each of the `n` coordinates. The
standing data (`IsZeroOfBoundedHeight`) say also that the `f i` are small and that `W` is large and
bounds the height of `x`.

Main result (`exists_modulus`): there is `q` with `log q ≤ 4 W` such that each vector `δ` of height
at most `W / (n + 1) ^ 3` with `df(δ) ≡ 0` modulo `q` has `df(δ) = 0`. The values `df(δ)` may be far
larger than `q`, so this fails for some `q`. If it fails for `δ`, multiply `q` by a large number
prime to `df(δ)`, and repeat. The vectors so met are linearly independent, as the rows of a
triangular matrix are (`exists_mem_zariskiTangentSpace_of_isTangentModulo`), so there are at most
`n` of them. `Box` imports the file; `Minima` and `Main` use the results.
-/

open MvPolynomial NumberField AdelicNorm Real Fintype Module Size Matrix Submodule
open Subring (logHouseBall)

noncomputable section

namespace LogTangent

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {P : ShortTangentParameters (ι ⊕ ι)}
  {f : ι → MvPolynomial ι (𝓞 F)} {x δ : ι → F} {Λ W ℓ t : ℝ} {q q' : ℕ+}

/-! ### Congruences -/

/-- The number `a` is prime to the positive integer `q`, or zero: it is a unit at the primes above
`q`, those where `|q| < 1`. -/
def IsPrimeTo (a : F) (q : ℕ+) : Prop := ∀ w : Place F, w.abs q < 1 → a ≠ 0 → w.abs a = 1

theorem IsPrimeTo.abs_le_one {a : F} (coprime : IsPrimeTo a q) {w : Place F} (above : w.abs q < 1) :
    w.abs a ≤ 1 := by
  by_cases zero : a = 0 <;> simp [zero, coprime w above]

theorem IsPrimeTo.prod {a : F} {α : Type*} {q : α → ℕ+} (coprime : ∀ i, IsPrimeTo a (q i))
    (s : Finset α) : IsPrimeTo a (∏ i ∈ s, q i) := fun w above ↦ by
  obtain ⟨i, lt⟩ : ∃ i, w.abs (q i) < 1 := by
    contrapose! above
    simpa using Finset.one_le_prod₀ fun i _ ↦ above i
  exact coprime i w lt

/-- A place above `q` is a prime. -/
theorem arch_eq_zero_of_above {w : Place F} (above : w.abs q < 1) : w.arch = 0 := by
  cases w <;> simp_all

variable (f x) in
/-- The vector `δ` is tangent at `x` to the equations `f` modulo `q`: the derivative of each `f i`
along `δ` is divisible by `q` at the primes above `q`. -/
def IsTangentModulo (q : ℕ+) (δ : ι → F) : Prop :=
  ∀ w : Place F, w.abs q < 1 → ∀ i, w.abs (derivAlong x δ (f i)) ≤ w.abs q

/-- A congruence holds modulo each divisor of the modulus. -/
theorem IsTangentModulo.of_dvd (congruent : IsTangentModulo f x q' δ) (dvd : q ∣ q') :
    IsTangentModulo f x q δ := fun w above i ↦ by
  obtain ⟨d, rfl⟩ := dvd
  have le : w.abs (q * d : ℕ+) ≤ w.abs q := by
    grw [PNat.mul_coe, Nat.cast_mul, map_mul, w.abs.natCast_le_pow_arch d]
    simp [arch_eq_zero_of_above above]
  exact (congruent w (le.trans_lt above) i).trans le

/-- **A triangular system of congruences has a tangent member.** Take `m` vectors `δ i`, more than
the dimension, with coordinates of height at most `t`, and moduli with `log (q i) > m ^ 2 (t + 1)`.
Let `q i` be prime to the nonzero values of `df(δ i)`, and let the later vectors be tangent modulo
`q i`. Then one of the vectors is tangent. -/
theorem exists_mem_zariskiTangentSpace_of_isTangentModulo {m : ℕ} (lt : card ι < m)
    {δ : Fin m → ι → F} {q : Fin m → ℕ+} (ht : 0 ≤ t)
    (height_le : ∀ i l, absLogHeight₁ (δ i l) ≤ t) (large : ∀ i, m ^ 2 * (t + 1) < log (q i))
    (coprime : ∀ i k, IsPrimeTo (derivAlong x (δ i) (f k)) (q i))
    (congruent : ∀ i j, i < j → IsTangentModulo f x (q i) (δ j)) :
    ∃ i, δ i ∈ zariskiTangentSpace (.range f) x := by
  -- The vectors have a linear relation `c` of small height. Let `c i` be its first nonzero term.
  obtain ⟨y, y_mem, y_ne⟩ := exists_mem_ne_zero_of_ne_bot <|
    (of δ)ᵀ.mulVecLin.ker_ne_bot_of_finrank_lt (by simpa)
  obtain ⟨c, c_ne, relation, small⟩ := exists_ne_zero_mulVec_eq_zero_absLogHeight_le
    (A := (of δ)ᵀ) (by positivity) (fun l ↦ (absLogHeight_le_affineAbsLogHeight _).trans <|
      affineAbsLogHeight_le_mul (card_fin m).le (height_le · l))
    y_ne y_mem
  obtain ⟨i, first⟩ := exists_minimal_of_wellFoundedLT (c · ≠ 0) (Function.ne_iff.1 c_ne)
  have combination : δ i = -∑ j ∈ .Ioi i, (c j / c i) • δ j := by
    have sum_eq : ∑ j ∈ .Ici i, c j • δ j = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ _) fun j _ earlier ↦
        smul_eq_zero_of_left (not_not.1 (first.not_prop_of_lt (by simpa using earlier))) _]
      rwa [mulVec_transpose, vecMul_eq_sum] at relation
    rw [← Finset.add_sum_Ioi_eq_sum_Ici, add_eq_zero_iff_eq_neg,
      ← eq_inv_smul_iff₀ first.prop] at sum_eq
    simpa [Finset.smul_sum, smul_smul, div_eq_inv_mul] using sum_eq
  -- If `df(δ i) ≠ 0`, then above `q i` some coefficient `c j / c i` has the poles of `1 / q i`.
  refine ⟨i, ?_⟩
  rintro _ ⟨k, rfl⟩ -
  by_contra not_tangent
  let size (w : Place F) := log⁺ (⨆ j, w.abs (c j / c i))
  have pole (w : Place F) : w.abs (q i : F)⁻¹ ≤ exp (size w) := by
    rw [map_inv₀, inv_le_iff_one_le_mul₀ (w.abs.pos (by simp))]
    obtain above | away := lt_or_ge (w.abs (q i)) 1
    · have term_le (j) (mem : j ∈ Finset.Ioi i) :
          w.abs (c j / c i * derivAlong x (δ j) (f k)) ≤ exp (size w) * w.abs (q i) := by
        grw [map_mul, w.abs_le_exp_posLog_iSup (c · / c i) j,
          congruent i j (by simpa using mem) w above]
      calc 1 = w.abs (derivAlong x (δ i) (f k)) := (coprime i k w above not_tangent).symm
        _ = w.abs (∑ j ∈ .Ioi i, c j / c i * derivAlong x (δ j) (f k)) := by simp [combination]
        _ ≤ _ := by
            simpa [arch_eq_zero_of_above above] using
              w.abs.sum_le_card_pow_arch_mul (by positivity) term_le
    · exact one_le_mul_of_one_le_of_one_le (one_le_exp posLog_nonneg) away
  -- So the relation has height at least `log (q i)`, which is too much.
  refine (large i).not_ge ?_
  calc log (q i) = absLogHeight₁ (q i : F)⁻¹ := by rw [absLogHeight₁_inv, absLogHeight₁_natCast]
    _ ≤ affineAbsLogHeight (c · / c i) := by
        rw [affineAbsLogHeight_eq_placeAverage]
        exact absLogHeight₁_le_placeAverage (fun _ ↦ posLog_nonneg) pole
    _ ≤ absLogHeight c := affineAbsLogHeight_div_le_absLogHeight c id i
    _ ≤ m ^ 2 * (t + 1) := by
        grw [small, card_fin, log_le_self m.cast_nonneg]
        linarith

/-! ### The standing data, and the choice of the modulus -/

variable (P f x Λ W ℓ) in
/-- The standing data of the proof: `x` is a zero of the `f l`, these polynomials are small, the
total height of `x` and the length `ℓ` allowed for the short vectors are small against `W`, and `W`
is large against the coefficients and the field. Here `P` (see `Parameters`) gives the bound `H` for
the size of the equations; in this file `atlasSize` is only a large constant. The constants in the
equations are algebraic integers all of whose conjugates are at most `exp Λ` (`logHouseBall`). -/
structure IsZeroOfBoundedHeight : Prop where
  /-- The bound for the log house of the constants is nonnegative. -/
  nonneg : 0 ≤ Λ
  /-- Each `f l` comes from an integer polynomial of degree at most `H` and `ℓ¹`-norm at most
  `2 ^ H` in the variables and in integers of house at most `exp Λ`. -/
  size : ∀ l, f l ∈ smallPolysOver P.H (logHouseBall ⊤ Λ) ι
  /-- The point is a common zero of the equations. -/
  root : ∀ l, aeval x (f l) = 0
  /-- The left side will bound the heights of the short vectors (`Minima`), and the right side is
  the height that `exists_modulus` allows. -/
  length_le : ℓ + (card (ι ⊕ ι) + 2) * (4 * ∑ l, absLogHeight₁ (x l)) ≤ W / (card ι + 1) ^ 3
  /-- The length `ℓ` is at least the share `1 / k` of `W`, for the precision `k`. -/
  le_mul_length : W ≤ P.precision * ℓ
  /-- `W` is at least `atlasSize`, a number polynomial in `H` and the jet order `m`, times the sum
  of `Λ` and the constant `8 (1 + log d) + log |disc F| / d`, `d = [F : ℚ]`, of Minkowski's theorem
  over `F`. -/
  large : P.atlasSize * (Λ + logDegreeRootDiscr F) ≤ W

namespace IsZeroOfBoundedHeight

variable (Z : IsZeroOfBoundedHeight P f x Λ W ℓ)
include Z

/-- The loss `logDegreeRootDiscr F` of the geometry of numbers, times any `c ≤ atlasSize`, is at
most `W`. -/
theorem mul_logDegreeRootDiscr_le {c : ℕ} (hc : c ≤ P.atlasSize) :
    c * logDegreeRootDiscr F ≤ W := by
  have one_le := one_le_logDegreeRootDiscr F
  grw [← Z.large, hc, ← Z.nonneg, zero_add]

/-- Every natural number up to `atlasSize` is at most `W`. -/
theorem natCast_le {c : ℕ} (hc : c ≤ P.atlasSize) : c ≤ W :=
  (le_mul_of_one_le_right c.cast_nonneg (one_le_logDegreeRootDiscr F)).trans
    (Z.mul_logDegreeRootDiscr_le hc)

theorem heightBound_pos : 0 < W := (P.growthScale.cast_pos 10).trans_le (Z.natCast_le le_rfl)

theorem length_pos : 0 < ℓ :=
  pos_of_mul_pos_right (Z.heightBound_pos.trans_le Z.le_mul_length) P.precision.cast_nonneg

theorem div_le : W / (card ι + 1) ^ 3 ≤ W :=
  div_le_self Z.heightBound_pos.le (by simp [one_le_pow₀])

theorem height_le : 4 * ∑ l, absLogHeight₁ (x l) ≤ W := by
  nlinarith [Z.length_le.trans Z.div_le, sum_absLogHeight₁_nonneg x,
    (card (ι ⊕ ι)).cast_nonneg (α := ℝ), Z.length_pos]

/-- Along a vector with coordinates of height at most `W`, the derivative of `f i` has height at
most a multiple of `W`, with a factor that is polynomial in the parameters. -/
theorem absLogHeight₁_derivAlong_le (le : ∀ l, absLogHeight₁ (δ l) ≤ W) (i) :
    absLogHeight₁ (derivAlong x δ (f i)) ≤ P.growthScale 3 * ((card ι + 2) * W) := by
  -- It is the value at `(x, δ)` of a small polynomial `D`.
  let D : MvPolynomial (ι ⊕ ι) (𝓞 F) := ∑ l, X (.inr l) * rename .inl (pderiv l (f i))
  have size : D ∈ smallPolysOver (P.growthScale 3) (logHouseBall ⊤ Λ) (ι ⊕ ι) := by
    have mem := smallPolysOver_mono P.H_le_growthScale_zero subset_rfl (Z.size i)
    small [fun l ↦ rename_mem_smallPolysOver (pderiv_mem_smallPolysOver mem l) (Sum.inl (β := ι)),
      P.card_right_le_growthScale_zero]
  have Λ_le : Λ + 1 ≤ W := by
    nlinarith only [Z.large, Z.nonneg, one_le_logDegreeRootDiscr F, P.growthScale.one_le_cast 10]
  calc _ = absLogHeight₁ (aeval (Sum.elim x δ) D) := by simp [D, derivAlong_apply, aeval_rename]
    _ ≤ P.growthScale 3 * (∑ l, absLogHeight₁ (x l) + ∑ l, absLogHeight₁ (δ l) + (Λ + 1)) := by
        grw [absLogHeight₁_aeval_le_of_mem_smallPolysOver Z.nonneg size, affineAbsLogHeight_le_sum]
        simp
    _ ≤ _ := by
        gcongr
        grw [le, Λ_le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith [Z.height_le, Z.heightBound_pos]

/-- Let the coordinates of `δ` have height at most `W`, and put `n = card ι`, `r = P.exponentBound`.
There is an `r`-th power `q` of a positive integer with `2 W / (n + 1) < log q ≤ 4 W / (n + 1)` such
that each coordinate of `x` and each derivative `df i (δ)` at `x` is a unit or zero at the primes
above `q` (`IsPrimeTo`). -/
theorem exists_isPrimeTo (height_le : ∀ l, absLogHeight₁ (δ l) ≤ W) :
    ∃ q : ℕ+, (∃ b, q = b ^ P.exponentBound) ∧
      log q ∈ Set.Ioc (2 * W / (card ι + 1)) (4 * W / (card ι + 1)) ∧
      ∀ o, IsPrimeTo (Sum.elim x (fun i ↦ derivAlong x δ (f i)) o) q := by
  -- Put `q = b ^ r`, where `2 Y < log b ≤ 4 Y` for `Y = W / R`, `R = (n + 1) r`, and no zero or
  -- pole of the numbers `y o` lies above `b`. Such a `b` exists if `Y` exceeds the error term of
  -- the field, and `exp Y` twice the sum of the heights of the `y o`.
  have W_pos := Z.heightBound_pos
  have r_le := P.exponentBound_le_growthScale_zero
  have card_le := P.card_right_le_growthScale_zero
  set r := P.exponentBound
  set n := card ι
  set y := Sum.elim x fun i ↦ derivAlong x δ (f i)
  let R := (n + 1) * r
  let Y := W / R
  have R_pos : (0 : ℝ) < R := mod_cast Nat.mul_pos n.succ_pos P.exponentBound_pos
  have field_le : logDegreeRootDiscr F ≤ Y :=
    (le_div_iff₀' R_pos).2 (Z.mul_logDegreeRootDiscr_le (by small))
  -- Each `df i (δ)` has height at most `B W`, and `x` at most `W / 4`. So twice the sum is
  -- at most `A W / 2`, linear in `W`, while `exp Y` is at least quadratic.
  let B := P.growthScale 3 * (n + 2)
  let A := 4 * n * B + 1
  have large : A * R ^ 2 ≤ W := mod_cast Z.natCast_le (c := A * R ^ 2) (by small)
  have degree_le := calc 2 * ∑ o, absLogHeight₁ (y o)
    _ = 2 * (∑ l, absLogHeight₁ (x l) + ∑ i, absLogHeight₁ (derivAlong x δ (f i))) := by simp [y]
    _ ≤ A * W / 2 := by
        grw [Z.absLogHeight₁_derivAlong_le height_le]
        push_cast [A, B, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith [Z.height_le]
    _ ≤ W / R ^ 2 * W / 2 := by grw [(le_div_iff₀ (by positivity)).2 large]
    _ = Y ^ 2 / 2 := by ring
    _ ≤ exp Y := pow_div_factorial_le_exp _ (by positivity) 2
  obtain ⟨b, log_mem : log b ∈ Set.Ioc (2 * Y) (4 * Y),
      avoids : ∀ w, w.valueGroupStep ≤ torusLocalHeight y w → 1 ≤ w.abs b⟩ :=
    exists_natCast_log_mem_Ioc_coprime field_le
      ((isEffectiveOfDegreeLE_torusLocalHeight y).mono degree_le)
  refine ⟨b ^ r, ⟨b, rfl⟩, ?_, fun o w above ne ↦ ?_⟩
  · -- We have `log q = r log b` and `r Y = W / (n + 1)`.
    have r_pos : (0 : ℝ) < r := mod_cast P.exponentBound_pos
    simpa [Y, R, ← div_div, ← mul_div_assoc, div_lt_iff₀' r_pos, le_div_iff₀' r_pos] using log_mem
  -- At a zero or pole of `y o` the local height is a step or more, so `w` is not above `q`.
  by_contra not_unit : w.abs (y o) ≠ 1
  have step_le : w.valueGroupStep ≤ torusLocalHeight y w :=
    (w.valueGroupStep_le_abs_log ne not_unit).trans (abs_log_le_torusLocalHeight y w o)
  exact above.not_ge (by simpa using one_le_pow₀ (avoids w step_le))

/-- **The modulus.** There is `q` prime to `x`, with `2 W ≤ log q ≤ 4 W`, such that each vector that
is tangent modulo `q` and has coordinates of height at most `W / (n + 1) ^ 3`, `n = card ι`, is
tangent. It is an `r`-th power, `r = P.exponentBound`, so that the scale of a chart above `q` can
have an order near `1 / r` of that of `q` (`exists_forall_isChartAt`). -/
theorem exists_modulus : ∃ q : ℕ+, (∃ b, q = b ^ P.exponentBound) ∧
    log q ∈ Set.Icc (2 * W) (4 * W) ∧ (∀ l, IsPrimeTo (x l) q) ∧
      ∀ δ, (∀ l, absLogHeight₁ (δ l) ≤ W / (card ι + 1) ^ 3) →
        IsTangentModulo f x q δ → δ ∈ zariskiTangentSpace (.range f) x := by
  -- For each modulus `q` choose a small congruent vector `δ q`, which is not tangent if there is
  -- such a one, and a factor prime to `df(δ q)`.
  set n := card ι
  set t := W / (n + 1) ^ 3
  set K := zariskiTangentSpace (.range f) x
  have W_pos := Z.heightBound_pos
  let S (q : ℕ+) := {δ : ι → F | (∀ l, absLogHeight₁ (δ l) ≤ t) ∧ IsTangentModulo f x q δ}
  have witness (q) : ∃ δ ∈ S q, δ ∈ K → S q ⊆ K := by
    by_cases good : S q ⊆ K
    · exact ⟨0, ⟨fun _ ↦ by simpa using by positivity, by simp [IsTangentModulo]⟩, fun _ ↦ good⟩
    · exact (Set.not_subset.1 good).imp fun δ ⟨mem, notMem⟩ ↦ ⟨mem, notMem.elim⟩
  choose δ δ_mem witness using witness
  choose factor power log_mem coprime using fun q ↦
    Z.exists_isPrimeTo fun l ↦ ((δ_mem q).1 l).trans Z.div_le
  have large (q) : (n + 1 : ℕ) ^ 2 * (t + 1) < log (factor q) := by
    have dim_le : (n + 1) ^ 3 ≤ W := mod_cast Z.natCast_le (c := (n + 1) ^ 3) <| by
      small [P.card_right_le_growthScale_zero]
    have mul_eq : (n + 1) ^ 3 * t = W := by simp [t, field]
    refine (log_mem q).1.trans_le' ((le_div_iff₀ (by positivity)).2 ?_)
    push_cast
    linarith
  -- Start from `q 0 = 1`, and multiply each modulus by its factor to get the next.
  obtain ⟨q, q_eq⟩ : ∃ q : ℕ → ℕ+, ∀ i, q i = ∏ j ∈ .range i, factor (q j) :=
    ⟨Nat.rec 1 fun _ q ↦ q * factor q, fun i ↦ by
      induction i <;> simp_all [Finset.prod_range_succ]⟩
  -- The vectors `δ (q i)` form a triangular system, so one of them is tangent.
  have congruent (i j : ℕ) (lt : i < j) : IsTangentModulo f x (factor (q i)) (δ (q j)) := by
    refine (δ_mem (q j)).2.of_dvd ?_
    rw [q_eq j]
    exact Finset.dvd_prod_of_mem _ (by simpa)
  obtain ⟨i, tangent⟩ : ∃ i : Fin (n + 1), δ (q i) ∈ K :=
    exists_mem_zariskiTangentSpace_of_isTangentModulo n.lt_add_one (by positivity)
      (fun i ↦ (δ_mem (q i)).1) (fun i ↦ large (q i)) (fun i k ↦ coprime (q i) (.inr k))
      (congruent · ·)
  -- So the modulus `q i` will do, and also its multiple `q (n + 1)`.
  refine ⟨∏ j ∈ .range (n + 1), factor (q j), ?_, ?_,
    fun l ↦ .prod (fun j ↦ coprime (q j) (.inl l)) _, fun ε small congruent ↦ ?_⟩
  · -- A product of `r`-th powers is an `r`-th power.
    choose b eq_pow using power
    exact ⟨∏ j ∈ .range (n + 1), b (q j), by simp [eq_pow, Finset.prod_pow]⟩
  · rw [Finset.PNat.coe_prod, Nat.cast_prod, log_prod (by simp)]
    constructor
    · grw [← (log_mem _).1]
      simp [field]
    · grw [(log_mem _).2]
      simp [field]
  · refine witness (q i) tangent ⟨small, congruent.of_dvd ?_⟩
    rw [q_eq i]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (by simp)

end IsZeroOfBoundedHeight

end LogTangent

import Lib.Theta.Torus.Point
import Lib.Theta.Height.LocalHeight

/-!
# Bounds for the local height difference

This file bounds the difference between the canonical and the naive local height of a principally
polarised complex torus with period matrix `τ`, at an absolute value `w` on `ℂ`. The letters, for a
point `x ∈ ℝ^{2g}` and a level `M ≥ 1`:
* `U_c(x)` (`unitaryThetaVector`): the theta function of characteristic `c / M`, normalised to have
  periodic modulus; its value at `0` is a theta null;
* `L_M(x) = log max_c |U_c(x)|_w` (`logMaxTheta`): the naive local height;
* `q` (`canonicalLocalHeight`): the quadratic form at bounded distance from `L_2`;
* `r` (`riemannRelationError`): the logarithm of the factor lost when Riemann's quartic relation is
  bounded by its largest term, and `B = L_2(0) + r / 2` (`logThetaBound`);
* `ψ_M = B + q - L_M` (`localHeightDiff`), and its supremum, the error `E_M` (`localHeightError`).

The results rest on Riemann's quartic relation, by which `ψ_2` satisfies the parallelogram
inequality, like the square of a distance.
* Translation by a torsion point changes `q` by the logarithm of a phase
  (`IsTorsionPoint.canonicalLocalHeight_add`).
* At an even level `0 ≤ ψ_M ≤ E_2`, and `E_{2M} ≤ (E_M + 3 r) / 4` (`localHeightError_two_mul_le`,
  iterated in `localHeightError_two_pow_le`).
* For even `M`, every class of characteristics modulo two has a null of level `2 M` of relative size
  at least `exp (-E_M)` (`exists_parity_eq_and_le`).
* In some class the nulls of level four have relative size at most `exp (2 r - 3 E_2 / 4)`
  (`exists_forall_apply_thetaNull_le`, `apply_prod_thetaNull_le`).
* At an odd prime `r = 0`, so steps on which `ψ_2` is small lead from every point to a zero of `ψ_2`
  (`exists_localHeightDiff_nsmul_add_eq_zero`).
* At the usual absolute value `q = 0` (`canonicalLocalHeight_complex`).

The bounds are used in `Lib.Theta.Height.GoodReduction`, `Lib.Theta.Estimates.Size` and
`New.Abelian.LangSilverman.BadPlaces`.

Reference: David, Philippon, Minorations des hauteurs normalisées … II, 2002, Prop. 3.9 (here in
local form); Pazuki, Theta height and Faltings height, 2012; for Néron functions, Lang, Fundamentals
of Diophantine Geometry, 1983; compare de Jong, Shokrieh, arXiv 1810.02637, Theorem B.
-/

open Matrix Real Filter Topology

noncomputable section

/-- Two characteristics of level four that agree modulo two differ by one of level two. -/
theorem ThetaChar.exists_raiseLevel_add_eq {ι : Type} {c d : ThetaChar ι 4}
    (parity : d.parity = c.parity) : ∃ e : ThetaChar ι 2, e.raiseLevel 4 + c = d := by
  have entry : ∀ a b : ZMod 4, (a.val : ZMod 2) = b.val →
      ∃ e : ZMod 2, (e.val * (4 / 2) : ℕ) + b = a := by decide
  choose e eq using fun s => entry (d s) (c s) (congrFun parity s)
  exact ⟨e, funext eq⟩

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) (w : AbsoluteValue ℂ ℝ)

variable (x y : ι ⊕ ι → ℝ) {M N : ℕ} [NeZero M] [NeZero N]

/-- **Translation by a torsion point** `t` adds `log |exp (π i E(x, t))|_w` to the canonical local
height at `x`. -/
theorem IsTorsionPoint.canonicalLocalHeight_add {t : ι ⊕ ι → ℝ} (torsion : IsTorsionPoint t) :
    τ.canonicalLocalHeight w (x + t) =
      log (w (symplecticPhase x t)) + τ.canonicalLocalHeight w x := by
  -- Let `N t` be a period. The law is true for `L_2` and the periods `k t` with `N ∣ k`.
  obtain ⟨a, rfl⟩ := torsion
  obtain ⟨N, pos, l, eq⟩ := Submodule.exists_intCast_eq_nsmul a
  set t : ι ⊕ ι → ℝ := (↑) ∘ a
  have naive {k : ℕ} (dvd : N ∣ k) : τ.logMaxTheta w 2 (k • (x + t)) =
      k ^ 2 * log (w (symplecticPhase x t)) + τ.logMaxTheta w 2 (k • x) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd dvd
    have period : (((2 * n) • l) · / (2 : ℕ) : _ → ℝ) = (n * N) • t :=
      funext fun s => by simpa [t, mul_assoc] using congr(n * (($eq s : ℚ) : ℝ))
    rw [smul_add, ← period, τ.logMaxTheta_add w even_two, period]
    simp [symplecticPhase_nsmul, sq, -nsmul_eq_mul]
  -- So the sequences in Tate's limit for the two sides agree at all multiples of `N`.
  have tate := Height.tendsto_div_sq (τ.localHeightDiff_mem_Icc w)
  refine tendsto_nhds_unique_of_frequently_eq (tate _)
    ((Height.tendsto_sq_mul_add_div_sq _ 0).add (tate x)) ?_
  refine (Nat.frequently_modEq pos.ne' 0).mono fun k multiple => ?_
  simp only [naive (Nat.modEq_zero_iff_dvd.1 multiple), add_zero, add_div]

/-- The canonical local height vanishes at the torsion points. -/
theorem IsTorsionPoint.canonicalLocalHeight_eq_zero {t : ι ⊕ ι → ℝ} (torsion : IsTorsionPoint t) :
    τ.canonicalLocalHeight w t = 0 := by
  simpa [symplecticPhase] using torsion.canonicalLocalHeight_add τ w 0

/-- **The parallelogram inequality** for the local height difference of level two:
`ψ_2(x + y) + ψ_2(x - y) ≤ 2 ψ_2(x) + 2 ψ_2(y)`. -/
theorem localHeightDiff_add_add_localHeightDiff_sub_le :
    τ.localHeightDiff w 2 (x + y) + τ.localHeightDiff w 2 (x - y) ≤
      2 * τ.localHeightDiff w 2 x + 2 * τ.localHeightDiff w 2 y := by
  simp only [localHeightDiff]
  linarith [τ.two_mul_logMaxTheta_add_le w x y, (τ.canonicalLocalHeight w).map_add_add_map_sub x y]

/-- Along the progression `x + n y` the local height difference `ψ_2` grows at most quadratically:
its increase over `n` steps is at most `n` times that of the first step plus `n (n - 1) ψ_2(y)`. -/
theorem localHeightDiff_add_nsmul_sub_le (n : ℕ) :
    τ.localHeightDiff w 2 (x + n • y) - τ.localHeightDiff w 2 x ≤
      n * (τ.localHeightDiff w 2 (x + y) - τ.localHeightDiff w 2 x) +
        n * (n - 1) * τ.localHeightDiff w 2 y := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have parallelogram := τ.localHeightDiff_add_add_localHeightDiff_sub_le w (x + y) y
    rw [add_sub_cancel_right] at parallelogram
    rw [succ_nsmul', ← add_assoc]
    push_cast
    linear_combination ih (x + y) + (n : ℝ) * parallelogram

section Even

variable (even : Even M)
include even

/-- **Each coset of characteristics contains a theta function of known size.** Let `M` be an even
divisor of `N`, and `l` an integer vector. For some `c`, the normalised theta function of
characteristic `c / M + l / N` has at `x` the absolute value `exp (B + q(x) - ψ_M(x + l / N))`. Here
`B` is the constant `logThetaBound`, the quadratic form `q` is the canonical local height, and
`ψ_M(y)` (`localHeightDiff`) is the amount by which the logarithm of the largest theta function of
level `M` at `y` falls short of `B + q(y)`. -/
theorem exists_apply_eq_exp_sub_localHeightDiff (dvd : M ∣ N) (l : ι ⊕ ι → ℤ) : ∃ c : ThetaChar ι M,
    w (τ.unitaryThetaVector N x (c.raiseLevel N + (↑) ∘ l)) =
      exp (τ.logThetaBound w + τ.canonicalLocalHeight w x - τ.localHeightDiff w M
        (x + (l · / N : _ → ℝ))) := by
  -- Take the largest function of level `M` at `x + t`. The phase is the growth of `q` from `x`.
  set t : ι ⊕ ι → ℝ := (l · / N)
  obtain ⟨c, largest⟩ := τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even (x + t)
  refine ⟨c, mul_left_cancel₀ (a := w (symplecticPhase x t)) (by simp) ?_⟩
  calc _ = exp (τ.logMaxTheta w M (x + t)) := by
        rw [← apply_unitaryThetaVector_add, τ.unitaryThetaVector_raiseLevel dvd, largest]
    _ = _ := by
        rw [localHeightDiff, (isTorsionPoint_div l N).canonicalLocalHeight_add]
        simp [exp_add, exp_sub, exp_log, field]

/-- At an even level `M` the `M`-torsion points are periods of the local height difference: the
canonical and the naive local height change by the logarithm of the same phase. -/
theorem localHeightDiff_add_div (l : ι ⊕ ι → ℤ) :
    τ.localHeightDiff w M (x + (l · / M : _ → ℝ)) = τ.localHeightDiff w M x := by
  simp only [localHeightDiff, (isTorsionPoint_div l M).canonicalLocalHeight_add,
    τ.logMaxTheta_add w even]
  ring

/-- For even `M`, some translate of `x` by an `M`-torsion point `l / M` satisfies
`ψ_2(x + l / M) ≤ ψ_M(x)`. -/
theorem exists_localHeightDiff_add_le : ∃ l : ι ⊕ ι → ℤ,
    τ.localHeightDiff w 2 (x + (l · / M : _ → ℝ)) ≤ τ.localHeightDiff w M x := by
  obtain ⟨c, le⟩ := τ.exists_logMaxTheta_add_le_two w even x
  obtain ⟨l, -, point⟩ := c.exists_toReal_eq_div
  use l
  rw [← τ.localHeightDiff_add_div w x even l, ← point]
  exact sub_le_sub_left le _

/-- At an even level the local height difference is nonnegative. -/
theorem localHeightDiff_nonneg : 0 ≤ τ.localHeightDiff w M x :=
  (τ.exists_localHeightDiff_add_le w x even).elim fun _ => (τ.localHeightDiff_mem_Icc w _).1.trans

/-- At every even level the local height difference is at most the error of level two. -/
theorem localHeightDiff_le_localHeightError_two :
    τ.localHeightDiff w M x ≤ τ.localHeightError w 2 :=
  (sub_le_sub_left (τ.logMaxTheta_two_le w even x) _).trans (τ.localHeightDiff_mem_Icc w x).2

/-- **Tate's limit.** At every even level `M`, the canonical local height of `x` is the limit of
`L_M(n x) / n²`. -/
theorem tendsto_logMaxTheta_div_sq : Tendsto (fun n : ℕ => τ.logMaxTheta w M (n • x) / n ^ 2) atTop
    (𝓝 (τ.canonicalLocalHeight w x)) :=
  Height.tendsto_div_sq (fun y => ⟨τ.localHeightDiff_nonneg w y even,
    τ.localHeightDiff_le_localHeightError_two w y even⟩) x

/-- The canonical local height is the only quadratic form at bounded distance from the naive local
height of an even level. -/
theorem canonicalLocalHeight_eq_of_abs_sub_le {q : QuadraticMap ℤ (ι ⊕ ι → ℝ) ℝ} {C : ℝ}
    (near : ∀ y, |τ.logMaxTheta w M y - q y| ≤ C) : τ.canonicalLocalHeight w = q :=
  -- Both are Tate's limit.
  QuadraticMap.ext fun x => tendsto_nhds_unique (τ.tendsto_logMaxTheta_div_sq w x even) <|
    Height.tendsto_div_sq (B := C) (E := 2 * C) (fun y => by grind [near y]) x

/-- At an even level the local height difference is at most its supremum, the error of that
level. -/
theorem localHeightDiff_le_localHeightError : τ.localHeightDiff w M x ≤ τ.localHeightError w M :=
  le_ciSup ⟨_, Set.forall_mem_range.2 (τ.localHeightDiff_le_localHeightError_two w · even)⟩ x

/-- **Doubling the level divides the error by at least four, up to `r`.** For even `M` the errors of
the naive local heights satisfy `E_{2M} ≤ (E_M + 3 r) / 4`, where `r` is the error of Riemann's
relation. -/
theorem localHeightError_two_mul_le : τ.localHeightError w (2 * M) ≤
    (τ.localHeightError w M + 3 * riemannRelationError ι w) / 4 := by
  refine ciSup_le fun x => ?_
  have halving : 4 * τ.localHeightDiff w (2 * M) x ≤
      τ.localHeightDiff w M (2 • x) + 3 * riemannRelationError ι w := by
    rw [localHeightDiff, localHeightDiff, QuadraticMap.map_nsmul_eq, two_nsmul]
    linear_combination τ.logMaxTheta_add_self_le_two_mul_level w even x
  linarith [τ.localHeightDiff_le_localHeightError w (2 • x) even]

/-- **A large null in every parity class.** Let `M` be even and `2 M ∣ N`, and let the local height
difference `ψ_M` be at most `E` at the `N`-torsion points. Then every class `γ` modulo `2` contains
a characteristic of level `N` whose null is at least `exp (-E)` times the largest null of that
level. -/
theorem exists_parity_eq_and_le (dvd : 2 * M ∣ N) {E : ℝ}
    (le : ∀ l : ι ⊕ ι → ℤ, τ.localHeightDiff w M (l · / N) ≤ E) (γ : ThetaChar ι 2) :
    ∃ p, p.parity = γ ∧ exp (τ.logMaxTheta w N 0 - E) ≤ w (τ.thetaNull N p) := by
  -- The class contains a coset of the points of order `M`, and no null exceeds the theta bound.
  obtain ⟨l, rfl, -⟩ := γ.exists_toReal_eq_div
  obtain ⟨c, value⟩ : ∃ c : ThetaChar ι M, w (τ.thetaNull N (c.raiseLevel N + (↑) ∘ l)) =
      exp (τ.logThetaBound w - τ.localHeightDiff w M (l · / N)) := by
    simpa using τ.exists_apply_eq_exp_sub_localHeightDiff w 0 even (dvd_of_mul_left_dvd dvd) l
  have bound : τ.logMaxTheta w N 0 ≤ τ.logThetaBound w := by
    simpa [localHeightDiff] using τ.localHeightDiff_nonneg w 0 ((even_two_mul M).trans_dvd dvd)
  refine ⟨_, c.parity_raiseLevel_add dvd l, ?_⟩
  grw [value, bound, le]

end Even

/-- Every theta function, of any level, satisfies `|U_c(x)|_w ≤ exp (B + q(x))`, where `B` is the
theta bound and `q` the canonical local height. -/
theorem apply_unitaryThetaVector_le (c : ThetaChar ι M) :
    w (τ.unitaryThetaVector M x c) ≤ exp (τ.logThetaBound w + τ.canonicalLocalHeight w x) := by
  grw [← τ.unitaryThetaVector_raiseLevel (dvd_mul_left M 2),
    apply_unitaryThetaVector_le_exp_logMaxTheta,
    sub_nonneg.1 (τ.localHeightDiff_nonneg w x (even_two_mul M))]

variable {τ w} in
/-- The error of the naive local height of level two is nonnegative. -/
theorem localHeightError_nonneg : 0 ≤ τ.localHeightError w 2 :=
  Set.nonempty_Icc.1 ⟨_, τ.localHeightDiff_mem_Icc w 0⟩

/-- **The nulls of some class are small if the torus is nearly degenerate.** Let `E` be the error of
the naive local height of level two, and `r` that of Riemann's relation. In some class `s` modulo
two of characteristics of level four, all theta nulls are at most `exp (2 r - 3 E / 4)` times the
largest null of a given even level `M`. -/
theorem exists_forall_apply_thetaNull_le (even : Even M) :
    ∃ s, ∀ d : ThetaChar ι 4, d.parity = s → w (τ.thetaNull 4 d) ≤ exp (τ.logMaxTheta w M 0 +
      (2 * riemannRelationError ι w - 3 / 4 * τ.localHeightError w 2)) := by
  -- The construction of the canonical local height bounds `E` in terms of one point `c / 4`. A null
  -- `d` in the class of `c` is the value at `c / 4` of a function `e` of level two.
  obtain ⟨c, mem⟩ := (τ.exists_quadraticMap_sub_logMaxTheta_mem w).choose_spec
  have error : τ.localHeightError w 2 ≤
      riemannRelationError ι w + 4 / 3 * (τ.logThetaBound w - τ.logMaxTheta w 2 c.toReal) :=
    ciSup_le fun x => (mem x).2
  refine ⟨c.parity, fun d parity => ?_⟩
  obtain ⟨e, rfl : e.raiseLevel 4 + c = d⟩ := ThetaChar.exists_raiseLevel_add_eq parity
  obtain ⟨l, lift, point⟩ := c.exists_toReal_eq_div
  calc w (τ.thetaNull 4 (e.raiseLevel 4 + c)) = w (τ.unitaryThetaVector 2 c.toReal e) := by
        -- A translation of the origin has no phase.
        rw [← τ.unitaryThetaVector_raiseLevel (M := 4) (by decide)]
        simpa [lift, point, symplecticPhase] using
          (τ.apply_unitaryThetaVector_add w 0 l (e.raiseLevel 4)).symm
    _ ≤ exp (τ.logMaxTheta w 2 c.toReal) := τ.apply_unitaryThetaVector_le_exp_logMaxTheta ..
    _ ≤ _ := exp_le_exp.2 <| by
        linear_combination τ.logThetaBound_le w even + 3 / 4 * error +
          3 / 4 * riemannRelationError_nonneg (ι := ι) w

/-- **A product of nulls is small if the error of the naive local height is large.** Let `4 ∣ M`,
and let `d` pick a characteristic of level four in each of the `4 ^ g` classes modulo two. At `w`
the product of their nulls is at most `exp (2 r - 3 E / 4) m ^ (4 ^ g)`. Here `m = exp (L_M(0))` is
the largest null of level `M`, taken once for each factor; `E` is `localHeightError` at level two,
and `r` is `riemannRelationError`. -/
theorem apply_prod_thetaNull_le (dvd : 4 ∣ M) {d : ThetaChar ι 2 → ThetaChar ι 4}
    (parity : ∀ s, (d s).parity = s) :
    w (∏ s, τ.thetaNull 4 (d s)) ≤ exp (4 ^ Fintype.card ι * τ.logMaxTheta w M 0 +
      (2 * riemannRelationError ι w - 3 / 4 * τ.localHeightError w 2)) := by
  -- Each factor is a null of level `M`, and that of the class `s` is small.
  obtain ⟨s, small⟩ := τ.exists_forall_apply_thetaNull_le w (M := M) (by grind)
  set δ := 2 * riemannRelationError ι w - 3 / 4 * τ.localHeightError w 2
  have factor (t) : w (τ.thetaNull 4 (d t)) ≤
      exp (τ.logMaxTheta w M 0 + if t = s then δ else 0) := by
    split_ifs with eq
    · exact small _ (eq ▸ parity t)
    · simpa [τ.thetaNull_raiseLevel dvd] using
        τ.apply_unitaryThetaVector_le_exp_logMaxTheta w 0 ((d t).raiseLevel M)
  grw [map_prod, factor, ← exp_sum]
  simp [Finset.sum_add_distrib, ← two_mul, pow_mul]

/-- **High levels have a small error.** At the level `2 ^ (a + 1)` the error of the naive local
height is at most `r + E / 4 ^ a`, where `E` is the error at level two and the error `r` of
Riemann's relation does not depend on `τ`. -/
theorem localHeightError_two_pow_le (a : ℕ) : τ.localHeightError w (2 ^ (a + 1)) ≤
    riemannRelationError ι w + τ.localHeightError w 2 / 4 ^ a := by
  induction a with
  | zero => simpa using riemannRelationError_nonneg w
  | succ a ih =>
    grw [pow_succ' 2 (a + 1), τ.localHeightError_two_mul_le w (by simp [parity_simps]), ih]
    exact le_of_eq (by ring)

variable {τ w x}

/-! ### Odd primes -/

section OddPrime

variable {p : ℕ} [Fact p.Prime] {w : PadicPlace p} (odd : p ≠ 2)
include odd

/-- At an odd prime the local height difference of level two vanishes at the origin. -/
theorem localHeightDiff_zero : τ.localHeightDiff w.abs 2 0 = 0 := by
  simp [localHeightDiff, logThetaBound, riemannRelationError_eq_zero odd]

/-- **Small steps lead to a zero.** Let `w` lie over an odd prime, with `ψ_2` the local height
difference of level two. For every point `x` and every `ε > 0` there are a point `ζ` with
`ψ_2(ζ) ≤ ε` and a natural number `n` with `ψ_2(n ζ + x) = 0`. As `ψ_2 ≥ 0` behaves like a squared
distance from its zeros, this says that `n` short translations by `ζ` take `x` to a zero. -/
theorem exists_localHeightDiff_nsmul_add_eq_zero (x : ι ⊕ ι → ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ ζ, τ.localHeightDiff w.abs 2 ζ ≤ ε ∧
      ∃ n : ℕ, τ.localHeightDiff w.abs 2 (n • ζ + x) = 0 := by
  -- Let `x = -2 ^ a y` with `a` large. By halving, `ψ_2` is small at `ζ = y + l / 2 ^ (a + 1)` for
  -- some `l`. Then `2 ^ a ζ + x` is the half period `l / 2`.
  obtain ⟨a, large⟩ :=
    pow_unbounded_of_one_lt (y := 4) (τ.localHeightError w.abs 2 / ε) (by norm_num)
  let y := -(2 ^ a : ℝ)⁻¹ • x
  have even : Even (2 ^ (a + 1)) := by simp [parity_simps]
  obtain ⟨l, best : _ ≤ τ.localHeightDiff w.abs (2 ^ (a + 1)) y⟩ :=
    τ.exists_localHeightDiff_add_le w.abs y even
  set ζ := y + (l · / (2 ^ (a + 1) : ℕ) : _ → ℝ)
  have half : 2 ^ a • ζ + x = 0 + (l · / (2 : ℕ) : _ → ℝ) :=
    funext (by simp [ζ, y, pow_succ, field])
  refine ⟨ζ, ?_, 2 ^ a, ?_⟩
  · calc τ.localHeightDiff w.abs 2 ζ ≤ τ.localHeightError w.abs (2 ^ (a + 1)) :=
          best.trans (τ.localHeightDiff_le_localHeightError w.abs y even)
      _ ≤ ε := by
          grw [localHeightError_two_pow_le, riemannRelationError_eq_zero odd, zero_add,
            div_le_comm₀ (by positivity) pos, large]
  · rw [half, τ.localHeightDiff_add_div _ _ even_two, localHeightDiff_zero odd]

end OddPrime

/-! ### The usual absolute value -/

omit [NeZero M] in
/-- The modulus of `U_c(x)` is that of the theta constant with the real characteristic
`x + c / M`. -/
theorem norm_unitaryThetaVector_apply (c : ThetaChar ι M) :
    ‖τ.unitaryThetaVector M x c‖ = ‖τ.theta (x + c.toReal) 0‖ := by
  simp [unitaryThetaVector, unitaryTheta_eq_symplecticPhase_mul_theta, symplecticPhase,
    Complex.norm_exp, add_comm x]

local notation "∞" => NormedField.toAbsoluteValue ℂ

/-- At the usual absolute value and an even level, the exponential of the naive local height is the
sup norm of the vector of theta functions. -/
theorem exp_logMaxTheta_complex (even : Even M) :
    exp (τ.logMaxTheta ∞ M x) = ‖τ.unitaryThetaVector M x‖ :=
  (τ.exp_logMaxTheta ∞ even x).trans (IsGreatest.pi_norm (τ.unitaryThetaVector M x)).csSup_eq

/-- At the usual absolute value on `ℂ` the canonical local height vanishes identically. -/
theorem canonicalLocalHeight_complex : τ.canonicalLocalHeight ∞ = 0 := by
  -- The naive local height `L` is continuous and periodic, hence bounded.
  let L := τ.logMaxTheta ∞ 2
  have continuous : Continuous L := isOpenEmbedding_exp.isInducing.continuous_iff.2 <|
    τ.continuous_unitaryThetaVector.norm.congr fun _ => (exp_logMaxTheta_complex even_two).symm
  have periodic : TorusFourier.IsPeriodic L := fun l x => by
    simp [L, logMaxTheta, unitaryThetaVector,
      Heisenberg.isPeriodic_norm (τ.unitaryTheta_mem_thetaFunctions _) l x]
  obtain ⟨C, le_C⟩ := (periodic.isCompact_range continuous).isBounded.exists_norm_le
  exact τ.canonicalLocalHeight_eq_of_abs_sub_le _ even_two fun y => by simpa using le_C _ ⟨y, rfl⟩

end SiegelSpace

end

import Lib.Recurrence.StableClass

/-!
# Tame power sums that are not stable have a negative value in an explicit window

For large `m` a recurrence sequence along a residue class has the sign of its dominant part
`D(m, m)` (`Recurrence.Sign`). This file finds negative values of `D(m, m)`; it does not use the
subspace theorem. Let the power sum `∑ Qᵢ(m) βᵢ ^ m`, called a *class* after this use, be small of
level `t` (`IsSmallPowerSum τ t β Q`, over no constants; see `LargeIndex`): it is real and
non-degenerate, and its data have degree and height at most about `τ t`. Let `R` be the largest
`|βᵢ|` and `D(x, m) = Re ∑ Qᵢ(x) βᵢ ^ m` over the *dominant* roots, `|βᵢ| = R`; freeing `x` from `m`
separates growth from rotation. With `exp (i θ) = (3 + 4 i) / 5`, the class is
* *stable* if `D(x, m) ≥ 0` for all `m` and all large real `x`, like `5 ^ m (2 + cos m θ)`;
* *oscillating* if the coefficient of the top power of `x` in `D` is negative for some `m`, like
  `5 ^ m cos m θ`;
* *tame* if it is stable, or oscillating, or has at most seven dominant roots, with multiplicity
  `deg Qᵢ + 1`, and with six is not of the *critical* shape below. These are the cases decided.

Division by `R ^ m` keeps these notions and puts the dominant roots on the unit circle
(`IsSmallPowerSum.exists_circle`). So below all roots `zᵢ` lie on the circle and are dominant.

Main result (`IsSmallPowerSum.exists_dominantPart_neg_of_isTameClass`, for `Recurrence.Dichotomy`):
if a tame class is not stable, then `D(m, m) < 0` for some `m` in `[τ v, 2 ^ τ (v + 80)]`, for every
large level `v`. `Lib.Recurrence.StableClass` has the oscillating case. In the other case the top
degree `e` is positive and is reached by the root `1` and by a pair `l`, `1 / l`. So `3 (e + 1) ≤ 7`
and `e = 1`, and a seventh root would be real, so `-1`; but its ratio to the root `1` is a root of
unity, which is excluded. The powers of `l` then find a negative value unless the class is critical.
-/

open Polynomial ComplexConjugate Size

namespace Recurrence

variable {s t v : ℕ} {z : Fin s → Circle} {Q : Fin s → ℂ[X]} {i : Fin s} {τ : GrowthScale}

/-!
### The critical shape

A class is *critical* (`IsCriticalClass 7`) if `D = R ^ m ((A x + C) (1 - Re w) + B Im w)` with
`w = l ^ m / ζ`, `|l| = |ζ| = 1` and real `A`, `B`, `C` with `0 < |B| < 7 A`. An example is the
integer sequence `5 ^ m (m (1 - cos m θ) + sin m θ)` with `exp (i θ) = (3 + 4 i) / 5`. For
`w = exp (i φ)` the bracket is about `A m φ² / 2 + B φ`, so it is negative only if `|φ|` is below
about `2 |B| / (A m)`. Its sign thus depends on how well `m arg l` approximates `arg ζ` modulo
`2 π`; this is the hard case of Ouaknine–Worrell.

The `7` in `IsCriticalClass 7` has nothing to do with the count of roots; it is a little more than
`2 π`. If a class with six roots on the circle is neither stable nor oscillating, then
`D = A x + C + Re (2 c(x) l ^ m)` for a linear `c`. For
suitable large `x`, some power of `l` up to `x` turns `-2 c(x)` into a sector slightly narrower than
`x |Im| ≤ 7 Re` (`exists_mul_abs_im_le_re_of_not_isOfFinOrder`). If `D` is not negative there, the
real part is at most `A x + C` and the imaginary part is below `7 A`, so
`|2 c|² - (A x + C)² < (7 A)²`. This section shows that a class with this property for all large
`x` is stable or critical; in the critical shape the left side is `B²`.
-/

section Contact

open Filter

/-- If `|η (y + u)|² - y²` lies in `(0, K)` for arbitrarily large real `y`, then `|η| = 1` and
`Re u = 0`, so that this function is the constant `(Im u)²`. In use `y = A x + C` and
`η (y + u) = -2 c(x)`; then `B = Im u` and `ζ = 1 / η` give the critical shape. -/
theorem norm_eq_one_and_re_eq_zero {η u : ℂ} {K : ℝ}
    (bounded : ∃ᶠ y : ℝ in atTop, ‖η * (y + u)‖ ^ 2 - y ^ 2 ∈ Set.Ioo 0 K) :
    ‖η‖ = 1 ∧ u.re = 0 ∧ u.im ^ 2 ∈ Set.Ioo 0 K := by
  -- It is a polynomial `Δ` that does not tend to infinity, so its upper coefficients vanish.
  let Δ : ℝ[X] := C (‖η‖ ^ 2) * ((X + C u.re) ^ 2 + C (u.im ^ 2)) - X ^ 2
  have eval_eq (y : ℝ) : ‖η * (y + u)‖ ^ 2 - y ^ 2 = Δ.eval y := by
    simp [Δ, mul_pow, Complex.sq_norm (_ + _), Complex.normSq_apply, ← sq]
  have constant : Δ = C (Δ.coeff 0) := eq_C_of_degree_le_zero <| not_lt.1 fun pos => bounded <|
    ((Δ.abs_tendsto_atTop pos).eventually_gt_atTop K).mono (by grind)
  have sq_eq : ‖η‖ ^ 2 = 1 := by
    simpa [Δ, coeff_X_add_C_pow, coeff_C, sub_eq_zero, -map_pow] using congr(($constant).coeff 2)
  have re_eq : u.re = 0 := by
    simpa [Δ, coeff_X_add_C_pow, coeff_C, sq_eq, -map_pow] using congr(($constant).coeff 1)
  refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg η) two_ne_zero).1 sq_eq, re_eq, ?_⟩
  simp only [eval_eq] at bounded
  simpa [Δ, sq_eq, re_eq] using bounded.exists

/-- **Close contact gives the critical shape**, the one in which the sign is not decided. Let the
roots lie on the unit circle and let `D(x, m) = A x + C + Re (2 c(x) l ^ m)`, with `A > 0`, a
complex polynomial `c` of degree one and `|l| = 1`. Let `|2 c|² - (A x + C)² < (7 A)²` for all large
`x`, and let `D` take negative values at arbitrarily large `x` (`not_stable`). Then
`D = (A x + C) (1 - Re w) + B Im w` for `w = l ^ m / ζ`, with `|ζ| = 1` and `0 < |B| < 7 A`
(`IsCriticalClass 7`). -/
theorem isCriticalClass_of_sq_sub_sq_lt {A C : ℝ} {c : ℂ[X]} {l : Circle} (hs : 0 < s) (hA : 0 < A)
    (hc : c.natDegree = 1)
    (eq : ∀ (x : ℝ) (m : ℕ), dominantPart (z ·) Q x m = A * x + C + (2 * c.eval ↑x * l ^ m).re)
    (lt : ∀ᶠ x : ℝ in atTop, ‖2 * c.eval ↑x‖ ^ 2 - (A * x + C) ^ 2 < (7 * A) ^ 2)
    (not_stable : ¬IsStableClass (z ·) Q) : IsCriticalClass 7 (z ·) Q := by
  -- As the class is not stable, `A x + C < |2 c|` for arbitrarily large `x`.
  have often : ∃ᶠ x : ℝ in atTop, A * x + C < ‖2 * c.eval ↑x‖ := by
    by_contra! never
    refine not_stable (eventually_atTop.1 (never.mono fun x norm_le (m : ℕ) => ?_))
    have abs_le : |(2 * c.eval ↑x * l ^ m).re| ≤ A * x + C :=
      (Complex.abs_re_le_norm _).trans (by simpa using norm_le)
    linarith [eq x m, neg_le_of_abs_le abs_le]
  -- Write `y = A x + C` and `2 c = -η (y + u)`.
  obtain ⟨η, u, eval_c⟩ : ∃ η u, ∀ x : ℝ, 2 * c.eval ↑x = -(η * ((A * x + C : ℝ) + u)) := by
    obtain ⟨a, ne, b, rfl⟩ := natDegree_eq_one.1 hc
    refine ⟨-2 * a / A, A * b / a - C, fun x => ?_⟩
    simp only [eval_add, eval_mul, eval_C, eval_X, Complex.ofReal_add, Complex.ofReal_mul]
    field [Complex.ofReal_ne_zero.2 hA.ne']
  simp only [eval_c, norm_neg] at eq lt often
  -- The difference `|2 c|² - y²` is often positive and less than `(7 A)²`.
  have grows : Tendsto (A * · + C) atTop atTop :=
    tendsto_atTop_add_const_right _ C (tendsto_id.const_mul_atTop hA)
  have bounded : ∃ᶠ y : ℝ in atTop, ‖η * (y + u)‖ ^ 2 - y ^ 2 ∈ Set.Ioo 0 ((7 * A) ^ 2) := by
    refine grows.frequently (often.mp ?_)
    filter_upwards [lt, grows.eventually_ge_atTop 0] with x lt nonneg gt
    exact ⟨sub_pos.2 (by gcongr), lt⟩
  -- Hence it is constant, which is the critical shape.
  obtain ⟨hη, re_eq, pos, lt⟩ := norm_eq_one_and_re_eq_zero bounded
  have expand (y : ℝ) (w : ℂ) : y + (-(η * (y + u)) * w).re =
      y * (1 - (w / η⁻¹).re) + u.im * (w / η⁻¹).im := by
    simp [re_eq]
    ring
  exact ⟨l, η⁻¹, A, u.im, C, l.norm_coe, by simp [hη], hA, by simpa using pos.ne',
    abs_lt_of_sq_lt_sq lt (by positivity),
    fun x m => by rw [eq, expand, dominantModulus_coe hs, one_pow, one_mul]⟩

/-- A long vector in a narrow sector has a large real part: if `N ≥ 0`, `N |Im ω| ≤ 7 Re ω`,
`p < A N` and `|ω|² - p² ≥ (7 A)²`, then `p < Re ω`. -/
theorem lt_re_of_mul_abs_im_le {ω : ℂ} {N A p : ℝ} (hN : 0 ≤ N) (sector : N * |ω.im| ≤ 7 * ω.re)
    (lt : p < A * N) (long : (7 * A) ^ 2 ≤ ‖ω‖ ^ 2 - p ^ 2) : p < ω.re := by
  -- Otherwise the imaginary part is below `7 A`, and `ω` is short by Pythagoras.
  by_contra! re_le
  have re_nonneg : 0 ≤ ω.re := by linarith [show 0 ≤ N * |ω.im| by positivity]
  have im_lt : |ω.im| < 7 * A := lt_of_mul_lt_mul_left (by linarith) hN
  refine long.not_gt ?_
  calc ‖ω‖ ^ 2 - p ^ 2 ≤ ‖ω‖ ^ 2 - ω.re ^ 2 := by gcongr
    _ = |ω.im| ^ 2 := by rw [Complex.sq_norm_sub_sq_re, sq_abs]
    _ < (7 * A) ^ 2 := by gcongr

end Contact

namespace IsSmallPowerSum

variable (h : IsSmallPowerSum τ t (z ·) Q)
include h

variable (not_stable : ¬IsStableClass (z ·) Q)
include not_stable

/-- Let `Re ∑ Qₖ(x) zₖ ^ m` be negative somewhere at arbitrarily large `x` (`not_stable`). Let
`zᵢ = 1`, and let the coefficient of `Qᵢ` in the top degree `e` have positive real part `A`. Then
another root has a polynomial of degree `e`. Otherwise the sum would be `A x ^ e` up to a bounded
multiple of `x ^ (e - 1)`, so positive for large `x`. -/
theorem exists_ne_coeff_ne_zero (one : z i = 1)
    (pos : 0 < ((Q i).coeff (dominantDegree (z ·) Q)).re) :
    ∃ j, j ≠ i ∧ (Q j).coeff (dominantDegree (z ·) Q) ≠ 0 := by
  -- Otherwise the leading term is the constant `A`.
  by_contra! zero
  set e := dominantDegree (z ·) Q
  set A := ((Q i).coeff e).re
  have lead_eq (m : ℕ) : dominantLead (z ·) Q m = A := by
    rw [dominantLead, dominantIndices_coe, Fintype.sum_eq_single i (by simp +contextual [e, zero])]
    simp [A, e, one]
  -- For large `x` it exceeds the error from the lower powers of `x`, so the class is stable.
  refine not_stable ⟨max 1 (2 ^ τ (t + 4) / A), fun x hx m => ?_⟩
  obtain ⟨one_le, large⟩ := max_le_iff.1 hx
  have error_le : 2 ^ τ (t + 4) / x ≤ A := (div_le_comm₀ pos (by positivity)).1 large
  have lower : |dominantPart (z ·) Q x m - x ^ e * A| ≤ x ^ e * (2 ^ τ (t + 4) / x) :=
    lead_eq m ▸ h.abs_dominantPart_sub_le one_le m
  -- So `|D(x, m) - A x ^ e| ≤ A x ^ e`.
  grw [error_le] at lower
  linarith [neg_le_of_abs_le lower]

/-- **Shape of the remaining classes.** Let `D(x, m) = Re ∑ Qᵢ(x) zᵢ ^ m` be negative somewhere at
arbitrarily large `x` (`not_stable`), while its top coefficient in `x` is never negative
(`not_oscillating`). If the roots are at most seven, in multiplicity, they are six, the top degree
is one, and `D = A x + C + Re (2 Qⱼ(x) zⱼ ^ m)`. Here `zⱼ` has infinite order, `Qⱼ` has degree one,
and `A > 0` and `C` are the real parts of the coefficients of some `Qᵢ`. In the proof the roots are
`zᵢ = 1`, `zⱼ` and its conjugate. -/
theorem exists_dominantPart_eq (not_oscillating : ¬IsOscillatingClass (z ·) Q)
    (count_le : dominantCount (z ·) Q ≤ 7) :
    dominantCount (z ·) Q = 6 ∧ dominantDegree (z ·) Q = 1 ∧
      ∃ i j, (Q j).natDegree = 1 ∧ 0 < ((Q i).coeff 1).re ∧ ¬IsOfFinOrder (z j : ℂ) ∧
        ∀ (x : ℝ) (m : ℕ), dominantPart (z ·) Q x m =
          ((Q i).coeff 1).re * x + ((Q i).coeff 0).re + (2 * (Q j).eval ↑x * z j ^ m).re := by
  -- The top degree `e` is positive. The root `z i = 1` and a second root `z j` have degree `e`.
  have e_ne : dominantDegree (z ·) Q ≠ 0 := fun degree_eq =>
    (isStableClass_or_isOscillatingClass degree_eq).elim not_stable not_oscillating
  obtain ⟨i, one, pos⟩ := h.exists_eq_one e_ne not_oscillating
  obtain ⟨j, ne, coeff_j⟩ := h.exists_ne_coeff_ne_zero not_stable one pos
  set e := dominantDegree (z ·) Q
  have top {k} (ne : (Q k).coeff e ≠ 0) : (Q k).natDegree = e :=
    (natDegree_le_dominantDegree Q (by simp [dominantIndices_coe])).antisymm
      (le_natDegree_of_ne_zero ne)
  have degree_i : (Q i).natDegree = e := top fun zero => by simp [zero] at pos
  have degree_j : (Q j).natDegree = e := top coeff_j
  -- No other root is a root of unity. So conjugation, which permutes the roots, fixes only `z i`:
  -- another real root would be `-1`.
  have eq_of_finite {k} (finite : IsOfFinOrder (z k : ℂ)) : k = i :=
    h.eq_of_isOfFinOrder_div k i (by simpa [one] using finite)
  obtain ⟨κ, involutive, root_conj, coeff_conj⟩ := h.exists_conj
  have fixed_iff (k) : κ k = k ↔ k = i := by
    rw [← h.injective.eq_iff, root_conj]
    refine ⟨fun real => eq_of_finite ?_, by simp +contextual [one]⟩
    exact isOfFinOrder_iff_pow_eq_one.2
      ⟨2, two_pos, by simpa [real, sq] using Complex.mul_conj' (z k)⟩
  have sum_eq {M} [AddCommMonoid M] (f : Fin s → M) :
      ∑ k ∈ {i, j, κ j}, f k = f i + (f j + f (κ j)) := by
    rw [Finset.sum_insert (by grind), Finset.sum_pair (by grind)]
  -- These three roots count `3 (e + 1) ≥ 6`. A further root would bring its conjugate.
  have count_three : ∑ k ∈ {i, j, κ j}, ((Q k).natDegree + 1) = 3 * (e + 1) := by
    rw [sum_eq, coeff_conj, natDegree_map, degree_i, degree_j]
    ring
  have indices_eq : dominantIndices (z ·) = {i, j, κ j} := by
    refine Finset.Subset.antisymm (fun k _ => ?_) (by simp [dominantIndices_coe])
    by_contra new
    -- Five roots would count at least `1 + 1 + 6`.
    have five_le : ∑ k ∈ {k, κ k, i, j, κ j}, ((Q k).natDegree + 1) ≤ 7 :=
      (Finset.sum_le_sum_of_subset (by simp [dominantIndices_coe])).trans count_le
    rw [Finset.sum_insert (by grind), Finset.sum_insert (by grind), count_three] at five_le
    omega
  -- So these are all the roots, and `3 (e + 1) ≤ 7`.
  rw [← indices_eq, ← dominantCount] at count_three
  have e_eq : e = 1 := by omega
  refine ⟨by omega, e_eq, i, j, by omega, by rwa [← e_eq], mt eq_of_finite ne, fun x (m : ℕ) => ?_⟩
  -- The term of `z i = 1` is linear in `x`, and the other two terms are conjugate.
  have linear : (Q i).eval ↑x * z i ^ m = (Q i).coeff 1 * x + (Q i).coeff 0 := by
    simp [(Q i).eval_eq_sum_range, degree_i, e_eq, one, Finset.sum_range_succ, add_comm]
  let w := (Q j).eval ↑x * z j ^ m
  have conjugate : (Q (κ j)).eval ↑x * z (κ j) ^ m = conj w := by
    simp [w, coeff_conj, root_conj, ← eval_map_apply]
  calc dominantPart (z ·) Q x m = ((Q i).coeff 1 * x + (Q i).coeff 0 + (w + conj w)).re := by
        rw [dominantPart, indices_eq, sum_eq, linear, conjugate]
    _ = _ := by
        rw [mul_assoc 2, two_mul w]
        simp

/-- **Negative values in explicit intervals.** Let `D(x, m) = Re ∑ Qᵢ(x) zᵢ ^ m`, with roots on the
unit circle, take negative values at arbitrarily large `x` (`not_stable`). Let the top coefficient
of `D` in `x` be negative for some `m`; or let the roots be at most seven, in multiplicity, and if
they are six let `D` not be `(A x + C) (1 - Re w) + B Im w` with `w = l ^ m / ζ`, `|l| = |ζ| = 1`
and `0 < |B| < 7 A` (`tame`, `IsCriticalClass 7`). Then `D(m, m) < 0` for some `m` in each interval
`[τ v, 2 ^ τ (v + 80)]` that starts at `2 ^ 2 ^ τ (t + 145)` or later, where `τ t` bounds the
degrees and heights of the data. The shifts `145` and `80` count algebraic operations generously. -/
theorem exists_dominantPart_neg_of_isTameClass (tame : IsTameClass (z ·) Q)
    (late : 2 ^ 2 ^ τ (t + 145) ≤ τ v) :
    ∃ m : ℕ, τ v ≤ m ∧ m ≤ 2 ^ τ (v + 80) ∧ dominantPart (z ·) Q m m < 0 := by
  -- Unless the class oscillates, `D(x, m) = A x + C - Re ω` with `ω = -2 Qⱼ(x) zⱼ ^ m`. We find
  -- `m ≤ x` in the window for which `ω` is long and nearly a positive real, so that
  -- `D(m, m) ≤ D(x, m) < 0`.
  have hv : 2 ^ τ (t + 145) ≤ τ v := Nat.lt_two_pow_self.le.trans late
  by_cases oscillating : IsOscillatingClass (z ·) Q
  · exact h.exists_dominantPart_neg_of_isOscillatingClass oscillating (hv.trans' (by small))
  -- The remaining cases in the definition of a tame class are those with few roots.
  obtain ⟨count_le, not_critical⟩ :
      dominantCount (z ·) Q ≤ 7 ∧ (dominantCount (z ·) Q = 6 → ¬IsCriticalClass 7 (z ·) Q) := by
    grind [IsTameClass]
  obtain ⟨count_eq, degree_eq, i, j, degree_j, pos, infinite, eq⟩ :=
    h.exists_dominantPart_eq not_stable oscillating count_le
  set A := ((Q i).coeff 1).re
  set C := ((Q i).coeff 0).re
  -- At the end `x` of a long window, some power `zⱼ ^ m` puts `ω` into a narrow sector.
  have high : t + 145 < v := τ.strictMono.lt_iff_lt.1 (Nat.lt_two_pow_self.trans_le hv)
  obtain ⟨x, x_le, turn⟩ : ∃ x : ℕ, x ≤ 2 ^ τ (v + 44) ∧
      ∀ w : ℂ, ∃ m ≤ x, τ v ≤ m ∧ (x + τ v) * |(w * z j ^ m).im| ≤ 7 * (w * z j ^ m).re :=
    exists_mul_abs_im_le_re_of_not_isOfFinOrder (by small [h.root_mem j]) infinite
  obtain ⟨m, m_le : m ≤ x, le_m : τ v ≤ m, sector⟩ := turn (-(2 * (Q j).eval ↑(x : ℝ)))
  set ω := -(2 * (Q j).eval ↑(x : ℝ)) * z j ^ m with hω
  refine ⟨m, le_m, by grw [m_le, x_le, τ.mono (by omega : v + 44 ≤ v + 80)], ?_⟩
  -- As the class is not critical, the next `ψ` is not negative at arbitrarily large points.
  let ψ (y : ℝ) := ‖2 * (Q j).eval ↑y‖ ^ 2 - (A * y + C) ^ 2 - (7 * A) ^ 2
  have often : ∃ᶠ y in .atTop, 0 ≤ ψ y := by
    by_contra! neg
    exact not_critical count_eq <| isCriticalClass_of_sq_sub_sq_lt j.pos pos degree_j eq
      (neg.mono fun _ => sub_neg.1) not_stable
  -- Each `ψ y` is built from `|Qⱼ(y)|`, `A`, `C` and `y` by a few sums and products. So it is a
  -- root of a small polynomial over `ℤ[y]`, and `ψ` does not change its sign at late points.
  have re_mem (k) : (((Q i).coeff k).re : ℂ) ∈ smallPolyRoots (τ (t + 20)) ∅ :=
    re_mem_smallPolyRoots (by simp) (h.coeff_mem i k)
  have ψ_mem (y : ℝ) : (ψ y : ℂ) ∈ smallPolyRoots (τ (t + 140)) {(y : ℂ)} := by
    have eval_mem : (Q j).eval ↑y ∈ smallPolyRoots (τ (t + 35)) {(y : ℂ)} :=
      h.eval_mem_roots j rfl (by simp)
    push_cast [ψ, A, C, norm_mul, Complex.norm_ofNat]
    small [norm_mem_smallPolyRoots (by simp) eval_mem]
  -- At `x` this says that `ω` is long.
  have long : (7 * A) ^ 2 ≤ ‖ω‖ ^ 2 - (A * x + C) ^ 2 := by
    simpa [ψ, hω] using nonneg_of_frequently_nonneg (x := x)
      (mod_cast late.trans (le_m.trans m_le)) (by fun_prop) ψ_mem often
  -- The window starts beyond `C / A`, by Cauchy's bound. So `Re ω` exceeds `A x + C`.
  have offset : C / A < τ v :=
    calc C / A ≤ ‖(C / A : ℂ)‖ := mod_cast le_abs_self _
      _ < 2 ^ τ (t + 145) :=
          norm_lt_two_pow_of_mem_smallPolyRoots (div_mem_smallPolyRoots (re_mem 0) (re_mem 1))
      _ ≤ τ v := mod_cast hv
  have lt_re : A * x + C < ω.re := lt_re_of_mul_abs_im_le (by positivity) sector
    (by linarith [(div_lt_iff₀ pos).1 offset]) long
  -- The dominant part is linear in the variable, and its slope is the leading term.
  have slope_nonneg : 0 ≤ dominantLead (z ·) Q m := not_lt.1 fun neg => oscillating ⟨_, neg⟩
  calc dominantPart (z ·) Q m m ≤ dominantPart (z ·) Q x m := by
        simpa [dominantPart_eq, degree_eq] using
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 m_le) slope_nonneg
    _ = A * x + C - ω.re := by rw [eq, hω, neg_mul, Complex.neg_re, sub_neg_eq_add]
    _ < 0 := sub_neg.2 lt_re

end IsSmallPowerSum

end Recurrence

import Theorems.Bridge.RationalApproximation
import New.Corollaries.Subspace.RothRidout

/-!
# The theorems of Roth and Ridout

For each `ε > 0`, only finitely many rationals `q` lie within `1 / q.den ^ (2 + ε)` of a given
irrational real algebraic number. The theorem is stated as a finiteness statement (`roth`), as a
lower bound, with Mathlib's `LiouvilleWith`, and with an explicit bound for the denominators of the
exceptions (`roth_effective`). Ridout's theorem adds `p`-adic factors (`ridout`,
`ridout_effective`).
-/

open Filter Polynomial Topology

namespace Theorems

/-- **Roth's theorem** (1955). For an irrational real algebraic number `α` and `ε > 0`, finitely
many rationals `q` have `|α - q| < 1 / q.den ^ (2 + ε)`. -/
theorem roth {α : ℝ} (algebraic : IsAlgebraic ℚ α) (irrational : Irrational α) {ε : ℝ}
    (hε : 0 < ε) : {q : ℚ | |α - q| < 1 / (q.den : ℝ) ^ (2 + ε)}.Finite := by
  -- A solution lies within one of `α`, and its denominator is below the effective threshold.
  obtain ⟨f, two_le, irreducible, root⟩ :=
    Bridge.exists_irreducible_of_irrational algebraic irrational
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, bound⟩ : ∃ B : ℝ, ∀ q : ℚ, B ≤ Real.log q.den →
      1 / (q.den : ℝ) ^ (2 + 1 / (n + 1) : ℝ) < |α - q| :=
    ⟨_, fun q ↦ Subspace.effective_roth two_le n irreducible root le_rfl⟩
  refine (Bridge.finite_log_den_le_and_abs_sub_le_one α B).subset ?_
  intro q (close : |α - q| < 1 / (q.den : ℝ) ^ (2 + ε))
  have one_le : (1 : ℝ) ≤ q.den := mod_cast q.den_pos
  refine ⟨le_of_not_ge fun large ↦ (bound q large).not_ge ?_, ?_⟩
  · grw [close, hn]
  · grw [close, ← Real.one_le_rpow one_le (by positivity), div_one]

/-- **Roth's theorem, as a lower bound.** For an irrational real algebraic number `α` and `ε > 0`
there is `c > 0` with `|α - q| > c / q.den ^ (2 + ε)` for all rationals `q`. -/
theorem roth_lower_bound {α : ℝ} (algebraic : IsAlgebraic ℚ α) (irrational : Irrational α) {ε : ℝ}
    (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, c / (q.den : ℝ) ^ (2 + ε) < |α - q| := by
  -- A small `c < 1` also serves for the finitely many exceptions in `roth`.
  have small (q : ℚ) : ∀ᶠ c in 𝓝 0, c < |α - q| * (q.den : ℝ) ^ (2 + ε) := by
    have ne : α - q ≠ 0 := sub_ne_zero.2 (irrational.ne_rat q)
    exact eventually_lt_nhds (by positivity)
  have exceptions := (roth algebraic irrational hε).eventually_all.2 fun q _ ↦ small q
  obtain ⟨c, pos, lt_one, hc⟩ := ((eventually_lt_nhds one_pos).and exceptions).exists_gt
  refine ⟨c, pos, fun q ↦ ?_⟩
  rcases lt_or_ge |α - q| (1 / (q.den : ℝ) ^ (2 + ε)) with close | far
  · exact (div_lt_iff₀ (by positivity)).2 (hc q close)
  · grw [← far]
    gcongr

/-- **Roth's theorem in Mathlib's terms.** A real algebraic number is not a Liouville number with
any exponent `p > 2`: its irrationality exponent is at most two. -/
theorem not_liouvilleWith_of_isAlgebraic {α : ℝ} (algebraic : IsAlgebraic ℚ α) {p : ℝ}
    (hp : 2 < p) : ¬LiouvilleWith p α := by
  -- With `p = 2 + 2ε`, an error below `C / n ^ p` contradicts the lower bound if `C / n ^ ε < c`.
  intro liouville
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, p = ε + (2 + ε) := ⟨(p - 2) / 2, by linarith, by ring⟩
  obtain ⟨c, pos, lower⟩ := roth_lower_bound algebraic (liouville.irrational (by linarith)) hε
  obtain ⟨C, frequently⟩ := liouville
  have unbounded : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have small : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) ^ ε < c :=
    (unbounded.const_div_atTop C).eventually_lt_const pos
  obtain ⟨n, ⟨m, -, close⟩, lt_c, n_pos⟩ :=
    (frequently.and_eventually (small.and (eventually_gt_atTop 0))).exists
  have den_le : (m / n : ℚ).den ≤ n := by
    apply Nat.le_of_dvd n_pos
    simpa [Rat.divInt_eq_div, Int.natCast_dvd_natCast] using Rat.den_dvd m n
  refine (lower (m / n)).not_ge ?_
  calc |α - (m / n : ℚ)| ≤ C / (n : ℝ) ^ (ε + (2 + ε)) := by simpa using close.le
    _ = C / (n : ℝ) ^ ε / (n : ℝ) ^ (2 + ε) := by rw [Real.rpow_add (by positivity), div_div]
    _ ≤ c / ((m / n : ℚ).den : ℝ) ^ (2 + ε) := by gcongr

/-- **Roth's theorem with an explicit threshold.** Let `α` be a real root of an integer polynomial
`f` of degree `d ≥ 2` that is irreducible over `ℚ`, let `L` be the sum of the absolute values of the
coefficients of `f`, and `ε = 1 / (t + 1)`. If `log y ≥ C (1 + log L)`, where
`C = 2 ^ (9 · 2 ^ 64 (t + 1) ^ 4 (⌊log₂ (d (t + 1))⌋ + 2) ^ 3)` depends on `d` and `t` only, then
every rational `q` of denominator at most `y` has `|α - q| > 1 / y ^ (2 + ε)`. The case
`y = q.den` bounds the denominators of the exceptions in `roth`, which Roth's proof does not do. -/
theorem roth_effective {f : ℤ[X]} {d : ℕ} (degree : f.natDegree = d) (two_le : 2 ≤ d)
    (irreducible : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (root : aeval α f = 0)
    (t : ℕ) {y : ℝ}
    (large : 2 ^ (9 * 2 ^ 64 * (t + 1) ^ 4 * (Nat.log 2 (d * (t + 1)) + 2) ^ 3) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y)
    {q : ℚ} (den_le : q.den ≤ y) :
    1 / y ^ (2 + 1 / (t + 1) : ℝ) < |α - q| := by
  subst degree
  refine Subspace.effective_roth two_le t irreducible root den_le ?_
  rwa [Subspace.rothThreshold, Nat.cast_pow, Nat.cast_ofNat]

/-- **Ridout's theorem** (1957). For an irrational real algebraic number `α`, a finite set `S` of
primes and `ε > 0`, finitely many rationals `q` have
`|α - q| ∏_{p ∈ S} |q.num|_p |q.den|_p < 1 / H ^ (2 + ε)`, where `H = max |q.num| q.den` is the
height of `q`. (With `q.den` in place of `H`, the integers `± p ^ k`, for a prime `p ∈ S`, would
be infinitely many exceptions.) The case of a rational `α ≠ 0` and approximation to `p`-adic
algebraic numbers (1958) are not stated. -/
theorem ridout {α : ℝ} (algebraic : IsAlgebraic ℚ α) (irrational : Irrational α) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    {q : ℚ | |α - q| * (∏ p ∈ S, padicNorm p q.num * padicNorm p q.den : ℚ) <
      1 / max |(q.num : ℝ)| q.den ^ (2 + ε)}.Finite := by
  -- A nonzero solution has a bounded denominator by the effective theorem. It lies within one of
  -- `α`, because the `p`-adic factor `P` is at least `1 / H ^ 2`, where `H` is the height.
  obtain ⟨f, two_le, irreducible, root⟩ :=
    Bridge.exists_irreducible_of_irrational algebraic irrational
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, bound⟩ : ∃ B : ℝ, ∀ q : ℚ, q ≠ 0 → B ≤ Real.log q.den →
      1 / (q.den : ℝ) ^ (2 + 1 / (n + 1) : ℝ) <
        |α - q| * (∏ p ∈ S, padicNorm p q.num * padicNorm p q.den : ℚ) :=
    ⟨_, fun q hq ↦ Subspace.effective_ridout two_le n irreducible root prime hq le_rfl⟩
  refine ((Bridge.finite_log_den_le_and_abs_sub_le_one α B).insert 0).subset fun q close ↦ ?_
  refine or_iff_not_imp_left.2 fun ne_zero ↦ ?_
  set H : ℝ := max |(q.num : ℝ)| q.den
  set P := ((∏ p ∈ S, padicNorm p q.num * padicNorm p q.den : ℚ) : ℝ)
  replace close : |α - q| * P < 1 / H ^ (2 + ε) := close
  have one_le_den : (1 : ℝ) ≤ q.den := mod_cast q.den_pos
  have den_le : q.den ≤ H := le_max_right ..
  have one_le_H : 1 ≤ H := one_le_den.trans den_le
  constructor
  · refine le_of_not_ge fun large ↦ (bound q ne_zero large).not_ge ?_
    grw [close, hn, den_le]
  · have factor : 1 ≤ H ^ 2 * P := by
      simpa [H, P] using (Rat.cast_le (K := ℝ)).2
        (Bridge.one_le_height_sq_mul_prod_padicNorm prime ne_zero)
    calc |α - q| ≤ |α - q| * (H ^ 2 * P) := le_mul_of_one_le_right (abs_nonneg _) factor
      _ = H ^ (2 : ℝ) * (|α - q| * P) := by rw [Real.rpow_two, mul_left_comm]
      _ ≤ H ^ (2 + ε) * (1 / H ^ (2 + ε)) := by
        grw [close]
        gcongr
        linarith
      _ = 1 := mul_one_div_cancel (by positivity)

/-- **Ridout's theorem with an explicit threshold.** Let `α`, `f`, `d`, `L`, `ε = 1 / (t + 1)` and
the constant `C` be as in `roth_effective`, and let `S` be a finite set of primes. If
`log y ≥ C (1 + log L + ∑_{p ∈ S} log p)`, then every rational `q ≠ 0` of denominator at most `y`
has `|α - q| ∏_{p ∈ S} |q.num|_p |q.den|_p > 1 / y ^ (2 + ε)`. The constant `C` does not depend on
`S`. The case `y = max |q.num| q.den` bounds the heights of the exceptions in `ridout`. -/
theorem ridout_effective {f : ℤ[X]} {d : ℕ} (degree : f.natDegree = d) (two_le : 2 ≤ d)
    (irreducible : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (root : aeval α f = 0)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) (t : ℕ) {y : ℝ}
    (large : 2 ^ (9 * 2 ^ 64 * (t + 1) ^ 4 * (Nat.log 2 (d * (t + 1)) + 2) ^ 3) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|) + ∑ p ∈ S, Real.log p) ≤ Real.log y)
    {q : ℚ} (hq : q ≠ 0) (den_le : q.den ≤ y) :
    1 / y ^ (2 + 1 / (t + 1) : ℝ) <
      |α - q| * (∏ p ∈ S, padicNorm p q.num * padicNorm p q.den : ℚ) := by
  subst degree
  refine Subspace.effective_ridout two_le t irreducible root prime hq den_le ?_
  rwa [Subspace.rothThreshold, Nat.cast_pow, Nat.cast_ofNat]

end Theorems

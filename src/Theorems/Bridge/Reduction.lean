import Theorems.Bridge.CubeSubSquare

/-!
# Good reduction of elliptic curves over `ℚ`

Mathlib defines minimal Weierstrass equations and good reduction over a discrete valuation ring.
This file draws a consequence over `ℤ` from the rings `ℤ_[p]`. The invariants `c₄`, `c₆` of an
elliptic curve scale to integers `x`, `y` such that `x ^ 3 - y ^ 2` is prime to every `p ≥ 5` of
good reduction (`exists_scaling_dvd_of_hasGoodReduction`), as is used for Shafarevich's theorem.
-/

open WeierstrassCurve

namespace Theorems.Bridge

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- A curve with good reduction has, after scaling by some `w`, integral invariants `c₄` and `c₆`
such that `c₄ ^ 3 - c₆ ^ 2` is `1728` times a unit. -/
theorem exists_scaling_of_hasGoodReduction {E : WeierstrassCurve K}
    (good : (E.minimal R).HasGoodReduction R) :
    ∃ (w : K) (a b : R) (d : Rˣ), E.c₄ = w ^ 4 * algebraMap R K a ∧
      E.c₆ = w ^ 6 * algebraMap R K b ∧ 1728 * d = a ^ 3 - b ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : VariableChange K, E.minimal R = u • E := ⟨_, rfl⟩
  set W := (E.minimal R).integralModel R
  have unit : IsUnit W.Δ := by
    have elliptic := (hasGoodReduction_iff_isElliptic_reduction R).1 good
    simpa [reduction] using elliptic.isUnit
  refine ⟨u.u, W.c₄, W.c₆, unit.unit, ?_, ?_, W.c_relation⟩
  · simp [W, integralModel_c₄_eq, hu, variableChange_c₄]
  · simp [W, integralModel_c₆_eq, hu, variableChange_c₆]

end DiscreteValuationRing

open IsLocalization nonZeroDivisors in
/-- A pair `(a, b)` of rationals with `a ^ 3 ≠ b ^ 2` is `(u ^ 4 x, u ^ 6 y)` for integers `x`, `y`
such that no twelfth power of a prime divides both `x ^ 3` and `y ^ 2`. -/
theorem exists_rat_eq_pow_mul_forall_not_dvd_gcd {a b : ℚ} (hab : a ^ 3 ≠ b ^ 2) :
    ∃ (u : ℚ) (x y : ℤ), u ≠ 0 ∧ a = u ^ 4 * x ∧ b = u ^ 6 * y ∧
      ∀ p : ℕ, p.Prime → ¬ p ^ 12 ∣ (x ^ 3).gcd (y ^ 2) := by
  -- Scale by a common denominator `n`, and apply the result for integers.
  obtain ⟨⟨n, hn⟩, ⟨a', ha⟩, b', hb⟩ : ∃ n : ℤ⁰, IsInteger ℤ (n • a) ∧ IsInteger ℤ (n • b) := by
    simpa using exist_integer_multiples_of_finset ℤ⁰ {a, b}
  have hn : (n : ℚ) ≠ 0 := mod_cast nonZeroDivisors.ne_zero hn
  simp only [eq_intCast, Submonoid.mk_smul, zsmul_eq_mul] at ha hb
  obtain ⟨v, x, y, hv, hx, hy, not_dvd⟩ :=
    exists_eq_pow_mul_forall_not_dvd_gcd (a := n ^ 3 * a') (b := n ^ 5 * b') (by qify; grind)
  qify at hx hy
  exact ⟨v / n, x, y, by positivity, by grind, by grind, not_dvd⟩

/-- The invariants `(c₄, c₆)` of an elliptic curve over `ℚ` are `(u ^ 4 x, u ^ 6 y)` for integers
`x`, `y` such that every prime of good reduction that divides `x ^ 3 - y ^ 2` divides `1728`. -/
theorem exists_scaling_dvd_of_hasGoodReduction (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (u : ℚ) (x y : ℤ), u ≠ 0 ∧ E.c₄ = u ^ 4 * x ∧ E.c₆ = u ^ 6 * y ∧
      ∀ (p : ℕ) [Fact p.Prime], ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] →
        (p : ℤ) ∣ x ^ 3 - y ^ 2 → p ∣ 1728 := by
  -- Take `x`, `y` such that no `p ^ 12` divides both `x ^ 3` and `y ^ 2`. At a prime of good
  -- reduction `x = t ^ 4 a`, `y = t ^ 6 b` and `x ^ 3 - y ^ 2 = 1728 t ^ 12 d` with `a`, `b`
  -- integral and `d` a unit. If `p` divides the last number but not `1728`, then `p` divides `t`.
  obtain ⟨u, x, y, hu, c₄_eq, c₆_eq, not_dvd⟩ := exists_rat_eq_pow_mul_forall_not_dvd_gcd
    (show E.c₄ ^ 3 ≠ E.c₆ ^ 2 by grind [E.c_relation, E.isUnit_Δ.ne_zero])
  refine ⟨u, x, y, hu, c₄_eq, c₆_eq, fun p hp good dvd_sub ↦ by_contra fun not_dvd_1728 ↦ ?_⟩
  obtain ⟨w, a, b, d, ha, hb, hd⟩ := exists_scaling_of_hasGoodReduction good
  simp only [baseChange, map_c₄, map_c₆, eq_ratCast, PadicInt.algebraMap_apply, c₄_eq, c₆_eq]
    at ha hb
  push_cast at ha hb
  have hu : (u : ℚ_[p]) ≠ 0 := mod_cast hu
  set t : ℚ_[p] := w / u with ht
  have x_eq : (x : ℚ_[p]) = t ^ 4 * a := by grind
  have y_eq : (y : ℚ_[p]) = t ^ 6 * b := by grind
  have sub_eq : ((x ^ 3 - y ^ 2 : ℤ) : ℚ_[p]) = t ^ 12 * ((1728 : ℕ) * (d : ℤ_[p])) := by
    have d_eq : ((1728 : ℕ) * (d : ℤ_[p]) : ℚ_[p]) = a ^ 3 - b ^ 2 := congr(($hd : ℚ_[p]))
    rw [d_eq, Int.cast_sub, Int.cast_pow, Int.cast_pow, x_eq, y_eq]
    ring
  have norm_lt : ‖t‖ < 1 := by
    have lt := Padic.norm_intCast_lt_one_iff.2 dvd_sub
    have norm_eq : ‖((1728 : ℕ) : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 not_dvd_1728)
    rw [sub_eq, norm_mul, norm_mul, norm_eq, ← PadicInt.norm_def, PadicInt.norm_units] at lt
    simpa [pow_lt_one_iff_of_nonneg] using lt
  obtain ⟨s, hs⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨t, norm_lt.le⟩).1 norm_lt
  have t_eq : t = p * s := congr(($hs : ℚ_[p]))
  have dvd_x : (p : ℤ) ^ 12 ∣ x ^ 3 :=
    (PadicInt.pow_p_dvd_int_iff ..).1 ⟨s ^ 12 * a ^ 3, Subtype.ext (by simp [x_eq, t_eq]; ring)⟩
  have dvd_y : (p : ℤ) ^ 12 ∣ y ^ 2 :=
    (PadicInt.pow_p_dvd_int_iff ..).1 ⟨s ^ 12 * b ^ 2, Subtype.ext (by simp [y_eq, t_eq]; ring)⟩
  exact not_dvd p hp.out (Int.dvd_gcd (mod_cast dvd_x) (mod_cast dvd_y))

end Theorems.Bridge

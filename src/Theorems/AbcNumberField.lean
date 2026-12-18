import Definitions.NumberField.Radical
import Theorems.Bridge.AbcNumberField
import New.Vojta.Abc.SlopeOne
import New.Vojta.Abc.SlopeTwo

/-!
# The `abc` conjecture over number fields and the unit equation

Let `K` be a number field and `x ≠ 0, 1` an element of `K`. The height of `x` is bounded in terms of
the norms of the primes at which `x` reduces to `0`, `1` or `∞`. In the first two theorems the
height is Mathlib's `Height.logHeight₁`, relative to `K`, and `S` is any finite set of primes that
contains these. The four explicit forms are divided by the degree: they use the absolute height
`h = absLogHeight₁`, the logarithmic radical `rad = logRadical` and the root discriminant
`rootDiscr`, and `ε = 1 / (n + 1)`. With Northcott's theorem it follows that the `S`-unit equation
has finitely many solutions.
-/

open NumberField IsDedekindDomain Height Module Real
open scoped Nat

namespace Theorems

/-- **The `abc` conjecture over a number field** (Vojta, 1987; Elkies, 1991). Let `x ≠ 0, 1` lie in
`K`, and let `S` contain the finitely many primes at which `x` or `1 - x` is not a unit. The
logarithmic height of `x` relative to `K` is at most `1 + ε` times the sum of `log N v` over `v` in
`S`, up to a constant that depends only on `K` and `ε`. For nonzero `a + b = c` take `x = a / c`:
the primes are those at which `a`, `b`, `c` do not all have the same order, and the height of
`(a : b : c)` exceeds that of `x` by at most `[K : ℚ] log 2`. -/
theorem abc_numberField (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : K, x ≠ 0 → x ≠ 1 → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ S, v.valuation K x = 1 ∧ v.valuation K (1 - x) = 1) →
      logHeight₁ x ≤ (1 + ε) * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal) + C := by
  -- For a fixed field the discriminant is part of the constant.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨_, fun x hx₀ hx₁ S hS ↦ by
    simpa only [mul_add, add_assoc] using Bridge.logHeight₁_le_sum hn.le hx₀ hx₁ hS⟩

/-- **The `abc` conjecture over number fields of bounded degree** (Vojta, 1987, 1998). Let
`x ≠ 0, 1` lie in a field `K` of degree at most `d`, and let `S` contain the primes at which `x` or
`1 - x` is not a unit. The logarithmic height of `x` relative to `K` is at most `1 + ε` times the
sum of `log |discr K|` and the `log N v` for `v` in `S`, up to a constant that depends only on `ε`
and `d`. The form of Granville and Stark, with a constant linear in `d`, is not claimed. -/
theorem abc_numberField_of_finrank_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
      ∀ x : K, x ≠ 0 → x ≠ 1 → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∉ S, v.valuation K x = 1 ∧ v.valuation K (1 - x) = 1) →
        logHeight₁ x ≤
          (1 + ε) * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal) + log |(discr K : ℝ)|) + C := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨d * 2 ^ 2 ^ ((d + 3)! ^ 160 * (n + 2) ^ 2), fun K _ _ hd x hx₀ hx₁ S hS ↦
    (Bridge.logHeight₁_le_sum hn.le hx₀ hx₁ hS).trans ?_⟩
  gcongr
  exact one_le_two

/-- **The `abc` conjecture in a fixed degree, with an explicit constant.** For `x ≠ 0, 1` in a
number field `K` of degree `d` and discriminant `D`, and `ε = 1 / (n + 1)`,
`h(x) ≤ (1 + ε) (rad(x) + log |D| / d) + 2 ^ 2 ^ ((d + 3)! ^ 160 (n + 2) ^ 2)`. Here `h` is the
absolute logarithmic height and `rad(x)` is `logRadical x`: the logarithm of the radical, divided by
`d`. The next three theorems use `h` and `rad` in the same sense. -/
theorem abc_numberField_explicit (n : ℕ) {K : Type} [Field K] [NumberField K] {x : K}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (n + 1)) * (logRadical x + log (rootDiscr K)) +
      2 ^ 2 ^ ((finrank ℚ K + 3)! ^ 160 * (n + 2) ^ 2) :=
  Bridge.absLogHeight₁_le n hx₀ hx₁

/-- **The `abc` inequality relative to a subfield.** Let `K / k` be number fields,
`ε = 1 / (n + 1)` and `E = 2 ^ (([K : k] + 3)! ^ 160 (n + 2) ^ 2)`. Write `δ` for the logarithm of
the root discriminant. For `x ≠ 0, 1` in `K`,
`h(x) ≤ (1 + ε) (rad(x) + δ(K)) + 2 ^ E * ((1 + log [k : ℚ]) ^ E + δ(k))`. So for a bounded relative
degree the error is linear in `δ(k)` and polynomial in `log [k : ℚ]`. The case `k = ℚ` is
`Theorems.abc_numberField_explicit`. -/
theorem abc_numberField_relative (n : ℕ) (k : Type) {K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {x : K} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    let E : ℕ := 2 ^ ((finrank k K + 3)! ^ 160 * (n + 2) ^ 2)
    absLogHeight₁ x ≤ (1 + 1 / (n + 1)) * (logRadical x + log (rootDiscr K)) +
      2 ^ E * ((1 + log (finrank ℚ k)) ^ E + log (rootDiscr k)) :=
  Abc.absLogHeight₁_le_relative n k hx₀ hx₁

/-- **The `abc` inequality, uniform in the degree.** For `x ≠ 0, 1` in a number field `K` of degree
`d` and discriminant `D`, and `ε = 1 / (n + 1)`,
`h(x) ≤ (1 + ε) rad(x) + A log |D| / d + C (1 + log d) ^ E`, where `A = 2 ^ (18 n + 40)`,
`C = 2 ^ 2 ^ (12 n + 89)` and `E = 2 ^ (6 n + 31)` depend on `ε` alone. The uniform conjecture of
Granville and Stark, with `A = 1 + ε` and `E = 0`, is not claimed. -/
theorem abc_numberField_all_degrees (n : ℕ) {K : Type} [Field K] [NumberField K] {x : K}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (n + 1)) * logRadical x + 2 ^ (18 * n + 40) * log (rootDiscr K) +
      2 ^ 2 ^ (12 * n + 89) * (1 + log (finrank ℚ K)) ^ 2 ^ (6 * n + 31) :=
  Abc.abc_inequality_slope_one n hx₀ hx₁

/-- **The `abc` inequality with exponent `2 + ε`, uniform in the degree.** For `x ≠ 0, 1` in a
number field `K` of degree `d` and discriminant `D`, and `ε = 1 / (n + 1)`,
`h(x) ≤ (2 + ε) (rad(x) + log |D| / d) + C (1 + log d) ^ E`, where `C = 2 ^ ((4096 / ε) ^ 9)` and
`E = 2 ^ 22`. Against `Theorems.abc_numberField_all_degrees`, the coefficient of the radical is
larger and that of the discriminant is much smaller. -/
theorem abc_numberField_all_degrees_two (n : ℕ) {K : Type} [Field K] [NumberField K] {x : K}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (2 + 1 / (n + 1)) * (logRadical x + log (rootDiscr K)) +
      2 ^ (4096 * (n + 1)) ^ 9 * (1 + log (finrank ℚ K)) ^ 2 ^ 22 :=
  Abc.abc_inequality_slope_two n hx₀ hx₁

/-- **The `S`-unit equation** (Siegel, Mahler, Lang). For a finite set `S` of primes and nonzero
`a`, `b`, the equation `a x + b y = 1` has finitely many solutions in `S`-units. -/
theorem unit_equation_finite {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    {(x, y) : Kˣ × Kˣ | x ∈ S.unit K ∧ y ∈ S.unit K ∧ a * x + b * y = 1}.Finite := by
  -- Enlarge `S` to a set `T` outside which `a` and `b` are units. For a solution, `a x` and
  -- `1 - a x = b y` are `T`-units, so `abc` bounds the height of `a x`. By Northcott's theorem
  -- there are finitely many such `a x`, and each determines `(x, y)`.
  have finite_a := HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) ha
  have finite_b := HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) hb
  obtain ⟨T, hT⟩ := (hS.union (finite_a.union finite_b)).exists_finset
  obtain ⟨C, hC⟩ := abc_numberField K one_pos
  have northcott := finite_setOfPred_logHeight₁_le K
    ((1 + 1) * ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) + C)
  refine .of_injOn (f := fun p ↦ a * p.1) ?height_le ?injective northcott
  case height_le =>
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    have one_sub : 1 - a * x = b * y := by linear_combination -hxy
    have ne_one : a * x ≠ 1 := fun h ↦ by simp [h, hb] at hxy
    refine hC (a * x) (by simp [ha]) ne_one T fun v hv ↦ ?_
    obtain ⟨hvS, hva, hvb⟩ : v ∉ S ∧ v.valuation K a = 1 ∧ v.valuation K b = 1 := by
      simpa [hT] using hv
    simp [one_sub, hva, hvb, hx v hvS, hy v hvS]
  case injective =>
    rintro ⟨x, y⟩ ⟨-, -, hxy⟩ ⟨x', y'⟩ ⟨-, -, hxy'⟩ (h : a * x = a * x')
    have h' : b * y = b * y' := by linear_combination hxy - hxy' - h
    exact Prod.ext (Units.ext (mul_left_cancel₀ ha h)) (Units.ext (mul_left_cancel₀ hb h'))

end Theorems

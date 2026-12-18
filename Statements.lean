import Mathlib
import Definitions.AbelianVariety.Basic
import Definitions.AbelianVariety.CanonicalHeight
import Definitions.AbelianVariety.ClosedEmbedding
import Definitions.AbelianVariety.FaltingsHeight
import Definitions.AbelianVariety.GroupWithLogForms
import Definitions.AbelianVariety.SemiabelianReduction
import Definitions.Curve.Arakelov
import Definitions.Curve.Basic
import Definitions.Curve.DiscHeight
import Definitions.Curve.Family
import Definitions.Curve.FormValue
import Definitions.Curve.Nodal
import Definitions.Curve.Pair
import Definitions.Curve.PlaneModel
import Definitions.Curve.Pluriform
import Definitions.EllipticCurve.GaloisAction
import Definitions.EllipticCurve.Invariants
import Definitions.NumberField.ArtinLFunction
import Definitions.NumberField.CMNumbers
import Definitions.NumberField.Place
import Definitions.NumberField.Radical
import Definitions.NumberField.Subfield
import Definitions.Recurrence
import Definitions.Shimura.LieLattice
import Definitions.Shimura.Mixed
import Definitions.Shimura.Model
import Definitions.Shimura.OptimalSubvariety
import Definitions.Shimura.Pure
import Definitions.Size.Coefficients
import Definitions.Size.Polynomial
import Definitions.Size.PolynomialCode
import Definitions.Size.Tower
import Definitions.Size.Variety
import Definitions.Variety.Affine
import Definitions.Variety.DisjointCompositum
import Definitions.Variety.GeneralType
import Definitions.Variety.GenericPoint
import Definitions.Variety.Hyperbolic
import Definitions.Variety.Hypersurface
import Definitions.Variety.LogGeneralType
import Definitions.Variety.Presentation
import Definitions.Variety.Projective
import Definitions.Variety.RationalFunction
import Definitions.Variety.SmoothProjective
import Definitions.Variety.SmoothProper
import Definitions.Variety.WeilFunction

/-!
# The statements of `src/Theorems`, on Mathlib and `src/Definitions` alone

In `src/Theorems` the names and instances of the whole project are in scope. Here each theorem is
stated again, in the same words, in a file that imports only Mathlib and `src/Definitions`.
`Check.lean` proves each of these propositions by the theorem of the same name.
-/

set_option linter.unusedVariables false

section
/-! ### From `src/Theorems/Abc.lean` -/

open UniqueFactorizationMonoid

namespace Statements

/-- **The `abc` conjecture** (Masser and Oesterlé, 1985). For every `ε > 0` there is a constant `K`
such that `c ≤ K * rad (a b c) ^ (1 + ε)` for all coprime positive integers with `a + b = c`. -/
def abc : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

/-- **The `abc` conjecture with an explicit constant.** For coprime positive integers with
`a + b = c` and `ε = 1 / (n + 1)`, we have `c ≤ K * rad (a b c) ^ (1 + ε)` with
`K = exp (2 ^ 2 ^ (⌊23 n / 2⌋ + 84))`. The sharper explicit forms conjectured by Baker are not claimed. -/
def abc_explicit : Prop :=
  ∀ (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c),
    c ≤ Real.exp (2 ^ 2 ^ (23 * n / 2 + 84)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ)

/-- **The `abc` conjecture, as a finiteness statement.** For every `ε > 0` only finitely many
triples of coprime positive integers with `a + b = c` have `c > rad (a b c) ^ (1 + ε)`. -/
def abc_finite : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c}.Finite

/-- **The `abc` conjecture for integers.** For nonzero coprime integers with `a + b = c`, each of
`|a|`, `|b|`, `|c|` is at most `K * rad (a b c) ^ (1 + ε)`, where `K` depends only on `ε > 0`. -/
def abc_int : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
      (max |a| (max |b| |c|) : ℤ) ≤ K * (radical (a * b * c) : ℤ) ^ (1 + ε)

end Statements
end

section
/-! ### From `src/Theorems/AbcNumberField.lean` -/

open NumberField IsDedekindDomain Height Module Real
open scoped Nat

namespace Statements

/-- **The `abc` conjecture over a number field** (Vojta, 1987; Elkies, 1991). Let `x ≠ 0, 1` lie in
`K`, and let `S` contain the finitely many primes at which `x` or `1 - x` is not a unit. The
logarithmic height of `x` relative to `K` is at most `1 + ε` times the sum of `log N v` over `v` in
`S`, up to a constant that depends only on `K` and `ε`. For nonzero `a + b = c` take `x = a / c`:
the primes are those at which `a`, `b`, `c` do not all have the same order, and the height of
`(a : b : c)` exceeds that of `x` by at most `[K : ℚ] log 2`. -/
def abc_numberField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ x : K, x ≠ 0 → x ≠ 1 → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ S, v.valuation K x = 1 ∧ v.valuation K (1 - x) = 1) →
      logHeight₁ x ≤ (1 + ε) * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal) + C

/-- **The `abc` conjecture over number fields of bounded degree** (Vojta, 1987, 1998). Let
`x ≠ 0, 1` lie in a field `K` of degree at most `d`, and let `S` contain the primes at which `x` or
`1 - x` is not a unit. The logarithmic height of `x` relative to `K` is at most `1 + ε` times the
sum of `log |discr K|` and the `log N v` for `v` in `S`, up to a constant that depends only on `ε`
and `d`. The form of Granville and Stark, with a constant linear in `d`, is not claimed. -/
def abc_numberField_of_finrank_le : Prop :=
  ∀ (d : ℕ) {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
      ∀ x : K, x ≠ 0 → x ≠ 1 → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∉ S, v.valuation K x = 1 ∧ v.valuation K (1 - x) = 1) →
        logHeight₁ x ≤
          (1 + ε) * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal) + log |(discr K : ℝ)|) + C

/-- **The `abc` conjecture in a fixed degree, with an explicit constant.** For `x ≠ 0, 1` in a
number field `K` of degree `d` and discriminant `D`, and `ε = 1 / (n + 1)`,
`h(x) ≤ (1 + ε) (rad(x) + log |D| / d) + 2 ^ 2 ^ ((d + 3)! ^ 160 (n + 2) ^ 2)`. Here `h` is the
absolute logarithmic height and `rad(x)` is `logRadical x`: the logarithm of the radical, divided by
`d`. The next three theorems use `h` and `rad` in the same sense. -/
def abc_numberField_explicit : Prop :=
  ∀ (n : ℕ) {K : Type} [Field K] [NumberField K] {x : K}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1),
    absLogHeight₁ x ≤ (1 + 1 / (n + 1)) * (logRadical x + log (rootDiscr K)) +
      2 ^ 2 ^ ((finrank ℚ K + 3)! ^ 160 * (n + 2) ^ 2)

/-- **The `abc` inequality relative to a subfield.** Let `K / k` be number fields,
`ε = 1 / (n + 1)` and `E = 2 ^ (([K : k] + 3)! ^ 160 (n + 2) ^ 2)`. Write `δ` for the logarithm of
the root discriminant. For `x ≠ 0, 1` in `K`,
`h(x) ≤ (1 + ε) (rad(x) + δ(K)) + 2 ^ E * ((1 + log [k : ℚ]) ^ E + δ(k))`. So for a bounded relative
degree the error is linear in `δ(k)` and polynomial in `log [k : ℚ]`. The case `k = ℚ` is
`Theorems.abc_numberField_explicit`. -/
def abc_numberField_relative : Prop :=
  ∀ (n : ℕ) (k : Type) {K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {x : K} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1),
    let E : ℕ := 2 ^ ((finrank k K + 3)! ^ 160 * (n + 2) ^ 2)
    absLogHeight₁ x ≤ (1 + 1 / (n + 1)) * (logRadical x + log (rootDiscr K)) +
      2 ^ E * ((1 + log (finrank ℚ k)) ^ E + log (rootDiscr k))

/-- **The `abc` inequality, uniform in the degree.** For `x ≠ 0, 1` in a number field `K` of degree
`d` and discriminant `D`, and `ε = 1 / (n + 1)`,
`h(x) ≤ (1 + ε) rad(x) + A log |D| / d + C (1 + log d) ^ E`, where `A = 2 ^ (18 n + 40)`,
`C = 2 ^ 2 ^ (12 n + 82)` and `E = 2 ^ (6 n + 31)` depend on `ε` alone. The uniform conjecture of
Granville and Stark, with `A = 1 + ε` and `E = 0`, is not claimed. -/
def abc_numberField_all_degrees : Prop :=
  ∀ (n : ℕ) {K : Type} [Field K] [NumberField K] {x : K}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1),
    absLogHeight₁ x ≤ (1 + 1 / (n + 1)) * logRadical x + 2 ^ (18 * n + 40) * log (rootDiscr K) +
      2 ^ 2 ^ (12 * n + 82) * (1 + log (finrank ℚ K)) ^ 2 ^ (6 * n + 31)

/-- **The `abc` inequality with exponent `2 + ε`, uniform in the degree.** For `x ≠ 0, 1` in a
number field `K` of degree `d` and discriminant `D`, and `ε = 1 / (n + 1)`,
`h(x) ≤ (2 + ε) (rad(x) + log |D| / d) + C (1 + log d) ^ E`, where `C = 2 ^ ((4096 / ε) ^ 9)` and
`E = 2 ^ 22`. Against `Theorems.abc_numberField_all_degrees`, the coefficient of the radical is
larger and that of the discriminant is much smaller. -/
def abc_numberField_all_degrees_two : Prop :=
  ∀ (n : ℕ) {K : Type} [Field K] [NumberField K] {x : K}
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1),
    absLogHeight₁ x ≤ (2 + 1 / (n + 1)) * (logRadical x + log (rootDiscr K)) +
      2 ^ (4096 * (n + 1)) ^ 9 * (1 + log (finrank ℚ K)) ^ 2 ^ 22

/-- **The `S`-unit equation** (Siegel, Mahler, Lang). For a finite set `S` of primes and nonzero
`a`, `b`, the equation `a x + b y = 1` has finitely many solutions in `S`-units. -/
def unit_equation_finite : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0),
    {(x, y) : Kˣ × Kˣ | x ∈ S.unit K ∧ y ∈ S.unit K ∧ a * x + b * y = 1}.Finite

end Statements
end

section
/-! ### From `src/Theorems/AbcManyTerms.lean` -/

open NumberField IsDedekindDomain Height Module Real UniqueFactorizationMonoid

namespace Statements

/-- **An `abc` inequality for many terms.** Let `n ≥ 1` and `ε > 0`. There is a constant `K` such
that all integers `x₀, …, xₙ` without common factor, with sum zero and no vanishing proper subsum,
are at most `K * rad (x₀ ⋯ xₙ) ^ (n (n - 1) / 2 + ε)` in absolute value. The terms need not be
coprime in pairs. The conjecture of Browkin and Brzeziński (1994) has the exponent `2 n - 3 + ε` for
`n + 1` terms. The two exponents agree for three and four terms; from five terms on the conjectured
one is smaller and is not claimed. -/
def abc_many_terms : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ x : Fin (n + 1) → ℤ, Finset.univ.gcd x = 1 → ∑ i, x i = 0 →
      (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0) →
      ∀ i, |(x i : ℝ)| ≤ K * (radical (∏ j, x j) : ℤ) ^ (n.choose 2 + ε)

/-- **The `abc` inequality for many terms over a number field.** Let `x₀ + ⋯ + xₙ = 0` in `K`, with
`n ≥ 1` and no vanishing proper subsum. The absolute height of `(x₀ : ⋯ : xₙ)` is at most
`n (n - 1) / 2 + ε` times the sum of `log N v / [K : ℚ]` over the primes `v` at which two terms
differ in order, up to a constant that depends on `K`, `n` and `ε`. -/
def abc_many_terms_numberField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0) →
      logHeight x / finrank ℚ K ≤ (n.choose 2 + ε) * truncatedCount
        {v : HeightOneSpectrum (𝓞 K) | ∃ i j, v.valuation K (x i) ≠ v.valuation K (x j)} + C

/-- **The `abc` inequality for many terms, with an explicit error.** Let `n ≥ 1`,
`g ≥ (n + 5) ^ (n + 5)`, `ε = 1 / g` and `κ ≥ 2 ^ (2 ^ 160 g ^ 19)`. Let `x₀ + ⋯ + xₙ = 0` in a
number field `K` of degree `d`, with no vanishing proper subsum. Then `1 - ε` times the absolute
height of `(x₀ : ⋯ : xₙ)` is at most `n (n - 1) / 2 + ε` times the sum of `log N v / d` over the
primes `v` at which two terms differ in order, plus
`g * 2 ^ κ * ((1 + log d) ^ κ + log |discr K| / d)`. The last term is the logarithm of the root
discriminant `rootDiscr K`. Its coefficient is large, so the bound is not uniform in the field in
the sense of Vojta. -/
def abc_many_terms_explicit : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n g κ : ℕ} (hn : 1 ≤ n)
    (hg : (n + 5) ^ (n + 5) ≤ g) (hκ : 2 ^ (2 ^ 160 * g ^ 19) ≤ κ) {x : Fin (n + 1) → K}
    (sum_eq : ∑ i, x i = 0)
    (subsum_ne : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0),
    (1 - 1 / g) * (logHeight x / finrank ℚ K) ≤
      (n.choose 2 + 1 / g) * truncatedCount
          {v : HeightOneSpectrum (𝓞 K) | ∃ i j, v.valuation K (x i) ≠ v.valuation K (x j)} +
        g * 2 ^ κ * ((1 + log (finrank ℚ K)) ^ κ + log (rootDiscr K))

end Statements
end

section
/-! ### From `src/Theorems/Fermat.lean` -/


namespace Statements

/-- **The asymptotic Fermat theorem.** Fermat's last theorem holds for all sufficiently large
exponents. The theorem for all `n ≥ 3` (Mathlib's `FermatLastTheorem`) is not claimed. -/
def eventually_fermatLastTheoremFor : Prop :=
  ∀ᶠ n in Filter.atTop, FermatLastTheoremFor n

/-- **Fermat's last theorem for large exponents.** For `n > 2 ^ 2 ^ 84 + 6` the equation
`x ^ n + y ^ n = z ^ n` has no solution in positive integers. Wiles and Taylor–Wiles proved this for
all `n ≥ 3` in 1995; here it comes from `abc_explicit` with `ε = 1`. -/
def fermatLastTheoremFor_of_lt : Prop :=
  ∀ {n : ℕ} (hn : 2 ^ 2 ^ 84 + 6 < n),
    FermatLastTheoremFor n

/-- **The Fermat–Catalan conjecture.** There are finitely many triples `(x ^ p, y ^ q, z ^ r)` of
coprime positive integers with `x ^ p + y ^ q = z ^ r` and `1 / p + 1 / q + 1 / r < 1`. The
exponents vary. This was conjectured by Darmon and Granville (1995), who proved it for fixed
exponents. -/
def fermat_catalan : Prop :=
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ∃ x y z p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧ (1 / p + 1 / q + 1 / r : ℚ) < 1 ∧
        a = x ^ p ∧ b = y ^ q ∧ c = z ^ r}.Finite

/-- **The generalized Fermat equation.** For positive `A`, `B`, `C` there are finitely many triples
`(x ^ p, y ^ q, z ^ r)` with `A x ^ p + B y ^ q = C z ^ r`, where `x`, `y`, `z` are positive
integers without a common factor and `1 / p + 1 / q + 1 / r < 1`. The exponents vary; Darmon and
Granville (1995) proved this for fixed exponents. Over the integers, moving terms across the sign
turns any solution with nonzero terms into one of this form with `A`, `B`, `C` permuted. -/
def generalized_fermat : Prop :=
  ∀ {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C),
    {(a, b, c) : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      Nat.gcd x (Nat.gcd y z) = 1 ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ (1 / p + 1 / q + 1 / r : ℚ) < 1 ∧
      a = x ^ p ∧ b = y ^ q ∧ c = z ^ r ∧ A * a + B * b = C * c}.Finite

/-- **The Beal (Tijdeman–Zagier) conjecture has at most finitely many counterexamples.** There are
finitely many triples `(x ^ p, y ^ q, z ^ r)` of coprime positive integers with
`x ^ p + y ^ q = z ^ r` and `p, q, r ≥ 3`. The conjecture itself, that there is none, is not
proved. -/
def beal_finite : Prop :=
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ∃ x y z p q r : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ a = x ^ p ∧ b = y ^ q ∧ c = z ^ r}.Finite

end Statements
end

section
/-! ### From `src/Theorems/PerfectPowers.lean` -/

open UniqueFactorizationMonoid

namespace Statements

/-- **Pillai's conjecture.** For positive `A`, `B`, `C` the equation `A x ^ m - B y ^ n = C` has
finitely many solutions with `x, y, m, n > 1` and `(m, n) ≠ (2, 2)`. -/
def pillai : Prop :=
  ∀ {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C),
    {(x, y, m, n) : ℕ × ℕ × ℕ × ℕ | 1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      A * x ^ m = B * y ^ n + C}.Finite

/-- **Pillai's conjecture for perfect powers.** A positive integer `k` is a difference
`x ^ m - y ^ n` with `x, y, m, n > 1` in finitely many ways. The case `k = 1` is the finiteness in
Tijdeman's theorem (1976) on Catalan's equation; that `3 ^ 2 - 2 ^ 3` is the only solution
(Mihăilescu) is not proved here. -/
def pillai_perfect_powers : Prop :=
  ∀ {k : ℕ} (hk : 0 < k),
    {(x, y, m, n) : ℕ × ℕ × ℕ × ℕ | 1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧
      x ^ m = y ^ n + k}.Finite

/-- **The weak Hall conjecture.** For every `ε > 0` there is `c > 0` such that
`|x ^ 3 - y ^ 2| ≥ c |x| ^ (1 / 2 - ε)` for all integers with `x ^ 3 ≠ y ^ 2`. Hall's original form
(1971), without `ε`, is not proved. -/
def hall : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
      c * |(x : ℝ)| ^ (1 / 2 - ε) ≤ |(x ^ 3 - y ^ 2 : ℝ)|

/-- **Mordell's equation** `y ^ 2 = x ^ 3 + k` with `k ≠ 0` has finitely many integer solutions
(Mordell, 1920). -/
def mordell_equation_finite : Prop :=
  ∀ {k : ℤ} (hk : k ≠ 0),
    {(x, y) : ℤ × ℤ | y ^ 2 = x ^ 3 + k}.Finite

/-- **A consequence of Mahler's theorem on the powers of `3 / 2`** (1957). For all large `k`, the
quotient and the remainder of `3 ^ k` on division by `2 ^ k` have sum at most `2 ^ k`. In Waring's
problem this condition gives `g(k) = 2 ^ k + ⌊(3 / 2) ^ k⌋ - 2` for the least number `g(k)` of
`k`-th powers whose sums give every natural number; that formula is not proved here. This is not
Mahler's `3 / 2` problem on Z-numbers (1968). -/
def mahler_waring : Prop :=
  ∀ᶠ k : ℕ in Filter.atTop, (3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k : ℕ) ≤ 2 ^ k

end Statements
end

section
/-! ### From `src/Theorems/PrimeFactors.lean` -/

open UniqueFactorizationMonoid

namespace Statements

/-- **There are infinitely many non-Wieferich primes** to every base `a ≥ 2`: primes `p` not
dividing `a` with `a ^ (p - 1) ≢ 1` modulo `p ^ 2`. Silverman deduced this from `abc` in 1988, with
at least a constant times `log x` of them below `x`; no count is claimed here. -/
def infinite_non_wieferich : Prop :=
  ∀ {a : ℕ} (ha : 2 ≤ a),
    {p : ℕ | p.Prime ∧ ¬p ∣ a ∧ ¬a ^ (p - 1) ≡ 1 [MOD p ^ 2]}.Infinite

/-- **Consecutive powerful numbers.** A number is powerful if it is divisible by the square of each
of its prime factors. There are finitely many `n` such that `n`, `n + 1`, `n + 2` are powerful.
Erdős, Mollin and Walsh conjectured that there is none; that is not proved. -/
def powerful_triples_finite : Prop :=
  {n : ℕ | ∀ i ≤ 2, ∀ p : ℕ, p.Prime → p ∣ n + i → p ^ 2 ∣ n + i}.Finite

/-- **The Erdős–Woods conjecture.** There is a `k` such that a positive integer `x` is determined by
the sets of prime factors of `x, x + 1, …, x + k`. No value of `k` is given. It follows from
`erdos_woods_finite`, which says that `k = 2` tells apart all but finitely many pairs. -/
def erdos_woods : Prop :=
  ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y →
      (∀ i ≤ k, (x + i).primeFactors = (y + i).primeFactors) → x = y

/-- There are finitely many pairs `x ≠ y` of positive integers such that `x + i` and `y + i` have
the same prime factors for `i = 0, 1, 2`. Langevin deduced this from `abc`. -/
def erdos_woods_finite : Prop :=
  {(x, y) : ℕ × ℕ | 0 < x ∧ 0 < y ∧ x ≠ y ∧
      ∀ i ≤ 2, (x + i).primeFactors = (y + i).primeFactors}.Finite

/-- **Brocard's problem.** The equation `n! + 1 = m ^ 2` has finitely many solutions. Overholt
deduced this in 1993 from a weak form of Szpiro's conjecture, which follows from `abc`. That
`n = 4, 5, 7` are the only ones is not proved. -/
def brocard_finite : Prop :=
  {n : ℕ | IsSquare (n.factorial + 1)}.Finite

end Statements
end

section
/-! ### From `src/Theorems/FourTerm.lean` -/

open NumberField IsDedekindDomain Height Module Real

namespace Statements

/-- **Diagonal surfaces.** For `N = 7` or `N ≥ 9` and nonzero coefficients `c i`, the surface
`∑ c i * x i ^ N = 0` in projective three-space has finitely many rational points outside the lines
on which two terms cancel. This is the strong form of the Bombieri–Lang conjecture for these
surfaces. Nothing is claimed for `N = 5, 6, 8`, where the surface is also of general type. -/
def fermat_surface_finite : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {N : ℕ}
    (hN : N = 7 ∨ 9 ≤ N) {c : Fin 4 → K} (hc : ∀ i, c i ≠ 0),
    {P : Projectivization K (Fin 4 → K) | ∑ i, c i * P.rep i ^ N = 0 ∧
      ∀ i j, i ≠ j → c i * P.rep i ^ N + c j * P.rep j ^ N ≠ 0}.Finite

/-- **The height of a point on a diagonal surface.** Let `N = 7` or `N ≥ 9`, let the `c i` be
nonzero, and let `∑ c i * x i ^ N = 0` with no two terms summing to zero. Then
`N h(x) ≤ h(c⁻¹) + C (R + (1 + log d) ^ C + log |discr K| / d)` with `C = ack 7 11000`. Here `h` is
the absolute height, `c⁻¹` is the point `(c₀⁻¹ : ⋯ : c₃⁻¹)`, and `R` is the sum of the logarithms of
the norms of the primes at which two coefficients differ in order, divided by `d = [K : ℚ]`. -/
def fermat_surface_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {N : ℕ}
    (hN : N = 7 ∨ 9 ≤ N) {c x : Fin 4 → K} (hc : ∀ i, c i ≠ 0)
    (sum_eq : ∑ i, c i * x i ^ N = 0)
    (off_lines : ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0),
    N * (logHeight x / finrank ℚ K) ≤ logHeight c⁻¹ / finrank ℚ K + ack 7 11000 *
      (truncatedCount
          {v : HeightOneSpectrum (𝓞 K) | ∃ i j, v.valuation K (c i) ≠ v.valuation K (c j)} +
        (1 + log (finrank ℚ K)) ^ ack 7 11000 + log (rootDiscr K))

/-- **An inequality of `abc` type for four terms.** Let `u₀ + ⋯ + u₃ = 0` with no two terms summing
to zero, and let `N = 7` or `N ≥ 9`. Let `S` be a finite set of primes outside which `N` divides the
orders of all ratios `u i / u j` of nonzero terms. Then the absolute height of `u` is at most
`C (R + (1 + log d) ^ C + log |discr K| / d)` with `C = ack 7 11000`, where `R` is the sum over `S`
of the logarithms of the norms, divided by `d = [K : ℚ]`. The order of `y` at `v` is
`-WithZero.log (v.valuation K y)`, which is `0` for `y = 0`; so a ratio with a zero term imposes no
condition. -/
def four_term_height_le : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {N : ℕ}
    (hN : N = 7 ∨ 9 ≤ N) {u : Fin 4 → K} (sum_eq : ∑ i, u i = 0)
    (off_lines : ∀ i j, i ≠ j → u i + u j ≠ 0) {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (dvd_order : ∀ v ∉ S, ∀ i j, (N : ℤ) ∣ WithZero.log (v.valuation K (u i / u j))),
    logHeight u / finrank ℚ K ≤ ack 7 11000 *
      (truncatedCount S + (1 + log (finrank ℚ K)) ^ ack 7 11000 + log (rootDiscr K))

end Statements
end

section
/-! ### From `src/Theorems/SumProduct.lean` -/

open Finset Module Growth
open scoped Pointwise

namespace Statements

/-- **The Erdős–Szemerédi conjecture** (1983). For every `ε > 0` there is `c > 0` such that
`max #(A + A) #(A * A) ≥ c * #A ^ (2 - ε)` for all nonempty finite sets `A` of integers. -/
def erdos_szemeredi : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      c * (#A : ℝ) ^ (2 - ε) ≤ max #(A + A) #(A * A)

/-- **The Erdős–Szemerédi conjecture for `h` terms.** Let `h ≥ 1` and `ε > 0`. There is `c > 0`
such that, for every nonempty finite set `A` of integers, the set `h • A` of sums of `h` elements of
`A` or the set `A ^ h` of products of `h` elements has at least `c * #A ^ (h - ε)` elements. -/
def erdos_szemeredi_iterated : Prop :=
  ∀ {h : ℕ} (one_le : 1 ≤ h) {ε : ℝ} (hε : 0 < ε),
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      c * (#A : ℝ) ^ (h - ε) ≤ max #(h • A) #(A ^ h)

/-- **The Erdős–Szemerédi conjecture in number fields, with an explicit constant.** Let `h ≥ 1`,
`ε = 1 / (n + 1)`, and let `A` be a nonempty finite set in a number field of degree `d`. Then
`#A ^ (h - ε) ≤ C * max #(h • A) #(A ^ h)`, where `C` is a tower of nine twos with
`700 h ^ 2 (n + 1) + d + 1` on top. As `C` grows with the degree, nothing is claimed for
arbitrary sets of real or complex numbers. -/
def erdos_szemeredi_explicit : Prop :=
  ∀ {h : ℕ} (one_le : 1 ≤ h) (n : ℕ) {K : Type} [Field K]
    [NumberField K] [DecidableEq K] {A : Finset K} (hA : A.Nonempty),
    (#A : ℝ) ^ (h - 1 / (n + 1) : ℝ) ≤
      tower 9 (700 * h ^ 2 * (n + 1) + finrank ℚ K + 1) * max #(h • A) #(A ^ h)

/-- **The sum-product theorem for three sets.** Let `ε = 1 / (n + 1)`, and let `A`, `B`, `C` be
nonempty sets of at most `N` elements in a number field of degree `d`, with `0` in neither `A` nor
`C`. If `N` is at least a tower of nine twos with `700 (n + 1) + d` on top, then
`#(A + B) > #A * #B * N ^ (-ε)` or `#(A * C) > #A * #C * N ^ (-ε)`. The case `A = B = C`, `N = #A`
gives the conjecture of Erdős and Szemerédi, with constant `1`, for large sets of nonzero
numbers. -/
def erdos_szemeredi_three_sets : Prop :=
  ∀ (n : ℕ) {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {A B C : Finset K} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (zero_notMem_A : 0 ∉ A) (zero_notMem_C : 0 ∉ C) {N : ℕ}
    (card_A_le : #A ≤ N) (card_B_le : #B ≤ N) (card_C_le : #C ≤ N)
    (large : tower 9 (700 * (n + 1) + finrank ℚ K) ≤ N),
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1)) : ℝ) < #(A + B) ∨
      (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1)) : ℝ) < #(A * C)

end Statements
end

section
/-! ### From `src/Theorems/Szpiro.lean` -/

open UniqueFactorizationMonoid WeierstrassCurve NumberField Module Real

namespace Statements

/-- **Szpiro's conjecture** (early 1980s), in the generalized form with `c₄`. For a globally minimal
Weierstrass equation, `|Δ|` and `|c₄| ^ 3` are at most `C * N ^ (6 + ε)`, where `N` is the tame
conductor and `C` depends on `ε` only. Classically `N` divides the conductor and differs from it at
most at `2` and `3`. -/
def szpiro : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) →
      (max |W.Δ| (|W.c₄| ^ 3) : ℤ) ≤ C * (W.baseChange ℚ).tameConductor.absNorm ^ (6 + ε)

/-- **Szpiro's conjecture with an explicit constant**, in the modified form of Oesterlé (1988). For
a globally minimal Weierstrass equation, `|c₄| ^ 3`, `c₆ ^ 2` and `1728 |Δ|` are at most
`K * N ^ (6 + ε)`, where `N` is the tame conductor, `ε = 36 / (n + 1)` and
`K = 2 ^ 2 ^ 2 ^ (12 n + 150)`. -/
def szpiro_explicit : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (minimal : ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]),
    (max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) ≤ (2 : ℝ) ^ 2 ^ 2 ^ (12 * n + 150) *
      (W.baseChange ℚ).tameConductor.absNorm ^ (6 + 36 / (n + 1) : ℝ)

/-- **Szpiro's conjecture for semistable curves.** If `c₄` and `Δ ≠ 0` are coprime, then `|Δ|` and
`|c₄| ^ 3` are at most `C * rad Δ ^ (6 + ε)`. Classically such an equation is minimal and
semistable, with the conductor `rad Δ`; the statement does not include this. -/
def szpiro_semistable : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
      (max |W.Δ| (|W.c₄| ^ 3) : ℤ) ≤ C * (radical W.Δ : ℤ) ^ (6 + ε)

/-- **Frey's height conjecture** (1989) over `ℚ`, in the sharp form. The Faltings height of an
elliptic curve, computed from a globally minimal equation, is at most `(1 / 2 + ε) log N + C`,
where `N` is the tame conductor and `C` depends on `ε` alone. -/
def szpiro_faltingsHeight : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) →
      W.faltingsHeight ≤ (1 / 2 + ε) * log (W.baseChange ℚ).tameConductor.absNorm + C

/-- **Frey's height conjecture with an explicit constant**: for `ε = 3 / (n + 1)` the bound of
`szpiro_faltingsHeight` holds with `C = 2 ^ 2 ^ (12 n + 150) / 12`. -/
def szpiro_faltingsHeight_explicit : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (minimal : ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]),
    W.faltingsHeight ≤ (1 / 2 + 3 / (n + 1)) * log (W.baseChange ℚ).tameConductor.absNorm +
      2 ^ 2 ^ (12 * n + 150) / 12

/-- **The Tamagawa product is `O(N ^ ε)`**, as de Weger (1998) deduced from Szpiro's conjecture. For
a globally minimal equation the product of the Tamagawa numbers is at most `C * N ^ ε`, where `N` is
the tame conductor and `C` depends on `ε` alone. -/
def szpiro_tamagawaProduct : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]) →
      W.tamagawaProduct ≤ C * (W.baseChange ℚ).tameConductor.absNorm ^ ε

/-- **The Tamagawa product, with an explicit constant.** For every `k ≥ 1` it is at most `k ^ 2 ^ k`
times the `k`-th root of the bound of `szpiro_explicit`. So the tame conductor has the exponent
`(6 + 36 / (n + 1)) / k`, which tends to `0` as `k` grows. -/
def szpiro_tamagawaProduct_explicit : Prop :=
  ∀ (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (minimal : ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]),
    W.tamagawaProduct ≤ k ^ 2 ^ k * ((2 : ℝ) ^ 2 ^ 2 ^ (12 * n + 150) *
      (W.baseChange ℚ).tameConductor.absNorm ^ (6 + 36 / (n + 1) : ℝ)) ^ (1 / k : ℝ)

/-- Every elliptic curve over `ℚ` has a globally minimal equation, so the theorems above for such
equations apply to it. This is classical. -/
def exists_globallyMinimal : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ), W.baseChange ℚ = C • E ∧ W.Δ ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime], (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]

/-- **Szpiro's conjecture over a number field.** The norm of the minimal discriminant of an elliptic
curve over `F` is at most `C * N ^ (6 + ε)`, where `N` is the norm of the tame conductor and `C`
depends on `F` and `ε`. -/
def szpiro_numberField : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ (E : WeierstrassCurve F) [E.IsElliptic],
      E.minimalDiscriminant.absNorm ≤ C * E.tameConductor.absNorm ^ (6 + ε)

/-- **The generalized Szpiro conjecture over a number field, with an explicit constant.** Let `F`
have the degree `d` and the discriminant `D`. The left side is the naive height of the curve: the
logarithm of the norm of the minimal discriminant plus the sum of `log⁺ |j|` over the complex
embeddings, divided by `d`; over `ℚ` it is `log (max |Δ| (|c₄| ^ 3))` for a globally minimal
equation. It is at most `(6 + ε) (log N + log |D|) / d + C`, where `N` is the norm of the tame
conductor, `ε = 1 / (m + 1)` and `C = 7 * 2 ^ 2 ^ ((d + 3)! ^ 160 (36 m + 42) ^ 2)`. A constant that
does not depend on `d` is not claimed. -/
def szpiro_numberField_explicit : Prop :=
  ∀ (m : ℕ) {F : Type} [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (E : WeierstrassCurve F) [E.IsElliptic],
    (log E.minimalDiscriminant.absNorm + ∑ σ : F →+* ℂ, log⁺ ‖σ E.j‖) / d ≤
      (6 + 1 / (m + 1)) * ((log E.tameConductor.absNorm + log |(discr F : ℝ)|) / d) +
        7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2)

/-- **The height of the `j`-invariant.** The bound of `szpiro_numberField_explicit` also holds for
the absolute logarithmic height of `j`. -/
def szpiro_height_j : Prop :=
  ∀ (m : ℕ) {F : Type} [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (E : WeierstrassCurve F) [E.IsElliptic],
    absLogHeight₁ E.j ≤
      (6 + 1 / (m + 1)) * ((log E.tameConductor.absNorm + log |(discr F : ℝ)|) / d) +
        7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2)

end Statements
end

section
/-! ### From `src/Theorems/Riemann.lean` -/

open NumberField

namespace Statements

/-- **The Riemann hypothesis** (Riemann, 1859), as stated in Mathlib: every zero `s ≠ 1` of
`riemannZeta` other than `-2, -4, …` has real part `1 / 2`. -/
def riemannHypothesis : Prop :=
  _root_.RiemannHypothesis

/-- **The generalized Riemann hypothesis** (Piltz, 1884). Every zero of a Dirichlet L-function in
the strip `0 < Re s < 1` has real part `1 / 2`. The character need not be primitive. Nothing is
claimed on zeros with `Re s ≤ 0`, nor on the value at `s = 1 / 2`. -/
def generalizedRiemannHypothesis : Prop :=
  ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (zero : χ.LFunction s = 0) (pos : 0 < s.re) (lt_one : s.re < 1),
    s.re = 1 / 2

/-- **The extended Riemann hypothesis.** Let `ζ` be the continuation of the Dedekind zeta function
of `K` to `ℂ \ {1}`. Every zero of `ζ` in the strip `0 < Re s < 1` has real part `1 / 2`. The
continuation exists (`exists_continuation_dedekindZeta`). -/
def extendedRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ζ : ℂ → ℂ}
    (differentiable : DifferentiableOn ℂ ζ {1}ᶜ)
    (eq : ∀ s : ℂ, 1 < s.re → ζ s = dedekindZeta K s) {s : ℂ}
    (zero : ζ s = 0) (pos : 0 < s.re) (lt_one : s.re < 1),
    s.re = 1 / 2

/-- **The extended Riemann hypothesis, with the continuation.** The function `(s - 1) ζ_K(s)`
extends from `Re s > 1` to an entire function `Z` (Hecke, 1917), and every zero of `Z` with
positive real part has real part `1 / 2`. So the continuation `Z s / (s - 1)` of `ζ_K` has a
simple pole at `s = 1` and no zero on the line `Re s = 1`; Mathlib's `dedekindZeta K s` itself is
only the Dirichlet series, and a junk value where it does not converge. Nothing is claimed on zeros
with `Re s ≤ 0`. -/
def extendedRiemannHypothesis_entire : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

/-- The Dedekind zeta function of a number field extends to a holomorphic function on `ℂ \ {1}`
(Hecke, 1917), so `extendedRiemannHypothesis` applies. -/
def exists_continuation_dedekindZeta : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → ζ s = dedekindZeta K s

end Statements
end

section
/-! ### From `src/Theorems/Artin.lean` -/

open IsDedekindDomain Module NumberField

namespace Statements

/-- **Artin's conjecture on L-functions** (1923). Let `ρ` be a nontrivial irreducible complex
representation of `Gal(L/K)`, and `P v z = det (1 - z Frob_v)` its Euler factor at the prime `v` of
`K`, taken on the vectors fixed by inertia. For `Re s > 1` the Euler product
`∏ (P v (N v ^ (-s)))⁻¹` converges, and it extends to an entire function. Here `N v` is the
absolute norm, and `ρ ≠ 1` says that some `ρ g` is not the identity. -/
def artin_holomorphy : Prop :=
  ∀ {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) [ρ.IsIrreducible] (nontrivial : ρ ≠ 1)
    {P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ} (euler : ∀ v, ρ.IsArtinEulerFactor v (P v)),
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v ↦ (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)

/-- **Artin's conjecture with the Riemann hypothesis.** Let `ρ` be any complex representation of
`Gal(L/K)` of finite dimension, `r` the dimension of its invariants, and `L(s, ρ)` the Euler
product of `artin_holomorphy`. Then `(s - 1) ^ r L(s, ρ)` extends to an entire function `f` whose
zeros with positive real part have real part `1 / 2`. In particular `f 1 ≠ 0`, so the pole at
`s = 1` has order exactly `r`. Nothing is claimed on zeros with `Re s ≤ 0` or on the functional
equation. -/
def artin_holomorphy_riemannHypothesis : Prop :=
  ∀ {K L V : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    {P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ} (euler : ∀ v, ρ.IsArtinEulerFactor v (P v)),
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v ↦ (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ finrank ℂ ρ.invariants)) ∧
      ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

/-- Every representation has an Euler factor at every prime, so the two theorems above apply. -/
def exists_isArtinEulerFactor : Prop :=
  ∀ {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (v : HeightOneSpectrum (𝓞 K)),
    ∃ P : ℂ → ℂ, ρ.IsArtinEulerFactor v P

/-- **Dedekind's conjecture.** For an extension `K / k` of number fields, not assumed Galois, the
quotient `ζ_K / ζ_k` extends to an entire function. For Galois extensions this is the theorem of
Aramata (1933) and Brauer (1947). The denominator has no zero with `Re s > 1`. -/
def dedekind_conjecture : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = dedekindZeta K s / dedekindZeta k s

/-- **Brauer's problem.** For number fields `K` and `M` inside a common field such as `ℂ`, the
quotient `ζ_{KM} ζ_{K ∩ M} / (ζ_K ζ_M)` extends to an entire function. Brauer (1973) proved this
when `K` and `M` are normal over `K ∩ M`. The compositum `K ⊔ M` and the intersection `K ⊓ M` are
always number fields, so the last two hypotheses always hold. The denominator has no zero with
`Re s > 1`. -/
def brauer_conjecture : Prop :=
  ∀ {Ω : Type} [Field Ω] [CharZero Ω] (K M : IntermediateField ℚ Ω)
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s /
        (dedekindZeta K s * dedekindZeta M s)

end Statements
end

section
/-! ### From `src/Theorems/NumberFields.lean` -/

open Growth Module NumberField

namespace Statements

/-- **The `l`-torsion conjecture for class groups** (Brumer and Silverman, Duke, Zhang, Ellenberg
and Venkatesh). For `l > 0` and fields of degree at most `d` the number of ideal classes `c` with
`c ^ l = 1` is at most `C * |discr K| ^ ε`, where `C` depends on `d`, `l`, `ε`. -/
def classGroup_torsion_le : Prop :=
  ∀ (d : ℕ) {l : ℕ} (hl : 0 < l) {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
      Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤ C * |(discr K : ℝ)| ^ ε

/-- The bound for the `l`-torsion of the class group of a field of degree at most `d`, with
`ε = 1 / n` and an explicit constant. -/
def classGroup_torsion_le_explicit : Prop :=
  ∀ {d l n : ℕ} (hl : 0 < l) (hn : 0 < n) (K : Type) [Field K]
    [NumberField K] (degree : finrank ℚ K ≤ d),
    Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤
      tower 4 ((n + 1) ^ 2 ^ (d * l + 41) ^ 2) * |(discr K : ℝ)| ^ (1 / n : ℝ)

/-- **Counting number fields.** There are at most `C * X ^ (1 + ε)` number fields of degree at most
`d` with `|discr K| ≤ X`. The conjectured bound `C * X`, known for `d ≤ 5`, is not claimed. -/
def card_numberFields_discr_le : Prop :=
  ∀ (d : ℕ) {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ T : Finset NumberSubfield,
      (∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X) → T.card ≤ C * X ^ (1 + ε)

/-- The count of fields with `|discr K| ≤ X`, with `ε = 1 / n` and an explicit constant. -/
def card_numberFields_discr_le_explicit : Prop :=
  ∀ {d n : ℕ} (hn : 0 < n) {X : ℝ} (hX : 1 ≤ X)
    (T : Finset NumberSubfield) (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X),
    T.card ≤ tower 4 ((n + 1) ^ 2 ^ (d + 40) ^ 2) * X ^ (1 + 1 / n : ℝ)

/-- **The upper bound in Malle's conjecture** (2002), over `ℚ`. The Galois group of the normal
closure of a number field `K` permutes the embeddings of `K`, and the index of a permutation is
the degree of `K` less the number of its orbits. For `a ≥ 1` there are at most
`C * X ^ (1 / a + ε)` fields of degree at most `d` with `|discr K| ≤ X` in which every permutation
other than the identity has index at least `a`. For the fields with a given group `G` take for `a`
the least index of an element `≠ 1` of `G`. The lower bound is not claimed.
Malle's power of `log X` (2004) can fail (Klüners, 2005). -/
def malle_upper_bound : Prop :=
  ∀ (d : ℕ) {a : ℕ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ T : Finset NumberSubfield,
      (∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, K.index σ ≠ 0 → a ≤ K.index σ) →
      T.card ≤ C * X ^ (1 / a + ε)

/-- Malle's upper bound, with `ε = 1 / n` and an explicit constant. -/
def malle_upper_bound_explicit : Prop :=
  ∀ {d a n : ℕ} (ha : 0 < a) (hn : 0 < n) {X : ℝ} (hX : 1 ≤ X)
    (T : Finset NumberSubfield) (hT : ∀ K ∈ T,
      finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, K.index σ ≠ 0 → a ≤ K.index σ),
    T.card ≤ tower 4 ((n + 1) ^ 2 ^ (d + 40) ^ 2) * X ^ (1 / a + 1 / n : ℝ)

/-- **The discriminant multiplicity conjecture** (Duke; Ellenberg and Venkatesh). There are at most
`C * D ^ ε` number fields of degree at most `d` with `|discr K| = D`. -/
def card_numberFields_discr_eq : Prop :=
  ∀ (d : ℕ) {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ D : ℕ, 0 < D → ∀ T : Finset NumberSubfield,
      (∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ (discr K.1).natAbs = D) → T.card ≤ C * D ^ ε

/-- The count of fields with `|discr K| = D`, with `ε = 1 / n` and an explicit constant. -/
def card_numberFields_discr_eq_explicit : Prop :=
  ∀ {d n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (T : Finset NumberSubfield) (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ (discr K.1).natAbs = D),
    T.card ≤ tower 4 ((n + 1) ^ 2 ^ (d + 40) ^ 2) * (D : ℝ) ^ (1 / n : ℝ)

/-- **Fields unramified outside `m`.** There are at most `C * m ^ ε` number fields of degree at
most `d` in which only primes that divide `m` ramify. The ramified primes are those that divide the
discriminant (Dedekind). That there are finitely many such fields is Hermite's theorem. -/
def card_numberFields_unramified_outside : Prop :=
  ∀ (d : ℕ) {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ T : Finset NumberSubfield,
      (∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) →
      T.card ≤ C * m ^ ε

/-- The count of fields unramified outside `m`, with `ε = 1 / n` and an explicit constant. -/
def card_numberFields_unramified_outside_explicit : Prop :=
  ∀ {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (T : Finset NumberSubfield)
    (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m),
    T.card ≤ tower 4 ((n + 1) ^ 2 ^ (d + 40) ^ 2) * (m : ℝ) ^ (1 / n : ℝ)

end Statements
end

section
/-! ### From `src/Theorems/Roth.lean` -/

open Filter Polynomial Topology

namespace Statements

/-- **Roth's theorem** (1955). For an irrational real algebraic number `α` and `ε > 0`, finitely
many rationals `q` have `|α - q| < 1 / q.den ^ (2 + ε)`. -/
def roth : Prop :=
  ∀ {α : ℝ} (algebraic : IsAlgebraic ℚ α) (irrational : Irrational α) {ε : ℝ}
    (hε : 0 < ε),
    {q : ℚ | |α - q| < 1 / (q.den : ℝ) ^ (2 + ε)}.Finite

/-- **Roth's theorem, as a lower bound.** For an irrational real algebraic number `α` and `ε > 0`
there is `c > 0` with `|α - q| > c / q.den ^ (2 + ε)` for all rationals `q`. -/
def roth_lower_bound : Prop :=
  ∀ {α : ℝ} (algebraic : IsAlgebraic ℚ α) (irrational : Irrational α) {ε : ℝ}
    (hε : 0 < ε),
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, c / (q.den : ℝ) ^ (2 + ε) < |α - q|

/-- **Roth's theorem in Mathlib's terms.** A real algebraic number is not a Liouville number with
any exponent `p > 2`: its irrationality exponent is at most two. -/
def not_liouvilleWith_of_isAlgebraic : Prop :=
  ∀ {α : ℝ} (algebraic : IsAlgebraic ℚ α) {p : ℝ}
    (hp : 2 < p),
    ¬LiouvilleWith p α

/-- **Roth's theorem with an explicit threshold.** Let `α` be a real root of an integer polynomial
`f` of degree `d ≥ 2` that is irreducible over `ℚ`, let `L` be the sum of the absolute values of the
coefficients of `f`, and `ε = 1 / (t + 1)`. If `log y ≥ C (1 + log L)`, where
`C = 2 ^ (9 · 2 ^ 64 (t + 1) ^ 4 (⌊log₂ (d (t + 1))⌋ + 2) ^ 3)` depends on `d` and `t` only, then
every rational `q` of denominator at most `y` has `|α - q| > 1 / y ^ (2 + ε)`. The case
`y = q.den` bounds the denominators of the exceptions in `roth`, which Roth's proof does not do. -/
def roth_effective : Prop :=
  ∀ {f : ℤ[X]} {d : ℕ} (degree : f.natDegree = d) (two_le : 2 ≤ d)
    (irreducible : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (root : aeval α f = 0)
    (t : ℕ) {y : ℝ}
    (large : 2 ^ (9 * 2 ^ 64 * (t + 1) ^ 4 * (Nat.log 2 (d * (t + 1)) + 2) ^ 3) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y)
    {q : ℚ} (den_le : q.den ≤ y),
    1 / y ^ (2 + 1 / (t + 1) : ℝ) < |α - q|

/-- **Ridout's theorem** (1957). For an irrational real algebraic number `α`, a finite set `S` of
primes and `ε > 0`, finitely many rationals `q` have
`|α - q| ∏_{p ∈ S} |q.num|_p |q.den|_p < 1 / H ^ (2 + ε)`, where `H = max |q.num| q.den` is the
height of `q`. (With `q.den` in place of `H`, the integers `± p ^ k`, for a prime `p ∈ S`, would
be infinitely many exceptions.) The case of a rational `α ≠ 0` and approximation to `p`-adic
algebraic numbers (1958) are not stated. -/
def ridout : Prop :=
  ∀ {α : ℝ} (algebraic : IsAlgebraic ℚ α) (irrational : Irrational α) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε),
    {q : ℚ | |α - q| * (∏ p ∈ S, padicNorm p q.num * padicNorm p q.den : ℚ) <
      1 / max |(q.num : ℝ)| q.den ^ (2 + ε)}.Finite

/-- **Ridout's theorem with an explicit threshold.** Let `α`, `f`, `d`, `L`, `ε = 1 / (t + 1)` and
the constant `C` be as in `roth_effective`, and let `S` be a finite set of primes. If
`log y ≥ C (1 + log L + ∑_{p ∈ S} log p)`, then every rational `q ≠ 0` of denominator at most `y`
has `|α - q| ∏_{p ∈ S} |q.num|_p |q.den|_p > 1 / y ^ (2 + ε)`. The constant `C` does not depend on
`S`. The case `y = max |q.num| q.den` bounds the heights of the exceptions in `ridout`. -/
def ridout_effective : Prop :=
  ∀ {f : ℤ[X]} {d : ℕ} (degree : f.natDegree = d) (two_le : 2 ≤ d)
    (irreducible : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (root : aeval α f = 0)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) (t : ℕ) {y : ℝ}
    (large : 2 ^ (9 * 2 ^ 64 * (t + 1) ^ 4 * (Nat.log 2 (d * (t + 1)) + 2) ^ 3) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|) + ∑ p ∈ S, Real.log p) ≤ Real.log y)
    {q : ℚ} (hq : q ≠ 0) (den_le : q.den ≤ y),
    1 / y ^ (2 + 1 / (t + 1) : ℝ) <
      |α - q| * (∏ p ∈ S, padicNorm p q.num * padicNorm p q.den : ℚ)

end Statements
end

section
/-! ### From `src/Theorems/Thue.lean` -/

open Polynomial

namespace Statements

/-- **Thue's theorem** (1909). Let `F (x, y) = y ^ d f (x / y)` be an integer binary form of degree
`d ≥ 3` that is irreducible over `ℚ` (every such form is the homogenization of `f = F (X, 1)`).
For every integer `m`, the equation `F (x, y) = m` has finitely many integer solutions. No bound
on the solutions is stated, and reducible forms are not covered. -/
def thue : Prop :=
  ∀ {f : ℤ[X]} (three_le : 3 ≤ f.natDegree)
    (irreducible : Irreducible (f.map (Int.castRingHom ℚ))) (m : ℤ),
    {(x, y) : ℤ × ℤ | MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = m}.Finite

end Statements
end

section
/-! ### From `src/Theorems/Subspace.lean` -/

open Height NumberField Module

namespace Statements

/-- **Schmidt's subspace theorem** (1972). Let `L₁, …, Lₙ`, `n ≥ 2`, be linearly independent linear
forms with algebraic coefficients `L i j`, and `‖x‖` the largest of the `|x j|`. The nonzero integer
points with `∏ |Lᵢ x| < ‖x‖ ^ (-ε)`, for a fixed `ε > 0`, lie in finitely many proper subspaces
of `ℚ ^ n`. -/
def schmidt_subspace : Prop :=
  ∀ {n : ℕ} (two_le : 2 ≤ n) (L : Fin n → Fin n → ℂ)
    (algebraic : ∀ i j, IsAlgebraic ℚ (L i j)) (independent : LinearIndependent ℂ L)
    {ε : ℝ} (hε : 0 < ε),
    ∃ T : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧ ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i, ‖∑ j, L i j * x j‖ < (‖x‖ : ℝ) ^ (-ε) → ∃ V ∈ T, (fun j ↦ (x j : ℚ)) ∈ V

/-- **The subspace theorem of Schmidt and Schlickewei** (1977). Let `K` be a number field, `S` a
finite set of primes of `K`, `n ≥ 2` and `ε > 0`. At each infinite place `w` and each `v ∈ S` take
`n` linearly independent linear forms `L w i`, `M v i` with coefficients in `K`. The nonzero points
of `K ^ n` with `∏ |Lᵢ x|_v / |x|_v ≤ H(x) ^ (-n - ε)`, the product over these places and forms, lie
in finitely many proper subspaces. Here `H` is the projective height relative to `K`, `|x|_v` is the
max norm, and the absolute values are those of the product formula (squared at complex places).
Coefficients outside `K` are not treated. -/
def schmidt_subspace_numberField : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : ℕ} (two_le : 2 ≤ n)
    (S : Finset (FinitePlace K))
    (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K)
    (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
    (finite_independent : ∀ v ∈ S, LinearIndependent K (M v)) {ε : ℝ} (hε : 0 < ε),
    ∃ T : Finset (Submodule K (Fin n → K)), (∀ V ∈ T, V ≠ ⊤) ∧ ∀ x : Fin n → K, x ≠ 0 →
      (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
        ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ mulHeight x ^ (-(n + ε)) →
      ∃ V ∈ T, x ∈ V

/-- **The subspace theorem with explicit bounds.** In the setting of
`schmidt_subspace_numberField`, for any `n`, let `d = [K : ℚ]` and `ε = 1 / (t + 1)`, and let `h` be
the absolute logarithmic height. Let the forms be taken from a set of `R` forms whose coefficient
vectors `l` have `h(1 : l) ≤ η`. Put
`C = 2 ^ ((16 (n + R + 1)) ^ (3 n + 37) (t + 1) ^ 4 (⌊log₂ ((d + 1) (t + 1))⌋ + 1) ^ 3)`. Let `H`
be a real number with `log H / d ≥ C (1 + η + log |disc K| + ∑_{v ∈ S} log N(v) / d)`. A point
`x ≠ 0` of relative height at most `H` with `∏ |Lᵢ x|_v / |x|_v ≤ H ^ (-n - ε)` lies on a hyperplane
`y ⬝ᵥ x = 0` over `K` with `h(y) ≤ 4 ^ n (n + 1) ^ 2 (1 + η)`. If `H` is the height of `x`, then
`log H / d = h(x)`: a solution of Schmidt's inequality has bounded height or lies on a hyperplane
of bounded height.
Vojta (1989) found effective subspaces that hold all but finitely many solutions; the classical
proofs do not bound the heights of the exceptions. -/
def schmidt_subspace_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {d n R : ℕ}
    (degree : finrank ℚ K = d) (forms : Finset (Fin n → K)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → K) / d ≤ η)
    (S : Finset (FinitePlace K))
    (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K)
    (infinite_mem : ∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms)
    (finite_mem : ∀ v ∈ S, ∀ i, M v i ∈ forms)
    (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
    (finite_independent : ∀ v ∈ S, LinearIndependent K (M v))
    (t : ℕ) {x : Fin n → K} (hx : x ≠ 0) {H : ℝ} (le_H : mulHeight x ≤ H)
    (small : (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large :
      2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 *
          (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 3) *
        (1 + η + Real.log |(discr K : ℝ)| +
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / d) ≤ Real.log H / d),
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η)

end Statements
end

section
/-! ### From `src/Theorems/Skolem.lean` -/

open Growth

namespace Statements

/-- **The Skolem problem is decidable.** Given the coefficients `z.1` and the initial values `z.2`
(missing ones are read as zero, extra ones are ignored) of an integer linear recurrence, it is
decidable whether the sequence has a zero term. The coefficient `z.1[i]` multiplies `u (n + i)`.
Orders at most four are classical
(Mignotte–Shorey–Tijdeman, Vereshchagin). -/
def skolem_decidable : Prop :=
  ComputablePred fun z : List ℤ × List ℤ ↦
      ∃ n, (LinearRecurrence.mk z.1.length z.1.get).mkSol (fun i ↦ z.2.getD i 0) n = 0

/-- **An explicit bound for the first zero.** Let `u` solve an integer recurrence of order `k` whose
coefficients and initial values are at most `H` in absolute value. If `u` has a zero, it has one at
an index at most `C (H + 1) ^ (2 k (2 k⁴)!)`, with `C = tower 4 (k + 121)`. For fixed order the
bound is polynomial in `H`. -/
def skolem_explicit : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u) {H : ℕ}
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H)
    (zero : ∃ n, u n = 0),
    ∃ n ≤ tower 4 (E.order + 121) * (H + 1) ^ (2 * E.order * (2 * E.order ^ 4).factorial),
      u n = 0

/-- **The Skolem–Mahler–Lech theorem** for integer sequences. The set of zeros of a linear
recurrence sequence is eventually periodic, that is, the union of a finite set and finitely many
arithmetic progressions (Skolem, Mahler, Lech). The classical p-adic proofs give no bound for where
the periodicity starts; `Theorems.skolem_mahler_lech_explicit` gives one. -/
def skolem_mahler_lech : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u),
    ∃ period : ℕ, 0 < period ∧ ∀ᶠ n in Filter.atTop, (u (n + period) = 0 ↔ u n = 0)

/-- **The Skolem–Mahler–Lech theorem, explicit form.** Let `u` solve an integer recurrence of order
`k` whose coefficients and initial values are at most `H` in absolute value. From the index
`tower 4 (k + 121) (H + 1) ^ (2 k (2 k⁴)!)` on, the zeros of `u` have the period `(2 k⁴)!`. -/
def skolem_mahler_lech_explicit : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) {H : ℕ} (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) {n : ℕ}
    (large : tower 4 (E.order + 121) * (H + 1) ^ (2 * E.order * (2 * E.order ^ 4).factorial) ≤ n),
    u (n + (2 * E.order ^ 4).factorial) = 0 ↔ u n = 0

/-- **The Skolem–Mahler–Lech theorem, computable form.** An algorithm computes, from the
coefficients and initial values of an integer recurrence of order `k`, two finite lists that
describe the set of zeros: it consists of the entries of the first list and of the arithmetic
progressions of difference `(2 k⁴)!` that start at the entries of the second. -/
def skolem_mahler_lech_computable : Prop :=
  ∃ zeros : List ℤ × List ℤ → List ℕ × List ℕ, Computable zeros ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → ∀ n, u n = 0 ↔
        n ∈ (zeros (E.toLists u)).1 ∨
          ∃ j ∈ (zeros (E.toLists u)).2, j ≤ n ∧ n ≡ j [MOD (2 * E.order ^ 4).factorial]

end Statements
end

section
/-! ### From `src/Theorems/Positivity.lean` -/

open Filter Growth Polynomial Recurrence

namespace Statements

/-- **The positivity problem is decidable for simple recurrences.** One algorithm decides, for all
integer recurrences whose characteristic polynomial has distinct nonzero complex roots, whether all
terms are nonnegative. Ouaknine and Worrell proved this for order at most nine. -/
def positivity_decidable_of_separable : Prop :=
  ∃ always : List ℤ × List ℤ → Bool, Computable always ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        (E.charPoly.map (Int.castRingHom ℚ)).Separable →
          (always (E.toLists u) ↔ ∀ n, 0 ≤ u n)

/-- **Positivity of simple recurrences, explicit form.** Let the recurrence have order `k`, distinct
nonzero characteristic roots, and coefficients and initial values that are at most `H` in
absolute value. If the terms of index below `tower 7 (k + H + 230)` are nonnegative, all are. -/
def positivity_explicit_of_separable : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0)
    (separable : (E.charPoly.map (Int.castRingHom ℚ)).Separable) {H : ℕ}
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H)
    (nonneg : ∀ n < tower 7 (E.order + H + 230), 0 ≤ u n) (n : ℕ),
    0 ≤ u n

/-- **The ultimate positivity problem is decidable for simple recurrences** (Ouaknine–Worrell). One
algorithm decides, for all integer recurrences whose characteristic polynomial has distinct nonzero
complex roots, whether all but finitely many terms are nonnegative. -/
def ultimate_positivity_decidable_of_separable : Prop :=
  ∃ ultimately : List ℤ × List ℤ → Bool, Computable ultimately ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        (E.charPoly.map (Int.castRingHom ℚ)).Separable →
          (ultimately (E.toLists u) ↔ ∀ᶠ n in atTop, 0 ≤ u n)

/-- **Ultimate positivity of simple recurrences, explicit form.** Let the recurrence have order
`k`, distinct nonzero characteristic roots, and coefficients and initial values that are at most `H`
in absolute value. If all but finitely many terms are nonnegative, then all terms from the index
`tower 6 (k + H + 227)` on are. The proof of Ouaknine and Worrell gives no such index. -/
def ultimate_positivity_explicit_of_separable : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0)
    (separable : (E.charPoly.map (Int.castRingHom ℚ)).Separable) {H : ℕ}
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H)
    (nonneg : ∀ᶠ n in atTop, 0 ≤ u n) {n : ℕ} (large : tower 6 (E.order + H + 227) ≤ n),
    0 ≤ u n

/-- **Positivity and ultimate positivity are decidable up to order five** (Ouaknine–Worrell), for
integer recurrences with nonzero characteristic roots. -/
def positivity_decidable_of_order_le_five : Prop :=
  ∃ always ultimately : List ℤ × List ℤ → Bool, Computable always ∧ Computable ultimately ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        E.order ≤ 5 →
          (always (E.toLists u) ↔ ∀ n, 0 ≤ u n) ∧
            (ultimately (E.toLists u) ↔ ∀ᶠ n in atTop, 0 ≤ u n)

/-- **Positivity and ultimate positivity are decidable for tame recurrences.** Two algorithms take
an integer recurrence with nonzero characteristic roots and a modulus `L > 0`. If the classes
`m ↦ u (L m + r)`, `r < L`, are non-degenerate and tame, they decide whether all terms, or all but
finitely many, are nonnegative. For `L = (2 k⁴)!` only tameness is a condition
(`Theorems.exists_classForm`, `Theorems.classForm_isNondegenerate`). -/
def positivity_decidable_of_hasTameClasses : Prop :=
  ∃ always ultimately : (List ℤ × List ℤ) × ℕ → Bool, Computable always ∧ Computable ultimately ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (L : ℕ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        0 < L → HasTameClasses u L →
          (always (E.toLists u, L) ↔ ∀ n, 0 ≤ u n) ∧
            (ultimately (E.toLists u, L) ↔ ∀ᶠ n in atTop, 0 ≤ u n)

/-- **Positivity of tame recurrences, explicit form.** Let the order, the coefficients and the
initial values be at most `H` in absolute value, let `0 < L ≤ tower 3 H`, and let the classes modulo
`L` be non-degenerate and tame. If the terms of index below `tower 7 (H + 226)` are nonnegative, all
are. If all but finitely many terms are nonnegative, all from `tower 6 (H + 223)` on are. -/
def positivity_explicit_of_hasTameClasses : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0) {H L : ℕ}
    (order_le : E.order ≤ H) (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) (modulus_pos : 0 < L) (modulus_le : L ≤ tower 3 H)
    (tame : HasTameClasses u L),
    ((∀ n < tower 7 (H + 226), 0 ≤ u n) → ∀ n, 0 ≤ u n) ∧
      ((∀ᶠ n in atTop, 0 ≤ u n) → ∀ n, tower 6 (H + 223) ≤ n → 0 ≤ u n)

/-- **Positivity and ultimate positivity are decidable if the dominant roots are simple**, for
non-degenerate sequences `u m = ∑ Qᵢ(m) βᵢ ^ m` in which the `Qᵢ` at the `βᵢ` of largest modulus are
constants. -/
def positivity_decidable_of_simple_dominant : Prop :=
  ∃ always ultimately : List ℤ × List ℤ → Bool, Computable always ∧ Computable ultimately ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u 1 0 β Q → IsNondegenerate β →
          dominantDegree β Q = 0 →
            (always (E.toLists u) ↔ ∀ n, 0 ≤ u n) ∧
              (ultimately (E.toLists u) ↔ ∀ᶠ n in atTop, 0 ≤ u n)

/-- **The dominant roots decide the sign, explicitly.** Let the order, the coefficients and the
initial values be at most `H` in absolute value, and let `r < L ≤ tower 3 H`. Let
`u (L m + r) = ∑ Qᵢ(m) βᵢ ^ m` be non-degenerate and not the empty sum. Then for
`m ≥ tower 5 (H + 125)` the term `u (L m + r)` and the sum of the terms with the largest `|βᵢ|` are
nonzero and have the same sign. For `L = 1` this concerns a non-degenerate sequence `u` itself. -/
def sign_eq_sign_dominantPart : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0) {H L r : ℕ}
    (order_le : E.order ≤ H) (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) (modulus_le : L ≤ tower 3 H) (residue_lt : r < L)
    {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (form : IsClassForm u L r β Q)
    (nondegenerate : IsNondegenerate β) (nonempty : 0 < s) {m : ℕ} (large : tower 5 (H + 125) ≤ m),
    0 < (u (L * m + r) : ℝ) * dominantPart β Q m m

/-- **The sign dichotomy for tame classes.** Let the order, the coefficients and the initial values
be at most `H` in absolute value, and let `r < L ≤ tower 3 H`. Let `u (L m + r) = ∑ Qᵢ(m) βᵢ ^ m` be
non-degenerate and tame. Then `u (L m + r) ≥ 0` for all `m ≥ tower 6 (H + 222)`, or else
`u (L m + r) < 0` for some `m` between this index and `tower 7 (H + 223)` and for infinitely many
`m`. -/
def sign_dichotomy_of_isTameClass : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0) {H L r : ℕ}
    (order_le : E.order ≤ H) (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) (modulus_le : L ≤ tower 3 H) (residue_lt : r < L)
    {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (form : IsClassForm u L r β Q)
    (nondegenerate : IsNondegenerate β) (tame : IsTameClass β Q),
    (∀ m, tower 6 (H + 222) ≤ m → 0 ≤ u (L * m + r)) ∨
      (∃ m, tower 6 (H + 222) ≤ m ∧ m ≤ tower 7 (H + 223) ∧ u (L * m + r) < 0) ∧
        ∃ᶠ m in atTop, u (L * m + r) < 0

/-- Every class `m ↦ u (L m + r)` of a recurrence sequence with nonzero characteristic roots has a
closed form `∑ Qᵢ(m) βᵢ ^ m` with distinct nonzero `βᵢ` and nonzero `Qᵢ`. -/
def exists_classForm : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u)
    (nonzero : E.charPoly.coeff 0 ≠ 0) (L r : ℕ),
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u L r β Q

/-- Modulo a positive multiple of `(2 k⁴)!`, the classes of a recurrence of order `k` are
non-degenerate. -/
def classForm_isNondegenerate : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u)
    (nonzero : E.charPoly.coeff 0 ≠ 0) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (form : IsClassForm u L r β Q) (pos : 0 < L) (dvd : (2 * E.order ^ 4).factorial ∣ L),
    IsNondegenerate β

/-- A class of a recurrence of order `k` has at most `k` roots with multiplicity. So up to order
seven a class is tame unless it is critical with the constant `7`. -/
def classForm_sum_natDegree_le : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u)
    (nonzero : E.charPoly.coeff 0 ≠ 0) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (form : IsClassForm u L r β Q),
    ∑ i, ((Q i).natDegree + 1) ≤ E.order

/-- The dominant roots of a class of a simple recurrence are simple. -/
def classForm_dominantDegree_eq_zero : Prop :=
  ∀ (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0)
    (separable : (E.charPoly.map (Int.castRingHom ℚ)).Separable) {L r s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (form : IsClassForm u L r β Q),
    dominantDegree β Q = 0

/-- A power sum whose dominant roots are simple is tame. -/
def isTameClass_of_dominantDegree_eq_zero : Prop :=
  ∀ {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (degree_eq : dominantDegree β Q = 0),
    IsTameClass β Q

end Statements
end

section
/-! ### From `src/Theorems/PolynomialMaps.lean` -/

open MvPolynomial

namespace Statements

/-- **The Fueter–Pólya conjecture.** A real polynomial that maps `ℕ × ℕ` bijectively onto `ℕ` is one
of the two Cantor pairing polynomials. Fueter and Pólya proved this for quadratic polynomials in
1923. -/
def fueter_polya_conjecture : Prop :=
  ∀ {f : MvPolynomial (Fin 2) ℝ}
    (bijective : Set.BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f) Set.univ
      (Set.range ((↑) : ℕ → ℝ))),
    f = C (1 / 2) * ((X 0 + X 1) ^ 2 + 3 * X 0 + X 1) ∨
      f = C (1 / 2) * ((X 0 + X 1) ^ 2 + X 0 + 3 * X 1)

/-- Conversely, Cantor's polynomial `((x + y)² + 3 x + y) / 2` maps `ℕ × ℕ` bijectively onto `ℕ`.
The other one is its mirror image. -/
def bijOn_cantor_pairing : Prop :=
  Set.BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)]
      (C (1 / 2) * ((X 0 + X 1) ^ 2 + 3 * X 0 + X 1))) Set.univ (Set.range ((↑) : ℕ → ℝ))

/-- **Packing polynomials are quadratic.** Let `s < t`, and consider the closed sector of the points
`(r cos θ, r sin θ)` with `r ≥ 0` and `s ≤ θ ≤ t`. A real polynomial that maps its integer points
bijectively onto `ℕ` has total degree two. For the first quadrant Lew and Rosenberg (1978) excluded
the degrees three and four. The quadratic packing polynomials are not classified here. -/
def totalDegree_eq_two_of_bijOn_sector : Prop :=
  ∀ {s t : ℝ} (hst : s < t) {f : MvPolynomial (Fin 2) ℝ}
    (bijective : Set.BijOn (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | ∃ r ≥ (0 : ℝ), ∃ θ ∈ Set.Icc s t, z.1 = r * Real.cos θ ∧ z.2 = r * Real.sin θ}
      (Set.range ((↑) : ℕ → ℝ))),
    f.totalDegree = 2

/-- **Sectors with a packing polynomial have rational slope.** Let `α > 0`. If a real polynomial
maps the points `(x, y)` of `ℕ × ℕ` with `y ≤ α x` bijectively onto `ℕ`, then `α` is rational.
(The polynomial is quadratic, by the case `s = 0`, `t = arctan α` of the theorem above.) Nathanson
(2014) studied these sectors, and Gjaldbæk (2021) proved this for quadratic polynomials. It is not
claimed that every rational slope occurs. -/
def not_irrational_of_bijOn_sector : Prop :=
  ∀ {α : ℝ} (pos : 0 < α) {f : MvPolynomial (Fin 2) ℝ}
    (bijective : Set.BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | z.2 ≤ α * z.1}
      (Set.range ((↑) : ℕ → ℝ))),
    ¬Irrational α

/-- No polynomial with rational coefficients maps `ℤ × ℤ` onto exactly the nonnegative integers. -/
def range_eval_int_ne_range_nat : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℚ),
    Set.range (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f) ≠ Set.range ((↑) : ℕ → ℚ)

/-- **A polynomial bounded below on `ℤ × ℤ` takes few values.** If a polynomial with rational
coefficients is bounded below on `ℤ × ℤ`, then for all `N ≥ 2` it takes there at most
`c N / √(log N)` distinct values of absolute value at most `N`. By Landau's theorem (1908) this is
the true order for `x² + y²`. The constant `c` depends on the polynomial and is not explicit. -/
def encard_range_eval_int_le_of_bddBelow : Prop :=
  ∀ {f : MvPolynomial (Fin 2) ℚ}
    (bounded : BddBelow (Set.range fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f)),
    ∃ c > (0 : ℝ), ∀ N ≥ (2 : ℝ),
      {r ∈ Set.range fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f | |(r : ℝ)| ≤ N}.encard ≤
        ⌊c * N / √(Real.log N)⌋₊

/-- No polynomial with rational coefficients maps `ℤ × ℤ` bijectively onto `ℤ`. -/
def not_bijOn_eval_int : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℚ),
    ¬Set.BijOn (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f) Set.univ
      (Set.range ((↑) : ℤ → ℚ))

/-- No polynomial with rational coefficients maps `ℚ × ℚ` bijectively onto `ℚ`. Bresciani (2021)
deduced this from the Bombieri–Lang conjecture. -/
def not_bijective_eval_rat : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℚ),
    ¬Function.Bijective fun z : ℚ × ℚ ↦ eval ![z.1, z.2] f

/-- There is a polynomial with rational coefficients that is injective on `ℚ × ℚ`. Friedman asked
for one, and Poonen (2010) deduced its existence from the Bombieri–Lang conjecture. -/
def exists_injective_eval_rat : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun z : ℚ × ℚ ↦ eval ![z.1, z.2] f

/-- **An explicit injective polynomial.** For every odd `n ≥ 2 ^ 2 ^ 2 ^ 324` the polynomial
`x ^ n + 3 y ^ n` is injective on `ℚ × ℚ`. Cornelissen (1999) deduced this for large odd `n` from
the abc conjecture with four terms. Zagier suggested `n = 7`, which this does not reach. -/
def injective_pow_add_three_mul_pow : Prop :=
  ∀ {n : ℕ} (odd : Odd n) (large : 2 ^ 2 ^ 2 ^ 324 ≤ n),
    Function.Injective fun z : ℚ × ℚ ↦ z.1 ^ n + 3 * z.2 ^ n

end Statements
end

section
/-! ### From `src/Theorems/Mordell.lean` -/

open NumberField Module Real Curve

namespace Statements

/-- **Mordell's conjecture** (Mordell, 1922; Faltings, 1983). A smooth, proper, geometrically
integral curve of genus at least two over a number field `K` has finitely many `K`-points. -/
def mordell : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (C : SmoothCurve K) (two_le : 2 ≤ C.genus),
    Finite C.Point

/-- **The uniform boundedness conjecture for rational points on curves.** The number of `K`-points
of a curve of genus `g ≥ 2` over a number field `K` is bounded in terms of `g` and the degree of `K`
alone. From the Bombieri–Lang conjecture, Caporaso, Harris and Mazur (1997) deduced a bound in terms
of `g` and `K`, and Pacelli (1997) one in terms of `g` and the degree. -/
def mordell_uniform : Prop :=
  ∀ (g d : ℕ) (two_le : 2 ≤ g),
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (C : SmoothCurve K),
      finrank ℚ K = d → C.genus = g → ENat.card C.Point ≤ B

/-- **Uniform boundedness with an explicit bound.** A curve of genus `g ≥ 2` over a number field of
degree `d` has at most `ack 11 (g + d + 1)` rational points. -/
def mordell_uniform_explicit : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (C : SmoothCurve K)
    (two_le : 2 ≤ C.genus),
    ENat.card C.Point ≤ ack 11 (C.genus + finrank ℚ K + 1)

open CategoryTheory in
/-- **Strong uniform boundedness.** For `g ≥ 2` there is a number `N`, depending on `g` alone, such
that over each number field `K` only finitely many curves of genus `g`, up to isomorphism over `K`,
have more than `N` rational points. Caporaso, Harris and Mazur (1997, corrected 2022) deduced this
from the strong Lang conjecture. -/
def mordell_uniform_strong : Prop :=
  ∀ (g : ℕ) (two_le : 2 ≤ g),
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K], ∃ T : Set (SmoothCurve K), T.Finite ∧
      ∀ C : SmoothCurve K, C.genus = g → N < ENat.card C.Point →
        ∃ C' ∈ T, ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom

/-- **Effective strong uniform boundedness.** Let `K` have degree `d` and discriminant `D`. If a
curve of genus `g ≥ 2` over `K` has more than `A = ack 9 (g + 1)` rational points, then it has a
plane model over `K`, possibly singular, of degree at most `A`, the heights of whose coefficients
sum to at most `A ((1 + log d) ^ A + log |D| / d)`. -/
def mordell_uniform_strong_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (C : SmoothCurve K)
    (two_le : 2 ≤ C.genus) (many : ack 9 (C.genus + 1) < ENat.card C.Point),
    ∃ (G : MvPolynomial (Fin 2) K) (x y : C.field), IsPlaneModel G x y ∧
      G.totalDegree ≤ ack 9 (C.genus + 1) ∧
      ∑ m ∈ G.support, absLogHeight₁ (G.coeff m) ≤ ack 9 (C.genus + 1) *
        ((1 + log (finrank ℚ K)) ^ ack 9 (C.genus + 1) + log (rootDiscr K))

open MvPolynomial in
/-- **Mordell's conjecture for affine plane curves** (Faltings, 1983). Let `G (x, y) = 0` be a plane
curve over a number field `K`, singular or not, which over an algebraic closure `k` is irreducible
and birational to a smooth proper curve `C` of genus at least two. Then it has finitely many
`K`-points. -/
def mordell_affine_plane_curve : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k]
    [IsAlgClosure K k] {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field}
    (model : IsPlaneModel (G.map (algebraMap K k)) x y) (two_le : 2 ≤ C.genus),
    {P : Fin 2 → K | eval P G = 0}.Finite

open MvPolynomial in
/-- **Effective Mordell.** Let `G (x, y) = 0` be a plane curve, singular or not, over a number field
`K` of degree `d` and discriminant `D`, which over an algebraic closure `k` is irreducible and
birational to a smooth proper curve `C` of genus at least two. Let `G` have degree at most `δ` and
coefficients of height at most `H`. Then the coordinates of a `K`-point have height at most
`(15 δ) ^ (2 · 10⁸) (H + log |D| / d) + (15 δ (1 + log d)) ^ 10 ^ 15`. The bound is linear in `H`
and in the logarithmic root discriminant, with a factor that does not depend on `K`. Every
geometrically irreducible plane curve other than a vertical line is birational in this way to some
smooth proper curve (`Theorems.exists_smoothCurve_isPlaneModel`). -/
def mordell_effective : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k]
    [IsAlgClosure K k] {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field}
    (model : IsPlaneModel (G.map (algebraMap K k)) x y) (two_le : 2 ≤ C.genus)
    {δ : ℕ} (degree_le : G.totalDegree ≤ δ)
    {H : ℝ} (height_le : ∀ m, absLogHeight₁ (G.coeff m) ≤ H)
    {P : Fin 2 → K} (on_curve : eval P G = 0) (j : Fin 2),
    absLogHeight₁ (P j) ≤ (15 * δ) ^ (2 * 10 ^ 8) * (H + log (rootDiscr K)) +
      (15 * δ * (1 + log (finrank ℚ K))) ^ 10 ^ 15

open MvPolynomial in
/-- **Mordell's conjecture for smooth plane curves** (Faltings, 1983). Over a number field, a
projective plane curve of degree at least four with no singular point over the algebraic closure has
finitely many rational points. -/
def mordell_plane_curve : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {G : MvPolynomial (Fin 3) K}
    {N : ℕ} (homogeneous : G.IsHomogeneous N) (four_le : 4 ≤ N)
    (smooth : ∀ P : Fin 3 → AlgebraicClosure K, P ≠ 0 → aeval P G = 0 →
      ∃ i, aeval P (pderiv i G) ≠ 0),
    {P : Projectivization K (Fin 3 → K) | eval P.rep G = 0}.Finite

open MvPolynomial in
/-- **Effective Mordell for smooth plane curves.** Let `G = 0` be a projective plane curve of degree
`N ≥ 4` over `K` with no singular point over the algebraic closure, and with coefficients of height
at most `H`. The ratios of the coordinates of a `K`-point have height at most
`(15 N) ^ (2 · 10⁸) (H + log |D| / d) + (15 N (1 + log d)) ^ 10 ^ 15`. -/
def mordell_plane_curve_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    {G : MvPolynomial (Fin 3) K} {N : ℕ} (homogeneous : G.IsHomogeneous N) (four_le : 4 ≤ N)
    (smooth : ∀ P : Fin 3 → AlgebraicClosure K, P ≠ 0 → aeval P G = 0 →
      ∃ i, aeval P (pderiv i G) ≠ 0)
    {H : ℝ} (height_le : ∀ m, absLogHeight₁ (G.coeff m) ≤ H)
    {P : Fin 3 → K} (on_curve : eval P G = 0) {i : Fin 3} (ne_zero : P i ≠ 0) (j : Fin 3),
    absLogHeight₁ (P j / P i) ≤ (15 * N) ^ (2 * 10 ^ 8) * (H + log (rootDiscr K)) +
      (15 * N * (1 + log (finrank ℚ K))) ^ 10 ^ 15

open Polynomial in
/-- **Mordell's conjecture for superelliptic curves** (Faltings, 1983). For `f` squarefree with
`(N - 1) deg f > 2 N`, which makes the genus at least two, `y ^ N = f (x)` has finitely many
solutions in a number field. The condition leaves out quadratic `f` with `N ≥ 5`, where completing
the square gives a hyperelliptic equation. -/
def mordell_superelliptic : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {f : K[X]} {N : ℕ}
    (squarefree : Squarefree f) (large : 2 * N < (N - 1) * f.natDegree),
    {(x, y) : K × K | y ^ N = f.eval x}.Finite

open Polynomial in
/-- **Effective Mordell for superelliptic curves.** Let `f` be squarefree with
`(N - 1) deg f > 2 N` and with coefficients of height at most `H`, and let `δ` be at least `N` and
`deg f`. For a solution of `y ^ N = f (x)` in `K`, both `x` and `y` have height at most
`(15 δ) ^ (2 · 10⁸) (H + log |D| / d) + (15 δ (1 + log d)) ^ 10 ^ 15`. -/
def mordell_superelliptic_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {f : K[X]} {N : ℕ}
    (squarefree : Squarefree f) (large : 2 * N < (N - 1) * f.natDegree)
    {δ : ℕ} (exponent_le : N ≤ δ) (degree_le : f.natDegree ≤ δ)
    {H : ℝ} (height_le : ∀ n, absLogHeight₁ (f.coeff n) ≤ H)
    {x y : K} (on_curve : y ^ N = f.eval x),
    max (absLogHeight₁ x) (absLogHeight₁ y) ≤
      (15 * δ) ^ (2 * 10 ^ 8) * (H + log (rootDiscr K)) +
        (15 * δ * (1 + log (finrank ℚ K))) ^ 10 ^ 15

open Polynomial in
/-- **Mordell's conjecture for hyperelliptic curves** (Faltings, 1983). For `f` squarefree of degree
at least five, `y ^ 2 = f (x)` has finitely many solutions in a number field. -/
def mordell_hyperelliptic : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {f : K[X]}
    (squarefree : Squarefree f) (five_le : 5 ≤ f.natDegree),
    {(x, y) : K × K | y ^ 2 = f.eval x}.Finite

open Polynomial in
/-- **Fermat curves** (Faltings, 1983). For `n ≥ 4` and nonzero `a`, `b` the equation
`a x ^ n + b y ^ n = 1` has finitely many solutions in a number field. -/
def fermat_curve_finite : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : ℕ} (four_le : 4 ≤ n)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0),
    {(x, y) : K × K | a * x ^ n + b * y ^ n = 1}.Finite

end Statements
end

section
/-! ### From `src/Theorems/SharpMordell.lean` -/

open Module NumberField SmoothCurve

namespace Statements

/-- **The sharp Mordell inequality**: Vojta's height inequality for points of bounded degree on
curves (conjectured by Vojta, 1987, and with truncated counting function, 1998), with a constant
that is uniform in the curve. Let `Φ` be a family of stable pointed curves over a proper base, with
a Weil height for `ω(Z)`, and let `2 g + n > 2` (only the genus `g` and the number `n` of marks of
the fibres of `Φ` matter). For `d` and `ε > 0` there is `B` such that each pair `(C, x, Δ)` of
genus `g` with `deg Δ = n` over a number field of degree at most `d` that occurs in `Φ`, with the
height `w` of `x`, has `w ≤ (1 + ε) * conductor + B`. No constant independent of `d` is claimed.
All pairs occur in finitely many families (`sharp_mordell_families`). For `Δ = ∅` only the bad
primes of the curve count (`isGoodAt_iff_hasGoodReduction`), so on a curve of genus at least two
the height for the canonical class is bounded on the rational points, which implies Mordell's
conjecture; `ℙ¹` with `n = 3` gives `abc` in bounded degree. These deductions are not made here;
see `mordell` and `abc_numberField_of_finrank_le`, and for one fixed curve `vojta_truncated`. -/
def sharp_mordell : Prop :=
  ∀ (Φ : WeilFamily) {g n : ℕ} (stable : 2 < 2 * g + n) (d : ℕ) {ε : ℝ}
    (hε : 0 < ε),
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
      ∀ P : Pair F, P.C.genus = g → P.degree = n → ∀ w, Φ.IsHeight P w →
        w ≤ (1 + ε) * P.conductor + B

/-- **Finitely many families contain all curves.** For `2 g + n > 2` there are finitely many
families of stable pointed curves with a Weil height such that each pair of genus `g` with
`deg Δ = n`, over any number field, occurs in one of them. This is a weak form of the properness of
the moduli stack of stable pointed curves (Deligne and Mumford, 1969; Knudsen, 1983). -/
def sharp_mordell_families : Prop :=
  ∀ {g n : ℕ} (stable : 2 < 2 * g + n),
    ∃ (N : ℕ) (Φ : Fin N → WeilFamily), ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus = g → P.degree = n → ∃ i w, (Φ i).IsHeight P w

/-- **The sharp Mordell inequality, explicit in `ε` and the degree.** For `s ≥ g + n` the constant
in `sharp_mordell` for `ε = 1 / (s + 1)` and degree at most `s` is `ack 6 (s + 2) + c`, where `c`
depends on the family, `g` and `n` only. No bound for `c` is claimed. -/
def sharp_mordell_explicit_family : Prop :=
  ∀ (Φ : WeilFamily) {g n : ℕ} (stable : 2 < 2 * g + n),
    ∃ c : ℝ, ∀ s : ℕ, g + n ≤ s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ P : Pair F, P.C.genus = g → P.degree = n → ∀ w, Φ.IsHeight P w →
        w ≤ (1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2) + c

/-- **The sharp Mordell inequality with an explicit constant.** If `2 g + n > 2` and `s` bounds
`g + n` and `[F : ℚ]`, the disc height of a pair is at most
`(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2)`. The disc height is a height of `x` for `ω(Δ)`
(`discHeight_sub_weilHeight_bounded`) that is defined without families. -/
def sharp_mordell_explicit : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (P : Pair F)
    (stable : 2 < 2 * P.C.genus + P.degree) {s : ℕ} (hs : P.C.genus + P.degree ≤ s)
    (hF : finrank ℚ F ≤ s),
    P.discHeight ≤ (1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2)

/-- **The explicit inequality for all pairs.** Without the hypothesis `2 g + n > 2`, there are discs
about `x` that miss `Δ` and have height at most `(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2)`.
In genus zero this bounds the height of the differences of the points of `Δ`, which is zero for
`n ≤ 2`. So the one new case is that of elliptic curves with `Δ = ∅`, where it is not sharp and
no comparison with another height is claimed; compare `szpiro_height_j`. -/
def sharp_mordell_discs : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (P : Pair F) {s : ℕ}
    (hs : P.C.genus + P.degree ≤ s) (hF : finrank ℚ F ≤ s),
    P.DiscLe ((1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2))

open KaehlerDifferential Curve in
/-- **The explicit inequality for pluricanonical forms**, a bound for an Arakelov degree of the
cotangent line at `x`. Let `2 g + n ≥ 2`, let `s` bound `g + n` and `[F : ℚ]`, and let `C'` be the
base change of the curve to a number field `E ⊇ F`, with a uniformiser `t` at the point `x'` above
`x`. At each place of `E` take an `m`-fold differential `φ (dt) ^ m` with poles above `Δ` only,
nonzero at `x'`, and of norm at most one: `∫ |φ (dt) ^ m| ^ (2 / m) ≤ 1` at an infinite place,
integral (`IsLogarithmic`) at a finite place, where it is written `ψ (dt) ^ m`. Let almost all
values at `x'` (`a` of `φ`, `b` of `ψ`) have size one. Then the sum of the logarithms of their
sizes, normalised as in the product formula and divided by `m [E : ℚ]`, is at most
`(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2)`. Finite mass forces poles of order less than `m`,
so in genus zero `(m - 1) n ≥ 2 m` is needed, and the case `g = 0`, `n = 2` is empty.
Neither the existence of such differentials nor a comparison with Weil heights is claimed. -/
def sharp_mordell_pluricanonical : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (P : Pair F) (two_le : 2 ≤ 2 * P.C.genus + P.degree) {s : ℕ}
    (hs : P.C.genus + P.degree ≤ s) (hF : finrank ℚ F ≤ s)
    {C' : SmoothCurve E} {p : C'.X ⟶ P.C.X} (baseChange : IsBaseChange p)
    {x' : C'.Point} (above : p x'.centre = P.x.centre) {t : C'.field} (parameter : IsParameter x' t)
    {m : ℕ} (hm : 0 < m)
    {φ : InfinitePlace E → C'.field} {a : InfinitePlace E → E}
    (value_infinite : ∀ v, IsSection x' (p ⁻¹' P.Δ) m t (φ v) (a v))
    (mass_le : ∀ σ : E →+* ℂ, C'.mass σ m (φ (.mk σ)) t ≤ 1)
    {ψ : FinitePlace E → C'.field} {b : FinitePlace E → E}
    (value_finite : ∀ v, IsSection x' (p ⁻¹' P.Δ) m t (ψ v) (b v))
    (integral : ∀ v, IsLogarithmic (ψ v • power E m (D E C'.field t)) v.1)
    (finite : {v : FinitePlace E | v (b v) ≠ 1}.Finite),
    ∑ v : InfinitePlace E, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace E, Real.log (v (b v)) ≤
      m * finrank ℚ E * ((1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2))

/-- **The disc height is a Weil height.** For `2 g + n > 2`, on the pairs of genus `g` with
`deg Δ = n` that occur in a family of stable pointed curves, the disc height differs from the Weil
height of `x` for `ω(Z)` by a bounded amount. So the Weil heights of any two families differ by a
bounded amount too. -/
def discHeight_sub_weilHeight_bounded : Prop :=
  ∀ (Φ : WeilFamily) {g n : ℕ} (stable : 2 < 2 * g + n),
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.genus = g → P.degree = n →
      ∀ w, Φ.IsHeight P w → |P.discHeight - w| ≤ c

/-- For `2 g + n > 2` the infimum that defines the disc height exists. -/
def isGLB_discHeight : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (P : Pair F)
    (stable : 2 < 2 * P.C.genus + P.degree),
    IsGLB {h | P.DiscLe h} P.discHeight

/-- The data over which `Pair.DiscLe` quantifies exist: a coordinate and the polynomial of `Δ`
exactly in genus zero, and an expansion at `x` with the ideal of `Δ` in every genus. -/
def exists_coordinate_and_expansion : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (P : Pair F),
    (P.C.genus = 0 ↔ ∃ u f, P.IsPolynomial u f) ∧ ∃ j I, IsExpansion P.x j ∧ P.IsIdeal j I

/-- The degree of `Δ` is the number of its geometric points: each number field `K ⊇ F` has a finite
extension `E` over which the points above `Δ` are `deg Δ` distinct rational points. The base change
to `E` also has a rational point above `x`. -/
def exists_rational_points_above_divisor : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (P : Pair F)
    (K : Type) [Field K] [NumberField K] [Algebra F K],
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (_ : Algebra K E)
      (_ : IsScalarTower F K E) (C' : SmoothCurve E) (p : C'.X ⟶ P.C.X) (x' : C'.Point)
      (y : Fin P.degree → C'.Point), IsBaseChange p ∧ p x'.centre = P.x.centre ∧ y.Injective ∧
        p ⁻¹' P.Δ = Set.range fun i ↦ (y i).centre

/-- A pair has finitely many primes of bad reduction, so the conductor is a finite sum. -/
def finite_bad_primes : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (P : Pair F),
    P.bad.Finite

/-- A curve with a rational point and no divisor has good reduction exactly where the curve has. So
its conductor does not depend on the point. -/
def isGoodAt_iff_hasGoodReduction : Prop :=
  ∀ {F : Type} [Field F] (P : Pair F) (empty : P.Δ = ∅)
    (O : ValuationSubring F),
    P.IsGoodAt O ↔ P.C.HasGoodReduction O

end Statements
end

section
/-! ### From `src/Theorems/Siegel.lean` -/

open NumberField IsDedekindDomain

namespace Statements

open MvPolynomial Module Real Curve in
open AlgebraicGeometry.Scheme (localRing) in
/-- **Siegel's theorem** (Siegel, 1929; for `S`-integers, Mahler, 1934, in genus one over `ℚ`, and
Lang, 1960). Let `G (x, y) = 0` be a plane curve over a number field `K`, singular or not, which
over an algebraic closure `k` is irreducible and birational to a smooth proper curve `C` of genus
`g`. Let `n` be the number of points at infinity, the points of `C` at which `x` or `y` has a pole.
If `2 g + n > 2` and `S` is a finite set of primes, the curve has finitely many `S`-integral
points. Every geometrically irreducible plane curve other than a vertical line has such a model `C`
(`Theorems.exists_smoothCurve_isPlaneModel`). Only plane curves are treated. -/
def siegel : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k] [IsAlgClosure K k]
    {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field}
    (model : IsPlaneModel (G.map (algebraMap K k)) x y)
    (two_lt : 2 < 2 * C.genus + {Q : C.X | x ∉ localRing Q ∨ y ∉ localRing Q}.encard)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite),
    {P : Fin 2 → K | (∀ j, P j ∈ S.integer K) ∧ eval P G = 0}.Finite

open MvPolynomial Module Real Curve in
open AlgebraicGeometry.Scheme (localRing) in
/-- **Effective Siegel.** In the situation of `siegel`, let `G` have degree at most `δ` and
coefficients of absolute logarithmic height at most `H`, and let `K` have degree `d` and
discriminant `D`. Then the coordinates of an `S`-integral point have height at most
`(225 δ³) ^ (2 · 10⁸) (H + ∑_{v ∈ S} log N(v) / d + log |D| / d)` plus
`(225 δ³ (1 + log d)) ^ (10¹⁵)`; here `log (rootDiscr K) = log |D| / d`. Baker's method gives
effective bounds only for special classes of curves, such as those of genus at most one. -/
def siegel_effective : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k]
    [IsAlgClosure K k] {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field}
    (model : IsPlaneModel (G.map (algebraMap K k)) x y)
    (two_lt : 2 < 2 * C.genus + {Q : C.X | x ∉ localRing Q ∨ y ∉ localRing Q}.encard)
    {δ : ℕ} (degree_le : G.totalDegree ≤ δ)
    {H : ℝ} (height_le : ∀ m, absLogHeight₁ (G.coeff m) ≤ H)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {P : Fin 2 → K}
    (integral : ∀ j, P j ∈ Set.integer (S : Set (HeightOneSpectrum (𝓞 K))) K)
    (on_curve : eval P G = 0) (j : Fin 2),
    absLogHeight₁ (P j) ≤ (225 * δ ^ 3) ^ (2 * 10 ^ 8) *
        (H + (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + log (rootDiscr K)) +
      (225 * δ ^ 3 * (1 + log (finrank ℚ K))) ^ 10 ^ 15

/-- **Siegel's theorem for hyperelliptic equations** (Siegel, 1926, over `ℤ`). Let `f` be a
squarefree polynomial of degree at least three over a number field `K`, and `S` a finite set of
primes. Then `f (x)` is a square in `K` for only finitely many `S`-integers `x` of `K`. -/
def siegel_hyperelliptic : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {f : Polynomial K}
    (squarefree : Squarefree f) (three_le : 3 ≤ f.natDegree)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite),
    {x : K | x ∈ S.integer K ∧ IsSquare (f.eval x)}.Finite

/-- **Siegel's theorem for elliptic curves** (Siegel, 1929; for `S`-integers, Mahler, 1934, over `ℚ`
and Lang, 1960). For a finite set `S` of primes, an elliptic curve over a number field has finitely
many points whose `x`-coordinate is an `S`-integer. -/
def siegel_elliptic : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    [W.IsElliptic] {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite),
    {(x, y) : K × K | x ∈ S.integer K ∧ W.toAffine.Equation x y}.Finite

/-- **Siegel's theorem for elliptic curves over `ℤ`** (Mordell, 1922; Siegel, 1926). A Weierstrass
equation with integer coefficients and nonzero discriminant has finitely many integer solutions. -/
def siegel_elliptic_int : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0),
    {(x, y) : ℤ × ℤ | W.toAffine.Equation x y}.Finite

end Statements
end

section
/-! ### From `src/Theorems/Shafarevich.lean` -/


namespace Statements

open NumberField IsDedekindDomain CategoryTheory Module Real Curve in
/-- **Shafarevich's conjecture for curves** (posed by Shafarevich, 1962; proved by Faltings, 1983).
Let `K` be a number field, `S` a finite set of primes and `g ≥ 2`. Up to isomorphism over `K` there
are finitely many smooth, proper, geometrically integral curves of genus `g` with good reduction
outside `S`. -/
def shafarevich : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    {g : ℕ} (two_le : 2 ≤ g),
    ∃ T : Set (SmoothCurve K), T.Finite ∧ ∀ C : SmoothCurve K, C.genus = g → C.IsGoodOutside S →
      ∃ C' ∈ T, ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom

open NumberField IsDedekindDomain CategoryTheory Module Real Curve in
/-- **Effective Shafarevich.** Let a curve of genus `g ≥ 2` over a number field `K` of degree `d`
and discriminant `D` have good reduction outside a finite set `S` of primes. Then it has a plane
model over `K`, possibly singular: the irreducible equation `G(x, y) = 0` of two generators of its
function field. The degree of `G` is at most `8 g - 8`, and the absolute logarithmic heights of its
coefficients sum to at most `ack 6 (g + d + 2) · (1 + ∑_{v ∈ S} log N(v) + log |D|) / d`, where
`ack` is the Ackermann function. -/
def shafarevich_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (C : SmoothCurve K)
    (two_le : 2 ≤ C.genus) {S : Finset (HeightOneSpectrum (𝓞 K))} (good : C.IsGoodOutside S),
    ∃ (G : MvPolynomial (Fin 2) K) (x y : C.field), IsPlaneModel G x y ∧
      G.totalDegree ≤ 8 * C.genus - 8 ∧
      ∑ m ∈ G.support, absLogHeight₁ (G.coeff m) ≤ ack 6 (C.genus + finrank ℚ K + 2) *
        ((1 + ∑ v ∈ S, log (Ideal.absNorm v.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K)

open WeierstrassCurve in
/-- **Shafarevich's theorem** (1962) over `ℚ`. For a finite set `S` of primes there is a finite set
`T` of curves such that every elliptic curve over `ℚ` with good reduction at all primes outside `S`
is isomorphic over `ℚ` to a member of `T`. Good reduction at `p` is read on a minimal Weierstrass
equation over `ℤ_[p]`. Number fields other than `ℚ` are not covered. -/
def shafarevich_elliptic : Prop :=
  ∀ (S : Finset ℕ),
    ∃ T : Finset (WeierstrassCurve ℚ), ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (∀ (p : ℕ) [Fact p.Prime], p ∉ S →
        ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) →
      ∃ u : VariableChange ℚ, u • E ∈ T

end Statements
end

section
/-! ### From `src/Theorems/BogomolovMiyaokaYau.lean` -/

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Real NodalModel

namespace Statements

/-- **An inequality of arithmetic Bogomolov–Miyaoka–Yau type**, of the shape proposed by Parshin
(1988). For `g ≥ 2`, `d` and `ε > 0` there is a constant `A` as follows; it is not claimed to be
linear in `d`. Let `C` be a curve of genus `g` over a number field `F` of degree at most `d`, with
good reduction outside a finite set `S` of primes, and over the local ring of `F` at each `l ∈ S` a
nodal model with at most `ν l` geometric nodes. Then
`κ ≤ (2 g - 2 + ε) log |D| + (3 + ε) ∑_{l ∈ S} ν l log N(l) + A`, where
`κ = (deg det H⁰(ω²) - deg det H⁰(ω)) / [E : F]` on a stable model over `𝓞 E`. A node counts once,
whatever its thickness; a regular model gives the classical count of double points. Arakelov's
intersection number and metric do not appear, and Parshin's inequality for them is not claimed.
That every such `C` acquires a stable model over some `E` (the stable reduction theorem) is not
proved here; `Theorems.exists_isStable` gives one example. -/
def bogomolov_miyaoka_yau : Prop :=
  ∀ {g : ℕ} (two_le : 2 ≤ g) (d : ℕ) {ε : ℝ} (hε : 0 < ε),
    ∃ A : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (ν : HeightOneSpectrum (𝓞 F) → ℕ)
      (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
      finrank ℚ F ≤ d → C.genus = g → C.IsGoodOutside S →
      (∀ l ∈ S, ∃ (𝒴 : Scheme) (h : 𝒴 ⟶ Spec (.of (l.valuation F).valuationSubring))
        (j : C.X ⟶ 𝒴), IsModel C h j ∧ Nat.card (Node h (IsLocalRing.maximalIdeal _)) ≤ ν l) →
      SmoothCurve.IsBaseChange p → IsStable C' f i →
      (hodgeDegree C' f i 2 - hodgeDegree C' f i 1) / finrank F E ≤
        (2 * g - 2 + ε) * log |(discr F : ℝ)| + (3 + ε) * ∑ l ∈ S, ν l * l.logNorm + A

/-- **An arithmetic canonical class inequality**, of the shape of Vojta's inequality (1988) over
function fields. For `g ≥ 2`, `d` and `ε > 0` there is a constant `A` as follows. Let `C` be a curve
of genus `g` over a number field `F` of degree at most `d`, with good reduction outside a finite set
`S` of primes. Then `κ ≤ (2 g - 2 + ε) (log |D| + ∑_{l ∈ S} log N(l)) + A`, with `κ` as in
`Theorems.bogomolov_miyaoka_yau`. The reduction at the primes of `S` need not be semistable. -/
def canonical_class_inequality : Prop :=
  ∀ {g : ℕ} (two_le : 2 ≤ g) (d : ℕ) {ε : ℝ} (hε : 0 < ε),
    ∃ A : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (C' : SmoothCurve E)
      (p : C'.X ⟶ C.X) (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
      finrank ℚ F ≤ d → C.genus = g → C.IsGoodOutside S →
      SmoothCurve.IsBaseChange p → IsStable C' f i →
      (hodgeDegree C' f i 2 - hodgeDegree C' f i 1) / finrank F E ≤
        (2 * g - 2 + ε) * (log |(discr F : ℝ)| + ∑ l ∈ S, l.logNorm) + A

/-- **Both inequalities for `κ`, with weighted primes and an explicit constant.** Let `C` have
genus `g ≥ 2` over `F` and let `g + [F : ℚ] ≤ s`. Then
`κ ≤ (1 + 1 / s) ((2 g - 2) log |D| + ∑ τ_l log N(l)) + ack 6 (s + 2)`, with the Ackermann function
`ack`. The weight `τ_l` (`reductionWeight`) of a prime `l` of `F` is at most `2 g - 2`, at most
three times the number of geometric nodes of a nodal model at `l`, and zero at the primes of good
reduction (`Theorems.reductionWeight_le`); so the sum is finite
(`Theorems.exists_isGoodOutside`). -/
def bogomolov_miyaoka_yau_explicit : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] {C : SmoothCurve F} (two_le : 2 ≤ C.genus) {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} (base : SmoothCurve.IsBaseChange p) {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C'.X ⟶ 𝒳} (stable : IsStable C' f i) {s : ℕ} (le_s : C.genus + finrank ℚ F ≤ s),
    (hodgeDegree C' f i 2 - hodgeDegree C' f i 1) / finrank F E ≤
      (1 + 1 / s) * ((2 * C.genus - 2) * log |(discr F : ℝ)| +
        ∑ᶠ l, reductionWeight C l * l.logNorm) + ack 6 (s + 2)

/-- **A Szpiro inequality in genus `g ≥ 2`.** For `g ≥ 2`, `d` and `ε > 0` there is a constant `A`
as follows. Let `C` be a curve of genus `g` over a number field `F` of degree at most `d`, with good
reduction outside a finite set `S` of primes. Then the degree of the nodes of a stable model over
`𝓞 E` satisfies `δ ≤ (4 g + 2 + ε) (log |D| + ∑_{l ∈ S} log N(l)) + A`. For `g = 1` the factor would
be the `6 + ε` of Szpiro's conjecture; over function fields `4 g + 2` follows from the canonical
class inequality, Noether's formula and the slope inequality of Cornalba–Harris and Xiao. -/
def szpiro_higher_genus : Prop :=
  ∀ {g : ℕ} (two_le : 2 ≤ g) (d : ℕ) {ε : ℝ} (hε : 0 < ε),
    ∃ A : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (C' : SmoothCurve E)
      (p : C'.X ⟶ C.X) (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
      finrank ℚ F ≤ d → C.genus = g → C.IsGoodOutside S →
      SmoothCurve.IsBaseChange p → IsStable C' f i →
      nodeSum f / finrank F E ≤
        (4 * g + 2 + ε) * (log |(discr F : ℝ)| + ∑ l ∈ S, l.logNorm) + A

/-- **The Szpiro inequality in genus `g ≥ 2` with weighted primes and an explicit constant.** Let
`C` have genus `g ≥ 2` over `F` and let `g + [F : ℚ] ≤ s`. Then `δ` is at most `(2 g + 1) / (g - 1)`
times the bound `(1 + 1 / s) ((2 g - 2) log |D| + ∑ τ_l log N(l)) + ack 6 (s + 2)` of
`Theorems.bogomolov_miyaoka_yau_explicit`. -/
def szpiro_higher_genus_explicit : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] {C : SmoothCurve F} (two_le : 2 ≤ C.genus) {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} (base : SmoothCurve.IsBaseChange p) {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C'.X ⟶ 𝒳} (stable : IsStable C' f i) {s : ℕ} (le_s : C.genus + finrank ℚ F ≤ s),
    nodeSum f / finrank F E ≤ (2 * C.genus + 1) / (C.genus - 1) *
      ((1 + 1 / s) * ((2 * C.genus - 2) * log |(discr F : ℝ)| +
        ∑ᶠ l, reductionWeight C l * l.logNorm) + ack 6 (s + 2))

end Statements
end

section
/-! ### From `src/Theorems/Vojta.lean` -/

open Module NumberField Real TopologicalSpace Growth

namespace Statements

/-- **Vojta's conjecture** for algebraic points of bounded degree (Vojta 1987, there with the factor
`dim V` on the discriminant term; this form 1998; `r = 1` is the Main Conjecture for rational
points). Let `ε > 0` and `r` be given. There is a proper closed subset `Z`, containing the three
supports, such that for every finite set `S` of places of `k` and every choice of Weil functions
there is a constant `C` for which the points `P` outside `Z` over fields `F` of degree at most `r`
over `k` satisfy `m_S(D, P) + h_K(P) ≤ δ_F + ε h_A(P) + C`. The set `Z` may depend on `ε` and
`r`, but not on `S`. -/
def vojta : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] (V : SmoothProperVariety k) {K D A : V.Divisor}
    (canonical : K.IsCanonical) (normalCrossings : D.IsNormalCrossings) (big : A.IsBig)
    {ε : ℝ} (hε : 0 < ε) (r : ℕ),
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
      ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
        K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA →
        ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
          ∀ P : V.Point F, P.pt ∉ Z →
            lD.proximity P S + lK.height P ≤ log (rootDiscr F) + ε * lA.height P + C

/-- **Vojta's conjecture with truncated counting function** (Vojta 1998, "A more general abc
conjecture"). In the setting of `vojta`, outside a proper closed subset `Z` that contains the three
supports, the points of degree at most `r` satisfy
`h_K(P) + h_D(P) ≤ N¹_S(D, P) + δ_F + ε h_A(P) + C`. This is stronger, as `m_S + N¹_S ≤ h_D`. -/
def vojta_truncated : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] (V : SmoothProperVariety k)
    {K D A : V.Divisor} (canonical : K.IsCanonical) (normalCrossings : D.IsNormalCrossings)
    (big : A.IsBig) {ε : ℝ} (hε : 0 < ε) (r : ℕ),
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
      ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
        K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA →
        ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
          ∀ P : V.Point F, P.pt ∉ Z → lK.height P + lD.height P ≤
            lD.truncatedCount P S + log (rootDiscr F) + ε * lA.height P + C

/-- **An inequality of Vojta type for algebraic points of all degrees.** Given `ε > 0` there are a
proper closed subset `Z` and an integer `B` such that, for every `S` and all Weil functions, there
is `C` for which all algebraic points `P` outside `Z` satisfy
`h_K(P) + h_D(P) ≤ N¹_S(D, P) + ε h_A(P) + B ((1 + log [F : ℚ]) ^ B + δ_F) + C`. Neither `Z` nor the
constants depend on the degree; the coefficient `1` (or `1 + ε`) of `δ_F` is not claimed. -/
def vojta_all_degrees : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] (V : SmoothProperVariety k)
    {K D A : V.Divisor} (canonical : K.IsCanonical) (normalCrossings : D.IsNormalCrossings)
    (big : A.IsBig) {ε : ℝ} (hε : 0 < ε),
    ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
      ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
        K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA →
        ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
          lK.height P + lD.height P ≤ lD.truncatedCount P S + ε * lA.height P +
            B * ((1 + log (finrank ℚ F)) ^ B + log (rootDiscr F)) + C

open SmoothProperVariety in
/-- **Vojta's inequality with explicit constants**, relative to a subfield. Let `Δ` present `V`,
`K`, `D`, `A` by equations of size at most `g`, which makes `K` canonical and `A` big; let `D` have
normal crossings and `0 < ε ≤ 1`. Let `M` be a multiple of the factorial of five exponentials (to
base two) of `(400 (g + 1)) ^ 2`, and let the integer `N` be a modulus of three local heights: each
is within `|log ‖N‖_w|` of `-log ‖f‖_w`, for its local equation `f` in `Δ`, where the coordinates
are at most `max (‖M‖_w, ‖M‖_w⁻¹)`. Let `P` be a point over `F`, let `k₀` be any subfield of `F`,
containing `k` or not, and let `E` be at least three exponentials of
`(⌈1 / ε⌉ + 1) ^ 2 ^ ((300 (g + [F : k₀])) ^ 4)`. If `P` is outside the exceptional set of size `E`,
`h_K + h_D ≤ N¹_S + δ_F - δ_{k₀} + ε h_A + E ((1 + log [k₀ : ℚ]) ^ E + δ_{k₀}) + c`, where
`c = 6 log N + ∑ log Norm(v)`, over the primes `v` in `S`. The case `k₀ = ℚ`, with the error
`δ_F + E + c`, is the explicit form of `vojta_truncated`, and `k₀ = F` that of `vojta_all_degrees`.
Presentations and moduli exist, and the exceptional sets are closed and proper
(`exists_presentation`, `exists_hasModulus`, `isClosed_exceptional_and_ne_univ`). The numerals are
not optimised. For `ε > 1` use `ε = 1` and the lower bound `neg_le_height_big`. -/
def vojta_explicit : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}
    {K D A : V.Divisor} (normalCrossings : D.IsNormalCrossings) {g : ℕ} (Δ : Presentation K D A g)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (S : Finset (Place k)) {lK lD lA : V.LocalHeight}
    {M N : ℕ+} (hM : (tower 5 ((400 * (g + 1)) ^ 2)).factorial ∣ M)
    (hK : Δ.atlas.HasModulus K Δ.κ lK M N) (hD : Δ.atlas.HasModulus D Δ.h lD M N)
    (hA : Δ.atlas.HasModulus A Δ.a lA M N)
    {F : Type} [Field F] [NumberField F] [Algebra k F]
    (k₀ : Type) [Field k₀] [NumberField k₀] [Algebra k₀ F]
    {E : ℕ} (hE : tower 3 ((⌈ε⁻¹⌉₊ + 1) ^ 2 ^ (300 * (g + finrank k₀ F)) ^ 4) ≤ E)
    {P : V.Point F} (hP : P.pt ∉ Δ.exceptional E),
    lK.height P + lD.height P ≤
      lD.truncatedCount P S + (log (rootDiscr F) - log (rootDiscr k₀)) + ε * lA.height P +
        E * ((1 + log (finrank ℚ k₀)) ^ E + log (rootDiscr k₀)) +
        6 * log (N : ℕ) + ∑ v ∈ S, v.logNorm

end Statements
end

section
/-! ### From `src/Theorems/BombieriLang.lean` -/

open MvPolynomial NumberField Module FunctionField Size

namespace Statements

/-- **The Bombieri–Lang conjecture** (the weak Lang conjecture; Bombieri 1980 for surfaces, Lang
1986; for curves it is Faltings's theorem). Let `V` be a projective variety of general type and
positive dimension over a number field `K`. For every number field `L ⊇ K` the
`L`-points are not Zariski dense: some form over `K` that does not vanish on the variety vanishes at
all `L`-points. General type is meant birationally, as a property of the function field, so `V` may
be singular. The comparison of `IsGeneralType` with sections of `m K_X` on a smooth projective model
is not formalised. Fermat curves of degree at least four are examples
(`Theorems.exists_fermatCurve_isGeneralType`). -/
def bombieri_lang : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (V : ProjVariety K)
    (dim_pos : 0 < Algebra.trdeg K V.functionField) (generalType : IsGeneralType K V.functionField)
    (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∃ (G : MvPolynomial (Fin (V.M + 1)) K) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
      ∀ x : Fin (V.M + 1) → L, V.IsPoint x → aeval x G = 0

/-- **The strong Lang conjecture** (Lang 1986). Let `V` be a projective variety of general type over
a field `K` finitely generated over `ℚ`, such as a number field. There is one hypersurface `G = 0`
over `K`, not containing `V`, off which `V` has finitely many points over every finitely generated
field `L ⊇ K`. That the exceptional set is Lang's special set, the closure of the images of
nonconstant rational maps from abelian varieties, is not claimed. -/
def bombieri_lang_strong : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    (V : ProjVariety K) (generalType : IsGeneralType K V.functionField),
    ∃ (G : MvPolynomial (Fin (V.M + 1)) K) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
      ∀ (L : Type) [Field L] [Algebra K L] [Algebra.EssFiniteType K L],
        {x : Projectivization L (Fin (V.M + 1) → L) |
          V.IsPoint x.rep ∧ aeval x.rep G ≠ 0}.Finite

/-- **Bombieri–Lang with a bound for heights.** Let `V ⊆ ℙ^M` be of general type over a number field
`K`, and let the chart `x_b ≠ 0` have size `g`. At a point `x` of the chart over a number field
`L ⊇ K`, either the parameters are a zero of a nonzero integer polynomial of size `ack 8 (g + 1)`,
or the logarithmic height of `x` relative to `L` (`[L : ℚ]` times the absolute height) is at most
`ack 8 (g + [L : ℚ] + 1) · (1 + log |D_L|)`. The first case describes finitely many hypersurfaces
that do not contain `V` and do not depend on `L`. Add the hyperplane `x_b = 0` to them: by
Northcott's theorem this is an effective form of `Theorems.bombieri_lang_strong` for number
fields. -/
def bombieri_lang_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (V : ProjVariety K)
    (generalType : IsGeneralType K V.functionField) {g n : ℕ} {b : Fin (V.M + 1)}
    (chart : X b ∉ V.ideal) (T : Fin n → Fin (V.M + 1)) (M_le : V.M ≤ g)
    (independent : AlgebraicIndependent ℚ (V.affineCoord chart ∘ T))
    (size : ∀ i, IsAlgebraicOfSize g (V.affineCoord chart ∘ T) (V.affineCoord chart i))
    (L : Type) [Field L] [NumberField L] [Algebra K L] (x : Fin (V.M + 1) → L)
    (point : V.IsPoint x) (in_chart : x b ≠ 0),
    HasRelationOfSize (ack 8 (g + 1)) (fun l ↦ x (T l) / x b) ∨
      Height.logHeight x ≤ ack 8 (g + finrank ℚ L + 1) * (1 + Real.log |(discr L : ℝ)|)

/-- **Bombieri–Lang with an explicit hypersurface.** Let `V ⊆ ℙ^M` be of general type and dimension
`n > 0` over a number field `K`, with a chart of size `g`. For all `d` and `D` there is an integer
form `Ψ` of size `(D + 2) ^ ack 9 (g + d + 1)` that does not vanish on `V` and vanishes at all
points of `V` over all number fields `L ⊇ K` with `[L : ℚ] ≤ d` and `|D_L| ≤ D`. -/
def bombieri_lang_explicit : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (V : ProjVariety K)
    (generalType : IsGeneralType K V.functionField) {g n : ℕ} (dim_pos : 0 < n)
    {b : Fin (V.M + 1)} (chart : X b ∉ V.ideal) (T : Fin n → Fin (V.M + 1)) (M_le : V.M ≤ g)
    (independent : AlgebraicIndependent ℚ (V.affineCoord chart ∘ T))
    (size : ∀ i, IsAlgebraicOfSize g (V.affineCoord chart ∘ T) (V.affineCoord chart i))
    (d D : ℕ),
    ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
      PolySizeLE ((D + 2) ^ ack 9 (g + d + 1)) Ψ ∧ map (Int.castRingHom K) Ψ ∉ V.ideal ∧
      ∀ (L : Type) [Field L] [NumberField L] [Algebra K L], finrank ℚ L ≤ d →
        (discr L).natAbs ≤ D → ∀ x : Fin (V.M + 1) → L, V.IsPoint x → aeval x Ψ = 0

/-- Every chart has some size, so the explicit bounds apply to every variety. If the chart
`x_b ≠ 0` meets `V`, some of the `xᵢ / x_b` form a transcendence basis of the function field over
`ℚ`, and for all large `g` all `xᵢ / x_b` satisfy integer equations of size `g` over them. -/
def exists_chart_size : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (V : ProjVariety K)
    {b : Fin (V.M + 1)} (chart : X b ∉ V.ideal),
    ∃ (n : ℕ) (T : Fin n → Fin (V.M + 1)), IsTranscendenceBasis ℚ (V.affineCoord chart ∘ T) ∧
      ∀ᶠ g in Filter.atTop, V.M ≤ g ∧
        ∀ i, IsAlgebraicOfSize g (V.affineCoord chart ∘ T) (V.affineCoord chart i)

end Statements
end

section
/-! ### From `src/Theorems/UniformBombieriLang.lean` -/

open MvPolynomial IntermediateField AffineVariety FunctionField

namespace Statements

/-- **Uniform Bombieri–Lang.** For each `d` there is a bound `B` with the following property. Let
`X` be an irreducible affine variety over `ℂ`, cut out by polynomials of degree at most `d` in at
most `d` variables, that is of general type and positive dimension or dominates such a variety. For
each number field `K ⊆ ℂ` of degree at most `d`, a hypersurface of degree at most `B` contains
`X(K)` but not `X`. The hypersurface may depend on `K`. For a fixed field, uniformity of this kind
was deduced from Lang's conjecture by Caporaso, Harris and Mazur (1997) for curves, and by Hassett
(1996) and Abramovich (1997) in higher dimension. -/
def bombieri_lang_uniform : Prop :=
  ∀ (d : ℕ),
    ∃ B : ℕ, ∀ N ≤ d, ∀ X : Set (Fin N → ℂ), IsCutOutInDegree d X → DominatesGeneralType X →
      ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ], Module.finrank ℚ K ≤ d →
        ∃ P : MvPolynomial (Fin N) ℂ, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
          ∀ x ∈ X, (∀ i, x i ∈ Set.range (algebraMap K ℂ)) → eval x P = 0

/-- **Uniform Bombieri–Lang, explicit and over larger fields.** Let `X ⊆ kᴺ` be cut out in degree at
most `d ≥ N`, and let `K ⊆ k` have degree at most `d` over a purely transcendental extension `ℚ(t)`.
If `X` is irreducible and dominates a variety of general type and positive dimension, then a
hypersurface of degree at most `ack 9 (d + 2)` contains `X(K)` but not `X`. No bound for the height
of the hypersurface is claimed. -/
def bombieri_lang_uniform_explicit : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {d N : ℕ} (N_le : N ≤ d) {t : Set k} (independent : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (adjoin ℚ t) k) (degree_le : Module.rank (adjoin ℚ t) K ≤ d)
    {X : Set (Fin N → k)} (cutOut : IsCutOutInDegree d X) (dominates : DominatesGeneralType X),
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ ack 9 (d + 2) ∧
      (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ X, (∀ i, x i ∈ K) → eval x P = 0

/-- **A uniform cover of the rational points.** Let `X ⊆ kᴺ` be any closed set cut out in degree at
most `d ≥ N`, and let `K ⊆ k` have degree at most `d` over a purely transcendental extension `ℚ(t)`.
Then `X(K)` is covered by at most `ack 9 (d + 1)` irreducible subvarieties of `X`, each cut out in
degree at most `ack 9 (d + 1)`, none of which dominates a variety of general type and positive
dimension. Points are such subvarieties. The cover may depend on `K`. -/
def bombieri_lang_uniform_cover : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {d N : ℕ} (N_le : N ≤ d) {t : Set k} (independent : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (adjoin ℚ t) k) (degree_le : Module.rank (adjoin ℚ t) K ≤ d)
    {X : Set (Fin N → k)} (cutOut : IsCutOutInDegree d X),
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ack 9 (d + 1) ∧
      {x ∈ X | ∀ i, x i ∈ K} ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, Z ⊆ X ∧ (vanishingIdeal k Z).IsPrime ∧ IsCutOutInDegree (ack 9 (d + 1)) Z ∧
        ¬ DominatesGeneralType Z

/-- **Uniform boundedness of the number of rational points.** Let `X ⊆ kᴺ` be cut out in degree at
most `d ≥ N`, and let `K ⊆ k` have degree at most `d` over a purely transcendental extension `ℚ(t)`.
Let every irreducible subvariety of `X`, given by its generic point `ξ`, be of general type, as for
a curve of genus at least two. Then `X(K)` has at most `ack 9 (d + 1)` points. A uniform bound was
deduced from Lang's conjecture by Caporaso, Harris and Mazur (1997) and Pacelli (1997) for curves,
and by Abramovich and Voloch (1996) with Abramovich (1997) for such varieties. -/
def bombieri_lang_uniform_count : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {d N : ℕ} (N_le : N ≤ d) {t : Set k} (independent : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (adjoin ℚ t) k) (degree_le : Module.rank (adjoin ℚ t) K ≤ d)
    {X : Set (Fin N → k)} (cutOut : IsCutOutInDegree d X)
    (generalType : ∀ (L : Type) [Field L] [Algebra k L], ∀ ξ ∈ zeroLocus L (vanishingIdeal k X),
      IsGeneralType k (adjoin k (Set.range ξ))),
    {x ∈ X | ∀ i, x i ∈ K}.encard ≤ ack 9 (d + 1)

end Statements
end

section
/-! ### From `src/Theorems/LangVojta.lean` -/

open MvPolynomial NumberField IsDedekindDomain Module Height FunctionField Size

namespace Statements

/-- **The Lang–Vojta conjecture.** Let `X ∖ D` be of logarithmic general type and positive dimension
over a number field `k`. Let `L ⊇ k` be a number field and `S` a finite set of primes of `L`. The
`S`-integral points of `X ∖ D` over `L`, those that meet `D` at no prime outside `S`, are not
Zariski dense: some form that does not vanish on `X` vanishes at all of them. For curves this is
the theorem of Siegel, Mahler and Faltings. If `D = X` there are no integral points. The comparison
of `IsLogGeneralType` with sections of `m (K + D)` on a smooth model is not formalised. -/
def lang_vojta : Prop :=
  ∀ {k K ρ : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [Finite ρ]
    {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤) (dim_pos : 0 < Algebra.trdeg k K)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (homogeneous : ∀ j, (B j).IsHomogeneous (e j))
    (logGeneralType : IsLogGeneralType k K (commonZeroValuations x B e))
    (L : Type) [Field L] [NumberField L] [Algebra k L] (S : Finset (HeightOneSpectrum (𝓞 L))),
    ∃ (G : MvPolynomial (Fin (M + 1)) k) (d : ℕ), G.IsHomogeneous d ∧ aeval x G ≠ 0 ∧
      ∀ y : Fin (M + 1) → L, IsProjectiveSpecialization k x y →
        (∀ v ∉ S, (v.valuation L).valuationSubring ∉ commonZeroValuations y B e) →
        aeval y G = 0

/-- **The strong Lang–Vojta conjecture over finitely generated fields.** Let `X ∖ D` be of
logarithmic general type over a field `k` that is finitely generated over `ℚ`. There is one
hypersurface `G = 0` over `k`, not containing `X`, such that for every finitely generated field
`L ⊇ k` and every finite set `T ⊆ L` only finitely many `T`-integral points over `L` lie off
`G = 0`. A point is `T`-integral if it meets `D` at no valuation ring of `L` that contains `T`. The
boundary `1 = 0` is empty, which gives `Theorems.bombieri_lang_strong`. That the exceptional set
is the closure of the images of semiabelian varieties is not claimed. -/
def lang_vojta_strong : Prop :=
  ∀ {k K ρ : Type} [Field k] [CharZero k] [Algebra.EssFiniteType ℚ k]
    [Field K] [Algebra k K] [Finite ρ] {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (homogeneous : ∀ j, (B j).IsHomogeneous (e j))
    (logGeneralType : IsLogGeneralType k K (commonZeroValuations x B e)),
    ∃ (G : MvPolynomial (Fin (M + 1)) k) (d : ℕ), G.IsHomogeneous d ∧ aeval x G ≠ 0 ∧
      ∀ (L : Type) [Field L] [Algebra k L] [Algebra.EssFiniteType k L] (T : Finset L),
        {y : Projectivization L (Fin (M + 1) → L) | IsProjectiveSpecialization k x y.rep ∧
          aeval y.rep G ≠ 0 ∧ ∀ O : ValuationSubring L, (∀ c ∈ T, c ∈ O) →
            O ∉ commonZeroValuations y.rep B e}.Finite

/-- **An explicit Lang–Vojta inequality.** Let `X ⊆ ℙ^M` and the forms that cut out `D ≠ X` have
size `g ≥ M` over a number field `k`, where `X` has the transcendence basis `x (T l)` as
parameters, and let `X ∖ D` be of logarithmic general type. Let `y` be a point of `X` with
`y₀ ≠ 0` over a number field `F ⊇ k`. Either the parameters `y_(T l) / y₀` satisfy a nonzero
integer polynomial of size `ack 8 (g + 1)`, so that `y` lies on one of finitely many hypersurfaces
that do not contain `X` and do not depend on `F`, or its height is bounded linearly by the truncated
counting function and `1 + log |D_F|`; only the factor of the latter depends on `[F : ℚ]`.
This is an inequality of Vojta's type with large factors in place of `1 + ε`; for `ℙ¹` minus
`0`, `1`, `∞` it is a weak but effective form of the `abc` conjecture. For `y ∈ D` the counting
function is read as `0`. -/
def lang_vojta_effective : Prop :=
  ∀ {k K ρ : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    {g M n : ℕ} (M_le : M ≤ g) {x : Fin (M + 1) → K} {T : Fin n → Fin (M + 1)}
    (size : IsGenericPointOfSize k g x T) {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ AlgebraicPolySizeLE g (B j))
    (proper : ∃ j, aeval x (B j) ≠ 0)
    (logGeneralType : IsLogGeneralType k K (commonZeroValuations x B e))
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F}
    (point : IsProjectiveSpecialization k x y) (chart : y 0 ≠ 0),
    HasRelationOfSize (ack 8 (g + 1)) (fun l ↦ y (T l) / y 0) ∨
      logHeight y ≤ ack 8 (g + 1) * boundaryPrimeSum y B e +
        ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|)

/-- **Points of large height lie on small subvarieties that are not of logarithmic general type.**
Let forms of size `g ≥ M` cut out `D ⊆ ℙ^M`, and let `y ∉ D` be a point with `y₀ ≠ 0` over a
number field `F ⊇ k`. Either `y` satisfies the bound of `Theorems.lang_vojta_effective`, or it
lies on a variety `Z` over `k` of positive dimension and size `ack 8 (g + 1)` such that `Z ∖ D` is
not of logarithmic general type. Moreover `Z` satisfies all affine equations of size `g` that
`y` satisfies, so it lies in every variety through `y` that is cut out by such equations. These
`Z` stand in for Lang's special set; it is not claimed that they are covered by images of
algebraic groups. -/
def lang_vojta_special_set : Prop :=
  ∀ {k ρ : Type} [Field k] [NumberField k] {g M : ℕ} (M_le : M ≤ g)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ AlgebraicPolySizeLE g (B j))
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F} (chart : y 0 ≠ 0)
    (off_boundary : ∃ j, aeval y (B j) ≠ 0),
    logHeight y ≤ ack 8 (g + 1) * boundaryPrimeSum y B e +
        ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (n : ℕ) (x : Fin (M + 1) → K)
        (T : Fin n → Fin (M + 1)), 0 < n ∧ IsGenericPointOfSize k (ack 8 (g + 1)) x T ∧
        IsProjectiveSpecialization k x y ∧
        (∀ P : MvPolynomial (Fin (M + 1)) k, AlgebraicPolySizeLE g P →
          aeval (fun i ↦ y i / y 0) P = 0 → aeval x P = 0) ∧
        ¬ IsLogGeneralType k K (commonZeroValuations x B e)

/-- **Points of large height lie on small subvarieties that are not of general type**, the case of
`Theorems.lang_vojta_special_set` without boundary. The exceptional variety satisfies all affine
equations of size `g` that `y` satisfies. So on a variety cut out by equations of size `g`, all of
whose subvarieties over `k` are of general type, every point with `y₀ ≠ 0` satisfies the height
bound. -/
def lang_special_set : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] {g M : ℕ} (M_le : M ≤ g)
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F} (chart : y 0 ≠ 0),
    logHeight y ≤ ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (n : ℕ) (x : Fin (M + 1) → K)
        (T : Fin n → Fin (M + 1)), 0 < n ∧ IsGenericPointOfSize k (ack 8 (g + 1)) x T ∧
        IsProjectiveSpecialization k x y ∧
        (∀ P : MvPolynomial (Fin (M + 1)) k, AlgebraicPolySizeLE g P →
          aeval (fun i ↦ y i / y 0) P = 0 → aeval x P = 0) ∧
        ¬ IsGeneralType k K

/-- **Hyperbolic implies general type**, as conjectured by Kobayashi and Lang. Let `X` be an
irreducible projective variety over a countable field `k ⊆ ℂ`; every complex variety is defined over
such a field. If every entire curve in `X(ℂ)` is constant, then `X` is of general type. No converse
is claimed (Lang, Green–Griffiths), nor Kobayashi's form, that the canonical bundle of a smooth `X`
is ample. The case `k = ℂ` needs a descent to a countable field of definition, which is not part of
the statement. -/
def kobayashi_lang : Prop :=
  ∀ {k K : Type} [Field k] [Countable k] [Algebra k ℂ] [Field K] [Algebra k K]
    {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤)
    (hyperbolic : IsBrodyHyperbolic {Y | IsProjectiveSpecialization k x Y}),
    IsGeneralType k K

/-- **Hyperbolic implies logarithmic general type**, modulo a hypersurface. Let `X` be an
irreducible projective variety over a countable field `k ⊆ ℂ` with boundary `D ≠ X`. If
`(X ∖ D)(ℂ)` is Kobayashi hyperbolic modulo a hypersurface `h = 0` that does not contain `X`, then
`X ∖ D` is of logarithmic general type. If `h` is not homogeneous, read for the hypersurface the
common zeros of its homogeneous components. No converse is claimed. -/
def kobayashi_lang_logarithmic : Prop :=
  ∀ {k K ρ : Type} [Field k] [Countable k] [Algebra k ℂ] [Field K]
    [Algebra k K] [Finite ρ] {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (homogeneous : ∀ j, (B j).IsHomogeneous (e j)) (proper : ∃ j, aeval x (B j) ≠ 0)
    {h : MvPolynomial (Fin (M + 1)) k} (h_ne : aeval x h ≠ 0)
    (hyperbolic : IsHyperbolicModulo
      {Y | IsProjectiveSpecialization k x Y ∧ ∃ j, aeval Y (B j) ≠ 0} {Y | aeval Y h = 0}),
    IsLogGeneralType k K (commonZeroValuations x B e)

/-- **Lang's conjecture on hyperbolic varieties.** Let `X` be the projective variety over a number
field `k ⊆ ℂ` cut out by the forms in `E`; it may be reducible. If every entire curve in `X(ℂ)` is
constant, then `X` has finitely many points over every number field `L ⊇ k`. The converse is not
claimed. -/
def lang_hyperbolic : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] [Algebra k ℂ] {N : ℕ}
    {E : Set (MvPolynomial (Fin N) k)} (homogeneous : ∀ P ∈ E, ∃ a, P.IsHomogeneous a)
    (hyperbolic : IsBrodyHyperbolic {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0})
    (L : Type) [Field L] [NumberField L] [Algebra k L],
    {y : Projectivization L (Fin N → L) | ∀ P ∈ E, aeval y.rep P = 0}.Finite

/-- **An explicit height bound on hyperbolic projective varieties.** Let `X ⊆ ℙ^M` be cut out by
forms of size `g ≥ M` over a number field `k ⊆ ℂ`, and let every entire curve in `X(ℂ)` be constant.
Then the height of every point over a number field `F ⊇ k` is at most `1 + log |D_F|` times
a factor that depends on `g` and `[F : ℚ]` only. -/
def lang_hyperbolic_effective : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] [Algebra k ℂ] {g M : ℕ}
    (M_le : M ≤ g) {E : Set (MvPolynomial (Fin (M + 1)) k)}
    (equations : ∀ P ∈ E, (∃ a, P.IsHomogeneous a) ∧ AlgebraicPolySizeLE g P)
    (hyperbolic : IsBrodyHyperbolic {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0})
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F} (y_ne : y ≠ 0)
    (on_variety : ∀ P ∈ E, aeval y P = 0),
    logHeight y ≤ ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|)

/-- **An explicit height bound on hyperbolic varieties with boundary.** Let `X ⊆ ℙ^M` and `D` be cut
out by forms of size `g ≥ M` over a number field `k ⊆ ℂ`. Let `(X ∖ D)(ℂ)` be Kobayashi hyperbolic
modulo a hypersurface `h = 0` over `k`, of any size. Then every point of `X ∖ D` off this
hypersurface, over a number field `F ⊇ k`, satisfies the bound of `Theorems.lang_vojta_effective`.
The form `1` gives the empty boundary, or the empty hypersurface. -/
def lang_vojta_hyperbolic_effective : Prop :=
  ∀ {k ρ : Type} [Field k] [NumberField k] [Algebra k ℂ]
    [Finite ρ] {g M : ℕ} (M_le : M ≤ g) {E : Set (MvPolynomial (Fin (M + 1)) k)}
    (equations : ∀ P ∈ E, (∃ a, P.IsHomogeneous a) ∧ AlgebraicPolySizeLE g P)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ AlgebraicPolySizeLE g (B j))
    {h : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (h_homogeneous : h.IsHomogeneous a)
    (hyperbolic : IsHyperbolicModulo
      {Y | Y ≠ 0 ∧ (∀ P ∈ E, aeval Y P = 0) ∧ ∃ j, aeval Y (B j) ≠ 0} {Y | aeval Y h = 0})
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F} (y_ne : y ≠ 0)
    (on_variety : ∀ P ∈ E, aeval y P = 0) (off_boundary : ∃ j, aeval y (B j) ≠ 0)
    (h_ne : aeval y h ≠ 0),
    logHeight y ≤ ack 8 (g + 1) * boundaryPrimeSum y B e +
      ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|)

open PolynomialCode in
/-- **The height bound on a hyperbolic variety is computable.** There is a computable function `C`
with this property. Let the code `w`, with all its variables read as one variable, give an
irreducible polynomial over `ℚ` with a complex root `θ`. Let the lists of codes `G` and `H` give
cones in `ℂ^N` over `ℤ[θ]`, that is, closed subsets `X` and `Z` of `ℙ^(N-1)`, which may be reducible
or empty. Let `X(ℂ)` be Kobayashi hyperbolic modulo `Z(ℂ)`. Then over each number field `F` with a
root `t` of `w` in place of `θ`, the points of `X` off `Z` have height at most
`C (N, w, G, [F : ℚ]) (1 + log |D_F|)`. It is not claimed that hyperbolicity can be decided. -/
def lang_hyperbolic_computable : Prop :=
  ∃ C : ℕ × PolynomialCode × List PolynomialCode × ℕ → ℕ, Computable C ∧
      ∀ (N : ℕ) (w : PolynomialCode) (G H : List PolynomialCode) (θ : ℂ),
        Irreducible (w.val fun _ ↦ (Polynomial.X : Polynomial ℚ)) → w.val (fun _ ↦ θ) = 0 →
        (∀ c : ℂ, ∀ Y ∈ zeroSet θ N G, c • Y ∈ zeroSet θ N G) →
        (∀ c : ℂ, ∀ Y ∈ zeroSet θ N H, c • Y ∈ zeroSet θ N H) →
        IsHyperbolicModulo (zeroSet θ N G \ {0}) (zeroSet θ N H) →
        ∀ (F : Type) [Field F] [NumberField F] (t : F), w.val (fun _ ↦ t) = 0 →
          ∀ y ∈ zeroSet t N G \ zeroSet t N H,
            logHeight y ≤ C (N, w, G, finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Statements
end

section
/-! ### From `src/Theorems/ShafarevichVarieties.lean` -/

open MvPolynomial NumberField IsDedekindDomain Module Real Height ProjectiveIdeal
open Ideal (absNorm)

namespace Statements

/-- **The Shafarevich conjecture for hypersurfaces** (formulated by Javanpeykar and Loughran, 2017).
Let `d ≥ 3`. Up to scaling and linear changes of variables over `K` there are finitely many forms of
degree `d` in `n` variables with good reduction outside `S`. The case of binary forms goes back to
Birch and Merriman (1972). -/
def shafarevich_hypersurfaces : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) {d : ℕ} (three_le : 3 ≤ d),
    ∃ T : Finset (MvPolynomial (Fin n) K),
      ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d → (∀ v ∉ S, F.HasGoodReduction v) →
        ∃ (a : Kˣ) (g : GL (Fin n) K), a • aeval g.val.toMvPolynomial F ∈ T

/-- **The Shafarevich conjecture for hypersurfaces, with a count.** The number of classes is at most
`exp (κ c)`, where `κ = (2 [K : ℚ]) ^ ack 8 (n + d)` and `c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
def shafarevich_hypersurfaces_count : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) {d : ℕ} (three_le : 3 ≤ d),
    ∃ T : Finset (MvPolynomial (Fin n) K),
      T.card ≤ exp ((2 * finrank ℚ K) ^ ack 8 (n + d) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)) ∧
      ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d → (∀ v ∉ S, F.HasGoodReduction v) →
        ∃ (a : Kˣ) (g : GL (Fin n) K), a • aeval g.val.toMvPolynomial F ∈ T

/-- **A height bound of Szpiro type for hypersurfaces.** A form of degree `d ≥ 3` in `n` variables
with good reduction outside `S` has, after scaling and a linear change of variables over `K`,
coefficients of height at most `κ c`, where `κ = (2 [K : ℚ]) ^ ack 8 (n + d)` and
`c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
def shafarevich_hypersurfaces_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {n d : ℕ} (three_le : 3 ≤ d)
    {F : MvPolynomial (Fin n) K} (homogeneous : F.IsHomogeneous d)
    (good : ∀ v ∉ S, F.HasGoodReduction v),
    ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
      logHeight₁ ((a • aeval g.val.toMvPolynomial F).coeff α) ≤ (2 * finrank ℚ K) ^ ack 8 (n + d) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)

/-- **A Shafarevich theorem for embedded varieties of general type.** The smooth, geometrically
integral varieties of general type and dimension `n` in `ℙ^(N-1)` over `K` that are cut out by forms
of degree `d` and have good reduction outside `S` lie in finitely many birational classes over `K`.
Good reduction is that of the embedded variety: the closure in projective space is smooth after a
linear change of coordinates that may depend on the prime. -/
def shafarevich_generalType : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N n d : ℕ),
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      ∀ I, IsSmoothVariety n d I → IsOfGeneralType I →
        (∀ v ∉ S, HasSmoothReduction n I v) → ∃ J ∈ T, IsSmoothVariety n d J ∧ Birational I J

/-- **The number of birational classes** in `shafarevich_generalType` is at most `exp (κ c)`, where
`κ = (2 [K : ℚ]) ^ ack (3 N + 10) (N + d + 2)` and `c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
def shafarevich_generalType_count : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N n d : ℕ),
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      T.card ≤ exp ((2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)) ∧
      ∀ I, IsSmoothVariety n d I → IsOfGeneralType I →
        (∀ v ∉ S, HasSmoothReduction n I v) → ∃ J ∈ T, IsSmoothVariety n d J ∧ Birational I J

/-- **A height bound of Szpiro type for varieties of general type.** A variety as in
`shafarevich_generalType` is birational over `K` to an affine hypersurface `χ = 0` of dimension `n`:
its function field `R` has `n + 1` generators `t` whose relations are the multiples of `χ`. The
degree of `χ` is at most `E = ack (3 N + 10) (N + d + 2)`, and its coefficients have height at most
`(2 [K : ℚ]) ^ E · c` with `c = 1 + ∑_{v ∈ S} log N v + log |D|`. The hypersurface may be singular,
and nothing is said about the height of the given embedding. -/
def shafarevich_generalType_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {N n d : ℕ} {I : Ideal (MvPolynomial (Fin N) K)}
    (smooth : IsSmoothVariety n d I) (generalType : IsOfGeneralType I)
    (good : ∀ v ∉ S, HasSmoothReduction n I v),
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R) (t : Fin (n + 1) → R)
      (χ : MvPolynomial (Fin (n + 1)) K),
      IsGenericZero I x ∧ IntermediateField.adjoin K (Set.range t) = ⊤ ∧
      χ ≠ 0 ∧ (∀ P, aeval t P = 0 ↔ χ ∣ P) ∧
      χ.totalDegree ≤ ack (3 * N + 10) (N + d + 2) ∧
      ∀ α, logHeight₁ (χ.coeff α) ≤ (2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)

/-- **The Shafarevich conjecture for embedded canonically polarised varieties.** The smooth,
geometrically integral varieties of dimension `n` in `ℙ^(N-1)` over `K` with ample canonical class
that are cut out by forms of degree `d` and have good reduction outside `S`, as embedded varieties,
lie in finitely many isomorphism classes over `K`. The embedding need not be pluricanonical, and the
reductions need not be canonically polarised. The bounds `N` and `d` stand in for a fixed Hilbert
polynomial; the passage from abstract smooth models to embedded ones is not formalised. For curves
this is the embedded form of the conjecture of Shafarevich (1962) proved by Faltings (1983). -/
def shafarevich_canonicallyPolarised : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N n d : ℕ),
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      ∀ I, IsSmoothVariety n d I → IsCanonicallyPolarised n I →
        (∀ v ∉ S, HasSmoothReduction n I v) → ∃ J ∈ T, IsSmoothVariety n d J ∧ Isomorphic I J

/-- **The number of isomorphism classes** in `shafarevich_canonicallyPolarised` is at most
`exp (κ c)`, where `κ = (2 [K : ℚ]) ^ ack (3 N + 10) (N + d + 2)` and
`c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
def shafarevich_canonicallyPolarised_count : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N n d : ℕ),
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      T.card ≤ exp ((2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)) ∧
      ∀ I, IsSmoothVariety n d I → IsCanonicallyPolarised n I →
        (∀ v ∉ S, HasSmoothReduction n I v) → ∃ J ∈ T, IsSmoothVariety n d J ∧ Isomorphic I J

/-- **The Shafarevich conjecture for embedded minimal surfaces of general type.** The smooth,
geometrically integral surfaces of general type in `ℙ^(N-1)` over `K` with semiample canonical class
(for these surfaces this means minimal) that are cut out by forms of degree `d` and have good
reduction outside `S`, as embedded varieties, lie in finitely many isomorphism classes over `K`. -/
def shafarevich_minimalSurfaces : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N d : ℕ),
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      ∀ I, IsSmoothVariety 2 d I → IsOfGeneralType I → HasSemiampleCanonicalClass 2 I →
        (∀ v ∉ S, HasSmoothReduction 2 I v) → ∃ J ∈ T, IsSmoothVariety 2 d J ∧ Isomorphic I J

/-- **The number of isomorphism classes** in `shafarevich_minimalSurfaces` is at most `exp (κ c)`,
where `κ = (2 [K : ℚ]) ^ ack (3 N + 10) (N + d + 2)` and `c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
def shafarevich_minimalSurfaces_count : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N d : ℕ),
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      T.card ≤ exp ((2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)) ∧
      ∀ I, IsSmoothVariety 2 d I → IsOfGeneralType I → HasSemiampleCanonicalClass 2 I →
        (∀ v ∉ S, HasSmoothReduction 2 I v) → ∃ J ∈ T, IsSmoothVariety 2 d J ∧ Isomorphic I J

end Statements
end

section
/-! ### From `src/Theorems/Faltings.lean` -/

open NumberField Height Module MvPolynomial AbelianVariety

namespace Statements

/-- **Faltings' theorem** (1991, 1994; conjectured by Lang). Let `X` be a closed subset of an
abelian variety `A` over a number field `K`. Then `X(K)` is a finite union of cosets of subgroups
of `A(K)`. This is equivalent to the form with translates of abelian subvarieties: the Zariski
closure of such a coset lies in `X` and is a finite union of translates of an abelian subvariety
(classical; not proved here). Finitely many cosets of connected algebraic subgroups of `A(K̄)`,
inside `X` and containing `X(K)`, come from `faltings_logForms` with the existence theorems
below. -/
def faltings : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {X : Set A.toOver.left} (closed : IsClosed X),
    ∃ cosets : Finset (A.RationalPoint × AddSubgroup A.RationalPoint),
      ∀ P : A.RationalPoint, P ∈ A.pointsIn X K ↔ ∃ c ∈ cosets, P - c.1 ∈ c.2

/-- **Faltings' finiteness theorem** (1991). A closed subset of an abelian variety that contains no
coset of an infinite subgroup of `A(K̄)` (classically: no translate of a nonzero abelian subvariety
over `K̄`) has finitely many points over the number field `K`. -/
def faltings_finite : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [Algebra K E]
    [IsAlgClosure K E] {A : AbelianVariety K} {X : Set A.toOver.left}
    (closed : IsClosed X)
    (no_coset : ∀ Q (H : AddSubgroup (A.points (algebraMap K E))),
      (∀ b ∈ H, Q + b ∈ A.pointsIn X E) → Finite H),
    (A.pointsIn X K).Finite

/-- **The Mordell–Lang conjecture** for finitely generated groups of algebraic points (Faltings
1994). Let `X` be a closed subset of an abelian variety over a number field, and `Γ` a finitely
generated subgroup of `A(K̄)`. Then `X ∩ Γ` is a finite union of cosets of subgroups of `Γ`. Groups
of finite rank that are not finitely generated (so the Manin–Mumford case) and transcendental
points are not treated here, and `X` is defined over the ground field, which can be enlarged. -/
def mordell_lang : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [Algebra K E]
    [IsAlgClosure K E] {A : AbelianVariety K} {X : Set A.toOver.left}
    (closed : IsClosed X) {Γ : AddSubgroup (A.points (algebraMap K E))} (fg : Γ.FG),
    ∃ cosets : Finset (Γ × AddSubgroup Γ),
      ∀ P : Γ, P.1 ∈ A.pointsIn X E ↔ ∃ c ∈ cosets, P - c.1 ∈ c.2

/-- **Effective Faltings theorem.** Let `V ⊆ A(K̄)` be the set of points of a subvariety of an
abelian variety in `ℙ^r`, cut out in `ℙ^r` by forms `e` over `K`. Let `g` bound their degrees and
their number plus `r`, and let `H ≥ 0` bound the heights of their coefficients. A point of `V`
with coordinates `z` in `K` lies on a coset of an infinite subgroup inside `V`, or
  `h(z) ≤ a(g) H + a(g + [K : ℚ]) (1 + log |disc K|)`,
where `a(g) = ack 8 (g + 5)` is a value of Ackermann's function. Heights are relative to `K`, and
the group law does not enter the bound. Faltings' proof gives no such bound. Nothing is claimed on
the number or the heights of the infinite cosets. Every closed subset has such equations
(`exists_equations_and_subtraction_laws`). -/
def faltings_effective : Prop :=
  ∀ {K E ι : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    [IsAlgClosure K E] [Fintype ι] {A : AbelianVariety K} {r : ℕ} (c : A.ClosedEmbedding (r + 1))
    {e : ι → MvPolynomial (Fin (r + 1)) K} {V : Set (A.points (algebraMap K E))}
    (cuts : c.CutsOut e V) {g : ℕ} (card_le : Fintype.card ι + r ≤ g)
    (degree_le : ∀ i, (e i).totalDegree ≤ g) {H : ℝ} (nonneg : 0 ≤ H)
    (height_le : ∀ i m, logHeight₁ ((e i).coeff m) ≤ H) {P : A.points (algebraMap K E)}
    (mem : P ∈ V) {z : Fin (r + 1) → K} (coordinates : c.HasCoordinates P (algebraMap K E ∘ z)),
    (∃ B : AddSubgroup (A.points (algebraMap K E)), Infinite B ∧ ∀ b ∈ B, P + b ∈ V) ∨
      logHeight z ≤
        ack 8 (g + 5) * H + ack 8 (g + finrank ℚ K + 5) * (1 + Real.log |(discr K : ℝ)|)

/-- **Effective Faltings theorem, with the degree of the coset.** In the setting of
`faltings_effective`, let `g` also bound the degrees of a complete system of subtraction laws on
`V`. Then the infinite subgroup `B` and its coset `P + B` can be taken to be cut out in `ℙ^r` by
forms over `K̄` of degree at most `(g + 2) ^ (2 (g + 2) ^ 2)`. Such laws always exist
(`exists_equations_and_subtraction_laws`). -/
def faltings_effective_degree : Prop :=
  ∀ {K E ι κ : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    [IsAlgClosure K E] [Fintype ι] {A : AbelianVariety K} {r : ℕ} (c : A.ClosedEmbedding (r + 1))
    {e : ι → MvPolynomial (Fin (r + 1)) K} {V : Set (A.points (algebraMap K E))}
    (cuts : c.CutsOut e V) {law : κ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K}
    (laws : c.IsSubtractionSystemOn law V) {g : ℕ} (card_le : Fintype.card ι + r ≤ g)
    (degree_le : ∀ i, (e i).totalDegree ≤ g) (law_degree_le : ∀ j l, (law j l).totalDegree ≤ g)
    {H : ℝ} (nonneg : 0 ≤ H) (height_le : ∀ i m, logHeight₁ ((e i).coeff m) ≤ H)
    {P : A.points (algebraMap K E)} (mem : P ∈ V) {z : Fin (r + 1) → K}
    (coordinates : c.HasCoordinates P (algebraMap K E ∘ z)),
    (∃ B : AddSubgroup (A.points (algebraMap K E)), Infinite B ∧ (∀ b ∈ B, P + b ∈ V) ∧
        c.IsCutOutInDegree ((g + 2) ^ (2 * (g + 2) ^ 2)) (B : Set (A.points (algebraMap K E))) ∧
        c.IsCutOutInDegree ((g + 2) ^ (2 * (g + 2) ^ 2)) ((P + ·) '' B)) ∨
      logHeight z ≤
        ack 8 (g + 5) * H + ack 8 (g + finrank ℚ K + 5) * (1 + Real.log |(discr K : ℝ)|)

/-- **Abelian varieties are projective** (Barsotti, Matsusaka, Weil), here over number fields: the
effective theorems apply to every abelian variety. -/
def exists_closedEmbedding : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
    ∃ r, Nonempty (A.ClosedEmbedding (r + 1))

/-- The data of the effective theorems exist. A closed subset of an abelian variety in `ℙ^r` over a
field `K` has finitely many homogeneous equations over `K`, and finitely many subtraction laws form
a complete system on every set of points. They serve over every field `E ⊇ K`. -/
def exists_equations_and_subtraction_laws : Prop :=
  ∀ {K : Type} [Field K] {A : AbelianVariety K} {r : ℕ}
    (c : A.ClosedEmbedding (r + 1)) {X : Set A.toOver.left} (closed : IsClosed X),
    ∃ (m n : ℕ) (e : Fin m → MvPolynomial (Fin (r + 1)) K)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K),
      ∀ (E : Type) [Field E] [Algebra K E], c.CutsOut e (A.pointsIn X E) ∧
        ∀ V : Set (A.points (algebraMap K E)), c.IsSubtractionSystemOn law V

/-- A point over `K`, seen over a field `E ⊇ K`, has homogeneous coordinates in `K`. So the
effective theorems apply to all rational points. -/
def exists_hasCoordinates_of_rational : Prop :=
  ∀ {K : Type} [Field K] (E : Type) [Field E] [Algebra K E]
    {A : AbelianVariety K} {r : ℕ} (c : A.ClosedEmbedding (r + 1))
    (P : A.RationalPoint),
    ∃ z : Fin (r + 1) → K,
      c.HasCoordinates (A.mapPoints (Algebra.ofId K E) P) (algebraMap K E ∘ z)

/-- An abelian variety in `ℙ^r` is a group with finitely many subtraction laws and closed invariant
forms and without boundary, with the same points and coordinates. So the theorems of
`Theorems.GroupsWithLogForms` apply to it, among them the bound `faltings_logForms_cosets` on the
cosets. There `g` depends on the laws and forms of this group, for which no bound is stated. -/
def exists_groupWithLogForms_abelianVariety : Prop :=
  ∀ {K : Type} [Field K] {A : AbelianVariety K} {r : ℕ}
    (c : A.ClosedEmbedding (r + 1)),
    ∃ G : Faltings.GroupWithLogForms K r, Finite G.κ ∧ Finite G.α ∧ G.HasClosedForms ∧
      (∀ o, G.boundaryCoords o = ∅) ∧ ∀ (L : Type) [Field L] [Algebra K L],
        ∃ φ : A.points (algebraMap K L) ≃+ G.Point L,
          ∀ P y, c.HasCoordinates P y ↔ (G.proj (φ P)).HasCoordinates y

end Statements
end

section
/-! ### From `src/Theorems/GroupsWithLogForms.lean` -/

open MvPolynomial NumberField Height Module Faltings

namespace Statements

open IsDedekindDomain in
/-- **Integral points lie on finitely many cosets**, a theorem of the type of Faltings (1994) and
Vojta (1996). Let `G ⊆ ℙ^r` over a number field `F` have finitely many subtraction laws and finitely
many invariant forms, which are closed. Let `X` be a subvariety and `S` a finite set of primes of
`F`. A point with coordinates `z` in `F` is `S`-integral if at each prime outside `S` it reduces
into a chart without boundary. There are finitely many cosets `Q + B` of connected algebraic
subgroups of `G(F̄)` (subgroups with equations of some size), each contained in `X`, that contain
all `S`-integral points of `X`. -/
def faltings_logForms : Prop :=
  ∀ {F E ι : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    [IsAlgClosure F E] {r : ℕ} (G : GroupWithLogForms F r) [Finite G.κ] [Finite G.α]
    (closed : G.HasClosedForms) (e : ι → MvPolynomial (Fin (r + 1)) F)
    (homogeneous : ∀ i, ∃ d, (e i).IsHomogeneous d) (S : Finset (HeightOneSpectrum (𝓞 F))),
    ∃ cosets : Finset (G.Point E × AddSubgroup (G.Point E)),
      (∀ c ∈ cosets, ∀ b ∈ c.2, c.1 + b ∈ G.zeroSet e E) ∧
      (∀ c ∈ cosets, ∃ g, G.IsSubgroupOfSize g c.2) ∧
      ∀ P ∈ G.zeroSet e E, ∀ z : Fin (r + 1) → F, (G.proj P).HasCoordinates (algebraMap F E ∘ z) →
        (∀ v ∉ S, ∃ o, G.boundaryCoords o = ∅ ∧ ∀ j, v.valuation F (z j) ≤ v.valuation F (z o)) →
          ∃ c ∈ cosets, P - c.1 ∈ c.2

/-- **A height bound of Faltings–Vojta type, off the infinite cosets.** Let `g` bound the degrees of
the equations in `ℙ^r` of a subvariety `X` of `G ⊆ ℙ^r` and their number plus `r`, and let `H ≥ 0`
bound the heights of their coefficients relative to `F`. A point of `X` with coordinates `z` in `F`
lies on a coset of an infinite subgroup inside `X`, or
  `h(z) ≤ a(g) (N + H) + a(g + [F : ℚ]) (1 + log |D_F|)`,
where `a(g) = ack 8 (g + 5)` and `N` sums the logarithms of the norms of the primes at which `z`
reduces into the boundary. For `x + y = 1` in the torus of the `(1 : x : 1 / x : y : 1 / y)`, which
contains no infinite coset, this has the shape of the abc inequality with a large constant in place
of `1 + ε`. Neither the forms nor the group law enter the bound. -/
def faltings_logForms_effective : Prop :=
  ∀ {F E ι : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    [IsAlgClosure F E] [Fintype ι] {r g : ℕ} (G : GroupWithLogForms F r)
    (e : ι → MvPolynomial (Fin (r + 1)) F) (homogeneous : ∀ i, ∃ d, (e i).IsHomogeneous d)
    (inside : ∀ y : Fin (r + 1) → E, y ≠ 0 → (∀ i, aeval y (e i) = 0) →
      ∀ j, aeval y (G.equation j) = 0)
    (card_le : Fintype.card ι + r ≤ g) (degree_le : ∀ i, (e i).totalDegree ≤ g)
    {H : ℝ} (nonneg : 0 ≤ H) (height_le : ∀ i m, logHeight₁ ((e i).coeff m) ≤ H)
    {P : G.Point E} (mem : P ∈ G.zeroSet e E) {z : Fin (r + 1) → F}
    (coordinates : (G.proj P).HasCoordinates (algebraMap F E ∘ z)),
    (∃ B : AddSubgroup (G.Point E), Infinite B ∧ ∀ b ∈ B, P + b ∈ G.zeroSet e E) ∨
      logHeight z ≤ ack 8 (g + 5) * (G.boundaryCount z + H) +
        ack 8 (g + finrank ℚ F + 5) * (1 + Real.log |(discr F : ℝ)|)

/-- **Each point lies on a coset of bounded complexity.** Let `G ⊆ ℙ^r` and its subvariety `X` be
defined over a number field `k`, and let the invariant forms be closed. Let `g` bound `r`, `[k : ℚ]`
and the degrees and absolute coefficient heights of the equations of `X` in `ℙ^r`, of the
subtraction laws and of the forms; put `a(g) = ack 6 (g + 5)`. Then each point `P` of `X` with
coordinates `z` in a number field `F ⊇ k` lies on a coset `Q + B` inside `X`. The subgroup `B`,
which may be trivial, is an irreducible subvariety with equations of size `a(g)`, and `Q` has
coordinates `y` in a field `F'` with `[F' : F] ≤ a(g)` and
  `h(y) ≤ a(g) N + a(g + [F : ℚ]) (1 + log |D_F|)`.
Here the height is relative to `F'`, and `N` sums the logarithms of the norms of the primes of `F`
at which `z` reduces into the boundary. -/
def faltings_logForms_cosets : Prop :=
  ∀ {k F E ι : Type} [Field k] [NumberField k] [Field F]
    [NumberField F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [IsAlgClosure F E] {r g : ℕ} (G : GroupWithLogForms k r) (closed : G.HasClosedForms)
    (e : ι → MvPolynomial (Fin (r + 1)) k) (homogeneous : ∀ i, ∃ d, (e i).IsHomogeneous d)
    (inside : ∀ y : Fin (r + 1) → E, y ≠ 0 → (∀ i, aeval y (e i) = 0) →
      ∀ j, aeval y (G.equation j) = 0)
    (finrank_le : finrank ℚ k ≤ g) (dimension_le : r ≤ g)
    (equations : ∀ i, (e i).totalDegree ≤ g ∧ ∀ m, absLogHeight₁ ((e i).coeff m) ≤ g)
    (laws : ∀ j l, (G.law j l).totalDegree ≤ g ∧ ∀ m, absLogHeight₁ ((G.law j l).coeff m) ≤ g)
    (forms : ∀ a b l, (G.formCoeff a b l).totalDegree ≤ g ∧
      ∀ m, absLogHeight₁ ((G.formCoeff a b l).coeff m) ≤ g)
    {P : G.Point E} (mem : P ∈ G.zeroSet e E) {z : Fin (r + 1) → F}
    (coordinates : (G.proj P).HasCoordinates (algebraMap F E ∘ z)),
    ∃ (B : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E)
      (_ : NumberField F') (y : Fin (r + 1) → F'),
      G.IsSubgroupOfSize (ack 6 (g + 5)) B ∧ (G.proj Q).HasCoordinates (algebraMap F' E ∘ y) ∧
      P - Q ∈ B ∧ (∀ b ∈ B, Q + b ∈ G.zeroSet e E) ∧ finrank F F' ≤ ack 6 (g + 5) ∧
      logHeight y ≤ ack 6 (g + 5) * G.boundaryCount z +
        ack 6 (g + finrank ℚ F + 5) * (1 + Real.log |(discr F : ℝ)|)

/-- The hypotheses on the group can be met with a nonempty boundary. The multiplicative group,
embedded in `ℙ²` by `t ↦ (1 : t : 1 / t)`, is a group with finitely many subtraction laws and
finitely many closed logarithmic forms, and `x₀ ≠ 0` is its only chart without boundary. -/
def exists_groupWithLogForms_multiplicative : Prop :=
  ∀ (k : Type) [Field k],
    ∃ G : GroupWithLogForms k 2, Finite G.κ ∧ Finite G.α ∧ G.HasClosedForms ∧
      (∀ o, G.boundaryCoords o = ∅ ↔ o = 0) ∧
      ∀ (L : Type) [Field L] [Algebra k L], ∃ φ : Additive Lˣ ≃+ G.Point L, ∀ t : Lˣ,
        (G.proj (φ (.ofMul t))).HasCoordinates ![1, t, (t : L)⁻¹]

end Statements
end

section
/-! ### From `src/Theorems/Torsion.lean` -/

open CategoryTheory AlgebraicGeometry MonObj NumberField Module IntermediateField

namespace Statements

/-- **The torsion conjecture for abelian varieties.** An abelian variety is a proper, geometrically
integral group scheme. Over a number field `K` the number of its rational torsion points is bounded
in terms of its dimension and the degree of `K`. Merel (1996) proved this for elliptic curves. -/
def torsion_conjecture : Prop :=
  ∀ (g d : ℕ),
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
      ∀ (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom],
        topologicalKrullDim A.left ≤ g →
        {P : Over.mk (𝟙 (Spec (.of K))) ⟶ A | IsOfFinOrder P}.encard ≤ B

/-- **The torsion conjecture with an explicit bound.** An abelian variety of dimension at most `g`
over a number field `K` of degree at most `d` has at most `(d + 1) ^ ack 6 (g + 9)` rational torsion
points. For fixed `g` the bound is polynomial in `d`; the exponent is not sharp. -/
def torsion_conjecture_explicit : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {g d : ℕ} (degree_le : finrank ℚ K ≤ d) (dim_le : A.dim ≤ g),
    {P : A.points (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ ((d + 1) ^ ack 6 (g + 9) : ℕ)

/-- **Uniform bound for the torsion over `K ℚ^cm`.** Let `K ⊆ ℂ` be a number field of degree at most
`d`, and `K ℚ^cm` the field generated over `K` by all CM numbers; it contains all roots of unity and
all totally real numbers. An abelian variety over `K` of dimension at most `g` has at most
`(d + 1) ^ ack 6 (g + 9)` torsion points over `K ℚ^cm`. Ribet (1981) proved that the torsion
over the field generated over `K` by the roots of unity is finite. -/
def torsion_conjecture_cm : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (A : AbelianVariety K) {g d : ℕ} (degree_le : finrank ℚ K ≤ d) (dim_le : A.dim ≤ g),
    {P : A.points (algebraMap K (adjoin K (Complex.cmNumbers : Set ℂ))) |
      IsOfFinAddOrder P}.encard ≤ ((d + 1) ^ ack 6 (g + 9) : ℕ)

/-- Roots of unity are CM numbers. -/
def mem_cmNumbers_of_isOfFinOrder : Prop :=
  ∀ {ζ : ℂ} (hζ : IsOfFinOrder ζ),
    ζ ∈ Complex.cmNumbers

/-- Under every embedding in `ℂ`, the elements of totally real fields and of CM fields are CM
numbers. -/
def mem_cmNumbers_of_isTotallyReal_or_isCMField : Prop :=
  ∀ {F : Type*} [Field F] [NumberField F]
    (hF : IsTotallyReal F ∨ IsCMField F) (e : F →+* ℂ) (x : F),
    e x ∈ Complex.cmNumbers

end Statements
end

section
/-! ### From `src/Theorems/SerreUniformity.lean` -/

open NumberField Module Matrix
open scoped Classical AddSubgroup

namespace Statements

/-- **Serre's uniformity question** (1972). For a number field `F` there is a bound `B` such that,
for every elliptic curve `E` over `F` without complex multiplication and every prime `p > B`, every
automorphism of the group `E[p]` is induced by an element of the absolute Galois group of `F`.
That `E[p]` is isomorphic to `𝔽_p ^ 2` is part of `serre_uniformity_explicit`. -/
def serre_uniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ B : ℕ, ∀ (E : WeierstrassCurve F) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ p : ℕ, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure F/F), ∀ P, E.galoisAction σ P.1 = φ P

/-- **Serre uniformity in the degree, with an explicit threshold.** Let `E` be an elliptic curve
without complex multiplication over a number field `F` of degree `d`, and let
`p > 2 ^ 2 ^ 145 * d ^ 4` be a prime. Then `E[p]` has a basis `e` of two points in which the image
of the absolute Galois group contains `SL₂(𝔽_p)`, and is `GL₂(𝔽_p)` if `p` does not divide the
discriminant of `F`. Some such condition is needed: the determinant is the cyclotomic character. -/
def serre_uniformity_explicit : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (not_cm : ¬E.HasComplexMultiplication) {p : ℕ} (prime : p.Prime)
    (large : 2 ^ 2 ^ 145 * finrank ℚ F ^ 4 < p),
    ∃ e : (Fin 2 → ZMod p) ≃+ E.GeometricPoint[p],
      ∀ g : GL (Fin 2) (ZMod p), g.1.det = 1 ∨ ¬(p : ℤ) ∣ discr F →
        ∃ σ : Gal(AlgebraicClosure F/F), ∀ v, E.galoisAction σ (e v) = e (g.1 *ᵥ v)

/-- **Serre uniformity over `ℚ`, with an explicit threshold.** For an elliptic curve `E` over `ℚ`
without complex multiplication and a prime `p > 2 ^ 2 ^ 145`, every automorphism of the group
`E[p]` is induced by an element of the absolute Galois group. Serre asked whether
`p > 37` suffices; that is not decided here. -/
def serre_uniformity_rat : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (not_cm : ¬E.HasComplexMultiplication) {p : ℕ} (prime : p.Prime) (large : 2 ^ 2 ^ 145 < p)
    (φ : AddAut E.GeometricPoint[p]),
    ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P

end Statements
end

section
/-! ### From `src/Theorems/FaltingsHeight.lean` -/

open AlgebraicGeometry IsDedekindDomain Module NumberField
open scoped nonZeroDivisors

namespace Statements

/-- **The height conjecture** (Frey, 1989; Hindry's generalised Szpiro conjecture, 2007), for the
stable height and with the radical of the conductor in place of the conductor.
Let `A` be an abelian variety of dimension `g` over a number field `K` of degree `d`, with
good reduction outside a finite set `S` of primes. For `ε > 0` its stable Faltings height is at
most `(g / 2 + ε) (∑_{w ∈ S} log N(w) + log |D_K|) / d + C`, where `C` depends only on `g`, `d` and
`ε`. This bounds the height over `K` itself if `A` has semistable reduction
(`Theorems.height_conjecture_semistable`); otherwise no such bound is claimed. -/
def height_conjecture : Prop :=
  ∀ (g d : ℕ) {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K], finrank ℚ K = d →
      ∀ A : AbelianVariety K, A.dim = g →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt w) →
        A.stableFaltingsHeight ≤ (g / 2 + ε) *
          ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / d) + C

/-- **The height conjecture for semistable abelian varieties.** If `A` has a model over `𝓞 K` with
semi-abelian reduction, the same bound holds for the Faltings height over `K` itself. -/
def height_conjecture_semistable : Prop :=
  ∀ (g d : ℕ) {ε : ℝ} (hε : 0 < ε),
    ∃ C : ℝ, ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K], finrank ℚ K = d →
      ∀ A : AbelianVariety K, A.dim = g → ∀ 𝒢 : A.SmoothModel (𝓞 K), 𝒢.HasSemiabelianReduction →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt w) →
        A.faltingsHeight ≤ (g / 2 + ε) *
          ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / d) + C

/-- **The height conjecture with an explicit constant.** For `ε = 1 / (n + 1)` the constant
`C = ack 7 (g + n + d + 1)` serves, where `ack` is Ackermann's function. The bound holds for the
height over some finite extension `L` of `K`; so it holds over all finite extensions of `L`
(`Theorems.faltingsHeightOver_comp_le`) and for the stable height
(`Theorems.isGLB_stableFaltingsHeight`). -/
def height_conjecture_explicit : Prop :=
  ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    {d : ℕ} (degree : finrank ℚ K = d) (A : AbelianVariety K) {g : ℕ} (dim : A.dim = g)
    {S : Finset (HeightOneSpectrum (𝓞 K))} (good : ∀ w ∉ S, A.HasGoodReductionAt w) (n : ℕ),
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : K →+* L),
      A.faltingsHeightOver a ≤ (g / 2 + 1 / (n + 1 : ℝ)) *
        ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / d) +
          ack 7 (g + n + d + 1)

/-- **The factor `g / 2` in the height conjecture is sharp**, over each number field `K` and in each
dimension `g > 0`: the bound fails with any factor `s < g / 2` and any constant `C`. Powers of Frey
curves show this; for elliptic curves over `ℚ` Masser (1990) proved more. As `K` is fixed, nothing
is claimed about the best factor of the discriminant alone, nor for the conductor itself. -/
def height_conjecture_sharp : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    {d : ℕ} (degree : finrank ℚ K = d) {g : ℕ} (hg : 0 < g) {s : ℝ} (hs : s < g / 2) (C : ℝ),
    ∃ (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))), A.dim = g ∧
      (∀ w ∉ S, A.HasGoodReductionAt w) ∧
      s * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / d) + C <
        A.stableFaltingsHeight

/-- An abelian variety over a number field has good reduction at all but finitely many primes. -/
def finite_setOf_not_hasGoodReductionAt : Prop :=
  ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [NumberField K] (A : AbelianVariety K),
    {w | ¬ A.HasGoodReductionAt w}.Finite

/-- An abelian variety over a number field `K` has a regular top form `ω`, and the regular top forms
are the nonzero multiples of `ω` by elements of `K`. -/
def exists_regular_topForm : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
    ∃ ω : TopFormModel K A.functionField A.dim, ω.Regular ∧
      ∀ ω' : TopFormModel K A.functionField A.dim, ω'.Regular ↔ ∃ c : K,
        ω'.formIn K A.functionField =
          algebraMap K A.functionField c • ω.formIn K A.functionField

/-- For every extension `L` of the number field `K` there is a function field `L(A)`. -/
def exists_isFunctionFieldOver : Prop :=
  ∀ {K L : Type} [Field K] [NumberField K] [Field L]
    (A : AbelianVariety K) (a : K →+* L),
    ∃ (E : Type) (_ : Field E) (_ : Algebra L E) (_ : Algebra A.functionField E),
      A.IsFunctionFieldOver E a

/-- **The Faltings height does not depend on choices.** For every regular top form `ω` and every
function field `E = L(A)`, the `c ∈ L` with `c ω` regular at all smooth places form a nonzero
fractional ideal `I`, and the height over `L` is the normalised Arakelov degree of `I ω`. -/
def faltingsHeightOver_eq_arakelovDegree : Prop :=
  ∀ {K L E : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Field E] {A : AbelianVariety K} [Algebra L E] [Algebra A.functionField E]
    {a : K →+* L} (hE : A.IsFunctionFieldOver E a)
    {ω : TopFormModel K A.functionField A.dim} (regular : ω.Regular),
    ∃ I : FractionalIdeal (𝓞 L)⁰ L, I ≠ 0 ∧
      (I : Set L) = FunctionField.smoothMultipliers L (ω.formIn L E) ∧
      A.faltingsHeightOver a = ω.arakelovDegree I

/-- **The Faltings height is the degree on a Néron model.** Let `B` be an abelian variety over `L`
with the function field `L(A)`, such as the base change of `A`. Let `𝒩` be a Néron model or a smooth
proper model of `B` over `𝓞 L`. The `c ∈ L` with `c ω` regular on `𝒩` form a nonzero fractional
ideal `I`, and the height of `A` over `L` is the normalised Arakelov degree of `I ω`. That `B`
and Néron models exist is not claimed; for `L = K` take `B = A`. -/
def faltingsHeightOver_eq_of_isNeron : Prop :=
  ∀ {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] {A : AbelianVariety K} {B : AbelianVariety L}
    [Algebra A.functionField B.functionField] {a : K →+* L}
    (hB : A.IsFunctionFieldOver B.functionField a)
    {𝒩 : B.SmoothModel (𝓞 L)} (neron : 𝒩.IsNeron ∨ IsProper 𝒩.hom)
    {ω : TopFormModel K A.functionField A.dim} (regular : ω.Regular),
    ∃ I : FractionalIdeal (𝓞 L)⁰ L, I ≠ 0 ∧
      (I : Set L) = 𝒩.multipliers (ω.formIn L B.functionField) ∧
      A.faltingsHeightOver a = ω.arakelovDegree I

/-- The Faltings height does not increase under extension of the number field. -/
def faltingsHeightOver_comp_le : Prop :=
  ∀ {K L M : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Field M] [NumberField M] (A : AbelianVariety K) (a : K →+* L) (b : L →+* M),
    A.faltingsHeightOver (b.comp a) ≤ A.faltingsHeightOver a

/-- The heights over the finite extensions of `K` are bounded below, and the stable height is their
greatest lower bound. In particular it is at most the height over `K`. -/
def isGLB_stableFaltingsHeight : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
    IsGLB {h | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : K →+* L),
      h = A.faltingsHeightOver a} A.stableFaltingsHeight

/-- **Over a field of semistable reduction the height is the stable height.** Let `B` be an abelian
variety over `L` with the function field `L(A)`, such as the base change of `A`, and let it have a
semistable model over `𝓞 L`: one with semi-abelian reduction, or one without empty fibres on which
all multiplications by `n > 0` extend to quasi-finite maps. For `L = K` take `B = A`. That such an
`L` exists (Grothendieck) is not claimed. -/
def faltingsHeightOver_eq_stableFaltingsHeight : Prop :=
  ∀ {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] {A : AbelianVariety K} {B : AbelianVariety L}
    [Algebra A.functionField B.functionField] {a : K →+* L}
    (hB : A.IsFunctionFieldOver B.functionField a) {𝒢 : B.SmoothModel (𝓞 L)}
    (semistable : 𝒢.HasSemiabelianReduction ∨ 𝒢.HasQuasiFiniteMultiplication),
    A.faltingsHeightOver a = A.stableFaltingsHeight

/-- **The stable height is the degree on a semi-abelian model**, which is Faltings' definition
(1983). Let `B` be an abelian variety over `L` with the function field `L(A)` and a semistable model
`𝒢`, as in the last theorem, and let `ω` be a regular top form on `A`. The `c ∈ L` with `c ω`
regular on `𝒢` form a nonzero fractional ideal `I`, and the stable height of `A` is the normalised
Arakelov degree of `I ω`. -/
def stableFaltingsHeight_eq_arakelovDegree : Prop :=
  ∀ {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] {A : AbelianVariety K} {B : AbelianVariety L}
    [Algebra A.functionField B.functionField] {a : K →+* L}
    (hB : A.IsFunctionFieldOver B.functionField a) {𝒢 : B.SmoothModel (𝓞 L)}
    (semistable : 𝒢.HasSemiabelianReduction ∨ 𝒢.HasQuasiFiniteMultiplication)
    {ω : TopFormModel K A.functionField A.dim} (regular : ω.Regular),
    ∃ I : FractionalIdeal (𝓞 L)⁰ L, I ≠ 0 ∧
      (I : Set L) = 𝒢.multipliers (ω.formIn L B.functionField) ∧
      A.stableFaltingsHeight = ω.arakelovDegree I

end Statements
end

section
/-! ### From `src/Theorems/LangSilverman.lean` -/

open Filter IsDedekindDomain Module NumberField

namespace Statements

/-- **The Lang–Silverman conjecture** (Lang, 1978, for elliptic curves; Silverman, 1984). Let `A` be
an abelian variety of dimension `g > 0` over a number field `K` of degree `d`, and `P` a rational
point whose multiples are Zariski dense. Then `ĥ(P) ≥ c max (1, h(A))` for the canonical height `ĥ`
of any projective embedding and the Faltings height `h(A)` over `K`, where `c > 0` depends only on
`g` and `d`. On an elliptic curve the multiples of each point of infinite order are dense (not
formalised here); in that case Hindry and Silverman (1988) deduced the bound from Szpiro's
conjecture, with `c` depending on `K`. -/
def lang_silverman : Prop :=
  ∀ (g d : ℕ) (hg : 0 < g),
    ∃ c > (0 : ℝ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
      finrank ℚ K = d → ∀ A : AbelianVariety K, A.dim = g →
      ∀ (m : ℕ) (e : A.Embedding m) (P : A.RationalPoint),
        Dense (⋃ n : ℤ, Set.range (n • P).toMul.left) →
          c * max 1 A.faltingsHeight ≤ e.canonicalHeight P

/-- **Lang–Silverman with an explicit constant, for generating sets.** If `A ≠ 0` is generated,
over its `K`-endomorphisms, by a set `S` of rational points with `ĥ ≤ t`, then
`max (1, h(A)) ≤ B t` for `B ≥ (2 d) ^ ack 7 (g + 1)`, where `ack` is Ackermann's function.
The conjecture for a point whose span over the endomorphism ring is dense is in Pazuki (2016). -/
def lang_silverman_explicit : Prop :=
  ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    {A : AbelianVariety K} (dim_ne : A.dim ≠ 0) {m : ℕ} (e : A.Embedding m)
    {B : ℕ} (hB : (2 * finrank ℚ K) ^ ack 7 (A.dim + 1) ≤ B)
    {S : Set A.RationalPoint} (generates : A.Generates S)
    {t : ℝ} (small : ∀ P ∈ S, e.canonicalHeight P ≤ t),
    max 1 A.faltingsHeight ≤ B * t

/-- **Small generators leave few bad primes.** If `A ≠ 0` is generated by a set `S` of rational
points with `ĥ ≤ t`, then the sum of `log N(w)` over the primes of bad reduction is at most
`B t`. -/
def lang_silverman_bad_primes : Prop :=
  ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    {A : AbelianVariety K} (dim_ne : A.dim ≠ 0) {m : ℕ} (e : A.Embedding m)
    {B : ℕ} (hB : (2 * finrank ℚ K) ^ ack 7 (A.dim + 1) ≤ B)
    {S : Set A.RationalPoint} (generates : A.Generates S)
    {t : ℝ} (small : ∀ P ∈ S, e.canonicalHeight P ≤ t),
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ T, A.HasGoodReductionAt w) ∧
      ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤ B * t

/-- **The regulator bounds the Faltings height.** If `A ≠ 0` is generated by `r` rational points
that are independent over `ℤ`, then `max (1, h(A))` is at most `(B r) ^ r` times their
regulator.
Pazuki (2016) deduced a bound of this kind from the Lang–Silverman conjecture. -/
def lang_silverman_regulator : Prop :=
  ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    {A : AbelianVariety K} (dim_ne : A.dim ≠ 0) {m : ℕ} (e : A.Embedding m)
    {B : ℕ} (hB : (2 * finrank ℚ K) ^ ack 7 (A.dim + 1) ≤ B)
    {r : ℕ} {P : Fin r → A.RationalPoint} (independent : LinearIndependent ℤ P)
    (generates : A.Generates (Set.range P)),
    max 1 A.faltingsHeight ≤ (B * r) ^ r * e.regulator P

/-- **The height gap.** A rational point of infinite order on an abelian variety of dimension `g`
over a number field of degree `d` has canonical height at least `c > 0`, for any projective
embedding, where `c` depends only on `g` and `d`. The sharp dependence on `d` asked for in Lehmer's
problem is not proved. -/
def canonical_height_gap : Prop :=
  ∀ (g d : ℕ),
    ∃ c > (0 : ℝ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
      finrank ℚ K = d → ∀ A : AbelianVariety K, A.dim = g →
      ∀ (m : ℕ) (e : A.Embedding m) (P : A.RationalPoint),
        ¬ IsOfFinAddOrder P → c ≤ e.canonicalHeight P

/-- **The height gap with an explicit constant.** A rational point of infinite order has
`ĥ(P) ≥ 1 / B` for `B ≥ (2 d) ^ ack 7 (g + 1)`. -/
def canonical_height_gap_explicit : Prop :=
  ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    {A : AbelianVariety K} {m : ℕ} (e : A.Embedding m)
    {B : ℕ} (hB : (2 * finrank ℚ K) ^ ack 7 (A.dim + 1) ≤ B)
    {P : A.RationalPoint} (infinite_order : ¬ IsOfFinAddOrder P),
    1 ≤ B * e.canonicalHeight P

/-- **Counting small points.** A group of rational points of rank at most `r` has at most
`B (⌊√(B T)⌋ + 1) ^ r` points with `ĥ ≤ T`, for each natural number `T`. -/
def canonical_height_count : Prop :=
  ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    {A : AbelianVariety K} {m : ℕ} (e : A.Embedding m)
    {B : ℕ} (hB : (2 * finrank ℚ K) ^ ack 7 (A.dim + 1) ≤ B)
    {r : ℕ} {Γ : AddSubgroup A.RationalPoint} (rank_le : Module.rank ℤ Γ ≤ r) (T : ℕ),
    {P ∈ Γ | e.canonicalHeight P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

/-- **Tate's limit exists**: `h(n P) / n²` tends to the canonical height of `P`. -/
def tendsto_canonicalHeight : Prop :=
  ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    {A : AbelianVariety K} {m : ℕ} (e : A.Embedding m) (P : A.RationalPoint),
    Tendsto (fun n : ℕ ↦ e.height (n • P) / n ^ 2) atTop (nhds (e.canonicalHeight P))

/-- **The canonical height is a quadratic form** (Néron, Tate): the parallelogram law holds. -/
def canonicalHeight_parallelogram : Prop :=
  ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    {A : AbelianVariety K} {m : ℕ} (e : A.Embedding m) (P Q : A.RationalPoint),
    e.canonicalHeight (P + Q) + e.canonicalHeight (P - Q) =
      2 * e.canonicalHeight P + 2 * e.canonicalHeight Q

end Statements
end

section
/-! ### From `src/Theorems/ZilberPink.lean` -/

open Zariski

namespace Statements

/-- **The Zilber–Pink conjecture for pure Shimura varieties** (a case of Pink, 2005), in the form of
Habegger and Pila, and of Daw and Ren. The defect of `W` is the dimension of the smallest special
subvariety containing `W` less the dimension of `W`, and `W ⊆ V` is optimal if every larger
subvariety of `V` has a larger defect. A subvariety `V` of `Γ \ X` has finitely many optimal
subvarieties. -/
def zilber_pink : Prop :=
  ∀ {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℝ)} (subvariety : D.IsSubvariety Γ V),
    {W | D.IsOptimal Γ V W}.Finite

/-- **The Zilber–Pink conjecture for pure Shimura varieties, atypical form** (after Zilber and
Bombieri, Masser, Zannier). Let `V` be a subvariety of a special subvariety `S`. A component of
`V ∩ T`, for a special `T ⊆ S`, is atypical if its dimension exceeds `dim V + dim T - dim S`.
Finitely many atypical subvarieties contain all the others. If `V` lies in a smaller special
subvariety, `V` itself is atypical and this says nothing. -/
def zilber_pink_atypical : Prop :=
  ∀ {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {S V : Set (Fin n → ℝ)} (special : D.IsSpecial Γ S)
    (subvariety : D.IsSubvariety Γ V) (subset : V ⊆ S),
    ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, D.IsAtypical Γ S V Q) ∧
      ∀ W, D.IsAtypical Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

/-- **The Zilber–Pink conjecture for pure Shimura varieties, Pink's form** (2005). Let `S` be the
least special subvariety that contains the subvariety `V` (it exists by `shimura_subvarieties`).
The intersections of `V` with the special `T ⊆ S` of codimension in `S` greater than `dim V` all lie
in one proper closed subset of `V`. -/
def zilber_pink_not_dense : Prop :=
  ∀ {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {S V : Set (Fin n → ℝ)} (subvariety : D.IsSubvariety Γ V)
    (generic : IsSpecialClosure (D.IsSpecial Γ) V S),
    ∃ Z, D.IsZariskiClosed Γ Z ∧ Z ⊂ V ∧ ∀ T, D.IsSpecial Γ T → T ⊆ S →
      dim (D.IsZariskiClosed Γ) V + dim (D.IsZariskiClosed Γ) T < dim (D.IsZariskiClosed Γ) S →
        V ∩ T ⊆ Z

/-- **The André–Oort conjecture for pure Shimura varieties** (a theorem of Pila, Shankar and
Tsimerman). A subvariety `V` in which the special points are Zariski dense is special. Special
points are the special subvarieties of dimension `0`, and dense means that every closed set that
contains those in `V` contains `V`. -/
def andre_oort : Prop :=
  ∀ {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℝ)} (subvariety : D.IsSubvariety Γ V)
    (dense : ∀ Z, D.IsZariskiClosed Γ Z → (∀ P, D.IsSpecial Γ P →
      dim (D.IsZariskiClosed Γ) P = 0 → P ⊆ V → P ⊆ Z) → V ⊆ Z),
    D.IsSpecial Γ V

/-- **The André–Oort conjecture for pure Shimura varieties, finiteness form.** A subvariety `V` has
finitely many maximal special subvarieties, and every special subvariety contained in `V` lies in
one of them. -/
def andre_oort_maximal : Prop :=
  ∀ {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℝ)} (subvariety : D.IsSubvariety Γ V),
    {Q | IsMaximalSpecial (D.IsSpecial Γ) V Q}.Finite ∧
      ∀ S, D.IsSpecial Γ S → S ⊆ V → ∃ Q, IsMaximalSpecial (D.IsSpecial Γ) V Q ∧ S ⊆ Q

/-- **Effective Zilber–Pink for pure Shimura varieties.** Let `s` bound the rank and the structure
constants of the Lie algebra and the index of `Γ`. Every closed set `V` is cut out by automorphic
forms of weight at most some `δ`. For each such `δ` it has at most `ack 13 (δ + s + 1)` optimal
subvarieties, and each is cut out by forms of at most that weight. The bound does not depend on a
field of definition of `V`. -/
def zilber_pink_effective : Prop :=
  ∀ {n s : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) (size : D.toLieLattice.SizeLE s)
    (index_le : Γ.relIndex D.aut ≤ s) {V : Set (Fin n → ℝ)} (closed : D.IsZariskiClosed Γ V),
    (∃ δ, D.IsCutOutInWeight Γ δ V) ∧ ∀ δ, D.IsCutOutInWeight Γ δ V →
      {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (δ + s + 1) ∧
        ∀ W, D.IsOptimal Γ V W → D.IsCutOutInWeight Γ (ack 13 (δ + s + 1)) W

/-- **Small quasi-projective models** (an effective form of theorems of Baily and Borel and of
Faltings). Let `Λ` be an arithmetic group whose elements are congruent to `1` modulo `3`, so that it
acts freely (Minkowski); such groups exist by `shimura_congruence_subgroup`. Let `s` bound its index
and the rank and the structure constants of the Lie algebra. Then cusp forms embed `Λ \ X` in
projective space, with equations over a number field, all of size at most `ack 13 (s + 1)`. So the
next two theorems apply, with this number in place of `s`. Nothing is claimed about canonical models
or the compactification. -/
def shimura_exists_model : Prop :=
  ∀ {n s : ℕ} {D : HermitianDatum n} {Λ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Λ) (level : ∀ γ ∈ Λ, ∀ i j, 3 ∣ (γ.1 - 1) i j)
    (size : D.toLieLattice.SizeLE s) (index_le : Λ.relIndex D.aut ≤ s),
    ∃ (r : ℕ) (θ : Fin r → D.FrameMatrix → ℂ) (ζ : ℂ),
      D.IsModel Λ θ (ack 13 (s + 1)) ζ

/-- **Zilber–Pink with heights.** Let `Λ ≤ Γ` be arithmetic groups, with `Λ` trivial modulo `3`, and
let `s` bound the Lie algebra, the index of `Λ` and the size of a projective model `θ` of `Λ \ X`.
Let the preimage of a closed `V ⊆ Γ \ X` have equations of size `b`: this bounds their degrees and
heights and the degree of their number field. Then `V` has at most `ack 13 (b + s + 1)` optimal
subvarieties, each has equations of that size, and the affine coordinates of the points above an
optimal point are algebraic numbers of that size (for `x j = 0` the quotient is `0`). -/
def zilber_pink_heights : Prop :=
  ∀ {n r s b : ℕ} {D : HermitianDatum n} {Λ Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Λ) (level : ∀ γ ∈ Λ, ∀ i j, 3 ∣ (γ.1 - 1) i j)
    (le : Λ ≤ Γ) (le_aut : Γ ≤ D.aut) (size : D.toLieLattice.SizeLE s)
    (index_le : Λ.relIndex D.aut ≤ s) {θ : Fin r → D.FrameMatrix → ℂ} {ζ : ℂ}
    (model : D.IsModel Λ θ s ζ) {V : Set (Fin n → ℝ)} (closed : D.IsZariskiClosed Γ V)
    (equations : D.IsCutOutOfSize θ b V),
    {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (b + s + 1) ∧ ∀ W, D.IsOptimal Γ V W →
      D.IsCutOutOfSize θ (ack 13 (b + s + 1)) W ∧
        (dim (D.IsZariskiClosed Γ) W = 0 →
          ∀ x ∈ D.cone θ W, ∀ i j, AlgebraicOfSize (ack 13 (b + s + 1)) (x i / x j))

/-- **Zilber–Pink with polynomial bounds.** Let `Λ`, `Γ`, `θ` and `s` be as in the last theorem,
and put `κ = ack 13 (s + 1)`. The model is defined over `ℤ[ξ]` for an algebraic number `ξ` of size
`κ` with the following property. The preimage of every closed `V ⊆ Γ \ X` is cut out in some degree
`δ` over a field `K ∋ ξ` of degree at most some `d` over a purely transcendental field
`ℚ(t₁, …, tₘ)`. For all such `δ`, `K` and `d`, `V` has at most `(δ + log₂ d + 2) ^ κ` optimal
subvarieties. Each is maximal among the subvarieties of `Γ \ X` whose preimage lies in a set `Z` cut
out over `K` in at most that degree (for `Γ = Λ`, a component of `Z`), and its special closure has
complexity at most `(δ + d + 2) ^ κ`. -/
def zilber_pink_polynomial : Prop :=
  ∀ {n r s : ℕ} {D : HermitianDatum n} {Λ Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Λ) (level : ∀ γ ∈ Λ, ∀ i j, 3 ∣ (γ.1 - 1) i j)
    (le : Λ ≤ Γ) (le_aut : Γ ≤ D.aut) (size : D.toLieLattice.SizeLE s)
    (index_le : Λ.relIndex D.aut ≤ s) {θ : Fin r → D.FrameMatrix → ℂ} {ζ : ℂ}
    (model : D.IsModel Λ θ s ζ),
    ∃ ξ, D.IsModel Λ θ (ack 13 (s + 1)) ξ ∧ ∀ V, D.IsZariskiClosed Γ V →
      (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ),
        K.FinitelyGeneratedOfDegree d ∧ ξ ∈ K ∧ D.IsCutOutOverField θ K δ V) ∧
      ∀ (δ d : ℕ) (K : IntermediateField ℚ ℂ),
        K.FinitelyGeneratedOfDegree d → ξ ∈ K → D.IsCutOutOverField θ K δ V →
          {W | D.IsOptimal Γ V W}.encard ≤ ((δ + Nat.log 2 d + 2) ^ ack 13 (s + 1) : ℕ) ∧
          ∀ W, D.IsOptimal Γ V W →
            (∃ Z, D.IsCutOutOverField θ K ((δ + Nat.log 2 d + 2) ^ ack 13 (s + 1)) Z ∧
              IsComponent (D.IsZariskiClosed Γ) W Z) ∧
            ∃ S, IsSpecialClosure (D.IsSpecial Γ) W S ∧
              D.ComplexityAtMost Γ ((δ + d + 2) ^ ack 13 (s + 1)) S

/-- **The Zilber–Pink conjecture for mixed Shimura varieties** (Pink, 2005), in the form of Habegger
and Pila: a subvariety `V` of `Γ \ X / u_ℂ` has finitely many optimal subvarieties. -/
def zilber_pink_mixed : Prop :=
  ∀ {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℂ)} (subvariety : D.IsSubvariety Γ V),
    {W | D.IsOptimal Γ V W}.Finite

/-- **The Zilber–Pink conjecture for mixed Shimura varieties, atypical form.** Let `V` be a
subvariety of a special subvariety `S`. Finitely many atypical subvarieties of `V` in `S` contain
all the others. -/
def zilber_pink_mixed_atypical : Prop :=
  ∀ {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {S V : Set (Fin n → ℂ)} (special : D.IsSpecial Γ S)
    (subvariety : D.IsSubvariety Γ V) (subset : V ⊆ S),
    ∃ 𝒬 : Set (Set (Fin n → ℂ)), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, D.IsAtypical Γ S V Q) ∧
      ∀ W, D.IsAtypical Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

/-- **The Zilber–Pink conjecture for mixed Shimura varieties, Pink's form** (2005). Let `S` be the
least special subvariety that contains the subvariety `V` (it exists by
`mixed_shimura_subvarieties`). The intersections of `V` with the special `T ⊆ S` of codimension in
`S` greater than `dim V` all lie in one proper closed subset of `V`. -/
def zilber_pink_mixed_not_dense : Prop :=
  ∀ {n : ℕ} {D : MixedShimuraDatum n}
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {S V : Set (Fin n → ℂ)} (subvariety : D.IsSubvariety Γ V)
    (generic : IsSpecialClosure (D.IsSpecial Γ) V S),
    ∃ Z, D.IsZariskiClosed Γ Z ∧ Z ⊂ V ∧ ∀ T, D.IsSpecial Γ T → T ⊆ S →
      dim (D.IsZariskiClosed Γ) V + dim (D.IsZariskiClosed Γ) T < dim (D.IsZariskiClosed Γ) S →
        V ∩ T ⊆ Z

/-- **The André–Oort conjecture for mixed Shimura varieties** (a theorem of Pila, Shankar and
Tsimerman, by Gao's reduction to a bound on Galois orbits in the pure case). A subvariety in which
the special points are Zariski dense is special. -/
def andre_oort_mixed : Prop :=
  ∀ {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℂ)} (subvariety : D.IsSubvariety Γ V)
    (dense : ∀ Z, D.IsZariskiClosed Γ Z → (∀ P, D.IsSpecial Γ P →
      dim (D.IsZariskiClosed Γ) P = 0 → P ⊆ V → P ⊆ Z) → V ⊆ Z),
    D.IsSpecial Γ V

/-- **The André–Oort conjecture for mixed Shimura varieties, finiteness form.** A subvariety `V` has
finitely many maximal special subvarieties, and every special subvariety contained in `V` lies in
one of them. -/
def andre_oort_mixed_maximal : Prop :=
  ∀ {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℂ)} (subvariety : D.IsSubvariety Γ V),
    {Q | IsMaximalSpecial (D.IsSpecial Γ) V Q}.Finite ∧
      ∀ S, D.IsSpecial Γ S → S ⊆ V → ∃ Q, IsMaximalSpecial (D.IsSpecial Γ) V Q ∧ S ⊆ Q

/-- **Effective Zilber–Pink for mixed Shimura varieties.** Let `s` bound the size of the datum and
the index of `Γ`. Every closed set `V` is cut out by sums of automorphic forms whose weight, and
the numerators and denominators of whose indices, are at most some `δ`. For each such `δ` it has at
most `ack 13 (δ + s + 1)` optimal subvarieties, and each is cut out by such sums with that bound
in place of `δ`. -/
def zilber_pink_mixed_effective : Prop :=
  ∀ {n s : ℕ} {D : MixedShimuraDatum n}
    {Γ : Subgroup (GL (Fin n) ℤ)} (arithmetic : D.IsArithmetic Γ) (size : D.SizeLE s)
    (index_le : Γ.relIndex D.aut ≤ s) {V : Set (Fin n → ℂ)} (closed : D.IsZariskiClosed Γ V),
    (∃ δ, D.IsCutOutInWeight Γ δ V) ∧ ∀ δ, D.IsCutOutInWeight Γ δ V →
      {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (δ + s + 1) ∧
        ∀ W, D.IsOptimal Γ V W → D.IsCutOutInWeight Γ (ack 13 (δ + s + 1)) W

/-- **Zilber–Pink with heights for mixed Shimura varieties.** For a datum of size at most `s` and
`0 < N ≤ s` there are an arithmetic group `Λ`, trivial modulo `N`, and a projective model `θ` of
`Λ \ X`, of index and size at most `ack 13 (s + 1)`, with two properties.
* If a rational subalgebra `U` is spanned by vectors of height at most `ω`, then `Λ (X ∩ U_ℂ)` has
  equations of size `ack 13 (ω + s + 1)`.
* Let `Γ ≥ Λ` be arithmetic, and let the preimage of a closed `V ⊆ Γ \ X / u_ℂ` have equations of
  size `b`. Then `V` has at most `ack 13 (b + s + 1)` optimal subvarieties, and each has equations
  of that size.

The claim is for this model, not for every model, and for the groups that contain `Λ`, such as the
congruence subgroups of level `N`. -/
def zilber_pink_mixed_heights : Prop :=
  ∀ {n s N : ℕ} {D : MixedShimuraDatum n} (size : D.SizeLE s)
    (N_pos : 0 < N) (N_le : N ≤ s),
    ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ),
      D.IsArithmetic Λ ∧ Λ.relIndex D.aut ≤ ack 13 (s + 1) ∧
      (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ D.IsModel Λ θ (ack 13 (s + 1)) ∧
      (∀ ω U, D.IsRationalSubalgebra U → U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost ω x} →
        D.IsCutOutOfSize θ (ack 13 (ω + s + 1)) (Λ.translates (D.subdomain U))) ∧
      ∀ Γ, Λ ≤ Γ → D.IsArithmetic Γ → ∀ V b, D.IsZariskiClosed Γ V →
        D.IsCutOutOfSize θ b V →
          {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (b + s + 1) ∧
            ∀ W, D.IsOptimal Γ V W → D.IsCutOutOfSize θ (ack 13 (b + s + 1)) W

/-- In a pure Shimura variety `Γ \ X`, points and special subvarieties are subvarieties, the Krull
dimension is the complex dimension of `X` (so chains of subvarieties have bounded length), and
every subvariety lies in a least special subvariety. -/
def shimura_subvarieties : Prop :=
  ∀ {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ),
    (∀ y ∈ D.domain, D.IsSubvariety Γ (Γ.translates {y})) ∧
      (∀ S, D.IsSpecial Γ S → D.IsSubvariety Γ S) ∧
      IsGreatest (chainLengths (D.IsZariskiClosed Γ) D.domain) D.dim ∧
      ∀ W, D.IsSubvariety Γ W → ∃ S, IsSpecialClosure (D.IsSpecial Γ) W S

/-- The elements of an arithmetic group `Γ` that are congruent to `1` modulo `M ≥ 1` form an
arithmetic group, of index at most `M ^ n²` times that of `Γ`. With `3 ∣ M` this gives, for every
`Γ`, groups `Λ` as in `shimura_exists_model` and the two theorems after it. -/
def shimura_congruence_subgroup : Prop :=
  ∀ {n M : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) (M_pos : 0 < M),
    ∃ Λ : Subgroup (GL (Fin n) ℤ), (∀ γ, γ ∈ Λ ↔ γ ∈ Γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) ∧
      D.IsArithmetic Λ ∧ Λ.relIndex D.aut ≤ Γ.relIndex D.aut * M ^ n ^ 2

/-- In a mixed Shimura variety `Γ \ X / u_ℂ`, points are subvarieties, closed subsets of `X` are
preimages of subsets of the quotient, special subvarieties are subvarieties, the Krull dimension is
`dim X - dim u`, and every subvariety lies in a least special subvariety. -/
def mixed_shimura_subvarieties : Prop :=
  ∀ {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ),
    (∀ μ ∈ D.domain, D.IsSubvariety Γ (D.saturation Γ {μ})) ∧
      (∀ W, D.IsZariskiClosed Γ W → D.saturation Γ W = W) ∧
      (∀ S, D.IsSpecial Γ S → D.IsSubvariety Γ S) ∧
      IsGreatest (chainLengths (D.IsZariskiClosed Γ) D.domain) (D.dim - Module.finrank ℚ D.u) ∧
      ∀ W, D.IsSubvariety Γ W → ∃ S, IsSpecialClosure (D.IsSpecial Γ) W S

end Statements
end

section
/-! ### From `src/Theorems/Sanity.lean` -/


namespace Statements

open Curve in
/-- Every irreducible plane curve over an algebraically closed field of characteristic zero, other
than a vertical line, is a plane model of a smooth proper curve. So the curve `C` in
`Theorems.mordell_effective` and `Theorems.siegel_effective` exists for every geometrically
irreducible equation that involves `y`. -/
def exists_smoothCurve_isPlaneModel : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : MvPolynomial (Fin 2) k} (irreducible : Irreducible G) (ne : G.degreeOf 1 ≠ 0),
    ∃ (C : SmoothCurve k) (x y : C.field), IsPlaneModel G x y

open Curve CategoryTheory in
/-- A plane model determines the smooth proper curve up to isomorphism over the base field. -/
def exists_iso_of_isPlaneModel : Prop :=
  ∀ {F : Type} [Field F] {C C' : SmoothCurve F}
    {G : MvPolynomial (Fin 2) F} {x y : C.field} {x' y' : C'.field} (model : IsPlaneModel G x y)
    (model' : IsPlaneModel G x' y'),
    ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom

open Curve Polynomial in
/-- Over an algebraically closed field of characteristic zero, for `f` separable with
`(N - 1) deg f > 2 N`, the equation `y ^ N = f (x)` is a plane model of a smooth proper curve of
genus at least two. So the hypotheses of `Theorems.mordell_effective` can be met. -/
def exists_isPlaneModel_superelliptic : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {f : k[X]} {N : ℕ} (separable : f.Separable) (large : 2 * N < (N - 1) * f.natDegree),
    ∃ (C : SmoothCurve k) (x y : C.field),
      IsPlaneModel (Bivariate.equivMvPolynomial k (X ^ N - Polynomial.C f)) x y ∧ 2 ≤ C.genus

open NumberField IsDedekindDomain in
/-- Every curve over a number field has good reduction outside some finite set of primes, so
`Theorems.shafarevich_effective` applies to every curve of genus at least two. -/
def exists_isGoodOutside : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (C : SmoothCurve K),
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), C.IsGoodOutside S

open Curve WithZero in
/-- **Riemann–Roch for divisors of large degree.** The genus `g`, defined by regular differentials,
is the genus of the Riemann–Roch theorem. Over an algebraically closed field, a divisor `D` is an
integer combination of places of the function field, that is, of normalised discrete valuations
trivial on the constants. If `deg D ≥ 2 g - 1`, the functions with poles bounded by `D` form a space
`L` of dimension `deg D + 1 - g`. -/
def riemannRoch_genus : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] (C : SmoothCurve k)
    (D : {v : Valuation C.field ℤᵐ⁰ //
      Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k C.field a) = 1} →₀ ℤ)
    (large : 2 * C.genus - 1 ≤ D.degree)
    {L : Submodule k C.field} (mem_iff : ∀ f, f ∈ L ↔ ∀ v, v.1 f ≤ exp (D v)),
    Module.finrank k L = D.degree + 1 - C.genus

/-- A curve has a base change to every extension of its ground field. -/
def exists_isBaseChange : Prop :=
  ∀ {F : Type} [Field F] (C : SmoothCurve F) (E : Type) [Field E]
    [Algebra F E],
    ∃ (C' : SmoothCurve E) (p : C'.X ⟶ C.X), SmoothCurve.IsBaseChange p

/-- In characteristic zero the genus does not change under extension of the ground field. -/
def genus_eq_of_isBaseChange : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    {C : SmoothCurve F} {C' : SmoothCurve E} {p : C'.X ⟶ C.X}
    (base : SmoothCurve.IsBaseChange p),
    C'.genus = C.genus

open CategoryTheory Limits AlgebraicGeometry NodalModel in
/-- The definition of a nodal model by charts is the usual one, over a Dedekind domain whose
fraction field is a number field: a proper flat scheme with generic fibre `C` is a nodal model if
and only if each point of each geometric fibre is smooth or an ordinary double point. -/
def isModel_iff_fibres : Prop :=
  ∀ {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A]
    [Algebra A E] [IsFractionRing A E] {C : SmoothCurve E} {𝒳 : Scheme} (f : 𝒳 ⟶ Spec (.of A))
    (i : C.X ⟶ 𝒳),
    IsModel C f i ↔
      IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
        ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A))
          (y : ↥(pullback f o)),
          ((pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (pullback.snd f o) y 0

open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain NodalModel in
/-- A nodal model over `𝓞 F` gives a nodal model over the local ring of `F` at each prime. -/
def exists_isModel_localRing : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {C : SmoothCurve F}
    {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 F))} {i : C.X ⟶ 𝒳} (model : IsModel C f i)
    (l : HeightOneSpectrum (𝓞 F)),
    ∃ (𝒴 : Scheme) (h : 𝒴 ⟶ Spec (.of (l.valuation F).valuationSubring)) (j : C.X ⟶ 𝒴),
      IsModel C h j

open AlgebraicGeometry NodalModel in
/-- On a nodal model the points that are not smooth are those with a thickness. The thickness is
positive and unique, and there are finitely many geometric nodes; so `nodeSum` is a finite sum that
counts each geometric node once. -/
def isThick_spec : Prop :=
  ∀ {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A]
    [Algebra A E] [IsFractionRing A E] {C : SmoothCurve E} {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of A)}
    {i : C.X ⟶ 𝒳} (model : IsModel C f i),
    (∀ y, ¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick f (f y).asIdeal y m) ∧
      (∀ y m m', IsThick f (f y).asIdeal y m → IsThick f (f y).asIdeal y m' → 0 < m ∧ m' = m) ∧
      Finite (Σ P : PrimeSpectrum A, Node f P.asIdeal)

open AlgebraicGeometry NumberField KaehlerDifferential NodalModel in
/-- On a nodal model over `𝓞 E` the functions on a nonempty chart embed in the function field of the
curve, and exactly one differential `ϑ` is dual to the derivation `δ` of the chart: the generator of
the dualising sheaf in `IsGenerator`. As charts cover the model, so do the open sets with a
generator. -/
def existsUnique_generator : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} {𝒳 : Scheme}
    {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} (model : IsModel C f i) {U : 𝒳.Opens}
    {δ : Γ(𝒳, U) → Γ(𝒳, U)} (chart : IsChart f U δ) (nonempty : U ≠ ⊥),
    ∃ h, Function.Injective (restrict C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
      ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ

open KaehlerDifferential in
/-- A nonzero regular `m`-fold differential has positive and finite mass, for `m > 0`. -/
def mass_pos_and_lt_top : Prop :=
  ∀ {F : Type} [Field F] (C : SmoothCurve F) (σ : F →+* ℂ) {m : ℕ}
    (hm : 0 < m) {s t : C.field} (ht : Transcendental F t) (hs : s ≠ 0)
    (regular : s • Curve.power F m (D F _ t) ∈ C.pluriforms ∅ m),
    0 < C.mass σ m s t ∧ C.mass σ m s t < ⊤

open NNReal in
/-- For coefficients in the ground field, the integral that defines the norms at infinity in the
Arakelov degree is a multiple of the mass. -/
def integral_eq_mul_mass : Prop :=
  ∀ {E : Type} [Field E] (C : SmoothCurve E) (a : ℝ≥0) (σ : E →+* ℂ)
    (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → E),
    NodalModel.integral C a σ m s t (fun j ↦ σ (c j)) = a * C.mass σ m (∑ j, c j • s j) t

open AlgebraicGeometry NumberField NodalModel TensorProduct in
/-- On a nodal model over `𝓞 E`, being a global section of `ω ^ m` is a local condition: it is
enough to be a regular multiple of `ϑ ^ m` for some generator `ϑ` on a chart around each point. -/
def mem_globalSections_iff_local : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {C : SmoothCurve E}
    {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} (model : IsModel C f i) (m : ℕ)
    (ω : ⨂[C.field]^m Ω[C.field⁄E]),
    ω ∈ GlobalSections C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a,
      y ∈ U ∧ IsGenerator C f i U h ϑ ∧ ω = restrict C i U h a • Curve.power E m ϑ

open AlgebraicGeometry NumberField NodalModel in
/-- On a nodal model over `𝓞 E` the global sections of `ω ^ m` form a lattice in `H⁰(C, Ω^{⊗m})`:
they are finitely generated, and span the regular `m`-fold differentials of the curve over `E`. -/
def span_globalSections : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} {𝒳 : Scheme}
    {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} (model : IsModel C f i) (m : ℕ),
    Module.Finite (𝓞 E) (GlobalSections C f i m) ∧
      Submodule.span E (GlobalSections C f i m : Set _) = C.pluriforms ∅ m

open AlgebraicGeometry NumberField Module NodalModel in
/-- On a nodal model of a curve of genus `g ≥ 2` the global sections of `ω` have rank `g`, and those
of `ω ^ m` have rank `(2 m - 1) (g - 1)` for `m ≥ 2`, as Riemann–Roch gives on the generic fibre. -/
def finrank_globalSections : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {C : SmoothCurve E}
    (two_le : 2 ≤ C.genus) {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳}
    (model : IsModel C f i),
    finrank (𝓞 E) (GlobalSections C f i 1) = C.genus ∧
      ∀ m ≥ 2, finrank (𝓞 E) (GlobalSections C f i m) = (2 * m - 1) * (C.genus - 1)

open AlgebraicGeometry NumberField NodalModel in
/-- The Arakelov degree of `det H⁰(ω ^ m)` takes no default value on a nodal model, for `m > 0`.
Frames exist; for each frame the index of the wedge is finite, its norms at infinity (for the
measure `2 • volume`) are positive and finite, and the degree computed from it is `hodgeDegree`. -/
def hodgeDegree_spec : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} {𝒳 : Scheme}
    {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} (model : IsModel C f i) {m : ℕ} (hm : 0 < m),
    (∃ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field),
      IsFrame C f i m ξ s t) ∧
    ∀ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field),
      IsFrame C f i m ξ s t → wedgeIndex (𝓞 E) ξ ≠ 0 ∧
        (∀ σ, 0 < wedgeNorm C 2 σ m s t ∧ wedgeNorm C 2 σ m s t < ⊤) ∧
        hodgeDegree C f i m = detDegree C 2 ξ s t

open AlgebraicGeometry NumberField IsDedekindDomain NodalModel in
/-- In genus `g ≥ 2` the weight of a prime `l` lies between `0` and `2 g - 2`, is at most three
times the number of geometric nodes of any nodal model at `l`, and is zero for good reduction. -/
def reductionWeight_le : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {C : SmoothCurve F}
    (two_le : 2 ≤ C.genus) (l : HeightOneSpectrum (𝓞 F)),
    0 ≤ reductionWeight C l ∧ reductionWeight C l ≤ 2 * C.genus - 2 ∧
      (∀ (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (l.valuation F).valuationSubring)) (i : C.X ⟶ 𝒳),
        IsModel C f i → reductionWeight C l ≤ 3 * Nat.card (Node f (IsLocalRing.maximalIdeal _))) ∧
      (C.HasGoodReduction (l.valuation F).valuationSubring → reductionWeight C l = 0)

open AlgebraicGeometry NumberField NodalModel in
/-- Some curve of genus at least two over `ℚ` has a stable model over `ℤ`, so the hypotheses of
`Theorems.bogomolov_miyaoka_yau` can be met; the local models come from
`Theorems.exists_isModel_localRing`. That every curve of genus at least two has a stable model
over a finite extension (Deligne and Mumford) is not proved in this form. -/
def exists_isStable : Prop :=
  ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
      2 ≤ C.genus ∧ IsStable C f i

/-- Every Cartier divisor on a smooth complete variety over a number field has a Weil function, so
the hypothesis on Weil functions can always be met. -/
def exists_isWeilFunction : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}
    (D : V.Divisor),
    ∃ l : V.LocalHeight, D.IsWeilFunction l

/-- At an algebraic point off the divisor, a Weil function vanishes at all but finitely many places.
So the sums over all places in `height` and `truncatedCount` are finite sums, and do not take the
default value `0` of `finsum`.
The same holds, but is not stated here, for a local height that only has a modulus, as in
`Theorems.vojta_explicit`: at almost all places the coordinates are integral, and `N` and the value
of the equation are units. -/
def finite_setOf_weilFunction_ne_zero : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    {V : SmoothProperVariety k} {D : V.Divisor} {l : V.LocalHeight} (hl : D.IsWeilFunction l)
    {F : Type} [Field F] [NumberField F] [Algebra k F] {P : V.Point F} (hP : P.pt ∉ D.support),
    {w | l F P w ≠ 0}.Finite

open NumberField in
/-- Off the divisor, the proximity function plus the truncated counting function is at most the
height, so `Theorems.vojta_truncated` implies `Theorems.vojta`. -/
def proximity_add_truncatedCount_le_height : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    {V : SmoothProperVariety k} {D : V.Divisor} {l : V.LocalHeight} (hl : D.IsWeilFunction l)
    {F : Type} [Field F] [NumberField F] [Algebra k F] {P : V.Point F} (hP : P.pt ∉ D.support)
    (S : Finset (Place k)),
    l.proximity P S + l.truncatedCount P S ≤ l.height P

/-- The divisor determines its height up to a bounded function: for two Weil functions of `D`, the
heights of all algebraic points off `D`, of whatever degree, differ by at most a constant. -/
def exists_abs_height_sub_height_le : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    {V : SmoothProperVariety k} {D : V.Divisor} {l l' : V.LocalHeight}
    (hl : D.IsWeilFunction l) (hl' : D.IsWeilFunction l'),
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F),
      P.pt ∉ D.support → |l.height P - l'.height P| ≤ C

open SmoothProperVariety in
/-- A variety with a canonical divisor `K`, any divisor `D` and a big divisor `A` has a presentation
of some size, so this hypothesis of `Theorems.vojta_explicit` can always be met. -/
def exists_presentation : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}
    {K A : V.Divisor} (D : V.Divisor) (canonical : K.IsCanonical) (big : A.IsBig),
    ∃ g, Nonempty (Presentation K D A g)

open SmoothProperVariety in
/-- The exceptional sets in `Theorems.vojta_explicit` are proper closed subsets. -/
def isClosed_exceptional_and_ne_univ : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    {V : SmoothProperVariety k} {K D A : V.Divisor} {g : ℕ} (Δ : Presentation K D A g) (e : ℕ),
    IsClosed (Δ.exceptional e) ∧ Δ.exceptional e ≠ Set.univ

open SmoothProperVariety in
/-- Weil functions of the divisors of a presentation have a common modulus `N` for each bound `M` on
the coordinates, so the hypotheses on moduli in `Theorems.vojta_explicit` can be met. -/
def exists_hasModulus : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}
    {K D A : V.Divisor} {g : ℕ} (Δ : Presentation K D A g) {lK lD lA : V.LocalHeight}
    (hK : K.IsWeilFunction lK) (hD : D.IsWeilFunction lD) (hA : A.IsWeilFunction lA) (M : ℕ+),
    ∃ N, Δ.atlas.HasModulus K Δ.κ lK M N ∧ Δ.atlas.HasModulus D Δ.h lD M N ∧
      Δ.atlas.HasModulus A Δ.a lA M N

open Real Growth SmoothProperVariety in
/-- The height of a big divisor is bounded below off a proper closed set: in the setting of
`Theorems.vojta_explicit`, `h_A ≥ -2 (log N + log M + 1)` off an exceptional set that depends
only on `Δ`. -/
def neg_le_height_big : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}
    {K D A : V.Divisor} {g : ℕ} (Δ : Presentation K D A g) {lA : V.LocalHeight}
    {M N : ℕ+} (hM : (tower 5 ((400 * (g + 1)) ^ 2)).factorial ∣ M)
    (hA : Δ.atlas.HasModulus A Δ.a lA M N) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {P : V.Point F} (hP : P.pt ∉ Δ.exceptional (2 ^ 2 ^ (400 * (g + 1)) ^ 2)),
    -(2 * (log (N : ℕ) + log (M : ℕ) + 1)) ≤ lA.height P

open AlgebraicGeometry NumberField SmoothProperVariety in
/-- **On the projective line minus `{0, 1, ∞}` the terms of Vojta's inequality are those of `abc`.**
Over every number field `k` there is a variety of dimension one with function field `k(t)`, the
projective line, with divisors that satisfy the hypotheses of the conjecture: the divisor `K` of
`dt`, a normal crossings divisor `D` with support `{0, 1, ∞}`, and a big divisor `A` with support
`{∞}`. The points off `D` over a field `F` correspond to the values `x ≠ 0, 1` of `t`. For all Weil
functions, up to a constant that does not depend on `F`, the heights `h_K + h_D` and `h_A` are the
absolute height of `x`, and the truncated counting function, with no place left out, is the
logarithmic radical of `x + (1 - x) = 1`. -/
def exists_projectiveLine_vojta_terms : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    ∃ (V : SmoothProperVariety k) (t : V.K) (K D A : V.Divisor),
      V.dim = 1 ∧ Transcendental k t ∧ IntermediateField.adjoin k {t} = ⊤ ∧
      K.IsDivisorOf (FunctionField.topWedge k fun _ ↦ t) ∧ K.IsCanonical ∧
      D.IsNormalCrossings ∧ A.IsBig ∧
      D.support = {p | ¬Scheme.IsUnitAt p t ∨ ¬Scheme.IsUnitAt p (1 - t)} ∧
      A.support = {p | t ∉ Scheme.localRing p} ∧
      (∀ (F : Type) [Field F] [Algebra k F],
        Set.BijOn (fun P : V.Point F ↦ P.value t) {P | P.pt ∉ D.support} {0, 1}ᶜ) ∧
      ∀ lK lD lA : V.LocalHeight, K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA →
        ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (x : F),
          P.pt ∉ D.support → P.value t = x →
            |lK.height P + lD.height P - absLogHeight₁ x| ≤ C ∧
            |lA.height P - absLogHeight₁ x| ≤ C ∧
            |lD.truncatedCount P ∅ - logRadical x| ≤ C

open FunctionField in
/-- In characteristic zero, logarithmic general type for the empty boundary is general type. -/
def isLogGeneralType_empty_iff_isGeneralType : Prop :=
  ∀ {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K],
    IsLogGeneralType k K ∅ ↔ IsGeneralType k K

/-- The projective line is not Brody hyperbolic. -/
def not_isBrodyHyperbolic_projectiveLine : Prop :=
  ¬ IsBrodyHyperbolic {Y : Fin 2 → ℂ | Y ≠ 0}

open MvPolynomial in
/-- **Brody's theorem** (1978). A Brody hyperbolic closed algebraic subset of projective space is
Kobayashi hyperbolic. No theorem here gives a hyperbolic variety of positive dimension. -/
def isHyperbolicModulo_of_isBrodyHyperbolic : Prop :=
  ∀ {N : ℕ} {E : Set (MvPolynomial (Fin N) ℂ)}
    (homogeneous : ∀ P ∈ E, ∃ a, P.IsHomogeneous a)
    (hyperbolic : IsBrodyHyperbolic {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0}),
    IsHyperbolicModulo {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0} ∅

open Size Filter in
/-- Over a number field every polynomial has size `g` for all large `g`, so the hypothesis on size
in `Theorems.lang_vojta_effective` and the theorems beside it can be met for all finite sets of
forms. -/
def eventually_algebraicPolySizeLE : Prop :=
  ∀ {k ι : Type} [Field k] [NumberField k]
    (P : MvPolynomial ι k),
    ∀ᶠ g in atTop, AlgebraicPolySizeLE g P

open Size Filter in
/-- Over a number field every variety given by a generic point has parameters among its coordinates,
and size `g` for all large `g`, so the hypothesis on size in `Theorems.lang_vojta_effective` can
be met. -/
def exists_eventually_isGenericPointOfSize : Prop :=
  ∀ {k K : Type} [Field k] [NumberField k] [Field K]
    [Algebra k K] {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤),
    ∃ (n : ℕ) (T : Fin n → Fin (M + 1)), ∀ᶠ g in atTop, IsGenericPointOfSize k g x T

open MvPolynomial FunctionField in
/-- In characteristic zero the projective line minus `0`, `1`, `∞` is of logarithmic general type,
so the hypotheses of `Theorems.lang_vojta` can be met with a nonempty boundary. The generic point
is `(1 : t)` in the field `k(t)` of rational functions. -/
def isLogGeneralType_projectiveLine_three_points : Prop :=
  ∀ (k : Type) [Field k] [CharZero k],
    IsLogGeneralType k (RatFunc k) (commonZeroValuations ![1, RatFunc.X]
      (fun _ : Unit ↦ (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) k)) fun _ ↦ 3)

open MvPolynomial FunctionField in
/-- In characteristic zero the Fermat curve `x ^ d + y ^ d = z ^ d` of degree `d ≥ 4` is a
`ProjVariety` of dimension one and of general type, so the hypotheses of
`Theorems.bombieri_lang` can be met. The bijection `i` names the three coordinates. -/
def exists_fermatCurve_isGeneralType : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] {d : ℕ} (hd : 4 ≤ d),
    ∃ (V : ProjVariety k) (i : Fin 3 ≃ Fin (V.M + 1)),
      V.ideal = Ideal.span {X (i 0) ^ d + X (i 1) ^ d - X (i 2) ^ d} ∧
      Algebra.trdeg k V.functionField = 1 ∧ IsGeneralType k V.functionField

open MvPolynomial FunctionField in
/-- Projective space of positive dimension over a number field is not of general type, since its
rational points are dense. So `IsGeneralType` does not hold for all varieties. -/
def not_isGeneralType_projectiveSpace : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] (V : ProjVariety k)
    (M_pos : 0 < V.M) (whole : V.ideal = ⊥),
    ¬IsGeneralType k V.functionField

open MvPolynomial FunctionField AffineVariety in
/-- The affine cone over a projective variety of general type and positive dimension dominates it.
So `Theorems.bombieri_lang_uniform` applies to the cones over such varieties over `ℂ`, such as
Fermat curves of degree at least four. -/
def dominatesGeneralType_cone : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] (V : ProjVariety k)
    (dim_pos : 0 < Algebra.trdeg k V.functionField)
    (generalType : IsGeneralType k V.functionField),
    DominatesGeneralType (zeroLocus k V.ideal)

open Matrix in
/-- The special points are those that come from tori: for an arithmetic group `Γ`, the `Γ`-orbit of
a point `y` of the domain is a special subvariety if and only if `y` lies in the real span of a
commutative rational subalgebra. -/
def special_orbit_iff_exists_commutative : Prop :=
  ∀ {n : ℕ} {D : HermitianDatum n}
    {Γ : Subgroup (GL (Fin n) ℤ)} (arithmetic : D.IsArithmetic Γ) {y : Fin n → ℝ}
    (hy : y ∈ D.domain),
    D.IsSpecial Γ (Γ.translates {y}) ↔ ∃ U : Submodule ℚ (Fin n → ℚ),
      (∀ a ∈ U, ∀ b ∈ U, D.ad ℚ a *ᵥ b = 0) ∧ y ∈ U.realSpan

open Matrix in
/-- **Siegel space with `Sp(2g, ℤ)` is a pure Shimura datum.** Classically its quotient is the
moduli space `𝒜_g` of principally polarised abelian varieties; this is not proved here. The Lie
algebra is `𝔰𝔭(2g, ℚ)`, by `e`, and the dimension is `g (g + 1) / 2`. The domain is homeomorphic to
the Siegel upper half-space: the point `φ τ` is the real matrix that acts on the columns of `(τ; 1)`
by `i / 2`. The group `Sp(2g, ℤ)` acts on the Lie algebra by conjugation, through an arithmetic
group, and on the domain this is the action `τ ↦ (A τ + B) (C τ + D)⁻¹`. The complex structure and
the modular forms of Siegel space are not compared here with those of the datum. -/
def exists_siegel_datum : Prop :=
  ∀ (g : ℕ),
    ∃ (n : ℕ) (S : HermitianDatum n) (e : (Fin n → ℚ) ≃ₗ[ℚ] LieAlgebra.Symplectic.sp (Fin g) ℚ)
      (φ : {τ : Matrix (Fin g) (Fin g) ℂ // τ.IsSymm ∧ (τ.map Complex.im).PosDef} ≃ₜ S.domain)
      (ρ : symplecticGroup (Fin g) ℤ →* GL (Fin n) ℤ),
      (∀ x y, e (S.ad ℚ x *ᵥ y) = ⁅e x, e y⁆) ∧ S.dim = g * (g + 1) / 2 ∧
      S.IsArithmetic ρ.range ∧
      (∀ τ, (∑ i, (φ τ).1 i • (e (Pi.single i 1)).1.map ((↑) : ℚ → ℂ)) *
        fromRows τ.1 (1 : Matrix (Fin g) (Fin g) ℂ) = (Complex.I / 2) • fromRows τ.1 1) ∧
      (∀ γ x, (e ((ρ γ).1.map (↑) *ᵥ x)).1 =
        γ.1.map (↑) * (e x).1 * (γ.1.map ((↑) : ℤ → ℚ))⁻¹) ∧
      ∀ γ A B C D, γ.1.map ((↑) : ℤ → ℂ) = fromBlocks A B C D → ∀ τ τ',
        (ρ γ).1.map (↑) *ᵥ (φ τ).1 = φ τ' ↔ τ'.1 = (A * τ.1 + B) * (C * τ.1 + D)⁻¹

open Matrix MatrixGroups UpperHalfPlane in
/-- **The modular curve is a pure Shimura variety, and its special points are the CM points.** The
Lie algebra is `𝔰𝔩₂`, by `M`, and the dimension is `1`. The domain is homeomorphic to the upper
half-plane: the point of `τ = u + i v` is the matrix `(u -|τ|²; 1 -u) / (2 v)`. The group `SL(2, ℤ)`
acts by Möbius maps, through an arithmetic group. The orbit of `τ` is a special subvariety if and
only if `τ` is an imaginary quadratic number. The forms and closed sets of the datum are not
compared here with classical modular forms. -/
def exists_modularCurve_datum : Prop :=
  let M (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x 0, x 1; x 2, -x 0]
    ∃ (D : HermitianDatum 3) (φ : ℍ ≃ₜ D.domain) (ρ : SL(2, ℤ) →* GL (Fin 3) ℤ),
      (∀ x y, M (D.ad ℝ x *ᵥ y) = M x * M y - M y * M x) ∧
      (∀ τ, M (φ τ) = (2 * τ.im)⁻¹ • !![τ.re, -Complex.normSq τ; 1, -τ.re]) ∧
      D.dim = 1 ∧ D.IsArithmetic ρ.range ∧
      (∀ γ τ, (ρ γ).1.map (↑) *ᵥ (φ τ).1 = φ (γ • τ)) ∧
      ∀ τ : ℍ, D.IsSpecial ρ.range (Set.range fun γ : SL(2, ℤ) ↦ (φ (γ • τ)).1) ↔
        ∃ b c : ℚ, (τ : ℂ) ^ 2 + b * τ + c = 0

open Matrix in
/-- For `r ≥ 1` the torus `(ℂˣ)^r` is, as a set, a mixed Shimura variety (its closed sets are not
compared here with those of the torus), with the expected special subvarieties. The Lie algebra is
`ℚ w ⊕ ℚ^r`, where `w` acts on `ℚ^r` by `2`, and the group is that of all integral automorphisms.
The domain is a copy of `ℂ^r`, by `μ`, and its dimension is `r`. Two of its points are equivalent if
and only if they have the same image under `e z = (exp (2πi z₁), …, exp (2πi z_r))`. The special
sets are the preimages of the torsion cosets `e a · e H_ℂ` of subtori, for rational `a` and `H`. -/
def exists_mixedShimura_torus : Prop :=
  ∀ (r : ℕ) [NeZero r],
    let μ (z : Fin r → ℂ) : Fin (r + 1) → ℂ := (-2⁻¹ : ℂ) • Fin.cons 1 z
    let e (z : Fin r → ℂ) : Fin r → ℂ := fun i ↦ Complex.exp (2 * Real.pi * Complex.I * z i)
    ∃ D : MixedShimuraDatum (r + 1),
      (∀ x y, D.ad ℚ x *ᵥ y = (2 * x 0) • y - (2 * y 0) • x) ∧
      D.w = Pi.single 0 1 ∧ D.u = ⊥ ∧ D.base = μ 0 ∧ D.IsArithmetic D.aut ∧
      D.domain = Set.range μ ∧ D.dim = r ∧
      (∀ z z', D.OrbitEquivalent D.aut (μ z) (μ z') ↔ e z' = e z) ∧
      ∀ S, D.IsSpecial D.aut S ↔ ∃ (a : Fin r → ℚ) (H : Submodule ℚ (Fin r → ℚ)),
        S = μ '' {z | ∃ h ∈ H.complexSpan, e z = e ((fun i ↦ (a i : ℂ)) + h)}

open Matrix ComplexConjugate UpperHalfPlane in
/-- The Heisenberg extension of the datum of the universal elliptic curve is a mixed Shimura datum.
(Classically its domain covers a `𝔾ₘ`-torsor over the universal elliptic curve, and dividing by `u`
gives that family, of dimension `2`; no group or special subvariety is described
here.) The Lie algebra is the semidirect product of `𝔤𝔩₂` with the Heisenberg algebra
`ℚ² ⊕ ℚ`, given by the faithful representation `M`. The grading element is the identity of `𝔤𝔩₂`,
and `u` is the centre of the Heisenberg algebra, a line. The domain consists of the points
`μ τ z s`, for `τ` in the upper half-plane and complex `z` and `s`, and its dimension is `3`. -/
def exists_mixedShimura_ellipticFamily : Prop :=
  let M (x : Fin 7 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
      !![x 0 + x 3, -x 5, x 4, x 6;
         0,          x 0, x 1, x 4;
         0,          x 2, x 3, x 5;
         0,            0,   0,   0]
    let μ (τ : ℍ) (z s : ℂ) : Fin 7 → ℂ :=
      (τ - conj (τ : ℂ))⁻¹ • ![conj (τ : ℂ), -(conj (τ : ℂ) * τ), 1, -τ, conj (τ : ℂ) * z, z, s]
    ∃ D : MixedShimuraDatum 7, (∀ x y, M (D.ad ℚ x *ᵥ y) = M x * M y - M y * M x) ∧
      D.w = ![1, 0, 0, 1, 0, 0, 0] ∧ D.u = ℚ ∙ Pi.single 6 1 ∧ D.base = μ I 0 0 ∧
      D.domain = {x | ∃ τ z s, μ τ z s = x} ∧ D.dim = 3 ∧ Module.finrank ℚ D.u = 1

open MvPolynomial NumberField IsDedekindDomain in
/-- The Fermat hypersurface `∑ Xᵢ ^ d = 0` has good reduction at every prime that does not divide
`d`. So `Theorems.shafarevich_hypersurfaces` applies to it for `d ≥ 3`. -/
def fermatHypersurface_hasGoodReduction : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (n : ℕ) {d : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} (notMem : (d : 𝓞 K) ∉ v.asIdeal),
    (∑ i : Fin n, X i ^ d : MvPolynomial (Fin n) K).HasGoodReduction v

open MvPolynomial NumberField ProjectiveIdeal in
/-- Projective space `ℙⁿ`, with the zero ideal, is a smooth variety of dimension `n` with good
reduction at every prime. No theorem here gives an example of `IsOfGeneralType`,
`IsCanonicallyPolarised` or `HasSemiampleCanonicalClass`. -/
def projectiveSpace_isSmoothVariety : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n d : ℕ),
    IsSmoothVariety n d (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) ∧
      ∀ v, HasSmoothReduction n (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) v

open ProjectiveIdeal in
/-- A smooth projective variety in characteristic zero has a generic point. So the notions that
speak of all generic points are not void. -/
def exists_isGenericZero : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {N n d : ℕ}
    {I : Ideal (MvPolynomial (Fin N) K)} (smooth : IsSmoothVariety n d I),
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), IsGenericZero I x

open ProjectiveIdeal in
/-- A smooth canonically polarised variety in characteristic zero is of general type. So over a
number field `Theorems.shafarevich_generalType_effective` applies to it, given a finite set of
primes outside which it has smooth reduction; that one exists is classical, and not proved here. -/
def isOfGeneralType_of_isCanonicallyPolarised : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {N n d : ℕ}
    {I : Ideal (MvPolynomial (Fin N) K)} (smooth : IsSmoothVariety n d I)
    (polarised : IsCanonicallyPolarised n I),
    IsOfGeneralType I

end Statements
end

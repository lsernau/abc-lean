import Mathlib

/-!
# Power sums and the residue classes of a recurrence sequence

Along an arithmetic progression, an integer linear recurrence sequence `u` with nonzero
characteristic roots is a power sum `u (L m + r) = ∑ Qᵢ(m) βᵢ ^ m` with complex roots `βᵢ` and
polynomial coefficients `Qᵢ` (`IsClassForm`); this subsequence is a *class* of `u` modulo `L`. If
the class is non-degenerate (`IsNondegenerate`), its sign for large `m` depends only on the
*dominant* roots, those of largest modulus. This file defines the dominant part of a power sum and
the *tame* classes (`IsTameClass`); `Theorems.Positivity` decides the sign of non-degenerate tame
classes. Recurrences themselves are Mathlib's `LinearRecurrence`, and algorithms read them as lists
(`LinearRecurrence.toLists`). Stable, oscillating, critical and tame are not standard terms. In the
examples, `exp (i θ) = (3 + 4 i) / 5`.
-/

open Polynomial

noncomputable section

/-- The input by which a solution `u` of the recurrence `E` is given to an algorithm: the list of
the coefficients of `E`, in the order of `E.coeffs` (the `i`-th multiplies `u (n + i)`), and the
list of the initial terms `u 0, …, u (k - 1)`, `k` the order. -/
def LinearRecurrence.toLists (E : LinearRecurrence ℤ) (u : ℕ → ℤ) : List ℤ × List ℤ :=
  (List.ofFn E.coeffs, (List.range E.order).map u)

namespace Recurrence

/-- The value at `k` of the generalised power sum (exponential polynomial) `∑ Pᵢ(k) αᵢ ^ k` with
roots `αᵢ` and polynomial coefficients `Pᵢ`. -/
def expPolySum {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

/-- The closed form of the class `m ↦ u (L m + r)` of an integer sequence `u`: it is the power sum
`∑ Qᵢ(m) βᵢ ^ m` with distinct nonzero complex roots `βᵢ` and nonzero polynomials `Qᵢ`; it is
unique up to the order of the terms. The zero sequence is the empty sum, `s = 0`. For `L = 1`,
`r = 0` this is the closed form of `u`. -/
def IsClassForm (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum β Q m

/-- A power sum with the nonzero roots `βᵢ` is *non-degenerate* if no quotient `βᵢ / βⱼ` with
`i ≠ j` is a root of unity. -/
def IsNondegenerate {s : ℕ} (β : Fin s → ℂ) : Prop :=
  ∀ i j, IsOfFinOrder (β i / β j) → i = j

/-- The largest modulus `R = max |βᵢ|` of the roots, and `0` if there are none. -/
def dominantModulus {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

/-- The indices of the *dominant* roots, those of largest modulus. -/
def dominantIndices {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus β

/-- The *dominant part* `D(x, m) = Re ∑ Qᵢ(x) βᵢ ^ m`, summed over the dominant roots. For `x = m`
it is the real part of the sum of the dominant terms of the power sum. The argument `x` of the
polynomials is kept apart from the exponent `m`, to separate growth from rotation. -/
def dominantPart {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m).re

/-- The largest degree `e` of a polynomial `Qᵢ` at a dominant root, and `0` if there are no roots.
It is `0` exactly if all dominant roots are simple, that is, have constant `Qᵢ`. -/
def dominantDegree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices β).sup fun i => (Q i).natDegree

/-- The coefficient of `x ^ e` in the dominant part `D(x, m)`, where `e` is `dominantDegree β Q`. -/
def dominantLead {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).coeff (dominantDegree β Q) * β i ^ m).re

/-- The number of dominant roots with multiplicity, where `βᵢ` has multiplicity `deg Qᵢ + 1` (and
`1` if `Qᵢ = 0`, which `IsClassForm` excludes). -/
def dominantCount {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices β, ((Q i).natDegree + 1)

/-- A power sum is *stable* if `D(x, m) ≥ 0` for all `m` and all real `x` above a bound that does
not depend on `m`. An example is `5 ^ m (2 + cos m θ)`. -/
def IsStableClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m

/-- A power sum is *oscillating* if the coefficient of `x ^ e` in `D(x, m)`, where `e` is
`dominantDegree β Q`, is negative for some `m`. An example is `5 ^ m cos m θ`; a negative
sequence such as `-2 ^ m` counts too. -/
def IsOscillatingClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead β Q m < 0

/-- A power sum is *critical* with constant `c` if
`D(x, m) = R ^ m ((A x + C) (1 - Re w) + B Im w)`, where `R` is the largest modulus, `w = l ^ m / z`
with `|l| = |z| = 1`, and `A > 0`, `B`, `C` are real with `0 < |B| < c A`. An example for `c > 1` is
`5 ^ m (m (1 - cos m θ) + sin m θ)`. Its sign depends on how well `m arg l` approximates `arg z`
modulo `2 π`; this is the shape in the hardness result of Ouaknine and Worrell for order six. The
notion is used only for six dominant roots with multiplicity; with `l = 1` it also holds for the
empty sum and for sums such as `2 m`. -/
def IsCriticalClass (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m =
      dominantModulus β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

/-- A power sum is *tame* if it is stable, or oscillating, or has at most seven dominant roots with
multiplicity and, if it has six, is not critical with the constant `7` (a little more than `2 π`).
The empty sum is tame. Six is the only exception because a non-degenerate class of a recurrence
with at most five, or with seven, dominant roots is stable or oscillating. -/
def IsTameClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass β Q ∨ IsOscillatingClass β Q ∨ dominantCount β Q ≤ 5 ∨ dominantCount β Q = 7 ∨
    (dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q)

/-- All classes `m ↦ u (L m + r)`, `r < L`, of the integer sequence `u` are non-degenerate tame
power sums. This holds trivially for `L = 0`. -/
def HasTameClasses (u : ℕ → ℤ) (L : ℕ) : Prop :=
  ∀ r < L, ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassForm u L r β Q ∧ IsNondegenerate β ∧ IsTameClass β Q

end Recurrence

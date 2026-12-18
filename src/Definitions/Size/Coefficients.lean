import Mathlib

/-!
# Sizes of equations of subsets of a projective variety

Bounds for degrees and heights in the Zilber–Pink theorems are bounds for equations. An integer
polynomial has *size* at most `R` if its degree and coefficients are at most `R`; a set has
equations of size `R` if they are such polynomials in the coordinates and in one algebraic number
of that size. A set `X` maps to projective space, and `line p` is the punctured line in `ℂ^κ` of
the homogeneous coordinates of the point `p`. The bound `R` is on the coefficients themselves;
`Size.PolySizeLE` bounds their logarithm.
-/

open MvPolynomial

variable {A κ : Type}

/-- The integer polynomial `P` has size at most `R`: its total degree and the absolute values of its
coefficients are at most `R`. -/
def MvPolynomial.SizeAtMost (R : ℕ) (P : MvPolynomial κ ℤ) : Prop :=
  P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

/-- The complex number `η` is a root of a nonzero integer polynomial of degree and coefficients at
most `R`. This bounds its degree and its height. For `R = 0` no number qualifies. -/
def AlgebraicOfSize (R : ℕ) (η : ℂ) : Prop :=
  ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ P.SizeAtMost R ∧ aeval (fun _ => η) P = 0

/-- The numerators and denominators of the entries of the rational vector `x` are at most `s` in
absolute value: each entry has multiplicative height at most `s`. -/
def HeightAtMost (s : ℕ) (x : κ → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

/-- The set `Z ⊆ ℂ^κ` is locally closed, with equations and inequations of size at most `R` over
`ℤ[ζ]`: it is the set where all members of a family `𝓔` vanish and some member of a family `𝓧` does
not. The members are integer polynomials in the coordinates and in `ζ` (the variable `none`);
nothing is asked of `ζ` itself. A closed set has `𝓧 = {1}`. -/
def IsLocallyClosedOfSize (R : ℕ) (ζ : ℂ) (Z : Set (κ → ℂ)) : Prop :=
  ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, P.SizeAtMost R) ∧
    Z = {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧
      ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

variable (X : Set A) (line : A → Set (κ → ℂ))

/-- The subset `V` of `X` has equations of size at most `R`: there are an algebraic number `η` and
integer polynomials `P(T, x)`, all of size at most `R`, such that `V` consists of the points on
whose line all `P(η, x)` vanish (a point whose line is empty lies in `V`). So `V` is the trace
on `X` of a closed set defined over the number field `ℚ(η)`. Together with a bound
for the equations of the image of `X`, this bounds the degree and the height of `V` and the degree
of a field of definition. The polynomials need not be homogeneous: one vanishes on a line iff its
homogeneous parts do. -/
def IsCutOutOfSize (R : ℕ) (V : Set A) : Prop :=
  ∃ η, AlgebraicOfSize R η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, P.SizeAtMost R) ∧
    V = {p ∈ X | ∀ P ∈ 𝓔, ∀ x ∈ line p, aeval (fun o => o.elim η x) P = 0}

/-- The subset `V` of `X` is cut out over the field `K ⊆ ℂ` in degree at most `δ`: it consists of
the points on whose line a family of polynomials of degree at most `δ` with coefficients in `K`
vanishes. If the image of `X` is defined over `K`, so is that of `V`. -/
def IsCutOutOverField (K : IntermediateField ℚ ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, P.totalDegree ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {p ∈ X | ∀ P ∈ 𝒢, ∀ x ∈ line p, eval x P = 0}

open IntermediateField in
/-- The field `K ⊆ ℂ` is a finite extension, of degree at most `d`, of a purely transcendental field
`ℚ(t₁, …, tₘ)`. For `m = 0` it is a number field of degree at most `d`. For `d = 0` no field
qualifies. The number `m`, the transcendence degree of `K`, is not bounded. -/
def IntermediateField.FinitelyGeneratedOfDegree (d : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (adjoin ℚ (Set.range t)) K₀ ≤ d ∧ K₀.restrictScalars ℚ = K

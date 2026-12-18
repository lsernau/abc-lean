import Mathlib

/-!
# Codes of integer polynomials

To be the input of a computable function, an integer polynomial is written as a list of signed
monomials (`PolynomialCode`). A list of codes is a system of equations over a ring `ℤ[θ]`, with the
solution set `PolynomialCode.zeroSet`.
-/

/-- A code of an integer polynomial in the variables `x₀, x₁, …`: a list of monomials, each given
by a sign (`true` for minus) and the list of the indices of its factors. So `x₁² - x₀ x₂` has the
code `[(false, [1, 1]), (true, [0, 2])]`. The empty list of indices is the monomial `1`, and a
coefficient is written by repeating its monomial. Every integer polynomial has a code. -/
abbrev PolynomialCode : Type := List (Bool × List ℕ)

namespace PolynomialCode

/-- The value at `x` of the polynomial with code `p`. With a constant `x`, all variables are read
as one, and `p` stands for a polynomial in one variable. -/
def val {R : Type} [CommRing R] (x : ℕ → R) (p : PolynomialCode) : R :=
  (p.map fun m ↦ (if m.1 then -1 else 1) * (m.2.map x).prod).sum

/-- The common zeros `y ∈ R^N` of a list `G` of codes, read as polynomials over `ℤ[θ]`: the
variables `x₀, x₁, …, x_N` take the values `θ, y₀, …, y_(N-1)`, and all further variables the value
zero. -/
def zeroSet {R : Type} [CommRing R] (θ : R) (N : ℕ) (G : List PolynomialCode) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, c.val ((θ :: List.ofFn y).getD · 0) = 0}

end PolynomialCode

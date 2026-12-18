import Definitions.Size.Polynomial

/-!
# The size of equations over a field and of a projective variety

The size of integer polynomials (`Size.PolySizeLE`) is extended to polynomials with algebraic
coefficients and to irreducible projective varieties given by a generic point. Over a number field
every polynomial has size `g` for all large `g`, and every variety has some parameters with
respect to which it has size `g` for all large `g` (`Theorems.eventually_algebraicPolySizeLE`,
`Theorems.exists_eventually_isGenericPointOfSize`).
-/

open MvPolynomial

namespace Size

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]

/-- The polynomial `P` over `k` has size `g`: it arises from an integer polynomial of size `g` in
more variables by substituting elements `θᵢ` of `k` for the extra variables, each `θᵢ` a root of a
nonzero integer polynomial of size `g`. In characteristic zero `g` bounds the degree of `P` and, by
a function of `g`, the degrees and heights of its coefficients. For an integer polynomial this is
weaker than `PolySizeLE`: the constant `9 = 3 ^ 2` has size `2`. Junk value: in characteristic
`p ≤ 2 ^ g` every element of `k` is such a root (see `HasRelationOfSize`), so the coefficients are
not bounded. -/
def AlgebraicPolySizeLE (g : ℕ) (P : MvPolynomial ι k) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → k) (Q : MvPolynomial (Fin r ⊕ ι) ℤ), (∀ i, HasRelationOfSize g ![θ i]) ∧
    PolySizeLE g Q ∧ aeval (Sum.elim (fun i ↦ C (θ i)) X) Q = P

variable (k) in
/-- `x` is the generic point of an irreducible subvariety of `ℙ^M` over `k` that is not contained in
the hyperplane `x₀ = 0`, with function field `K` and dimension `n`, and the variety has size `g`
with respect to the parameters `x (T 0), …, x (T (n - 1))`: each coordinate is a root of a nonzero
integer polynomial of size `g` in itself and the parameters. The size depends on the choice of
parameters. The variety need not be geometrically irreducible. In characteristic zero `ℙ^M` has
finitely many subvarieties over `k` of each size. Junk value: in characteristic `p ≤ 2 ^ g` the
bound on the size is no condition. -/
structure IsGenericPointOfSize (g : ℕ) {M n : ℕ} (x : Fin (M + 1) → K) (T : Fin n → Fin (M + 1)) :
    Prop where
  /-- The homogeneous coordinates are scaled to the affine chart `x₀ = 1`. -/
  x_zero : x 0 = 1
  /-- The affine coordinates generate the function field. -/
  adjoin_eq_top : IntermediateField.adjoin k (Set.range x) = ⊤
  /-- The parameters are a transcendence basis. -/
  isTranscendenceBasis : IsTranscendenceBasis k (x ∘ T)
  /-- Each coordinate satisfies an integer equation of size `g` over the parameters. -/
  isAlgebraicOfSize (i : Fin (M + 1)) : IsAlgebraicOfSize g (x ∘ T) (x i)

end Size

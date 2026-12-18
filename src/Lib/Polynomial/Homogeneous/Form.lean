import Lib.Elimination.Tactic
import Lib.Polynomial.Homogeneous.Basic

/-!
# Forms given by their coefficients

This file identifies homogeneous polynomials with their vectors of coefficients, so that they can be
treated as points of an affine space. `Exponent n d` is the set of exponent vectors of the monomials
of degree `d` in `n` variables, and `Form A n d` is the module of functions from it to a commutative
ring `A`. The linear maps `Form.poly` and `Form.ofPoly` are inverse bijections between these vectors
and the homogeneous polynomials of degree `d` (`poly_ofPoly`, `ofPoly_poly`).

Let `σ` be a growth scale (`GrowthScale`); each bound `σ s` is at least the square of the one
before. If `n + d ≤ σ s`, then a form arises by substituting its coefficients and the variables into
an integer polynomial of degree and logarithmic height at most `σ (s + 2)`
(`poly_mem_smallPolysOver`). If also `σ.Absorbs id`, so that `2 ^ σ s` is at most a later term, then
there are at most `σ (s + 5)` exponents (`card_exponent_le`). The file is used in
`Lib.Projective.Smooth.Discriminant`, to show that smoothness is an open condition.
-/

open Size Set

namespace MvPolynomial

/-- The exponent vectors of the monomials of degree `d` in `n` variables. -/
abbrev Exponent (n d : ℕ) : Type := Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) d

/-- A homogeneous polynomial of degree `d` in `n` variables over `A`, given by its vector of
coefficients. -/
abbrev Form (A : Type) (n d : ℕ) : Type := Exponent n d → A

variable {A B : Type} [CommRing A] [CommRing B] {n d s : ℕ} {σ : GrowthScale}

/-- If `n + d ≤ σ s`, there are at most `σ (s + 5)` monomials of degree `d` in `n` variables. Their
number is at most `2 ^ (n + d)`, and the hypothesis `σ.Absorbs id`, which says that
`σ s ≤ σ.dim (s + 1)`, allows `n + d` to be used as an exponent. -/
theorem card_exponent_le (hσ : σ.Absorbs id) (size : n + d ≤ σ s) :
    Fintype.card (Exponent n d) ≤ σ (s + 5) := by
  grw [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose, Nat.choose_le_two_pow,
    Finset.card_fin, Nat.sub_le]
  small

namespace Form

/-- The homogeneous polynomial of degree `d` with a given vector of coefficients. -/
@[irreducible] noncomputable def poly : Form A n d →ₗ[A] MvPolynomial (Fin n) A :=
  ∑ α, monomial α.1 ∘ₗ LinearMap.proj α

/-- The vector of the coefficients of a polynomial at the monomials of degree `d`. -/
noncomputable def ofPoly (d : ℕ) : MvPolynomial (Fin n) A →ₗ[A] Form A n d :=
  LinearMap.pi fun α ↦ lcoeff A α.1

theorem poly_apply (F : Form A n d) : F.poly = ∑ α, monomial α.1 (F α) := by
  simp [poly]

/-- The polynomial of a vector of coefficients commutes with a change of the ring. -/
theorem map_poly (φ : A →+* B) (F : Form A n d) : map φ F.poly = poly (φ ∘ F) := by
  simp [poly_apply]

theorem isHomogeneous_poly (F : Form A n d) : F.poly.IsHomogeneous d := by
  rw [poly_apply]
  refine IsHomogeneous.sum _ _ _ fun α _ ↦ isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_sum]
  exact (Finset.mem_finsuppAntidiag.mp α.2).1

theorem coeff_poly (F : Form A n d) (α : Exponent n d) : F.poly.coeff α = F α := by
  simp [poly_apply, coeff_monomial]

/-- To prove a property of all coefficients of `F.poly`, check it for the entries of `F`, and for
zero at the exponents of other degrees. -/
theorem forall_coeff_poly {F : Form A n d} {P : (Fin n →₀ ℕ) → A → Prop}
    (zero : ∀ α, α.degree ≠ d → P α 0) (hF : ∀ α : Exponent n d, P α (F α)) (α : Fin n →₀ ℕ) :
    P α (F.poly.coeff α) := by
  by_cases hα : α.degree = d
  · have mem : α ∈ Finset.univ.finsuppAntidiag d := by simpa [Finsupp.degree_eq_sum] using hα
    exact F.coeff_poly ⟨α, mem⟩ ▸ hF ⟨α, mem⟩
  · exact F.isHomogeneous_poly.coeff_eq_zero hα ▸ zero α hα

/-- A homogeneous polynomial of degree `d` is recovered from its coefficients in degree `d`. -/
theorem poly_ofPoly {F : MvPolynomial (Fin n) A} (hF : F.IsHomogeneous d) :
    (ofPoly d F).poly = F :=
  MvPolynomial.ext _ _ <| forall_coeff_poly (P := fun α a ↦ a = F.coeff α)
    (fun _ hα ↦ (hF.coeff_eq_zero hα).symm) fun _ ↦ rfl

theorem ofPoly_poly (F : Form A n d) : ofPoly d F.poly = F :=
  _root_.funext F.coeff_poly

/-- If `n + d ≤ σ s`, a form with coefficients in `W` is small of level `s + 2` over `W`: it is
obtained by substituting the variables and constants from `W` into an integer polynomial of degree
at most `σ (s + 2)` and `ℓ¹`-norm at most `2 ^ σ (s + 2)`. -/
theorem poly_mem_smallPolysOver (size : n + d ≤ σ s) {F : Form A n d} {W : Set A}
    (hF : ∀ α, F α ∈ W) :
    F.poly ∈ smallPolysOver (σ (s + 2)) W (Fin n) :=
  mem_smallPolysOver_of_coeff (by small) (F.isHomogeneous_poly.totalDegree_le.trans (by small))
    (forall_coeff_poly (fun _ _ ↦ zero_mem_smallPolyValues) fun α ↦
      mem_smallPolyValues_of_mem (hF α))

end Form

end MvPolynomial

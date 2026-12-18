import Lib.Derivation.Basic
import Lib.WittJet.Teichmuller

/-!
# The second Witt coordinate

This file computes the second coordinate `x₁` of sums, products and polynomial expressions of Witt
vectors `x = (x₀, x₁, …)` for a prime `p`. These are the rules for a `p`-derivation. One has
`(x + y)₁ = x₁ + y₁ + carry p x₀ y₀`, where the *carry* is the integer polynomial
`(a ^ p + b ^ p - (a + b) ^ p) / p`, and in characteristic `p` one has
`(x y)₁ = x₀ ^ p y₁ + y₀ ^ p x₁`.

Let `f` be a polynomial with coefficients in `W(K)`, `f₀` its reduction to `K`, and `z` a
tuple of Witt vectors over a `K`-algebra of characteristic `p`. By the chain rule for a derivation
along Frobenius, the second coordinate of `f(z)` is `c(z₀) + ∑ₗ (∂ₗ f₀)(z₀) ^ p zₗ₁` for a
polynomial `c` that depends only on `f` (`coeff_one_eval₂`). The rule without `c` holds for
`D y₁ + y₀ ^ (p - 1) D y₀`, where `D` is a `K`-derivation (`derivation_coeff_one_eval₂`). These
formulas are used for lifts of Frobenius modulo `p²` (`Lib.Cartier.Period.Lift`) and for the first
`p`-jet space of a plane curve (`New.Corollaries.Mordell.AuxiliaryFunction`).

Reference: Cuntz, Deninger, An alternative to Witt vectors, arXiv 1311.2774, formulas (1), (2) after
Thm 1; for `p`-derivations, Joyal, δ-anneaux et vecteurs de Witt, 1985; Buium, Geometry of p-jets,
1996, Introduction.
-/

open Finset MvPolynomial WittJet

noncomputable section

namespace WittVector

variable (p : ℕ) {R : Type*} [CommRing R]

/-! ### Sums and products -/

/-- The carry in the addition of Witt vectors: for a prime `p`, the value at `a`, `b` of the integer
polynomial `(a ^ p + b ^ p - (a + b) ^ p) / p`. It is the correction term in the second coordinate
of a sum (`add_coeff_one_eq_add_carry`). -/
def carry (a b : R) : R := -∑ i ∈ Ioo 0 p, (p.choose i / p : ℕ) * a ^ i * b ^ (p - i)

theorem map_carry {R' Φ : Type*} [CommRing R'] [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ)
    (a b : R) : φ (carry p a b) = carry p (φ a) (φ b) := by
  simp [carry]

variable {p} [Fact p.Prime]

theorem natCast_mul_carry (a b : R) : p * carry p a b = a ^ p + b ^ p - (a + b) ^ p := by
  simp [carry, add_pow_prime_eq' (Fact.out : p.Prime), mul_comm, mul_assoc, mul_left_comm]

/-- For a derivation `D`, the derivative of the carry of `a` and `b` is
`a ^ (p - 1) D a + b ^ (p - 1) D b - (a + b) ^ (p - 1) D (a + b)`. -/
theorem derivation_carry {K : Type*} [CommRing K] [Algebra K R] (D : Derivation K R R) (a b : R) :
    D (carry p a b) = a ^ (p - 1) * D a + b ^ (p - 1) * D b - (a + b) ^ (p - 1) * D (a + b) := by
  -- The partial derivatives of the form are computed over `ℤ`, where `p` cancels.
  have pderiv_eq (i : Fin 2) : pderiv i (carry p (X 0) (X 1) : MvPolynomial (Fin 2) ℤ) =
      X i ^ (p - 1) - (X 0 + X 1) ^ (p - 1) := by
    apply mul_left_cancel₀ (NeZero.natCast_ne p _)
    have eq := natCast_mul_carry (p := p) (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    apply_fun pderiv i at eq
    fin_cases i <;> simpa [mul_sub] using eq
  have chain : D (carry p a b) = (a ^ (p - 1) - (a + b) ^ (p - 1)) * D a +
      (b ^ (p - 1) - (a + b) ^ (p - 1)) * D b := by
    simpa [pderiv_eq, map_carry] using
      (D.restrictScalars ℤ).map_aeval_eq_sum_pderiv ![a, b] (carry p (X 0) (X 1))
  rw [chain, map_add]
  ring

/-- The ghost component `w₁ = x₀ ^ p + p x₁`. -/
theorem ghostComponent_one (x : WittVector p R) :
    ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
  simp [ghostComponent_apply, add_comm]

/-- The second coordinate of a sum of Witt vectors is the sum of the second coordinates plus the
carry of the first coordinates. -/
theorem add_coeff_one_eq_add_carry (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + carry p (x.coeff 0) (y.coeff 0) := by
  -- `R` is a quotient of a polynomial ring over `ℤ`, where `p` cancels from the additivity of `w₁`.
  obtain ⟨x, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) y
  have ghost := map_add (ghostComponent 1) x y
  simp only [ghostComponent_one, add_coeff_zero] at ghost
  have over_int : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + carry p (x.coeff 0) (y.coeff 0) := by
    apply mul_left_cancel₀ (NeZero.natCast_ne p _)
    linear_combination ghost - natCast_mul_carry (p := p) (x.coeff 0) (y.coeff 0)
  rw [← map_add, map_coeff, over_int]
  simp [map_carry]

/-- The carry is a cocycle, because addition of Witt vectors is associative. -/
theorem carry_add_carry (a b c : R) :
    carry p a (b + c) + carry p b c = carry p a b + carry p (a + b) c := by
  have assoc := congr(($(add_assoc (teichmuller p a) (teichmuller p b) (teichmuller p c))).coeff 1)
  simp only [add_coeff_one_eq_add_carry, add_coeff_zero, teichmuller_coeff_zero] at assoc
  linear_combination -assoc

omit [Fact p.Prime] in
/-- If `a` and `b` have valuation at most `γ`, then their carry has valuation at most `γ ^ p`, since
it is a form of degree `p` with integer coefficients. -/
theorem valuation_carry_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {a b : R} {γ : Γ} (ha : v a ≤ γ) (hb : v b ≤ γ) :
    v (carry p a b) ≤ γ ^ p := by
  refine (v.map_neg _).trans_le (v.map_sum_le fun i hi ↦ ?_)
  grw [map_mul, map_mul, map_pow, map_pow, ha, hb, (v.mem_integer_iff _).1 (natCast_mem _ _),
    one_mul, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ioo.1 hi).2.le]

/-- In characteristic `p`, the second coordinate of a product of Witt vectors is
`x₀ ^ p y₁ + y₀ ^ p x₁`. -/
theorem mul_coeff_one [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  -- As for sums, `p` cancels over `ℤ` from the multiplicativity of `w₁`. The term `p x₁ y₁` is zero
  -- in `R`.
  obtain ⟨x, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) y
  have ghost := map_mul (ghostComponent 1) x y
  simp only [ghostComponent_one, mul_coeff_zero] at ghost
  have over_int : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) :=
    mul_left_cancel₀ (NeZero.natCast_ne p _) (by linear_combination ghost)
  rw [← map_mul, map_coeff, over_int]
  simp

/-! ### Polynomial expressions -/

variable {K S σ : Type*} [CommRing K] [CommRing S] [Algebra K S]
  (f : MvPolynomial σ (WittVector p K))

/-- The first coordinate of `f(z)` is the value, at the first coordinates of `z`, of the reduction
of `f` to `K`. -/
theorem coeff_zero_eval₂ (z : σ → WittVector p S) :
    (valueAt z f).coeff 0 = aeval (fun l ↦ (z l).coeff 0) (f.map constantCoeff) := by
  rw [← constantCoeff_apply, eval₂_comp_left, aeval_def, eval₂_map]
  rfl

/-- The second Witt coordinate of `f([X₁], [X₂], …)`, where `[X]` is the Teichmüller representative.
It is a polynomial over `K`, the part of the second coordinate of `f(z)` that depends only on the
first coordinates of `z` (`coeff_one_eval₂`). -/
def coeffOneAtTeichmuller : MvPolynomial σ K :=
  (valueAt (fun l ↦ teichmuller p (X l)) f).coeff 1

/-- The value at `x` of `coeffOneAtTeichmuller f` is the second coordinate of `f([x₁], [x₂], …)`. -/
theorem aeval_coeffOneAtTeichmuller (x : σ → S) :
    aeval x (coeffOneAtTeichmuller f) = (valueAt (teichmuller p ∘ x) f).coeff 1 := by
  rw [coeffOneAtTeichmuller, ← RingHom.coe_coe, ← map_coeff, eval₂_comp_left]
  congr 2 <;> ext <;> simp

variable [Fintype σ] [CharP S p]

/-- **The second coordinate of a polynomial expression.** In characteristic `p`, the second
coordinate of `f(z)` is `c(z₀) + ∑ₗ (∂ₗ f₀)(z₀) ^ p zₗ₁`. Here `z₀` is the tuple of first
coordinates, `f₀` is the reduction of `f` to `K`, and `c = coeffOneAtTeichmuller f`. -/
theorem coeff_one_eval₂ (z : σ → WittVector p S) :
    (valueAt z f).coeff 1 =
      aeval (fun l ↦ (z l).coeff 0) (coeffOneAtTeichmuller f) + ∑ l, aeval (fun l ↦ (z l).coeff 0)
        (pderiv l (f.map constantCoeff)) ^ p * (z l).coeff 1 := by
  -- The difference `δ f = f(z)₁ - f([z₀])₁` is a derivation along `f ↦ f(z)₀ ^ p`.
  let δ (f : MvPolynomial σ (WittVector p K)) :=
    (valueAt z f).coeff 1 - (valueAt (teichmuller p ∘ fun l ↦ (z l).coeff 0) f).coeff 1
  suffices chain : ∀ f, δ f = ∑ l, (valueAt z (pderiv l f)).coeff 0 ^ p * (z l).coeff 1 by
    simpa only [← sub_eq_iff_eq_add', pderiv_map, aeval_coeffOneAtTeichmuller, ← coeff_zero_eval₂]
      using chain f
  apply eq_sum_pderiv_smul <| (_root_.frobenius S p).comp <| constantCoeff.comp (eval₂Hom _ z)
  case const => simp [δ]
  case var => simp [δ]
  case add =>
    -- Both terms gain the same carry, that of `f(z₀)` and `g(z₀)`.
    intro f g
    simp [δ, add_coeff_one_eq_add_carry, coeff_zero_eval₂]
    ring
  case mul =>
    -- Both terms obey the product rule for second coordinates.
    intro f g
    simp only [RingHom.comp_apply, frobenius_def]
    simp [δ, mul_coeff_one, coeff_zero_eval₂]
    ring

/-- **The chain rule for the second coordinate.** In characteristic `p` let `D` be a `K`-derivation,
and put `Fd y = D y₁ + y₀ ^ (p - 1) D y₀`; formally this is `1 / p` times the derivative of the
ghost component `y₀ ^ p + p y₁` (the map `F d` of the de Rham–Witt complex). Then
`Fd (f(z)) = ∑ₗ (∂ₗ f)(z)₀ ^ p Fd zₗ`. -/
theorem derivation_coeff_one_eval₂ (D : Derivation K S S) (z : σ → WittVector p S) :
    let Fd (y : WittVector p S) := D (y.coeff 1) + y.coeff 0 ^ (p - 1) * D (y.coeff 0)
    Fd (valueAt z f) = ∑ l, (valueAt z (pderiv l f)).coeff 0 ^ p * Fd (z l) := by
  -- The map `Fd` is a derivation along `y ↦ y₀ ^ p` that vanishes on `W(K)`.
  intro Fd
  have add (x y) : Fd (x + y) = Fd x + Fd y := by
    -- The derivative of the carry is what `y₀ ^ (p - 1) D y₀` lacks to be additive.
    simp only [Fd, add_coeff_zero, add_coeff_one_eq_add_carry, map_add, derivation_carry]
    ring
  have mul (x y) : Fd (x * y) = x.coeff 0 ^ p * Fd y + y.coeff 0 ^ p * Fd x := by
    have constant (a : S) : D (a ^ p) = 0 := by simp
    simp only [Fd, mul_coeff_zero, mul_coeff_one, map_add, D.leibniz, constant]
    rw [← pow_sub_one_mul (NeZero.ne p) (x.coeff 0), ← pow_sub_one_mul (NeZero.ne p) (y.coeff 0)]
    ring
  revert f
  apply eq_sum_pderiv_smul <| (_root_.frobenius S p).comp <| constantCoeff.comp (eval₂Hom _ z)
  case const => simp [Fd]
  case var => simp
  case add => simp [add]
  case mul =>
    simp only [RingHom.comp_apply, frobenius_def]
    simp [mul]

end WittVector

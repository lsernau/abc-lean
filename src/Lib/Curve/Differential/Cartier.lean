import Lib.Cartier.Operator
import Lib.Curve.Differential.Basic

/-!
# Katz's formula for the Cartier operator of a curve

Let `F / k` be a function field of one variable over a perfect field of characteristic `p`, and
`dx ≠ 0`. The powers `x ^ i`, `i < p`, span `F` over its `p`-th powers, and the Cartier operator `C`
takes `φ = ∑ aᵢ ^ p x ^ i` to `a_(p-1)`. Hochschild's formula, applied to each term, expresses
`(C φ * D x) ^ p` through the iterates of a vector field `D` (`katz_formula`). It follows that
the functions with zero differential are `p`-th powers (`exists_pow_eq_of_diff_eq_zero`). As `C`
vanishes on exact forms, `x ^ (p - 1) dx` is not exact (`derivation_ne_pow_char_sub_one`). The
results are used in `Lib.Cartier.Curve`, `Lib.Curve.LowGenus.Fermat` and
`New.Corollaries.Mordell.AuxiliaryFunction`.

Reference: Cartier, Une nouvelle opération sur les formes différentielles, 1957; Katz, Nilpotent
connections and the monodromy theorem, 1970, §7.1.
-/

open Cartier

namespace Curve

variable {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} {x f : F}
  [PerfectField k] [IsFunctionField k F] [Fact p.Prime]

section

variable (hx : diff k x ≠ 0)
include hx

section

variable [CharP F p]

local notation "C" => cartierOperator p fun _ : Unit ↦ x

/-- The function `x` generates the field over its `p`-th powers. -/
theorem mem_pthField_of_diff_ne_zero (f : F) : f ∈ pthField p fun _ : Unit ↦ x :=
  mem_pthField_of_isSeparable
    (Set.range_const (ι := Unit) ▸ (isSeparating_iff_diff_ne_zero.2 hx).separable) f

omit [PerfectField k] [IsFunctionField k F] in
variable (p) in
/-- If `dx ≠ 0`, the powers `x ^ i` with `i < p` are independent over the `p`-th powers. -/
theorem isPIndependent_of_diff_ne_zero : IsPIndependent p fun _ : Unit ↦ x :=
  Derivation.linearIndependent_monomial (D := fun _ ↦ derivation k x) p (frobenius F p).range
    (by simp [frobenius_def]) fun _ _ ↦ derivation_self hx

omit [PerfectField k] [IsFunctionField k F] in
variable (p) in
/-- The Cartier operator takes `x ^ (p - 1) dx` to `dx`. -/
theorem cartierOperator_pow_char_sub_one : C (x ^ (p - 1)) = 1 := by
  simpa using (isPIndependent_of_diff_ne_zero p hx).cartierOperator_pow_mul_prod_pow_sub_one 1

/-- **Katz's formula**, in any weight. Let the vector field `D` have `D ^ p = c D`; it is enough
that this holds on one function `u` with `du ≠ 0`. Evaluate forms on `D`, so that `φ (dx)^(n p + 1)`
has a value `g` and its image `C φ (dx)^(n + 1)` a value `y`. Then `y ^ p = c g - D ^ (p - 1) g`.
For `n = 0` and `ω = φ dx` this is `⟨C ω, D⟩ ^ p = ⟨ω, D ^ p⟩ - D ^ (p - 1) ⟨ω, D⟩`. -/
theorem katz_formula {D : Derivation k F F} {u c φ g : F} {n : ℕ} (hu : diff k u ≠ 0)
    (hc : D^[p] u = c * D u) (hg : g = φ * D x ^ (n * p + 1)) :
    (C φ * D x ^ (n + 1)) ^ p = c * g - D^[p - 1] g := by
  -- The `p`-th iterate of `D` is a vector field `E`. By the chain rule the equation passes to `x`.
  have power : D^[p] x = c * D x := by
    obtain ⟨E, eq⟩ := D.exists_coe_eq_iterate (p := p)
    rw [← eq, apply_eq_derivation_mul_apply hu E, eq, hc, apply_eq_derivation_mul_apply hu D x,
      mul_left_comm]
  -- Write `g = ψ D x` and expand `ψ` in the `a i ^ p x ^ i`. Hochschild's formula keeps the top
  -- term.
  let ψ := (D x ^ n) ^ p * φ
  obtain ⟨a, expansion⟩ := mem_pthField_iff.1 (mem_pthField_of_diff_ne_zero (p := p) hx ψ)
  let t := ∑ i with (i ()).1 + 1 = p, a i ^ p
  have top : C ψ ^ p = t := by
    simp [t, expansion, cartierOperator_pow_mul,
      (isPIndependent_of_diff_ne_zero p hx).cartierOperator_monomial, sum_pow_char,
      Finset.sum_filter, NeZero.ne p, Unique.forall_iff, -Finset.univ_unique]
  have hochschild : D^[p - 1] (ψ * D x) = ψ * D^[p] x - D x ^ p * t := by
    simpa [Finset.compl_singleton] using D.iterate_mul_of_eq_sum (j := ()) (by simp) expansion
  rw [show g = ψ * D x by rw [hg]; ring, hochschild, power, ← top, cartierOperator_pow_mul]
  ring

/-- Katz's formula for `d/dx` says that `(C φ) ^ p = -(d/dx)^(p-1) φ`. -/
theorem cartierOperator_pow (φ : F) : C φ ^ p = -(derivation k x)^[p - 1] φ := by
  simpa [derivation_self hx] using katz_formula hx (D := derivation k x) (n := 0) (c := 0) hx
    (by simp [derivation_self hx, Derivation.iterate_char_eq_zero]) rfl

end

/-- **The form `x ^ (p - 1) dx` is not exact**: if `dx ≠ 0`, no function `z` has
`dz/dx = x ^ (p - 1)`. Indeed the Cartier operator vanishes on exact forms. -/
theorem derivation_ne_pow_char_sub_one [CharP k p] (z : F) :
    derivation k x z ≠ x ^ (p - 1) := fun eq ↦ by
  have : CharP F p := charP_of_injective_algebraMap' k p
  simpa [eq, cartierOperator_pow_char_sub_one p hx] using
    (isPIndependent_of_diff_ne_zero p hx).cartierOperator_derivation_eq_zero (j := ())
      (fun _ ↦ derivation_self hx) (mem_pthField_of_diff_ne_zero hx) z

end

variable (p) in
/-- In characteristic `p` a function `f` with `df = 0` is a `p`-th power. -/
theorem exists_pow_eq_of_diff_eq_zero [CharP F p] (zero : diff k f = 0) : ∃ c, c ^ p = f := by
  -- Derivatives commute with multiplication by `f`. So `C (f φ) ^ p = f (C φ) ^ p`; take `φ` with
  -- `C φ = 1`.
  obtain ⟨x, separating⟩ := IsFunctionField.exists_isSeparating (k := k) (K := F)
  have hx := separating.diff_ne_zero
  let C := cartierOperator p fun _ : Unit ↦ x
  have linear (φ) : C (f * φ) ^ p = f * C φ ^ p := by
    rw [cartierOperator_pow hx, cartierOperator_pow hx,
      Derivation.iterate_mul_of_eq_zero _ _ ((derivation_eq_zero_iff hx).2 zero), mul_neg]
  exact ⟨C (f * x ^ (p - 1)), by simp [linear, C, cartierOperator_pow_char_sub_one p hx]⟩

end Curve

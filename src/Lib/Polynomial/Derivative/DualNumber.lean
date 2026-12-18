import Lib.Polynomial.Derivative.Directional

/-!
# Polynomials at dual numbers

This file expresses first derivatives of polynomials through the dual numbers `A[ε]`, where `A` is a
commutative ring and `ε ^ 2 = 0`. The dual number `a + ε b` is written `inl a + inr b`, and its two
parts are `fst` and `snd`.

The value of a polynomial at `x + ε v` is its value at `x` plus `ε` times its derivative in the
direction `v` (`MvPolynomial.aeval_inl_add_inr`). Over a field, a simple root of a polynomial modulo
`ε` lifts to a root in the dual numbers, by one step of Newton's method
(`Polynomial.exists_eval_inl_add_inr_eq`). This is used to treat tangent vectors as points with
values in `A[ε]`, as in `Lib.Elimination.Derivation.Tangent` and `Lib.Projective.Smooth.System`.
-/

open TrivSqZeroExt DualNumber

@[simp] theorem DualNumber.fst_prod {R ι : Type*} [CommRing R] (s : Finset ι) (z : ι → R[ε]) :
    (∏ i ∈ s, z i).fst = ∏ i ∈ s, (z i).fst :=
  map_prod (fstHom R R R) z s

/-- The value of `P` at `x + ε v` is `P(x)` plus `ε` times the derivative of `P` at `x` in the
direction `v`. -/
theorem MvPolynomial.aeval_inl_add_inr {σ R A : Type*} [Fintype σ] [CommRing R] [CommRing A]
    [Algebra R A] (x v : σ → A) (P : MvPolynomial σ R) :
    aeval (fun l ↦ (inl (x l) + inr (v l) : A[ε])) P =
      inl (aeval x P) + inr (derivAlong x v P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [algebraMap_eq_inl']
  | add P Q hP hQ =>
    rw [map_add, hP, hQ]
    ext <;> simp
  | mul_X P l hP =>
    rw [map_mul, hP]
    ext <;> simp [derivAlong_mul, add_comm]

/-- A polynomial vanishes at the point `p + ε w` over the dual numbers if and only if it vanishes at
`p` and its derivative at `p` along `w` is zero. -/
theorem MvPolynomial.aeval_dualNumber_eq_zero {σ R A : Type*} [Fintype σ] [CommRing R] [CommRing A]
    [Algebra R A] {x : σ → A[ε]} {P : MvPolynomial σ R} :
    aeval x P = 0 ↔ aeval (fst ∘ x) P = 0 ∧ derivAlong (fst ∘ x) (snd ∘ x) P = 0 := by
  have expansion := aeval_inl_add_inr (fst ∘ x) (snd ∘ x) P
  simp only [Function.comp_apply, inl_fst_add_inr_snd_eq] at expansion
  simp [expansion, TrivSqZeroExt.ext_iff]

namespace Polynomial

variable {A : Type*} [CommRing A]

/-- Taylor's formula in the dual numbers: `p(a + ε c) = p(a) + p'(a) ε c` for a dual number `a`. -/
theorem eval_add_inr (p : A[ε][X]) (a : A[ε]) (c : A) :
    p.eval (a + inr c) = p.eval a + p.derivative.eval a * inr c :=
  eval_add_of_sq_eq_zero p a _ (by rw [sq, inr_mul_inr])

/-- **Hensel's lemma** for the dual numbers over a field `K`. If `p(a) = b` and `p'(a) ≠ 0` modulo
`ε`, then `p(a + ε a') = b` for some `a'`. -/
theorem exists_eval_inl_add_inr_eq {K : Type*} [Field K] {p : K[ε][X]} {a : K} {b : K[ε]}
    (root : (p.eval (inl a)).fst = b.fst) (simple : (p.derivative.eval (inl a)).fst ≠ 0) :
    ∃ a', p.eval (inl a + inr a') = b := by
  use (b - p.eval (inl a)).snd / (p.derivative.eval (inl a)).fst
  ext <;> simp [eval_add_inr, root, mul_div_cancel₀ _ simple, -inr_eq_smul_eps]

end Polynomial

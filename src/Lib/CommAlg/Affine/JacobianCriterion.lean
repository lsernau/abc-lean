import Lib.Derivation.Basic
import Lib.Polynomial.Divisibility.Relations

/-!
# The Jacobian criterion for independence

This file proves the independence of elements `xᵢ` of a domain by means of derivations `Dⱼ`. If
`det (Dⱼ xᵢ) ≠ 0`, the relations between the `xᵢ` form a differential ideal by the chain rule: the
partial derivatives of a relation are relations. So a nonzero relation of least degree has the
derivative zero, which is impossible in characteristic zero
(`MvPolynomial.eq_zero_of_pderiv_stable`). There the `xᵢ` are algebraically independent
(`Derivation.algebraicIndependent_of_det_ne_zero`); this is applied to modular and abelian
functions. Over a perfect field of characteristic `p` a least relation has an exponent prime to
`p`, so again a differential ideal of relations is zero
(`algebraicIndependent_of_aeval_pderiv_eq_zero`); this recognises the generic point of a special
fibre in `Lib.Hermitian.IntegralModel.SmoothModel`.

In characteristic `p`, if the `Dⱼ` are dual to the `xᵢ`, the monomials with exponents below `p` are
linearly independent over the constants, being eigenvectors of Euler's operators `xᵢ Dᵢ` with
distinct eigenvalues (`Derivation.linearIndependent_monomial`); this is used for the Cartier
operator and for special fibres of integral models.
-/

open MvPolynomial

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {x : ι → A}

/-! ### Relations that form a differential ideal -/

section Relations

variable [IsDomain R] {P : MvPolynomial ι R}

/-- A monomial whose exponent of `Xᵢ` is not zero in the domain leaves a nonzero term in
`∂P/∂Xᵢ`. -/
theorem MvPolynomial.pderiv_ne_zero_of_mem_support {m : ι →₀ ℕ} (hm : m ∈ P.support) {i : ι}
    (ne : (m i : R) ≠ 0) : pderiv i P ≠ 0 := by
  have pos : m i ≠ 0 := fun zero ↦ by simp [zero] at ne
  obtain ⟨m, rfl⟩ : ∃ n, n + .single i 1 = m := ⟨_, m.sub_add_single_one_cancel pos⟩
  have term : P.coeff (m + .single i 1) * (m i + 1) ≠ 0 :=
    mul_ne_zero (mem_support_iff.1 hm) (by simpa using ne)
  exact ne_zero_iff.2 ⟨m, by rwa [coeff_pderiv]⟩

variable [CharZero R]

/-- A polynomial over a domain of characteristic zero is constant if its partial derivatives
vanish. -/
theorem MvPolynomial.eq_C_of_pderiv_eq_zero (closed : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.1 <| (totalDegree_eq_zero_iff _ P).2 fun _ hm i ↦
    by_contra fun ne ↦ pderiv_ne_zero_of_mem_support hm (Nat.cast_ne_zero.2 ne) (closed i)

/-- Over a domain of characteristic zero, let a property `S` of polynomials pass to partial
derivatives and hold for no nonzero constant. Then it holds for no nonzero polynomial. -/
theorem MvPolynomial.eq_zero_of_pderiv_stable {S : MvPolynomial ι R → Prop}
    (stable : ∀ i P, S P → S (pderiv i P)) (constant : ∀ c, S (C c) → c = 0) (hP : S P) :
    P = 0 := by
  -- The derivatives are such polynomials of lower degree, so they are zero and `P` is constant.
  induction degree : P.totalDegree using Nat.strong_induction_on generalizing P with | _ n ih
  subst degree
  have closed (i) : pderiv i P = 0 :=
    by_contra fun ne ↦ ne (ih _ (totalDegree_pderiv_lt ne) (stable i P hP) rfl)
  rw [eq_C_of_pderiv_eq_zero closed] at hP ⊢
  simp [constant _ hP]

variable [FaithfulSMul R A]

/-- In an algebra that contains the domain `R` of characteristic zero, elements `x i` are
algebraically independent over `R` if the partial derivatives of every polynomial that vanishes at
`x` also vanish at `x`. -/
theorem AlgebraicIndependent.of_aeval_pderiv_eq_zero
    (stable : ∀ i (P : MvPolynomial ι R), aeval x P = 0 → aeval x (pderiv i P) = 0) :
    AlgebraicIndependent R x :=
  algebraicIndependent_iff.2 fun _ root ↦ eq_zero_of_pderiv_stable stable (by simp) root

end Relations

section Perfect

variable {k : Type*} [Field k] [PerfectField k] {p : ℕ} [Fact p.Prime]

/-- Over a perfect field of characteristic `p`, the `p`-th powers of linearly independent elements
of a domain are linearly independent. -/
theorem LinearIndependent.pow_char [IsDomain A] [Algebra k A] [CharP A p]
    (h : LinearIndependent k x) : LinearIndependent k (x · ^ p) :=
  have : CharP k p := (algebraMap k A).charP (algebraMap k A).injective p
  h.map_of_surjective_injectiveₛ (frobenius k p) (frobenius A p : A →+ A)
    (surjective_frobenius k p) (frobenius_inj A p) (by simp [frobenius_def, smul_pow])

/-- Over a perfect field `k` of characteristic `p`, elements `x i` of a larger field are
algebraically independent if the partial derivatives of every polynomial that vanishes at `x` also
vanish at `x`. -/
theorem algebraicIndependent_of_aeval_pderiv_eq_zero {L : Type*} [Field L] [Algebra k L] [CharP k p]
    {x : ι → L} (stable : ∀ i (P : MvPolynomial ι k), aeval x P = 0 → aeval x (pderiv i P) = 0) :
    AlgebraicIndependent k x := by
  -- A nonzero relation `P` of least degree is not a polynomial in the `Xᵢ ^ p`, as `k` is perfect.
  -- So one of its partial derivatives is a nonzero relation of lower degree.
  rw [algebraicIndependent_iff]
  by_contra! dependent
  obtain ⟨P, least⟩ := exists_minimalFor_of_wellFoundedLT _ totalDegree dependent
  obtain ⟨root, ne⟩ := least.prop
  have le (Q) (ne : Q ≠ 0) (root : aeval x Q = 0) : P.totalDegree ≤ Q.totalDegree :=
    least.le ⟨root, ne⟩
  have := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨i, m, hm, not_dvd⟩ : ∃ i, ∃ m ∈ P.support, ¬ p ∣ m i :=
    exists_mem_support_not_dvd_of_forall_totalDegree_le p Fact.out (fun _ h ↦ h.pow_char) le ne root
  have pderiv_ne : pderiv i P ≠ 0 :=
    pderiv_ne_zero_of_mem_support hm ((CharP.cast_eq_zero_iff k p _).not.2 not_dvd)
  exact (totalDegree_pderiv_lt pderiv_ne).not_ge (le _ pderiv_ne (stable i P root))

end Perfect

/-! ### The Jacobian criterion -/

namespace Derivation

variable [IsDomain A] [Fintype ι] [DecidableEq ι] (D : ι → Derivation R A A)

/-- **Jacobian criterion**, one direction. In a domain that contains the ring `R` of characteristic
zero, finitely many elements `x i` are algebraically independent over `R` if there are as many
`R`-derivations `D j` with `det (D j (x i)) ≠ 0`. -/
theorem algebraicIndependent_of_det_ne_zero [IsDomain R] [CharZero R] [FaithfulSMul R A]
    (ne : (jacobian D x).det ≠ 0) : AlgebraicIndependent R x := by
  refine .of_aeval_pderiv_eq_zero fun i P root ↦ ?_
  -- By the chain rule the Jacobian matrix kills the gradient of a relation `P`.
  have chain_rule : Matrix.vecMul (fun i ↦ aeval x (pderiv i P)) (jacobian D x) = 0 := by
    ext j
    simpa [root, Matrix.vecMul, dotProduct] using ((D j).map_aeval_eq_sum_pderiv x P).symm
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero ne chain_rule) i

variable {D} in
/-- In a domain of characteristic `p`, let the derivations `D i` be dual to the elements `x j`.
Then the monomials `∏ i, x i ^ α i` with all `α i < p` are linearly independent over every subring
`S` on which the derivations vanish, such as that of the `p`-th powers. -/
theorem linearIndependent_monomial (p : ℕ) [CharP A p] (S : Subring A)
    (constant : ∀ i (c : S), D i c = 0) (dual : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent S fun α : ι → Fin p ↦ ∏ i, x i ^ (α i : ℕ) := by
  -- Euler's operator `E i = x i • D i` is linear over `S`. By the chain rule it acts on
  -- polynomials in `x` as `X i ∂/∂X i`.
  let E (i) : Module.End S A := (x i • (D i).extendScalars S (constant i)).toLinearMap
  have euler (i) (P : MvPolynomial ι R) : E i (aeval x P) = aeval x (X i * pderiv i P) := by
    simp [E, extendScalars, (D i).map_aeval_eq_sum_pderiv, dual]
  -- So the monomial with exponents `α` is an eigenvector of `E i` with the eigenvalue `α i`.
  have eigen (α : ι → Fin p) (i) : ∏ j, x j ^ (α j : ℕ) ∈ (E i).eigenspace (α i : ℕ) := by
    have value := euler i (monomial (Finsupp.equivFunOnFinite.symm (α ·)) 1)
    rw [X_mul_pderiv_monomial] at value
    simpa [aeval_monomial, Subring.smul_def] using value
  -- The numbers below `p` are distinct in `S`, so these joint eigenspaces are independent.
  have distinct : Function.Injective fun a : Fin p ↦ ((a : ℕ) : S) :=
    fun a b eq ↦ Fin.ext (CharP.natCast_injOn_Iio S p a.2 b.2 eq)
  have independent : iSupIndep fun α : ι → Fin p ↦ ⨅ i, (E i).eigenspace (α i : ℕ) :=
    .iInf _ fun i ↦ (E i).eigenspaces_iSupIndep.comp distinct
  have ne (i) : x i ≠ 0 := fun zero ↦ by simpa [zero] using dual i i
  exact independent.linearIndependent _ (by simp [eigen]) (by simp [Finset.prod_ne_zero_iff, ne])

end Derivation

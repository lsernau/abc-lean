import Lib.CommAlg.Affine.JacobianCriterion
import Lib.Field.Transcendence.Basis
import Lib.Padic.Ring.Rationalization

/-!
# Independent monomials in characteristic `p`

This file gives criteria for the linear independence of monomials with bounded exponents. Let `K` be
a domain over a perfect field `k` of characteristic `p`, and `s` a finite family in `K`. Assume that
the monomials in `s` with exponents below `p` are independent over a subalgebra `S` that contains
the powers `s ^ p` and an element `r`, as holds for the constants of derivations that are dual
to `s` (`Derivation.linearIndependent_monomial`).

If the monomials in `r` and `s ^ p`, with exponents below `l` and `m`, are independent over `k`, so
are those in `r` and `s`, with exponents below `l` and `m p` (`linearIndependent_boxMonomial_mul`).
Frobenius followed by this step, repeated, passes from `r` and `s` with exponents below `l` and `m`
to `r ^ p ^ e` and `s` with exponents below `l` and `m p ^ e` (`linearIndependent_boxMonomial_pow`).
So it is enough to test the relations of low degree between `r` and `s ^ p`
(`linearIndependent_boxMonomial_of_relations`); this is used for the congruence relation on Shimura
varieties, in `New.Period.IntegralModel.Frobenius.Congruence`.
-/

variable {k K σ : Type} [Field k] [CommRing K] [Algebra k K] [Fintype σ] {r : K}
    {s : σ → K} {l m : ℕ}

variable (r s l m) in
/-- The monomials `r ^ j * ∏ c, s c ^ α c` with `j < l` and all `α c < m`, indexed by the box of
their exponents. -/
def boxMonomial (i : Fin l × (σ → Fin m)) : K := r ^ (i.1 : ℕ) * ∏ c, s c ^ (i.2 c : ℕ)

variable [IsDomain K]

variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectField k]

/-- Over a perfect field, the monomials stay independent when `r` and `s` are raised to the `p`-th
power. -/
theorem LinearIndependent.boxMonomial_frobenius (h : LinearIndependent k (boxMonomial r s l m)) :
    LinearIndependent k (boxMonomial (r ^ p) (s ^ p) l m) := by
  convert h.pow_char (p := p) using 2
  simp [boxMonomial, mul_pow, ← Finset.prod_pow, pow_right_comm _ p]

variable {S : Subalgebra k K}
  (digits : LinearIndependent S fun α : σ → Fin p ↦ ∏ c, s c ^ (α c : ℕ)) (power : ∀ c, s c ^ p ∈ S)
include digits power

omit [Fact p.Prime] [IsDomain K] [CharP K p] [PerfectField k] in
/-- If the monomials in `r` and `s ^ p` with exponents below `l` and `m` are linearly independent
over `k`, so are those in `r` and `s` with exponents below `l` and `m * p`. -/
theorem linearIndependent_boxMonomial_mul (mem : r ∈ S)
    (h : LinearIndependent k (boxMonomial r (s ^ p) l m)) :
    LinearIndependent k (boxMonomial r s l (m * p)) := by
  -- Write each exponent of `s` as `p q + α` with `α < p`. The monomials with exponents `p q` are
  -- elements of `S` independent over `k`; those with exponents `α` are independent over `S`.
  have tower : LinearIndependent k fun i : _ × (σ → Fin p) ↦
      boxMonomial r (s ^ p) l m i.1 * ∏ c, s c ^ (i.2 c : ℕ) := h.mul_of_forall_mem digits
    fun _ ↦ mul_mem (pow_mem mem _) (prod_mem fun c _ ↦ pow_mem (power c) _)
  let exponents : (Fin l × (σ → Fin m)) × (σ → Fin p) ≃ Fin l × (σ → Fin (m * p)) :=
    (Equiv.prodAssoc ..).trans <| (Equiv.refl _).prodCongr <|
      (Equiv.arrowProdEquivProdArrow ..).symm.trans (.piCongrRight fun _ ↦ finProdFinEquiv)
  refine (linearIndependent_equiv' exponents (funext fun i ↦ ?_)).1 tower
  simp [exponents, boxMonomial, pow_add, pow_mul, Finset.prod_mul_distrib]
  ring

/-- If the monomials in `r` and `s` with exponents below `l` and `m` are linearly independent over
`k`, so are those in `r ^ p ^ e` and `s` with exponents below `l` and `m * p ^ e`: apply Frobenius,
multiply by the monomials in `s` with exponents below `p`, and repeat. -/
theorem linearIndependent_boxMonomial_pow (mem : r ∈ S)
    (h : LinearIndependent k (boxMonomial r s l m)) (e : ℕ) :
    LinearIndependent k (boxMonomial (r ^ p ^ e) s l (m * p ^ e)) := by
  induction e with
  | zero => rwa [pow_zero p, pow_one, mul_one]
  | succ e ih =>
    rw [pow_succ p e, ← mul_assoc, pow_mul]
    exact linearIndependent_boxMonomial_mul digits power (pow_mem (pow_mem mem _) p)
      ih.boxMonomial_frobenius

/-- The monomials in `s` alone, with exponents below any `m`, are independent over `k`: start from
the monomial `1`. -/
theorem linearIndependent_monomial_of_digits (m) :
    LinearIndependent k fun α : σ → Fin m ↦ ∏ c, s c ^ (α c : ℕ) := by
  -- Take `r = 1`. From the monomial `1` pass to the exponents below `p ^ m`.
  have one : LinearIndependent k (boxMonomial 1 s 1 1) := by simp [boxMonomial]
  have box : LinearIndependent k (boxMonomial (1 ^ p ^ m) s 1 (1 * p ^ m)) :=
    linearIndependent_boxMonomial_pow digits power (one_mem S) one m
  -- As `m ≤ p ^ m`, the monomials with exponents below `m` form a subfamily.
  have le : m ≤ 1 * p ^ m := by simpa using (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  let incl (α : σ → Fin m) : Fin 1 × (σ → Fin (1 * p ^ m)) := (0, Fin.castLE le ∘ α)
  have injective : incl.Injective :=
    fun _ _ eq ↦ (Fin.castLE_injective le).comp_left (congrArg Prod.snd eq)
  simpa [incl, boxMonomial, Function.comp_def] using box.comp incl injective

/-- **Relations of low degree decide independence.** Let `r ≠ 0` lie in `S` and `q = p ^ e`. Assume
that `F (r, s ^ p) = 0` implies `F (0, s) = 0` for all polynomials `F (X, Z)` over `k` of degree
less than `m` in each `Z c`; the `a i` are the coefficients of `F` at the monomials `boxMonomial`,
and `d` bounds its degree in `X`. Then the monomials in `r ^ q` and `s` with exponents below any `l`
and `m p q` are independent over `k`. -/
theorem linearIndependent_boxMonomial_of_relations (mem : r ∈ S) [DecidableEq σ] (ne : r ≠ 0)
    (special : ∀ (d : ℕ) (a : _ → k), ∑ i, a i • boxMonomial r (s ^ p) d m i = 0 →
      ∑ i, a i • boxMonomial 0 s d m i = 0) (e : ℕ) :
    LinearIndependent k (boxMonomial (r ^ p ^ e) s l (m * p ^ (e + 1))) := by
  -- It is enough that the monomials in `r` and `t = s ^ p` are independent.
  suffices LinearIndependent k (boxMonomial r (s ^ p) l m) by
    rw [pow_succ' p e, ← mul_assoc]
    exact linearIndependent_boxMonomial_pow digits power mem
      (linearIndependent_boxMonomial_mul digits power mem this) e
  -- Use induction on `l`. In a relation `a` the terms free of `r` vanish: they give a relation
  -- among the monomials in `s`, which are independent. Divide the other terms by `r`.
  have free := linearIndependent_monomial_of_digits digits power m
  generalize s ^ p = t at *
  induction l with
  | zero => exact linearIndependent_empty_type
  | succ l ih =>
    rw [Fintype.linearIndependent_iff] at free ih ⊢
    intro a zero
    have first : ∀ β, a (0, β) = 0 := free _
      (by simpa [boxMonomial, Fintype.sum_prod_type, Fin.sum_univ_succ] using special _ a zero)
    have rest : r * ∑ i, a (i.1.succ, i.2) • boxMonomial r t l m i = 0 := by
      simpa [boxMonomial, Fintype.sum_prod_type, Fin.sum_univ_succ,
        first, Finset.mul_sum, pow_succ', mul_assoc]
        using zero
    have others (j β) : a (.succ j, β) = 0 := ih _ ((mul_eq_zero_iff_left ne).1 rest) (j, β)
    exact Prod.forall.2 (Fin.cases first others)

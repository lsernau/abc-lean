import Lib.Cartier.Operator
import Lib.Polynomial.Multivariate.TotalDegree
import Lib.Polynomial.Divisibility.Relations
import Lib.Valuation.Inertia.Field
import Lib.CommAlg.Generators
import Lib.CommAlg.Submodule.Pow
import Lib.Elimination.Variety.Noether
import Lib.WittJet.Weight
import Lib.CommAlg.Submodule.DegreeFiltration

/-!
# The Cartier operator divides degrees by `p`

This file bounds the degrees of the coefficients `a_α` in an expansion `∑ a_α^p z^α`, `αᵢ < p`;
these are values of the Cartier operator. Let `κ` be a perfect field of characteristic `p`. Let a
finite family `y = (θ, z)` in a `κ`-algebra, with `θ = y none` and `z = y ∘ some`, satisfy
`P(θ, z) = 0`, for a polynomial `P(X, z)` of degree at most `N`, and write `P' = ∂P/∂X`. The
polynomials of degree at most `m` in a set `x` form the space `affineForms κ x ^ m`.

Let `P'(y)` be a unit, and let `H` be the space of the quotients `g(y) / P'(y)` with `g` of degree
at most `N`. Then each member of `H^(m p)` is a sum `∑ a_α^p z^α` with `a_α ∈ H^(m + 1)`
(`pow_le_pthExpansions`). Indeed, divide all exponents of the polynomial `P^(p-1) P' g` by `p`, and
differentiate `p - 1` times in `X`. This shows that the coefficient of `X^(p-1)` has the value
`P'(y)^p g(y)` at `y`. The file first shows that each finite subset of an unramified local ring lies
in such a space `H` (`exists_simple_root`). The bounds are used for the reductions of a function
field modulo primes in `Lib.Cartier.Reduction`.

Reference: Blickle, Mustață, Smith, *Discreteness and rationality of F-thresholds*, 2008, proof of
Prop. 3.2 (polynomial rings); Fedder, 1983 (the factor `P^(p-1)`); Cartier, 1957, Thm 1.
-/

namespace Cartier

open FunctionField IntermediateField Set Submodule

variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {σ : Type}
  {z : σ → L} {N p : ℕ}

/-! ### Rings that are unramified over coordinates -/

section Division

variable {A : Type} [CommRing A] [Algebra κ A] {z : σ → A} {y : Option σ → A}
  {P : MvPolynomial (Option σ) κ} {m : ℕ}

open MvPolynomial in
/-- Let `A` be a local ring, essentially of finite type over `κ`, whose differentials are generated
by the `d zᵢ`, and let `T` be a finite subset. There is a zero `y = (θ, z)` of a polynomial
`P(X, z)` such that `∂P/∂X (y)` has an inverse `w`, and each member of `T` is `w` times a polynomial
in `y`, of degree at most `N` for all large `N`. -/
theorem exists_simple_root [IsLocalRing A] [Algebra.EssFiniteType κ A]
    (generate : span A (range fun i ↦ KaehlerDifferential.D κ A (z i)) = ⊤) {T : Set A}
    (finite : T.Finite) :
    ∃ (y : Option σ → A) (P : MvPolynomial (Option σ) κ) (w : A), y ∘ some = z ∧ P.aeval y = 0 ∧
      w * (P.pderiv none).aeval y = 1 ∧
        ∀ᶠ N : ℕ in Filter.atTop, T ⊆ ↑((κ ∙ w) * affineForms κ (range y) ^ N) := by
  -- The ring is unramified over `κ[z]`. So `T` lies in `κ[z][θ][1 / g(θ)]`, for a simple root `θ`
  -- of a polynomial `f` over `κ[z]`.
  algebraize [(MvPolynomial.aeval (R := κ) z).toRingHom]
  set B := MvPolynomial σ κ
  have : Algebra.FormallyUnramified B A :=
    KaehlerDifferential.formallyUnramified_of_span_eq_top generate B fun i ↦
      ⟨.X i, MvPolynomial.aeval_X z i⟩
  have : Algebra.EssFiniteType B A := .of_comp κ _ _
  obtain ⟨E₀, φ, image⟩ := Algebra.FormallyUnramified.exists_standardEtalePair B finite
  obtain ⟨E⟩ : Nonempty (StandardEtalePresentation B E₀.Ring) := inferInstance
  let θ := φ E.x
  have root : E.HasMap θ := E.hasMap.map φ
  have fraction (x) (hx : x ∈ T) :
      ∀ᶠ n : ℕ in Filter.atTop, ∃ a : Polynomial B, x * E.g.aeval θ ^ n = a.aeval θ := by
    obtain ⟨x, rfl⟩ := image hx
    obtain ⟨a, n, eq⟩ := E.exists_mul_aeval_x_g_pow_eq_aeval_x x
    refine Filter.eventually_atTop.2 ⟨n, fun l le ↦ ⟨a * E.g ^ (l - n), ?_⟩⟩
    simp [θ, Polynomial.aeval_algHom_apply, ← eq, mul_assoc, pow_mul_pow_sub _ le]
  obtain ⟨n, cleared⟩ := (finite.eventually_all.2 fraction).exists
  -- Take `P = f gⁿ`. Then the common denominator `g(θ)ⁿ` divides the derivative at `θ`.
  let y : Option σ → A := (Option.elim · θ z)
  have value (P : MvPolynomial (Option σ) κ) : P.aeval y = (optionEquivLeft κ _ P).aeval θ := by
    rw [← Polynomial.eval_map_algebraMap, RingHom.algebraMap_toAlgebra, aeval_optionElim]
  obtain ⟨P, hP⟩ := (optionEquivLeft κ σ).surjective (E.f * E.g ^ n)
  have slope : (P.pderiv none).aeval y = E.f.derivative.aeval θ * E.g.aeval θ ^ n := by
    simp [value, optionEquivLeft_pderiv_none, hP, root.1]
  obtain ⟨w, inverse⟩ := (root.isUnit_derivative_f.mul (root.2.pow n)).exists_left_inv
  refine ⟨y, P, w, rfl, by simp [value, hP, root.1], by rwa [slope],
    finite.eventually_all.2 fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := cleared x hx
  obtain ⟨Q, hQ⟩ := (optionEquivLeft κ σ).surjective (E.f.derivative * a)
  have eq : w * Q.aeval y = x := by
    rw [value, hQ, map_mul, ← ha]
    linear_combination x * inverse
  filter_upwards [Filter.eventually_ge_atTop Q.totalDegree] with N le
  exact eq ▸ mul_mem_mul (mem_span_singleton_self w)
    (mem_affineForms_pow_range_iff_exists_aeval.2 ⟨Q, le, rfl⟩)

/-! ### Division of degrees -/

variable [Fact p.Prime] [Fintype σ] [DecidableEq σ] [CharP κ p] [ExpChar A p]
  {V W : Submodule κ A} {f : A}

variable (κ z) in
/-- The map that takes coefficients `a` to the sum `∑ a_α^p z^α` over the exponents with all
`αᵢ < p`. It is additive, and `c • a` gives `c^p` times the sum. -/
def expansion : ((σ → Fin p) → A) →ₛₗ[frobenius κ p] A where
  toFun a := ∑ α, a α ^ p * ∏ i, z i ^ (α i : ℕ)
  map_add' := by simp [add_pow_expChar, add_mul, Finset.sum_add_distrib]
  map_smul' := by simp [smul_pow, Finset.smul_sum, frobenius_def]

variable [PerfectField κ]

instance : RingHomSurjective (frobenius κ p) := ⟨surjective_frobenius κ p⟩

variable (p) in
/-- The sums `∑ a_α^p z^α` over the exponents `αᵢ < p` with coefficients `a_α ∈ V`. They are the
values of `expansion` at the vectors with entries in `V`, and form a subspace because `κ` is
perfect. -/
def pthExpansions (V : Submodule κ A) (z : σ → A) : Submodule κ A :=
  ((expansion (p := p) κ z).comp (V.subtype.compLeft _)).range

theorem pow_mul_prod_pow_mem_pthExpansions (hf : f ∈ V) (α : σ → Fin p) :
    f ^ p * ∏ i, z i ^ (α i : ℕ) ∈ pthExpansions p V z :=
  ⟨Pi.single α ⟨f, hf⟩, by simp [expansion, Pi.single_apply, apply_ite Subtype.val, NeZero.ne p]⟩

/-- A sum `∑ a_α^p z^α` is a combination of the `a_α^p` whose coefficients are polynomials of degree
at most `#z p` in any set that contains the `zᵢ`. -/
theorem pthExpansions_le {x : Set A} (hz : ∀ i, z i ∈ x) : pthExpansions p V z ≤
    V.map (LinearMap.frobenius κ A p) * affineForms κ x ^ (Fintype.card σ * p) := by
  rintro _ ⟨a, rfl⟩
  exact sum_mem fun α _ ↦ mul_mem_mul (mem_map_of_mem (a α).2)
    (prod_pow_mem_affineForms_pow_card_mul hz fun i ↦ (α i).2.le)

/-- The `p`-th power of a member of `V` times a sum `∑ a_α^p z^α` with `a_α ∈ W` is such a sum with
coefficients in `V W`. -/
theorem map_frobenius_mul_pthExpansions_le :
    V.map (LinearMap.frobenius κ A p) * pthExpansions p W z ≤ pthExpansions p (V * W) z := by
  refine mul_le.2 ?_
  rintro _ ⟨b, hb, rfl⟩ _ ⟨a, rfl⟩
  exact ⟨fun α ↦ ⟨b * a α, mul_mem_mul hb (a α).2⟩, by
    simp [expansion, LinearMap.frobenius_def, mul_pow, Finset.mul_sum, mul_assoc]⟩

open MvPolynomial in
/-- A polynomial of degree at most `m p` in `z` is a sum `∑ a_α^p z^α` over the exponents `αᵢ < p`,
with polynomials `a_α` of degree at most `m`. -/
theorem affineForms_pow_le_pthExpansions :
    affineForms κ (range z) ^ (m * p) ≤ pthExpansions p (affineForms κ (range z) ^ m) z := by
  -- The monomials `z^γ` span, and `z^γ = (z^⌊γ/p⌋)^p z^(γ mod p)`.
  rw [affineForms_pow_range_eq_map, restrictTotalDegree, restrictSupport_eq_span, map_span, span_le]
  rintro _ ⟨_, ⟨γ, degree, rfl⟩, rfl⟩
  have le : (∑ i, γ i / p) * p ≤ m * p :=
    calc (∑ i, γ i / p) * p ≤ ∑ i, γ i := by grw [Finset.sum_mul, Nat.div_mul_le_self]
      _ ≤ m * p := by simpa [Finsupp.sum_fintype] using degree
  have quotient : ∏ i, z i ^ (γ i / p) ∈ affineForms κ (range z) ^ m :=
    prod_pow_mem_affineForms_pow mem_range_self (Nat.le_of_mul_le_mul_right le (NeZero.pos p))
  simpa [aeval_monomial, Finsupp.prod_fintype, prod_pow_eq_pow_mul_prod_pow_mod p z γ] using
    pow_mul_prod_pow_mem_pthExpansions quotient fun i ↦ Fin.ofNat p (γ i)

open MvPolynomial in
/-- **Division of degrees by `p`.** Let `y = (θ, z)` be a zero of a polynomial `P(X, z)` of total
degree at most `N`, and let `w` be the inverse of `∂P/∂X (y)`. Let `H` consist of the `w g(y)` for
the polynomials `g` of degree at most `N`. Then every member of `H^(m p)` is a sum `∑ a_α^p z^α`
with `αᵢ < p` and `a_α ∈ H^(m + 1)`. -/
theorem pow_le_pthExpansions {w : A} {H : Submodule κ A} (degree_P : P.totalDegree ≤ N)
    (root : P.aeval y = 0) (inverse : w * (P.pderiv none).aeval y = 1)
    (hH : H = (κ ∙ w) * affineForms κ (range y) ^ N) :
    H ^ (m * p) ≤ pthExpansions p (H ^ (m + 1)) (y ∘ some) := by
  -- For a member `w^(m p) g(y)` expand `G = P^(p-1) P' g`, which has degree `N (m + 1) p`.
  have mem_pow {n x} : x ∈ H ^ n ↔
      ∃ g : MvPolynomial _ κ, g.totalDegree ≤ N * n ∧ w ^ n * g.aeval y = x := by
    simp [hH, mul_pow, span_pow, ← pow_mul, mem_span_singleton_mul,
      mem_affineForms_pow_range_iff_exists_aeval]
  have degree_iff {n} {Q : MvPolynomial (Option σ) κ} :
      Q ∈ affineForms κ (range X) ^ n ↔ Q.totalDegree ≤ n := by
    simp [mem_affineForms_pow_range_iff_exists_aeval]
  intro _ mem
  obtain ⟨g, degree_g, rfl⟩ := mem_pow.1 mem
  set δ := pderiv (R := κ) (none : Option σ)
  let G := P ^ (p - 1) * (δ P * g)
  have degree : G.totalDegree ≤ N * (m + 1) * p := by
    grw [totalDegree_mul, totalDegree_mul, totalDegree_pow, totalDegree_pderiv_le,
      degree_P, degree_g, ← add_assoc, ← add_one_mul, Nat.sub_add_cancel NeZero.one_le]
    linarith
  obtain ⟨a, sum : ∑ α, (a α).1 ^ p * ∏ l, X l ^ (α l : ℕ) = G⟩ :=
    affineForms_pow_le_pthExpansions (degree_iff.2 degree)
  have coefficient (α) : w ^ (m + 1) * (a α).1.aeval y ∈ H ^ (m + 1) :=
    mem_pow.2 ⟨_, degree_iff.1 (a α).2, rfl⟩
  -- Differentiate `p - 1` times in `X`. This gives `-c`, for the coefficient `c` of `X^(p-1)`, and
  -- modulo `P` it gives `-P'^p g`.
  let c := ∑ α with (α none : ℕ) + 1 = p, (a α).1 ^ p * ∏ l ∈ {none}ᶜ, X l ^ (α l : ℕ)
  have hochschild : δ^[p - 1] G = -c := by
    simpa [δ, δ.iterate_char_eq_zero (p := p) (X none) (by simp [δ])] using
      δ.iterate_mul_of_eq_sum (j := none) (fun _ ↦ pderiv_X_of_ne) sum.symm
  have dvd : P ∣ -c + δ P ^ p * g := by
    rw [← hochschild]
    exact δ.dvd_iterate_pow_pred_mul_add ..
  have value : w ^ (m * p) * g.aeval y = (w ^ (m + 1)) ^ p * c.aeval y := by
    have : c.aeval y = (δ P).aeval y ^ p * g.aeval y := by
      simpa [root, neg_add_eq_zero] using map_dvd (aeval y) dvd
    rw [this, ← mul_assoc, ← mul_pow, pow_succ, mul_assoc _ w, inverse, mul_one, pow_mul]
  -- At `y` each term of `c` is a `p`-th power times a monomial in `z`.
  rw [value, map_sum, Finset.mul_sum]
  refine sum_mem fun α _ ↦ ?_
  have others : ({none}ᶜ : Finset (Option σ)) = .map .some .univ := by ext (_ | _) <;> simp
  simpa [others, mul_pow, mul_assoc] using
    pow_mul_prod_pow_mem_pthExpansions (z := y ∘ some) (coefficient α) (α ∘ some)

end Division

/-! ### The Cartier operator on sums `∑ a_α^p z^α` -/

variable [Fact p.Prime] [Fintype σ] [DecidableEq σ] [CharP κ p] [PerfectField κ] [CharP L p]
  {V : Submodule κ L} {f : L}

/-- Such a sum lies in the field `L^p(z)`. -/
theorem mem_pthField_of_mem_pthExpansions (hf : f ∈ pthExpansions p V z) : f ∈ pthField p z :=
  have ⟨a, eq⟩ := hf
  mem_pthField_iff.2 ⟨(a ·), eq.symm⟩

/-- Let `z` be `p`-independent. If the `a_α` lie in `V`, so does the Cartier image of
`(∑ a_α^p z^α) z^γ` for `γᵢ < p`. -/
theorem IsPIndependent.cartierOperator_mul_monomial_mem (hz : IsPIndependent p z)
    (hf : f ∈ pthExpansions p V z) (γ : σ → Fin p) :
    cartierOperator p z (f * ∏ i, z i ^ (γ i : ℕ)) ∈ V := by
  obtain ⟨a, rfl⟩ := hf
  simp [expansion, hz.cartierOperator_sum_mul_monomial_eq_coeff]

end Cartier

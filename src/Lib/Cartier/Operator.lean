import Lib.Pluricanonical.Basic
import Lib.Birational.Growth
import Lib.CommAlg.Submodule.DegreeFiltration
import Lib.Derivation.Hochschild
import Lib.WittJet.Weight
import Lib.Valuation.AbsoluteValue.Real
import Lib.Valuation.IntegralClosure.Domination
import Lib.Valuation.LinearAlgebra.MaxValue

/-!
# The Cartier operator

This file constructs the Cartier operator on the top differential forms of a field of characteristic
`p`, in coordinates. Let `L / κ` be a field extension, let `z = (z₁, …, zₙ)` be elements of `L` that
have partial derivatives `D i = ∂/∂zᵢ`, and write `dz = dz₁ ∧ ⋯ ∧ dzₙ`. The monomials `z^α` with
`0 ≤ αᵢ < p` are linearly independent over `L^p` (`IsPIndependent`). They span the field `L^p(z)`,
which is `L` if `κ` is perfect and `L` is separable algebraic over `κ(z)`. The Cartier operator
takes `f dz`, where `f = ∑ a_α^p z^α`, to `a_(p-1, …, p-1) dz` (`cartierOperator`). By Hochschild's
formula, `(∂/∂zⱼ)^(p-1)` reads the terms with `αⱼ = p - 1`. So the operator vanishes on exact forms
if `L = L^p(z)` (`IsPIndependent.cartierOperator_derivation_eq_zero`),
and it does not change when one coordinate is
replaced (`IsPIndependent.cartierOperator_mul_derivation`).

`Lib.Cartier.Degree` bounds the degrees of its values, `Lib.Cartier.Limit` passes to any other
coordinates, and `Lib.Curve.Differential.Cartier` treats curves.

Reference: Cartier, Une nouvelle opération sur les formes différentielles, 1957, Thm 1; Katz,
Nilpotent connections and the monodromy theorem, 1970, Thm 7.2.
-/

namespace Cartier

open FunctionField IntermediateField MvPolynomial Set

variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {p : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- A monomial is a `p`-th power times the monomial of the remainders of its exponents. -/
theorem prod_pow_eq_pow_mul_prod_pow_mod {A : Type} [CommMonoid A] (p : ℕ) (z : σ → A) (γ : σ → ℕ) :
    ∏ i, z i ^ γ i = (∏ i, z i ^ (γ i / p)) ^ p * ∏ i, z i ^ (γ i % p) := by
  simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod']

variable {z : σ → L} {f : L} [Fact p.Prime] [CharP L p]

/-! ### The operator and its values on monomials -/

variable (p z) in
/-- The elements `z` are *`p`-independent* if the monomials `z^α` with `0 ≤ αᵢ < p` are linearly
independent over `L^p`. This holds if they have partial derivatives
(`Derivation.linearIndependent_monomial`). -/
def IsPIndependent : Prop :=
  LinearIndependent (frobenius L p).fieldRange fun α : σ → Fin p ↦ ∏ i, z i ^ (α i : ℕ)

variable (p z) in
/-- The *Cartier operator* `f dz ↦ C f dz` on top forms, written in `p`-independent coordinates `z`.
It takes `∑ a_α^p z^α`, a sum over the exponents `0 ≤ αᵢ < p`, to the coefficient `a_α` with
`αᵢ = p - 1` for all `i`. A chosen `L^p`-linear map `ℓ` on `L` takes each such sum to its
coefficients, and `C` is the `p`-th root of the top one. It is zero if `z` is not
`p`-independent. -/
noncomputable def cartierOperator : L →+ L :=
  let ℓ := (Finsupp.linearCombination (frobenius L p).fieldRange
    fun α : σ → Fin p ↦ ∏ i, z i ^ (α i : ℕ)).leftInverse
  .mk' (fun f ↦ (frobenius L p).rangeRestrictFieldEquiv.symm (ℓ f fun _ ↦ .rev 0)) (by simp)

local notation "C" => cartierOperator p

omit [DecidableEq σ] in
/-- The Cartier operator is linear for the inverse of the Frobenius. -/
theorem cartierOperator_pow_mul (a f : L) : C z (a ^ p * f) = a * C z f := by
  let e := (frobenius L p).rangeRestrictFieldEquiv
  have root : a ^ p * f = e a • f := rfl
  simp [cartierOperator, root, e]

namespace IsPIndependent

variable (hz : IsPIndependent p z)
include hz

omit [DecidableEq σ] in
/-- The Cartier operator sends `∏ zᵢ^(p-1)` to `1`, and the other monomials with exponents less than
`p` to `0`. -/
theorem cartierOperator_monomial (α : σ → Fin p) :
    C z (∏ i, z i ^ (α i : ℕ)) = if ∀ i, (α i : ℕ) + 1 = p then 1 else 0 := by
  have coefficients := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 hz) (.single α 1)
  have top (n : Fin p) : n = .rev 0 ↔ (n : ℕ) + 1 = p := by grind
  rw [Finsupp.linearCombination_single, one_smul] at coefficients
  simp [cartierOperator, coefficients, Finsupp.single_apply, funext_iff, top,
    apply_ite (frobenius L p).rangeRestrictFieldEquiv.symm]

omit [DecidableEq σ] in
/-- For the pairing `(f, g) ↦ C (f g)`, the monomial `z^β` is dual to `z^(p-1-β)` among the
monomials `z^α` with exponents less than `p`. -/
theorem cartierOperator_monomial_mul (α β : σ → Fin p) :
    C z ((∏ i, z i ^ (α i : ℕ)) * ∏ i, z i ^ (β i : ℕ)) = if α = Fin.rev ∘ β then 1 else 0 := by
  -- `α + β` is `p - 1` modulo `p` only for `α = p - 1 - β`, and then the quotient is zero.
  have remainder (m n : Fin p) : ((m : ℕ) + n) % p + 1 = p ↔ m = n.rev := by
    rw [← Fin.val_add, Fin.val_add_eq_ite]
    grind
  have quotient (n : Fin p) : ((n.rev : ℕ) + n) / p = 0 := Nat.div_eq_of_lt (by grind)
  have value : C z (∏ i, z i ^ (((α i : ℕ) + β i) % p)) = if α = Fin.rev ∘ β then 1 else 0 := by
    simpa [Fin.val_add, remainder, funext_iff] using hz.cartierOperator_monomial (α + β)
  simp only [← Finset.prod_mul_distrib, ← pow_add]
  rw [prod_pow_eq_pow_mul_prod_pow_mod p, cartierOperator_pow_mul, value]
  split_ifs with same <;> simp [same, quotient, -Fin.val_rev]

/-- If `f = ∑ a_α^p z^α`, with exponents less than `p`, then `C (f z^β)` is the coefficient
`a_(p-1-β)`. -/
theorem cartierOperator_sum_mul_monomial_eq_coeff (a : (σ → Fin p) → L) (β : σ → Fin p) :
    C z ((∑ α, a α ^ p * ∏ i, z i ^ (α i : ℕ)) * ∏ i, z i ^ (β i : ℕ)) = a (Fin.rev ∘ β) := by
  simp [Finset.sum_mul, mul_assoc, cartierOperator_pow_mul, hz.cartierOperator_monomial_mul]

omit [DecidableEq σ] in
/-- The Cartier operator sends `a^p ∏ zᵢ^(p-1)` to `a`. -/
theorem cartierOperator_pow_mul_prod_pow_sub_one (a : L) :
    C z (a ^ p * ∏ i, z i ^ (p - 1)) = a := by
  have top : C z (∏ i, z i ^ (p - 1)) = 1 := by
    simpa using hz.cartierOperator_monomial_mul (Fin.rev ∘ 0) 0
  rw [cartierOperator_pow_mul, top, mul_one]

end IsPIndependent

/-! ### The field generated by `z` over the `p`-th powers -/

variable (p z) in
/-- The field `L^p(z)`, on which the Cartier operator in the coordinates `z` is determined. -/
abbrev pthField : IntermediateField (frobenius L p).fieldRange L := adjoin _ (range z)

/-- The members of the field `L^p(z)` are the sums `∑ a_α^p z^α` with `0 ≤ αᵢ < p`. -/
theorem mem_pthField_iff :
    f ∈ pthField p z ↔ ∃ a : (σ → Fin p) → L, f = ∑ α, a α ^ p * ∏ i, z i ^ (α i : ℕ) := by
  let E := (frobenius L p).fieldRange
  -- The `zᵢ` are algebraic over `L^p`, so their monomials span. Divide the exponents by `p`.
  have algebraic (x : L) : IsAlgebraic E x :=
    .of_pow (NeZero.pos p) (.of_mem ⟨x, rfl⟩)
  have spans : (pthField p z).toSubalgebra.toSubmodule =
      .span E (range fun α : σ → Fin p ↦ ∏ i, z i ^ (α i : ℕ)) := by
    rw [adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦ algebraic x, Algebra.adjoin_eq_span]
    refine Submodule.span_eq_span (fun _ product ↦ ?_) (range_subset_iff.2 fun α ↦ ?_)
    · obtain ⟨γ, rfl⟩ := Submonoid.exists_of_mem_closure_range _ _ product
      rw [prod_pow_eq_pow_mul_prod_pow_mod p]
      exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : E)
        (Submodule.subset_span ⟨fun i ↦ Fin.ofNat p (γ i), rfl⟩)
    · exact Submodule.subset_span
        (prod_mem fun i _ ↦ pow_mem (Submonoid.subset_closure (by simp)) _)
  -- The coefficients lie in `L^p`, so they have the form `a_α^p`.
  have roots : Function.Surjective fun a : L ↦ (⟨a ^ p, a, rfl⟩ : E) := fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩
  refine (SetLike.ext_iff.1 spans f).trans ?_
  rw [Submodule.mem_span_range_iff_exists_fun, roots.comp_left.exists]
  simp [Subfield.smul_def, eq_comm]

omit [Fintype σ] [DecidableEq σ] in
/-- If `κ` is perfect and `L` is separable algebraic over `κ(z)`, then `L = L^p(z)`. -/
theorem mem_pthField_of_isSeparable [PerfectField κ]
    (separable : Algebra.IsSeparable (adjoin κ (range z)) L) (f : L) : f ∈ pthField p z := by
  -- The constants are `p`-th powers, so `S = L^p(z)` contains `F = κ(z)`.
  have : CharP κ p := (Algebra.charP_iff κ L p).2 ‹_›
  set S := pthField p z
  set F := adjoin κ (range z)
  have powers (a : L) : a ^ p ∈ S := S.algebraMap_mem ⟨_, a, rfl⟩
  have rational : F.toSubfield ≤ S.toSubfield := adjoin_le_subfield κ _
    (by simp [range_subset_iff, (surjective_frobenius κ p).forall, frobenius_def, powers])
    (subset_adjoin _ _)
  -- By separability the `p`-th powers generate `L` over `F`.
  have generate : ⊤ = adjoin F (range fun a : L ↦ a ^ p) := by
    simpa using adjoin_eq_adjoin_pow_expChar_of_isSeparable' F L univ p
  exact adjoin_le_subfield F _ (K := S.toSubfield) (range_subset_iff.2 fun c ↦ rational c.2)
    (range_subset_iff.2 powers) (generate.le mem_top)

/-- If `f ∈ L^p(z)` is nonzero, then `C (f z^γ) ≠ 0` for some `γ` with all `γᵢ < p`. -/
theorem IsPIndependent.exists_cartierOperator_mul_ne_zero (hz : IsPIndependent p z)
    (hf : f ∈ pthField p z) (ne : f ≠ 0) :
    ∃ γ : σ → Fin p, C z (f * ∏ i, z i ^ (γ i : ℕ)) ≠ 0 := by
  obtain ⟨a, rfl⟩ := mem_pthField_iff.1 hf
  obtain ⟨α, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact ⟨Fin.rev ∘ α, (hz.cartierOperator_sum_mul_monomial_eq_coeff ..).trans_ne
    (by simp_all [Function.comp_def, NeZero.ne p])⟩

/-- **Further coordinates.** For `f ∈ L^p(z)`, the operator in the coordinates `(z, y)` takes
`f ∏ yᵢ^(p-1)` to the image of `f` under the operator in the coordinates `z`. -/
theorem IsPIndependent.cartierOperator_sumElim (hz : IsPIndependent p z) (hf : f ∈ pthField p z)
    {τ : Type} [Fintype τ] {y : τ → L} (hy : IsPIndependent p (Sum.elim z y)) :
    C (Sum.elim z y) (f * ∏ i, y i ^ (p - 1)) = C z f := by
  obtain ⟨a, rfl⟩ := mem_pthField_iff.1 hf
  have monomial (α : σ → Fin p) :
      C (Sum.elim z y) ((∏ i, z i ^ (α i : ℕ)) * ∏ i, y i ^ (p - 1)) =
        C z (∏ i, z i ^ (α i : ℕ)) := by
    simpa [hz.cartierOperator_monomial, Nat.sub_add_cancel NeZero.one_le] using
      hy.cartierOperator_monomial (Sum.elim α fun _ ↦ .rev 0)
  simp only [Finset.sum_mul, map_sum, mul_assoc, cartierOperator_pow_mul, monomial]

/-! ### Exact forms and the change of a coordinate -/

variable {δ : Derivation κ L L} {j : σ} (dual : ∀ i, δ (z i) = if j = i then 1 else 0)
include dual

/-- The `p`-th iterate of `δ = ∂/∂zⱼ` vanishes on `L^p(z)`. -/
theorem iterate_char_eq_zero (hf : f ∈ pthField p z) : δ^[p] f = 0 := by
  -- It is a derivation that kills `z`.
  obtain ⟨E, eq⟩ := δ.exists_coe_eq_iterate (p := p)
  have kills (i) : E (z i) = 0 := eq ▸ δ.iterate_char_eq_zero _ (by simp [dual, apply_ite δ])
  obtain ⟨a, rfl⟩ := mem_pthField_iff.1 hf
  simp [← eq, E.leibniz_finsetProd, kills]

namespace IsPIndependent

variable (hz : IsPIndependent p z) {w : σ → L} (hw : IsPIndependent p w)
  (same : ∀ i ≠ j, w i = z i) (le : pthField p w ≤ pthField p z) (hf : f ∈ pthField p w)
include hz

include hw same le hf in
/-- **The Cartier operator through the `(p-1)`-st derivative.** Let `δ = ∂/∂zⱼ`. Let `w` be
coordinates in `L^p(z)` with `wᵢ = zᵢ` for `i ≠ j`, and let `C_z`, `C_w` be the Cartier operators.
Then `C_z (zⱼ^(p-1) δ^(p-1) (f δwⱼ)) = -δwⱼ C_w f` for `f ∈ L^p(w)`. -/
theorem cartierOperator_pow_mul_iterate :
    C z (z j ^ (p - 1) * δ^[p - 1] (f * δ (w j))) = -(δ (w j) * C w f) := by
  -- Expand `f` in the monomials `w^α`. Hochschild's formula keeps the terms with `αⱼ = p - 1`.
  obtain ⟨a, expansion⟩ := mem_pthField_iff.1 hf
  let c := ∑ α with (α j : ℕ) + 1 = p, a α ^ p * ∏ i ∈ {j}ᶜ, w i ^ (α i : ℕ)
  have hochschild : δ^[p - 1] (f * δ (w j)) = -(δ (w j) ^ p * c) := by
    rw [δ.iterate_mul_of_eq_sum (by simp +contextual [same, dual, eq_comm]) expansion,
      iterate_char_eq_zero dual (le (subset_adjoin _ _ ⟨j, rfl⟩)), mul_zero, zero_sub]
  -- The factor `zⱼ^(p-1)` turns them into the terms `a_α^p z^α`, among which is the top one.
  have terms : z j ^ (p - 1) * c = ∑ α with (α j : ℕ) + 1 = p, a α ^ p * ∏ i, z i ^ (α i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α top ↦ ?_
    rw [Fintype.prod_eq_mul_prod_compl j, mul_left_comm, show p - 1 = α j by grind,
      Finset.prod_congr rfl fun i hi ↦ by rw [same i (by simpa using hi)]]
  have top : C z (z j ^ (p - 1) * c) = C w f := by
    simp only [terms, expansion, map_sum, cartierOperator_pow_mul, hz.cartierOperator_monomial,
      hw.cartierOperator_monomial]
    exact Finset.sum_subset (by simp) (by simp +contextual [not_forall_of_exists_not ⟨j, _⟩])
  rw [hochschild, mul_neg, mul_left_comm, map_neg, cartierOperator_pow_mul, top]

/-- The case `w = z` of `cartierOperator_pow_mul_iterate`: for `δ = ∂/∂zⱼ` and `f ∈ L^p(z)`,
`C (zⱼ^(p-1) δ^(p-1) f) = -C f`. -/
theorem cartierOperator_pow_mul_iterate_self (hf : f ∈ pthField p z) :
    C z (z j ^ (p - 1) * δ^[p - 1] f) = -C z f := by
  simpa [dual] using hz.cartierOperator_pow_mul_iterate dual hz (by simp) le_rfl hf

/-- The Cartier operator vanishes on exact forms: if `L = L^p(z)` and `δ = ∂/∂zⱼ`, then
`C (δ b) = 0` for all `b`. -/
theorem cartierOperator_derivation_eq_zero (all : ∀ f, f ∈ pthField p z) (b : L) :
    C z (δ b) = 0 := by
  -- The `(p-1)`-st derivative of `δ b` is `δ^p b = 0`.
  have zero : δ^[p - 1] (δ b) = 0 := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel NeZero.one_le,
      iterate_char_eq_zero dual (all b)]
  rw [← neg_eq_zero, ← hz.cartierOperator_pow_mul_iterate_self dual (all _), zero, mul_zero,
    map_zero]

include hw same le hf in
/-- **Change of a coordinate.** Let `δ = ∂/∂zⱼ`, and let `w` be coordinates in `L^p(z)` with
`wᵢ = zᵢ` for `i ≠ j`, so that `dw = δwⱼ dz`. Then the Cartier operators for `z` and `w` have
`C_z (δwⱼ f) = δwⱼ C_w f` for `f ∈ L^p(w)`: they define the same operator on top forms. -/
theorem cartierOperator_mul_derivation (mem : δ (w j) ∈ pthField p z) :
    C z (δ (w j) * f) = δ (w j) * C w f := by
  -- Compute with the `(p-1)`-st derivative of `f δwⱼ` in both systems of coordinates.
  rw [← neg_inj, ← hz.cartierOperator_pow_mul_iterate dual hw same le hf, mul_comm f,
    hz.cartierOperator_pow_mul_iterate_self dual (mul_mem mem (le hf))]

end IsPIndependent

end Cartier

import Lib.BDivisor.Valuation
import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.Valuation.Gauss.Norm

/-!
# Galois descent of Cartier b-divisors

This file descends b-divisors along a Galois extension `E / K` of fields over `k`. All b-divisors
here are Cartier (`CartierBDivisor`): `ℚ`-Cartier divisors on some model, up to pull-back to higher
models, each given by its coefficients at the real valuations; the hyperplane divisor of finitely
many functions `xᵢ` is `v ↦ log max |xᵢ|ᵥ`.

If the Galois group permutes finitely many nonzero families in `E`, the sum of their hyperplane
divisors is the pull-back of a hyperplane divisor of `K`
(`exists_pullback_eq_sum_hyperplaneDivisor`), by Gauss's lemma for the product of the linear forms
with these coefficients. Hence every Galois-invariant Cartier b-divisor of `E` is a pull-back
(`exists_pullback_eq_of_invariant`): a multiple of it is a sum over conjugates. The second result
defines a b-divisor on moduli of pointed curves in
`New.Curves.SharpMordell.PointedCurve.PsiDivisor`; the first also serves to test sections on Galois
covers in `Lib.BDivisor.Model`.
-/

open Finset
open scoped NNReal

namespace FunctionField.CartierBDivisor

variable (k : Type) {K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
  [Algebra k E] [IsScalarTower k K E] [IsGalois K E]

open MvPolynomial in
/-- **Norms descend.** Let the Galois group permute finitely many nonzero families `y i` in `E`.
Then the sum of their hyperplane divisors is the pull-back of a hyperplane divisor of `K`. -/
theorem exists_pullback_eq_sum_hyperplaneDivisor {ι α : Type} [Fintype ι] [Fintype α]
    [MulAction Gal(E/K) ι] {y : ι → α → E} (ne : ∀ i, y i ≠ 0)
    (permutes : ∀ (σ : Gal(E/K)) i a, σ (y i a) = y (σ • i) a) :
    ∃ (β : Type) (_ : Fintype β) (x : β → K),
      pullback k E (hyperplaneDivisor k x) = ∑ i, hyperplaneDivisor k (y i) := by
  -- The product `P` of the linear forms with the coefficients `y i` is Galois-invariant, so its
  -- coefficients `x` lie in `K`.
  classical
  let L := (Matrix.of y).toMvPolynomial
  let P := ∏ i, L i
  have invariant (σ : Gal(E/K)) : P.map σ = P := by
    simpa [P, L, Matrix.toMvPolynomial, permutes] using Equiv.prod_comp (MulAction.toPerm σ) L
  have rational (d) : ∃ c, algebraMap K E c = P.coeff d :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ by
      simpa [coeff_map] using congr($(invariant σ).coeff d)
  choose x hx using rational
  refine ⟨P.support, inferInstance, (x ·), ext fun v ↦ ?_⟩
  -- By Gauss's lemma the largest value `N` of a coefficient is multiplicative.
  let N : Valuation (MvPolynomial α E) ℝ≥0 := v.1.monoidGauss 1
  have linear (i) : N (L i) = maxValue v.1 (y i) := by
    refine (N.map_sum_le fun a _ ↦ ?_).antisymm (maxValue_le_iff.2 fun a ↦ ?_)
    · -- The form is a sum of terms with the coefficients `y i a`.
      exact (v.1.supTerms_single ..).trans_le (by simpa using le_maxValue ..)
    · -- Each `y i a` is a coefficient.
      simpa [L, Matrix.toMvPolynomial, coeff_sum, coeff_monomial, Finsupp.single_left_inj] using!
        v.1.le_supTerms 1 (L i) (.single a 1)
  have product := calc maxValue v.1 (algebraMap K E ∘ (x · : P.support → K))
    _ = P.support.sup (v.1 <| P.coeff ·) := by simp [maxValue, hx, ← sup_attach P.support]
    _ = N P := sup_congr rfl (by simp)
    _ = ∏ i, maxValue v.1 (y i) := by simp [P, linear]
  simp [hyperplaneDivisor_apply, product, Real.log_prod, ne]

/-- **Galois descent.** A Cartier b-divisor of `E` that is invariant under the Galois group of
`E / K` is the pull-back of a Cartier b-divisor of `K`. -/
theorem exists_pullback_eq_of_invariant {X : CartierBDivisor k E}
    (invariant : ∀ (σ : Gal(E/K)) (v : RealValuation k E),
      X v = X (v.comap (σ.toAlgHom.restrictScalars k))) :
    ∃ Y : CartierBDivisor k K, pullback k E Y = X := by
  -- Write `m X = (y) - (z)` with divisors of poles. The pair has finitely many conjugates `p`.
  obtain ⟨m, hm, _, _, y, z, eq⟩ := X.exists_nsmul_eq_poleDivisor_sub
  let O := MulAction.orbit Gal(E/K) (Sum.elim y z)
  have finite : O.Finite := MulAction.finite_orbit_pi fun _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K) _).finite_orbit _
  have := finite.fintype
  -- By invariance each of them gives `m X`: evaluate at the restriction of `v` along `σ`.
  have conj (p : O) : poleDivisor k (p.1 ∘ .inl) - poleDivisor k (p.1 ∘ .inr) = m • X := by
    obtain ⟨_, σ, rfl⟩ := p
    ext v
    simpa [poleDivisor_apply_comap, ← invariant] using!
      congr($eq (v.comap (σ.toAlgHom.restrictScalars k))).symm
  -- The sums over the conjugates are pull-backs, and these form a space over `ℚ`.
  let R := (pullback k E : CartierBDivisor k K →ₗ[ℚ] _).range
  have descends {l} (s : Fin l → _) : ∑ p : O, poleDivisor k (p.1 ∘ s) ∈ R := by
    -- The group permutes the families `(1 : p ∘ s)`.
    obtain ⟨_, _, x, eq⟩ := exists_pullback_eq_sum_hyperplaneDivisor k (K := K)
      (y := fun (p : O) (a : Option _) ↦ a.elim 1 (p.1 ∘ s))
      (fun _ ↦ Function.ne_iff.2 ⟨none, one_ne_zero⟩) (by simp [O, Option.forall])
    exact ⟨hyperplaneDivisor k x, eq⟩
  have multiple : ((Fintype.card O * m : ℕ) : ℚ) • X ∈ R := by
    simpa [← sum_sub_distrib, conj, mul_smul, Nat.cast_smul_eq_nsmul] using
      sub_mem (descends .inl) (descends .inr)
  have pos : 0 < Fintype.card O := Fintype.card_pos_iff.2 (MulAction.nonempty_orbit _).to_subtype
  exact (R.smul_mem_iff (by positivity)).1 multiple

end FunctionField.CartierBDivisor

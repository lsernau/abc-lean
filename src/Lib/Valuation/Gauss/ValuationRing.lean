import Lib.Valuation.Divisorial.Basic
import Lib.Curve.Extension.Integral
import Lib.Valuation.LocalAt
import Lib.Valuation.Extension.Finite
import Lib.Valuation.Place.Chevalley
import Lib.Valuation.Place.Conjugate
import Lib.Valuation.Basic

/-!
# Valuation rings with a Gauss family

Let `K ⊆ L` be fields. A family `T` in `L` is a Gauss family for a valuation of `L`
(`IsGaussFamily`) if the value of every polynomial in `T` over `K` is the largest value of a
coefficient. If `T` has one member `s`, a *Gauss variable*, the valuation is the generic point of
the unit disc with coordinate `s`.

Let `T` be algebraically independent over `K`. An element that is integral over `K[T]` lies in a
valuation ring `O ∋ T` if it lies in all valuation rings that agree with `O` on `K` and have the
Gauss family `T` (`mem_of_forall_isGaussFamily`). Such a valuation is determined on `K(T)` by its
restriction to `K`. So let `K` have characteristic zero, let the Gauss family `T` be a transcendence
basis of `L / K`, and let `Ω` be an algebraically closed valued field with the same valuation ring
in `K` and a Gauss family `S` of the same size. Then the valuation ring of `L` is the preimage of
that of `Ω` under an embedding that takes `T` to `S` (`exists_algHom_comp_eq_and_comap_eq`). In
one variable we get Cauchy's inequality for the coefficients of a polynomial
(`mul_coeff_mem_of_mul_aeval_mem`). This is used for curves, abelian varieties and divisors.

Reference: Bourbaki, Commutative Algebra, 1972, VI §10.1; Engler, Prestel, Valued Fields, 2005,
Corollary 2.2.2; Gabber, Ramero, Almost Ring Theory, 2003, Example 6.1.4(iii).
-/

open MvPolynomial IntermediateField.algebraAdjoinAdjoin in
/-- **The Gauss test for integrality.** Let the valuation ring `O` contain a family `t` that is
algebraically independent over `k`, and let `a` be integral over `k[t]`. Then `a ∈ O` if `a` lies in
every valuation ring that meets `k` in `O ∩ k` and for which `t` is a Gauss family: each polynomial
in `t` over `k` has the absolute value of its largest coefficient. -/
theorem AlgebraicIndependent.mem_of_forall_isGaussFamily {k E ι : Type*} [Field k] [Field E]
    [Algebra k E] {t : ι → E} (independent : AlgebraicIndependent k t) {a : E}
    (integral : IsIntegral (Algebra.adjoin k (Set.range t)) a) {O : ValuationSubring E}
    (ht : ∀ i, t i ∈ O) (mem : ∀ U : ValuationSubring E, U.LiesOver (O.comap (algebraMap k E)) →
      U.valuation.IsGaussFamily k t → a ∈ U) : a ∈ O := by
  -- Let `V` be the Gauss extension of `O ∩ k` to `F = k(t)`. The rings above `V` contain `a`.
  let F := IntermediateField.adjoin k (Set.range t)
  let s (i) : F := ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  obtain ⟨V, above, gauss⟩ := (O.comap (algebraMap k E)).exists_isGaussFamily (T := s)
    (.of_comp F.val independent)
  have extensions (U : ValuationSubring E) (same : U.LiesOver V) : a ∈ U := by
    subst same
    exact mem U above (U.isGaussFamily_comap_iff.1 gauss)
  -- So `V` contains the coefficients of the minimal polynomial of `a` over `F`. It suffices that
  -- `O ∩ F` contains them.
  have criterion (W : ValuationSubring F) :=
    W.forall_coeff_minpoly_mem_iff (L := E) integral.tower_top
  refine (criterion _).1 (fun i ↦ ?_) O rfl
  have in_V : (minpoly F a).coeff i ∈ V := (criterion V).2 extensions i
  -- As `k[t]` is normal, such a coefficient is a polynomial `P(t)`. Those of `P` lie in `O`.
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range t)) :=
    .of_equiv independent.aevalEquiv.toRingEquiv
  obtain ⟨P, value⟩ : ∃ P, aeval s P = (minpoly F a).coeff i := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F integral, Polynomial.coeff_map]
    exact ((Algebra.adjoin_range_eq_range_aeval k t).le (Subtype.prop _)).imp
      fun P eq ↦ Subtype.ext ((aeval_algebraMap_apply E s P).symm.trans eq)
  rw [← value] at in_V ⊢
  have constants (d) : algebraMap k E (P.coeff d) ∈ O :=
    above.le (V.mem_of_valuation_le (gauss.coeff_le P d) in_V)
  exact eval₂_mem (s := O.comap _) (fun d _ ↦ constants d) ht

open IntermediateField

variable {K L Ω Γ Γ' ι : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ'] {v : Valuation L Γ}
  {T : ι → L}

namespace Valuation.IsGaussFamily

/-! ### Embeddings that induce a given valuation -/

/-- Let the valuations `v` of `L` and `w` of the algebraically closed field `Ω` have the same
valuation ring in `K`, of characteristic zero. Let `T` be a transcendence basis of `L / K` that is a
Gauss family for `v`, and `S` a Gauss family for `w` of the same size. Then some embedding of `L` in
`Ω` takes `T` to `S` and induces the valuation ring of `v`. -/
theorem exists_algHom_comp_eq_and_comap_eq [CharZero K] [IsAlgClosed Ω]
    (hT : v.IsGaussFamily K T) (basis : IsTranscendenceBasis K T) {w : Valuation Ω Γ'} {S : ι → Ω}
    (hS : w.IsGaussFamily K S) (same : ∀ c, v (algebraMap K L c) ≤ 1 ↔ w (algebraMap K Ω c) ≤ 1) :
    ∃ χ : L →ₐ[K] Ω, χ ∘ T = S ∧ (w.comap χ.toRingHom).valuationSubring = v.valuationSubring := by
  -- An embedding with `T ↦ S` does this on `E = K(T)`; correct it on the algebraic part `L / E`.
  obtain ⟨χ₀, rfl⟩ := basis.exists_algHom_comp_eq hS.algebraicIndependent
  let E := adjoin K (Set.range T)
  algebraize [(χ₀.comp E.val).toRingHom]
  have := basis.isAlgebraic_field
  have agree (x : E) : v (algebraMap E L x) ≤ 1 ↔ w (algebraMap E Ω x) ≤ 1 :=
    hT.le_one_iff_of_mem_adjoin ((isGaussFamily_comap_algHom_iff χ₀).2 hS) (by simpa) x.2
  obtain ⟨χ, hχ⟩ : ∃ χ : L →ₐ[E] Ω, w.valuationSubring.comap χ = v.valuationSubring :=
    ValuationSubring.exists_algHom_comap_eq agree
  exact ⟨χ.restrictScalars K, funext fun i ↦ χ.commutes ⟨T i, subset_adjoin K _ ⟨i, rfl⟩⟩, hχ⟩

/-! ### Gauss families with one member -/

open Polynomial

variable {U : ValuationSubring L} {s : L} {P : K[X]}

/-- If a polynomial in the Gauss variable `s` is integral, then so are its coefficients. -/
theorem coeff_mem (h : U.valuation.IsGaussFamily K fun _ : Unit ↦ s) (mem : aeval s P ∈ U)
    (n : ℕ) : algebraMap K L (P.coeff n) ∈ U := by
  obtain ⟨P, rfl⟩ := (MvPolynomial.uniqueAlgEquiv K Unit).surjective P
  rw [aeval_def, MvPolynomial.eval₂_const_uniqueAlgEquiv] at mem
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  exact U.mem_of_valuation_le (h.coeff_le P _) mem

/-- **Cauchy's inequality** on the disc of radius `1 / |a|`. Let `a * s` be a Gauss variable for
`U`, where `a ≠ 0`. If `c * a ^ i * P(s)` lies in `U`, then so does `c` times the `i`-th coefficient
of `P`. -/
theorem mul_coeff_mem_of_mul_aeval_mem {a c : K} {i : ℕ}
    (h : U.valuation.IsGaussFamily K fun _ : Unit ↦ algebraMap K L a * s) (ha : a ≠ 0)
    (mem : algebraMap K L (c * a ^ i) * aeval s P ∈ U) :
    c * P.coeff i ∈ U.comap (algebraMap K L) := by
  -- Write the multiple of `P s` as a polynomial `Q` in `a s`.
  let Q := C (c * a ^ i) * P.comp (C a⁻¹ * X)
  have coeff_eq : Q.coeff i = c * P.coeff i := by simp [Q, -map_mul, -map_pow, field]
  have value : aeval (algebraMap K L a * s) Q ∈ U := by simpa [Q, aeval_comp, ha] using mem
  exact coeff_eq ▸ h.coeff_mem value i

end Valuation.IsGaussFamily

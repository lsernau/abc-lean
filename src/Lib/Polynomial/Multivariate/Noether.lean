import Lib.Field.Embedding
import Lib.Polynomial.Multivariate.Descent

/-!
# Noether's theorem on absolutely irreducible polynomials

This file proves that an absolutely irreducible polynomial stays irreducible modulo all large
primes. Let `R` be a domain that is algebraic over `ℤ` and whose field of fractions `k` is
algebraically closed, such as the ring of all algebraic integers. Let `P` be a polynomial over `R`
in finitely many variables that is irreducible over `k`. Its image is irreducible, with the same
degrees, under every homomorphism from `R` to a field of large characteristic
(`eventually_irreducible_map`).

That `P` is a product of two polynomials of lower degree is a system of equations for their
coefficients (`exists_ideal_irreducible_map_iff`). It has no solution over `k`, so by the
Nullstellensatz its ideal contains `1`, and membership in an ideal survives reduction
(`eventually_map_mem`). Both results are used for good reduction of curves in
`New.Corollaries.Mordell.Reduction`.

Reference: E. Noether, Ein algebraisches Kriterium für absolute Irreduzibilität, 1922; Ostrowski,
Zur arithmetischen Theorie der algebraischen Größen, 1919; stated in Busé, Chèze, Najib, Noether's
forms…, 2009, Theorem 1.
-/

open Filter

namespace MvPolynomial

variable {R σ : Type} [CommRing R]

/-- A polynomial over a field is irreducible if and only if it is not constant and not a product of
two polynomials of lower total degree. -/
theorem irreducible_iff_totalDegree {κ : Type} [Field κ] {P : MvPolynomial σ κ} :
    Irreducible P ↔ 0 < P.totalDegree ∧ ∀ B D : MvPolynomial σ κ,
      B.totalDegree < P.totalDegree → D.totalDegree < P.totalDegree → P ≠ B * D := by
  -- A factor is a unit if and only if the other factor has the whole degree.
  have unit_iff {B : MvPolynomial σ κ} (ne : B ≠ 0) : IsUnit B ↔ B.totalDegree = 0 := by
    grind [isUnit_iff_totalDegree_of_isReduced, totalDegree_eq_zero_iff_eq_C, isUnit_iff_ne_zero]
  obtain rfl | ne := eq_or_ne P 0
  · simp
  rw [irreducible_iff, unit_iff ne, pos_iff_ne_zero]
  refine and_congr_right' (forall₂_congr fun B D ↦ ?_)
  by_cases eq : P = B * D
  · obtain ⟨B_ne, D_ne⟩ : B ≠ 0 ∧ D ≠ 0 := by simpa [eq] using ne
    grind [totalDegree_mul_of_isDomain B_ne D_ne]
  · simp [eq]

variable [Finite σ]

/-- **Reducibility is a system of equations.** For a polynomial `P` over `R` and `d > 0` there is an
ideal `J` of polynomials over `R` in finitely many variables such that an image of `P` of degree `d`
over a field is irreducible if and only if `J` has no zero in that field. -/
theorem exists_ideal_irreducible_map_iff (P : MvPolynomial σ R) {d : ℕ} (pos : 0 < d) :
    ∃ (τ : Type) (_ : Finite τ) (J : Ideal (MvPolynomial τ R)),
      ∀ {κ : Type} [Field κ] (φ : R →+* κ), (P.map φ).totalDegree = d →
        (Irreducible (P.map φ) ↔ zeroLocus κ (J.map (map φ)) = ∅) := by
  -- Let `B c` have the coefficients `c` at the monomials of degree less than `d`, and let `J` be
  -- the ideal of the equations `B c * B e = P` in indeterminates `c`, `e`.
  let I := (Finsupp.finite_of_degree_lt (σ := σ) d).toFinset
  let B {S : Type} [CommRing S] (c : I → S) := ∑ m : I, c m • monomial m.1 (1 : S)
  let equation := B (X ∘ Sum.inl) * B (X ∘ Sum.inr) - P.map C
  let J := Ideal.span (.range equation.coeff)
  refine ⟨I ⊕ I, inferInstance, J, fun {κ} _ φ degree ↦ ?_⟩
  have zero_iff (x : I ⊕ I → κ) :
      x ∈ zeroLocus κ (J.map (map φ)) ↔ P.map φ = B (x ∘ .inl) * B (x ∘ .inr) :=
    calc _ ↔ equation.map (eval₂Hom φ x) = 0 := by
          rw [MvPolynomial.ext_iff]
          simp [J, Ideal.map_span, zeroLocus_span, coeff_map]
      _ ↔ _ := by simp [equation, B, smul_monomial, map_map, sub_eq_zero, eq_comm (a := P.map φ)]
  -- The `B c` are exactly the polynomials of degree less than `d`.
  have low_iff {D : MvPolynomial σ κ} : D.totalDegree < d ↔ ∃ c, B c = D :=
    calc _ ↔ D ∈ restrictSupport κ I := by
          simp [mem_restrictSupport_iff, totalDegree, Finset.sup_lt_iff pos, I, Set.subset_def,
            Finsupp.degree_apply, Finsupp.sum]
      _ ↔ _ := restrictSupport_eq_span κ _ ▸ Submodule.mem_span_image_finset_iff_exists_fun κ
  -- So the zeros of `J` are the factorizations into two polynomials of lower degree.
  simp only [irreducible_iff_totalDegree, degree, pos, true_and, low_iff,
    Set.eq_empty_iff_forall_notMem, zero_iff]
  constructor
  · exact fun none x ↦ none _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
  · rintro none _ _ ⟨c, rfl⟩ ⟨e, rfl⟩
    exact none (Sum.elim c e)

variable [IsDomain R] [Algebra.IsAlgebraic ℤ R] (k : Type) [Field k] [Algebra R k]
  [IsFractionRing R k]

omit [Finite σ] in
/-- **Membership in an ideal survives reduction.** Let `f` lie in the ideal `J` over the field of
fractions of `R`. Then it does so over every field of large characteristic to which `R` maps. -/
theorem eventually_map_mem {J : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (mem : f.map (algebraMap R k) ∈ J.map (map (algebraMap R k))) :
    ∀ᶠ p in atTop, ∀ (κ : Type) [Field κ] [CharP κ p] (φ : R →+* κ), f.map φ ∈ J.map (map φ) := by
  -- A constant `a ≠ 0` multiplies `f` into `J`, and it becomes a unit.
  obtain ⟨a, regular, multiple⟩ := exists_C_mul_mem (nonZeroDivisors R) mem
  filter_upwards [eventually_map_ne_zero (nonZeroDivisors.ne_zero regular)] with p ne κ _ _ φ
  simpa [Ideal.unit_mul_mem_iff_mem _ ((ne κ φ).isUnit.map C)] using
    Ideal.mem_map_of_mem (map φ) multiple

/-- **The theorem of Noether and Ostrowski.** Let `R` be a domain that is algebraic over `ℤ`, with
algebraically closed field of fractions `k`, and `P` a polynomial over `R` that is
irreducible over `k`. Under every homomorphism `φ` from `R` to a field of large characteristic, the
image of `P` has the same degree in each variable as `P` and is irreducible. -/
theorem eventually_irreducible_map [IsAlgClosed k] {P : MvPolynomial σ R}
    (hP : Irreducible (P.map (algebraMap R k))) :
    ∀ᶠ p in atTop, ∀ (κ : Type) [Field κ] [CharP κ p] (φ : R →+* κ),
      (∀ i, (P.map φ).degreeOf i = (P.map (algebraMap R k)).degreeOf i) ∧
        Irreducible (P.map φ) := by
  -- The equations for a factorization have no zero in `k`. By the Nullstellensatz they generate
  -- the unit ideal.
  obtain ⟨τ, _, J, irreducible_iff⟩ :=
    P.exists_ideal_irreducible_map_iff (irreducible_iff_totalDegree.1 hP).1
  have one : map (algebraMap R k) 1 ∈ J.map (map (algebraMap R k)) := by
    rw [map_one, ← Ideal.eq_top_iff_one, ← Ideal.radical_eq_top,
      ← vanishingIdeal_zeroLocus_eq_radical (K := k), (irreducible_iff _ rfl).1 hP,
      vanishingIdeal_empty]
  -- This stays so in large characteristic, and no monomial of `P` is lost.
  filter_upwards [eventually_map_mem k one, P.support.eventually_all.2 fun m hm ↦
    eventually_map_ne_zero (mem_support_iff.1 hm)] with p one coeff_ne κ _ _ φ
  have support_eq : (P.map φ).support = (P.map (algebraMap R k)).support := by
    rw [P.support_map_of_injective (IsFractionRing.injective R k)]
    exact (support_map_subset ..).antisymm fun m hm ↦ by simpa [coeff_map] using coeff_ne m hm κ φ
  refine ⟨fun i ↦ by simp only [degreeOf_eq_sup, support_eq],
    (irreducible_iff φ (by simp only [totalDegree, support_eq])).2 ?_⟩
  exact Set.eq_empty_of_forall_notMem fun x zero ↦ by simpa using zero _ (one κ φ)

end MvPolynomial

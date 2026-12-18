import Lib.NumberField.Galois.Complex
import Lib.Modular.Expansions.LaurentSeries

/-!
# Conjugates of a root of unity over a number field

This file provides automorphisms of `ℂ` that fix a given subfield `K` and raise a root of unity to a
given power. Let `ζ` be a primitive `n`-th root of unity and let `y` be prime to `n`. If the `n`-th
cyclotomic polynomial is irreducible over `K`, then all primitive `n`-th roots of unity are
conjugate over `K` (`IsPrimitiveRoot.isConjRoot_of_irreducible`), so `σ ζ = ζ ^ y` for some
automorphism `σ` of `ℂ` over `K`, and the cyclotomic character sends `σ` to `y` modulo `n`
(`ProfiniteInt.exists_reduce_cyclotomic_eq`). The polynomial is irreducible if `K` is a number field
and `n` is prime to its discriminant (`NumberField.irreducible_cyclotomic_of_coprime_discr`),
because `K` and `ℚ(ζ)` then have coprime discriminants and so are linearly disjoint.

`Lib.Modular.Galois.TorsionRepresentation` deduces that the Galois action on the `p`-torsion of an
elliptic curve has surjective determinant for primes `p` of this kind.
`Lib.Modular.Galois.Kronecker` uses the automorphism `σ` for `K = ℚ`, and
`Lib.ClassField.Cyclotomic` the conjugacy over a number field.
-/

open Polynomial NumberField

/-- If the `n`-th cyclotomic polynomial is irreducible over `K`, any two primitive `n`-th roots of
unity are conjugate over `K`: it is the minimal polynomial of both. -/
theorem IsPrimitiveRoot.isConjRoot_of_irreducible {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} [NeZero (n : K)] {ζ η : L} (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n)
    (irreducible : Irreducible (cyclotomic n K)) : IsConjRoot K ζ η :=
  (hζ.minpoly_eq_cyclotomic_of_irreducible irreducible).symm.trans
    (hη.minpoly_eq_cyclotomic_of_irreducible irreducible)

/-- If `τ ζ = ζ ^ k`, the cyclotomic character sends `τ` to `k`. -/
theorem IsPrimitiveRoot.coe_autToPow_eq {K L : Type*} [Field K] [Field L] [Algebra K L] {m k : ℕ}
    [NeZero m] {ζ : L} (hζ : IsPrimitiveRoot ζ m) {τ : Gal(L/K)} (apply_eq : τ ζ = ζ ^ k) :
    (hζ.autToPow K τ : ZMod m) = k := by
  refine ZMod.val_injective m (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  simp [apply_eq, ← pow_eq_pow_mod k hζ.pow_eq_one]

/-- If the `n`-th cyclotomic polynomial is irreducible over `K ⊆ ℂ`, then the cyclotomic character
modulo `n` takes every value `y` prime to `n` on the automorphisms of `ℂ` over `K`. -/
theorem ProfiniteInt.exists_reduce_cyclotomic_eq {K : Type} [Field K] [Algebra K ℂ] {n y : ℕ}
    [NeZero n] (irreducible : Irreducible (Polynomial.cyclotomic n K)) (coprime : y.Coprime n) :
    ∃ σ : Gal(ℂ/K), reduce n (cyclotomic σ) = y := by
  -- A primitive root `ζ` is conjugate to `ζ ^ y`, and the action on `ζ` gives the character.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ n
  have conj : IsConjRoot K ζ (ζ ^ y) :=
    hζ.isConjRoot_of_irreducible (hζ.pow_of_coprime y coprime) irreducible
  obtain ⟨σ, moves : σ ζ = ζ ^ y⟩ := conj.exists_algEquiv_apply_eq
  exact ⟨σ, by simpa [moves] using map_zpow_eq_zpow_iff (σ := σ) hζ 1 y⟩

open ZMod ProfiniteInt in
/-- An automorphism `σ` of `ℂ` takes `ζ_n ^ t` to `ζ_n ^ (s t)`, where `ζ_n = exp (2 π i / n)` and
`s` is the value of the cyclotomic character modulo `n`. -/
theorem Modular.map_stdAddChar {n : ℕ} [NeZero n] (σ : ℂ ≃+* ℂ) (t : ZMod n) :
    σ (stdAddChar t) = stdAddChar (reduce n (cyclotomic σ) * t) := by
  simp [map_eq_pow_cyclotomic σ (stdAddChar_pow_eq_one t), ← AddChar.map_nsmul_eq_pow]

open IntermediateField in
/-- If `n` is prime to the discriminant of the number field `K`, the `n`-th cyclotomic polynomial
is irreducible over `K`. -/
theorem NumberField.irreducible_cyclotomic_of_coprime_discr {K : Type} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (prime_to : n.Coprime (discr K).natAbs) : Irreducible (cyclotomic n K) := by
  -- The fields `ℚ(ζ)` and `K` have coprime discriminants, so they are linearly disjoint. Hence
  -- the first `φ(n)` powers of `ζ` stay independent over `K`, and `Φₙ` is the minimal polynomial.
  let L := CyclotomicField n K
  obtain ⟨ζ, hζ⟩ : ∃ ζ : L, IsPrimitiveRoot ζ n := ⟨_, IsCyclotomicExtension.zeta_spec n K L⟩
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.isGalois {n} ℚ ℚ⟮ζ⟯
  let ι := IsScalarTower.toAlgHom ℚ K L
  have coprime : IsCoprime (discr ℚ⟮ζ⟯) (discr ι.fieldRange) := by
    rw [Int.isCoprime_iff_nat_coprime, IsCyclotomicExtension.Rat.natAbs_discr n,
      ← discr_eq_discr_of_algEquiv K ι.equivFieldRange]
    exact (prime_to.pow_left _).coprime_div_left n.prod_primeFactors_pow_totient_ediv_dvd
  have disjoint : ℚ⟮ζ⟯.LinearDisjoint K :=
    linearDisjoint_iff'.1 (linearDisjoint_of_isGalois_isCoprime_discr L _ _ coprime)
  have independent : LinearIndependent K fun i : Fin n.totient => ζ ^ i.1 := by
    rw [← natDegree_cyclotomic n ℚ, cyclotomic_eq_minpoly_rat hζ (NeZero.pos n), ← minpoly_gen]
    exact disjoint.linearIndependent_left (linearIndependent_pow (AdjoinSimple.gen ℚ ζ))
  rw [← minpoly.eq_of_linearIndependent K ζ (cyclotomic.monic n K)
    (by simpa [aeval_def, ← eval_map] using hζ.isRoot_cyclotomic (NeZero.pos n)) _
    (degree_cyclotomic n K) independent]
  exact minpoly.irreducible (.of_finite K ζ)

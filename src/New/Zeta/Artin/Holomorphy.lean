import Lib.LFunction.Artin.Brauer
import New.Zeta.Artin.Positivity

/-!
# Artin's holomorphy conjecture and the Riemann hypothesis for Artin L-functions

This file ends the step *Castelnuovo–Severi for primes* with Artin's conjecture, for
`Theorems.Artin`. Let `E / K` be a Galois extension of number fields, and `ρ` a
finite-dimensional complex representation of its group whose invariants have dimension `r`. Then
`(s - 1) ^ r L(s, ρ)` is entire, and its zeros with `re s > 0` have `re s = 1 / 2`
(`exists_differentiable_eq_pow_mul_artinLSeries`). So at each `s ≠ 1` Heilbronn's virtual character,
the sum of the irreducible characters times the orders of their L-functions, is a true character or
zero.

Take a Galois number field `L ⊇ E` that contains `√-1`. Inflate `ρ` to `Gal(L/K)` and induce its
character to `Gal(L/ℚ)`. This keeps the L-function and gives a character `W` with the mean
`r`. Brauer's induction theorem writes `L(s, W)` as a quotient of products of L-functions of linear
characters. By Artin reciprocity and a quadratic twist, the zeros and poles of their completions are
zeros of completed Dedekind zeta functions (`brauer_meromorphy`, in `Lib.LFunction.Artin.Brauer`).
So the criterion of `New.Zeta.Artin.Positivity` applies: the Riemann hypothesis for these zeta
functions puts the zeros and poles on the critical line, and natural multiplicities exclude the
poles.
-/

open IsGaloisGroup Module Representation
open scoped BigOperators

/-- **Artin's holomorphy conjecture.** Let `ρ` be a finite-dimensional complex representation of the
group of a Galois extension `E / K` of number fields, and `r` the dimension of its invariants. Then
`(s - 1) ^ r L(s, ρ)` extends from `re s > 1` to an entire function, whose zeros with positive real
part lie on the critical line. In particular `L(s, ρ)` is entire if `ρ` has no nonzero invariant
vector.

Here `L(s, ρ)` is `artinLSeries E ρ.character`; the base `K` enters through the group `Gal(E/K)` on
which the character is defined. It is the usual Euler product over the primes of `K`, with the
factors at the ramified primes included (`hasProd_artinLSeries`). -/
theorem NumberField.exists_differentiable_eq_pow_mul_artinLSeries {K E V : Type} [Field K]
    [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(E/K) V) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re →
        f s = (s - 1) ^ finrank ℂ ρ.invariants * artinLSeries E ρ.character s := by
  -- Inflate `ρ` to a representation `π` of the group `H` of `L / K`. Inflation and induction keep
  -- the L-function.
  obtain ⟨L, _, _, _, _, ⟨i⟩⟩ := exists_isGalois_isSquare E
  algebraize [i, i.comp (algebraMap K E)]
  let H := fixingSubgroup Gal(L/ℚ) (Set.range (algebraMap K L))
  have : IsGaloisGroup H K L := .of_isScalarTower Gal(L/ℚ) ℚ L K
  have := Fintype.ofFinite H
  let π : Representation ℂ H V := ρ.comp (restrictHom H Gal(E/K) K E L)
  have inflation : artinLSeries L π.character = artinLSeries E ρ.character :=
    (artinLSeries_comp_restrictHom K L H E ρ.char_conj :)
  -- By Frobenius reciprocity the multiplicities of the induced character `W` are dimensions of
  -- invariants of tensor products.
  let W := H.inducedClassFun π.character
  have natural : HasNatMultiplicities W := ⟨H.inducedClassFun_conj _, fun π' => by
    use finrank ℂ (π.tprod (π'.comp H.subtype)).invariants
    rw [multiplicity_inducedClassFun, ← expect_character]
    simp [Representation.multiplicity]⟩
  -- Induction and inflation preserve means.
  have mean : 𝔼 σ, W σ = finrank ℂ ρ.invariants :=
    calc _ = 𝔼 σ, π.character σ := H.expect_inducedClassFun _
      _ = 𝔼 σ, ρ.character σ := MonoidHom.expect_comp_of_surjective
          (restrictHom_surjective H Gal(E/K) K E L) ρ.character
      _ = _ := ρ.expect_character
  -- By Brauer's theorem the completed L-function of `W` is meromorphic, with zeros and poles among
  -- the zeros of completed Dedekind zeta functions.
  have regular : W ∈ meromorphicSubgroup L _ :=
    inducedClassFun_mem_meromorphicSubgroup (brauer_meromorphy π)
  simpa only [W, artinLSeries_inducedClassFun, inflation] using
    exists_differentiable_eq_of_hasNatMultiplicities mean regular natural

import Lib.ClassField.Existence
import Lib.NumberField.Discriminant.SmallField
import Lib.NumberField.Prime.CoprimeIntegers
import Lib.NumberField.Discriminant.Basic
import Lib.NumberField.Ideal.Count
import Lib.Valuation.Inertia.FrobeniusLift
import Lib.Padic.Place.Split
import Lib.Padic.Place.Liouville
import Lib.Polynomial.Norm.RootBound

/-!
# A prime at which all small polynomials split is principal

This file gives an effective criterion for a prime to have a generator congruent to one. Let `E ⊆ ℂ`
be a number field, `m` a positive integer, and `v` a `p`-adic place of `ℂ`, that is, an isomorphism
of `ℂ` with `ℂ_p`; it gives a copy of `ℚ_p` in `ℂ`. Suppose that this copy contains all algebraic
numbers of degree and height below a bound that depends explicitly on `m` and on the degree and
discriminant of `E`. Then `E ⊆ ℚ_p`, and the prime of `E` below `v` has a generator `π ≡ 1` modulo
`m` (`exists_isPrimeGeneratorOneMod`). So `|π| = |p|` at `v`, and at every other finite place of `E`
the element `π` is a unit congruent to one modulo `m`; this serves to estimate norms of cocharacters
of tori.

Let `n` kill the ray class group. Adjoin to `E` the roots of unity of order `n`, and then the `n`-th
roots of the units outside a large integer. This field lies in `ℚ_p`, so the prime below `v` splits
in it, and the existence theorem applies. Bounds are terms of a scale `σ` (`GrowthScale`), a fast
growing sequence. An integer polynomial is *bounded by* `g` if its degree is at most `g` and its
coefficients have total absolute value at most `2 ^ g`; `smallPolyRoots g ∅` is the set of the roots
of the nonzero ones. The result supplies the generators of split primes in
`New.Period.IntegralModel.GoodPrimes.Main`.

Reference: Milne, Class Field Theory (notes v4.03, 2020), V Thm 3.6, VII Lemmas 9.3, 9.4.
-/

open IsDedekindDomain Module IntermediateField Size

namespace NumberField

open Divisor

variable {E : IntermediateField ℚ ℂ} [NumberField E] {σ : GrowthScale} {s m p q : ℕ} [Fact p.Prime]
  [Fact q.Prime] {v : PadicPlace p} {𝔭 : HeightOneSpectrum (𝓞 E)} {π : Eˣ}

/-! ### The absolute values of a generator -/

variable (v) in
/-- `π` is a prime generator congruent to one: the field `E` lies in the copy of `ℚ_p` given by the
place `v`, and `π ≡ 1` modulo `m` generates the prime of `E` below `v`. This is stated as: `π` has
the order of `p` at that prime, which is one, and the order zero at all others. For `E = ℚ` an
example is a prime `π = p` with `p ≡ 1` modulo `m`. -/
structure IsPrimeGeneratorOneMod (m : ℕ) (π : Eˣ) : Prop where
  /-- The field `E` lies in the copy of `ℚ_p` in `ℂ` given by `v`. -/
  mem_range : ∀ a ∈ E, a ∈ v.ofPadic.range
  /-- `π` is congruent to one modulo `m` at the primes that divide `m`. -/
  mem_congruentOne : .ofMul π ∈ congruentOne (primesDividing E m) m
  /-- The divisor of `π` is the part of the divisor of `p` at the prime of `E` below `v`. -/
  exists_liesOver : ∃ 𝔭, v.abs.LiesOver (Place.finite 𝔭).abs ∧
    principal E (.ofMul π) = .single 𝔭 (𝔭.ord (p : E))

namespace IsPrimeGeneratorOneMod

variable (hπ : IsPrimeGeneratorOneMod v m π)
include hπ

/-- At the place `v` the generator `π` has the same absolute value as `p`. -/
theorem abs_eq_abs_prime : v.abs (π : E) = v.abs p := by
  obtain ⟨𝔭, below, eq⟩ := hπ.exists_liesOver
  have order : 𝔭.ord (π : E) = 𝔭.ord (p : E) := by simpa using congr($eq 𝔭)
  calc _ = (Place.finite 𝔭).abs π := below.apply _
    _ = (Place.finite 𝔭).abs p := by simp [Place.abs_finite_eq_exp, order, NeZero.ne]
    _ = v.abs p := (below.apply p).symm

/-- Let `π ≡ 1` modulo `m` generate the prime of `E` below `v`. Let `w` be a `q`-adic place of `ℂ`
that induces a different prime of `E` through the embedding `φ : E → ℂ`. Then `φ π` has absolute
value one and is congruent to one modulo `m` at `w`. -/
theorem map_mem_higherUnits (w : PadicPlace q) (φ : E →+* ℂ)
    (other : ¬ ∀ a, w.abs (φ a) = v.abs a) :
    π.map φ ∈ w.valuation.higherUnits (w.valuation m) := by
  -- The prime `Q` that `φ` induces is not the prime `𝔭` of `π`, so `π` is a unit there.
  obtain ⟨𝔭, below, eq⟩ := hπ.exists_liesOver
  obtain ⟨Q, -, liesOver⟩ := (w.isPadic_abs.comp φ).exists_liesOver E
  have above (a) : w.abs (φ a) = (Place.finite Q).abs a := liesOver.apply a
  have ne : 𝔭 ≠ Q := by
    rintro rfl
    exact other fun a => (above a).trans (below.apply a).symm
  have unit : Q.valuation E π = 1 :=
    (Q.ord_eq_zero_iff π.ne_zero).1 (by simpa [ne] using congr($eq Q))
  have mem : π ∈ (Q.valuation E).higherUnits (Q.valuation E m) := by
    by_cases dvd : Q.p ∣ m
    · exact hπ.mem_congruentOne Q dvd
    · rwa [Q.valuation_natCast_eq_one_iff.2 dvd, Valuation.mem_higherUnits_one]
  -- The place `w` orders the elements of `E` as `Q` does.
  refine (Valuation.map_mem_higherUnits_iff fun a b => ?_).2 mem
  rw [← Place.abs_finite_le_iff, ← above, ← above]
  rfl

/-- At `v` the other conjugates of `π` are units, so a monomial in the conjugates has the absolute
value of `p` to the exponent of `π` itself. -/
theorem abs_prod_zpow (k : (E →+* ℂ) → ℤ) :
    v.abs (∏ φ, φ π.1 ^ k φ) = v.abs p ^ k (algebraMap E ℂ) := by
  -- As `E ⊆ ℚ_p`, an embedding that keeps absolute values at `v` is the inclusion.
  have inclusion {φ : E →+* ℂ} (same : ∀ a, v.abs (φ a) = v.abs a) : φ = algebraMap E ℂ :=
    RingHom.ext fun a ↦ v.apply_eq_of_mem_range_ofPadic same (hπ.mem_range _ a.2)
  have unit (φ) (ne : φ ≠ algebraMap E ℂ) : v.abs (φ π) = 1 :=
    NNReal.coe_eq_one.2 (hπ.map_mem_higherUnits v φ (mt inclusion ne)).1
  rw [map_prod, Fintype.prod_eq_single (algebraMap E ℂ) fun φ ne ↦ by simp [unit φ ne]]
  simp [hπ.abs_eq_abs_prime]

/-- At a place `w` over a prime `q ≠ p` each monomial in the conjugates of `π` is congruent to one
modulo `m`. -/
theorem abs_prod_zpow_sub_one_le (w : PadicPlace q) (ne : q ≠ p) (k : (E →+* ℂ) → ℤ) :
    w.abs (∏ φ, φ π.1 ^ k φ - 1) ≤ w.abs m := by
  -- At `w` the number `p` is a unit, so no embedding carries `v` to `w`.
  have unit : w.abs p = 1 := w.isPadic_abs.apply_prime_eq_one_of_ne Fact.out ne
  have other (φ : E →+* ℂ) : ¬ ∀ a, w.abs (φ a) = v.abs a := fun same =>
    v.isPadic_abs.apply_prime_lt_one.ne' (by simpa [unit] using same p)
  -- So the conjugates of `π` are units congruent to one, and these form a group.
  have mem : ∏ φ : E →+* ℂ, π.map φ ^ k φ ∈ w.valuation.higherUnits (w.valuation m) :=
    prod_mem fun φ _ ↦ zpow_mem (hπ.map_mem_higherUnits w φ (other φ)) _
  simpa using NNReal.coe_le_coe.2 mem.2

end IsPrimeGeneratorOneMod

/-! ### Existence -/

/-- The prime of `E ⊆ ℚ_p` below the place `v` splits over each subfield `K`: the identity is a
Frobenius element (a first power of Frobenius), by Fermat's little theorem in `ℤ_p`. -/
theorem _root_.AbsoluteValue.LiesOver.isFrobeniusPowAt_one
    (below : v.abs.LiesOver (Place.finite 𝔭).abs) (char_eq : 𝔭.p = p)
    (mem_range : ∀ a ∈ E, a ∈ v.ofPadic.range)
    (K G : Type*) [Field K] [NumberField K] [Algebra K E] [Group G] [MulSemiringAction G E] :
    IsFrobeniusPowAt E (1 : G) (𝔭.under (𝓞 K)) 1 := by
  have fermat : ActsAsPow (1 : G) p 𝔭 := fun a => by
    have integral : v.abs (algebraMap E ℂ a) ≤ 1 :=
      v.abs_le_one_of_isIntegral (a.isIntegral_coe.map E.val)
    rw [← below.apply_lt_one_iff_mem]
    simpa [v.abs.map_sub] using v.abs_pow_sub_lt_one ⟨integral, mem_range _ (a : E).2⟩
  -- The norm of the prime below is a power of `p`.
  refine ⟨𝔭, rfl, ?_⟩
  rw [pow_one, ← Ideal.pow_inertiaDeg (𝔭.under (𝓞 K)).p]
  simpa [char_eq] using fermat.pow _

/-- **An effective criterion for a prime to have a generator `≡ 1` modulo `m`.** Let `E ⊆ ℂ` be a
number field and `v` a `p`-adic place of `ℂ`. If the copy of `ℤ_p` in `ℂ` given by `v` holds all
algebraic numbers up to a size that depends on `E` and `m`, then `E ⊆ ℚ_p`, and some `π ≡ 1` modulo
`m` generates the prime of `E` below `v`. Sizes are terms of two fast growing sequences
`σ.dim t ≤ σ t`, and `hσ` says that `σ t ≤ σ.dim (t + 1)` for all `t`. The degree of `E` is at most
`σ.dim s`, `|disc E|` and `m > 0` are at most `σ s`, and the numbers are the roots of the nonzero
integer polynomials of degree at most `g = σ (s + 63)` and `ℓ¹`-norm at most `2 ^ g`; the offset
leaves room to adjoin roots of unity and roots of units. -/
theorem exists_isPrimeGeneratorOneMod (hσ : σ.Absorbs id) (hE : E.IsSmallNumberField σ s)
    (pos : 0 < m) (hm : m ≤ σ s)
    (split : v.SplitsSmallPolynomials (σ (s + 63))) : ∃ π : Eˣ, IsPrimeGeneratorOneMod v m π := by
  -- Let `N` be a multiple of all small numbers. Let `e` kill the ray classes, and `n = 3 e > 2`.
  let N := (σ (s + 40)).factorial
  have : NeZero N := ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨e, ⟨e_pos, e_le⟩, kills⟩ := exists_nsmul_mem_sup_ray (S := primesDividing E N) pos.ne'
  let n := e * 3
  have n_le : n ≤ σ (s + 24) :=
    (Nat.mul_le_mul_right 3 e_le).trans (by small [hE.finrank_le, hE.natAbs_discr_le])
  have n_gt : 2 < n := by omega
  have : NeZero n := ⟨by omega⟩
  -- Adjoin to `E` a primitive `n`-th root of the unit `1`; this gives a small field `F`.
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ n
  obtain ⟨F, E_le, mem, hF⟩ : ∃ F ≥ E, ω ∈ F ∧ F.IsSmallNumberField σ (s + 40) :=
    (hE.mono (by omega)).exists_mem_of_pow_eq (z := 1) (N := 1) hω.pow_eq_one
      (hσ.le_dim_succ_of_le_size (by small [hE.finrank_le])) ⟨one_pos, by small⟩ (by simp)
  have := hF.numberField
  lift ω to F using mem
  replace hω : IsPrimitiveRoot ω n := hω.of_map_of_injective F.val.injective
  have : IsTotallyComplex F := nrRealPlaces_eq_zero_iff.1
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt n_gt hω)
  -- A Galois field `M` between `F` and `ℚ_p` holds the `n`-th roots of the units outside `N`,
  -- since they lie in small fields.
  let M := adjoin ℚ (smallPolyRoots (R := ℂ) (σ (s + 63)) ∅)
  obtain ⟨_, _, -⟩ : Normal ℚ M ∧ FiniteDimensional ℚ M ∧ _ :=
    normal_and_finrank_le_adjoin_smallPolyRoots hσ Set.finite_empty (by simp) (by simp)
  have F_le : F ≤ M := (hF.mono (t := s + 56) (by omega)).le_adjoin_smallPolyRoots
  have padic : ∀ a ∈ M, a ∈ v.ofPadic.range := fun _ ↦ v.mem_range_of_mem_adjoin split
  let := (inclusion E_le).toAlgebra
  let := (inclusion F_le).toAlgebra
  let := (inclusion (E_le.trans F_le)).toAlgebra
  have : IsScalarTower E F M := .of_algebraMap_eq' rfl
  have : IsScalarTower E M ℂ := .of_algebraMap_eq' rfl
  have : IsGalois ℚ M := {}
  have : IsGalois F M := .tower_top_of_isGalois ℚ F M
  have N_le : N ≤ σ (s + 42) := GrowthScale.factorial_le (hσ.le_dim_succ_of_le_size le_rfl)
  have degree_le : finrank ℚ F * n ≤ σ.dim (s + 49) :=
    hσ.le_dim_succ_of_le_size (by small [hF.finrank_le])
  have roots (u) (hu : u ∈ (primesDividing F N).unit F) : ∃ t : M, t ^ n = algebraMap F M u := by
    obtain ⟨t, root⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F ℂ u) (NeZero.pos n)
    obtain ⟨K, -, mem, hK⟩ : ∃ K ≥ F, t ∈ K ∧ K.IsSmallNumberField σ (s + 56) :=
      (hF.mono (by omega)).exists_mem_of_pow_eq root degree_le ⟨NeZero.pos N, by small⟩
        fun w off ↦ (w.ord_eq_zero_iff u.ne_zero).2 (hu w off)
    exact ⟨⟨t, hK.le_adjoin_smallPolyRoots mem⟩, Subtype.ext root⟩
  -- The prime `𝔭` of `E` below `v` is prime to `N` and splits in `M`. So it lies in the ray group.
  obtain ⟨P, char_eq, below⟩ := v.isPadic_abs.exists_liesOver M
  let 𝔭 := P.under (𝓞 E)
  have large : σ (s + 40) < p := split.lt_prime (by omega)
  have off : 𝔭 ∉ primesDividing E N := by
    simpa [𝔭, char_eq] using (Fact.out : p.Prime).dvd_factorial.not.2 large.not_ge
  have dvd : m ∣ N := Nat.dvd_factorial pos (by small)
  have mem : .single 𝔭 1 ∈ ray (primesDividing E N) m :=
    single_mem_ray_of_split hω (Nat.dvd_factorial n_gt.pos (by small)) roots
      (supportedOn_sup_range_principal (Nat.factorial_dvd_factorial hF.natAbs_discr_le)) dvd
      (fun a ↦ by simpa only [n, mul_nsmul] using nsmul_mem (kills a) 3) off
      (below.isFrobeniusPowAt_one char_eq padic E _)
  obtain ⟨π, near, eq⟩ := zsmul_mem mem (𝔭.ord (p : E))
  exact ⟨π.toMul,
    { mem_range a ha := padic a (F_le (E_le ha))
      mem_congruentOne := congruentOne_mono (fun _ mem => dvd_trans mem dvd) dvd_rfl near
      exists_liesOver := ⟨𝔭, below.under, by simpa using eq⟩ }⟩

end NumberField

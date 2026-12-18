import Lib.ClassField.ArtinMap
import Lib.NumberField.Galois.RootsOfUnity

/-!
# The cyclotomic character

This file proves the reciprocity law for roots of unity, and constructs Dirichlet characters with
prescribed values on Galois elements. Let `L / K` be an extension of number fields, and let `L`
contain a primitive `m`-th root of unity `ζ`. The cyclotomic character is the action of `Gal(L/K)`
on `ζ` (Mathlib's `IsPrimitiveRoot.autToPow`). A Frobenius element for `j 𝔭` raises residues above
`𝔭` to the power `N 𝔭 ^ j` (`IsFrobeniusPowAt`). For `𝔭 ∤ m` it acts on `ζ` in the same way.

So the Artin symbol of a Dirichlet character is its value at the residue of the norm
(`Divisor.residue`). This residue is `± 1` on the ray group modulo `m`, where the symbol of an even
character is therefore trivial (`isReciprocalOutside_comp_autToPow`). Modulo `b ^ (2 n) - 1` such a
character takes any given `n`-th root of unity as its value at `b`
(`exists_isReciprocalOutside_apply_eq_pow`). For `b = N 𝔭` this prescribes the value at a Frobenius
element (`IsFrobeniusPowAt.exists_isReciprocalOutside`).
If `L / K` is Galois, some character that satisfies the reciprocity law is independent of `L`
(`exists_isReciprocalOutside_independent`): for a multiple `b` of the discriminant of `L` the
cyclotomic polynomial is irreducible over `L`. These two facts, a form of Artin's lemma, are the
inputs of the crossing argument in `Lib.ClassField.UnramifiedReciprocity`.

Reference: Milne, Class Field Theory (notes v4.03, 2020), V Ex. 3.2, 3.10.
-/

open IsDedekindDomain

namespace NumberField

open Divisor

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {j m : ℕ} [NeZero m] {ζ : L} {τ : Gal(L/K)}

/-! ### The cyclotomic character -/

omit [NumberField K] [NeZero m] in
/-- If `𝔭 ∤ m`, a Frobenius element for `j 𝔭` raises the `m`-th roots of unity to the power
`N 𝔭 ^ j`. -/
theorem IsFrobeniusPowAt.apply_eq_pow {F : Type} [Field F] [NumberField F] [Algebra F L] {𝔭}
    (hτ : IsFrobeniusPowAt L τ 𝔭 j) (hζ : IsPrimitiveRoot ζ m) (prime_to : 𝔭 ∉ primesDividing F m) :
    τ ζ = ζ ^ Ideal.absNorm 𝔭.asIdeal ^ j := by
  obtain ⟨P, rfl, acts⟩ := hτ
  have tame : P.valuation L m = 1 := P.valuation_natCast_eq_one_iff.2 (by simpa using prime_to)
  exact (P.valuation L).apply_eq_pow_of_pow (fun _ => P.valuation_smul_sub_pow_lt_one acts) tame
    (by simp [hζ.pow_eq_one]) (by simp [hζ.pow_eq_one])

/-! ### Reciprocity -/

namespace Divisor

open Classical in
variable (m) in
/-- The residue modulo `m` of a divisor of `ℚ`: a prime number goes to its residue if that is a
unit, and to `1` otherwise. On divisors prime to `m` this is the Artin map of the field of the
`m`-th roots of unity. -/
noncomputable def residue : AddChar (Divisor ℚ) (ZMod m)ˣ :=
  AddChar.toAddMonoidHomEquiv.symm <| Finsupp.weight fun p => .ofMul <|
    if unit : IsUnit (Ideal.absNorm p.asIdeal : ZMod m) then unit.unit else 1

/-- The residue of the divisor of an ideal prime to `m` is that of its norm. -/
theorem residue_ofIdeal {I : Ideal (𝓞 ℚ)} (ne : I ≠ ⊥) (unit : IsUnit (I.absNorm : ZMod m)) :
    (residue m (ofIdeal I) : ZMod m) = I.absNorm := by
  -- Both sides are multiplicative, and they agree at a prime by the definition of the residue.
  revert unit
  refine Ideal.induction_on_heightOneSpectrum ne (by simp) fun v I ne ih unit => ?_
  rw [map_mul, Nat.cast_mul, IsUnit.mul_iff] at unit
  have prime : (residue m (.single v 1) : ZMod m) = v.asIdeal.absNorm := by
    simp [residue, Finsupp.weight_single, unit.1]
  simp [ofIdeal_mul, v.ne_bot, ne, prime, ih unit.2]

/-- The residue of the divisor of an integer `a` prime to `m` is the class `u` of `|a|`. -/
theorem residue_principal {y : ℚˣ} {a : ℤ} (hy : (y : ℚ) = a) {u : (ZMod m)ˣ}
    (hu : u.val = |a|) : residue m (principal ℚ (.ofMul y)) = u := by
  -- The divisor of `y` is that of the ideal `(a)`, of norm `|a|`.
  let I : Ideal (𝓞 ℚ) := .span {(a : 𝓞 ℚ)}
  have divisor_eq : principal ℚ (.ofMul y) = ofIdeal I := by
    rw [principal_eq_ofIdeal, hy, ← map_intCast (algebraMap (𝓞 ℚ) ℚ),
      FractionalIdeal.coeIdeal_span_singleton]
  have norm_eq : u.val = I.absNorm := by
    unfold I
    rw [← eq_intCast (algebraMap ℤ (𝓞 ℚ)), Ideal.absNorm_span_singleton, Algebra.norm_algebraMap]
    simp [hu, RingOfIntegers.rank]
  rw [Units.ext_iff, divisor_eq, norm_eq]
  exact residue_ofIdeal (by simpa [I, hy] using y.ne_zero) (by simp [← norm_eq])

/-- The residue of a divisor in the ray group modulo `m` is `± 1`. -/
theorem residue_eq_one_or_neg_one {a} (mem : a ∈ ray (primesDividing ℚ m) m) :
    residue m a = 1 ∨ residue m a = -1 := by
  -- Write `(x - 1) / m = k / b` in lowest terms. Then `b` is prime to `m`, and `x b = b + m k`.
  obtain ⟨x, hx, rfl⟩ := mem
  let z : ℚ := (x.toMul - 1) / m
  let b : ℚˣ := .mk0 z.den (by simp)
  have coprime : z.den.Coprime m := Nat.coprime_of_dvd fun p prime den dvd => by
    have := Fact.mk prime
    obtain ⟨v, rfl⟩ := exists_prime_above ℚ p
    have integral : v.valuation ℚ z ≤ 1 :=
      (map_div₀ ..).trans_le (div_le_one_of_le₀ (hx v dvd).2 zero_le)
    exact Rat.valuation_le_one_iff_den.1 integral (v.natCast_mem_iff.2 den)
  have product : (x.toMul * z.den : ℚ) = (z.den + m * z.num : ℤ) := by
    have := NeZero.ne m
    simp [← Rat.mul_den_eq_num, z, field]
  -- The residue of `b` is its class `u`, and that of `x b` is `ε u` for the sign `ε` of `b + m k`.
  let u := ZMod.unitOfCoprime z.den coprime
  have denominator : residue m (principal ℚ (.ofMul b)) = u :=
    residue_principal (a := z.den) rfl (by simp [u])
  have quotient (ε) (sign : (ε * u).val = |z.den + m * z.num|) : residue m (principal ℚ x) = ε := by
    simpa [denominator] using residue_principal (y := x.toMul * b) product sign
  obtain eq | eq := abs_choice (z.den + m * z.num)
  · exact .inl (quotient 1 (by simp [u, eq]))
  · exact .inr (quotient (-1) (by simp [u, eq]))

end Divisor

variable (K) in
/-- **Cyclotomic reciprocity.** An even Dirichlet character modulo `m`, composed with the
cyclotomic character, satisfies the reciprocity law outside `m`. -/
theorem isReciprocalOutside_comp_autToPow (hζ : IsPrimitiveRoot ζ m) {Θ : (ZMod m)ˣ →* ℂˣ}
    (even : Θ (-1) = 1) :
    IsReciprocalOutside L (primesDividing K m) (Θ.comp (hζ.autToPow K)) := by
  -- It suffices to work over `ℚ`, as the primes dividing `m` lie above those of `ℚ`. There the
  -- symbol is `Θ` at the residue, which is `± 1` on the ray group.
  suffices law : IsReciprocalOutside L (primesDividing ℚ m) (Θ.comp (hζ.autToPow K)) by
    simpa [primesLyingOver] using law.baseChange K
  refine ⟨Θ.compAddChar (residue m), fun τ p j off hτ => ?_, m, NeZero.ne m, subset_rfl,
    fun a mem => by cases residue_eq_one_or_neg_one mem <;> simp [*]⟩
  have unit : IsUnit (Ideal.absNorm p.asIdeal : ZMod m) :=
    (ZMod.isUnit_iff_coprime ..).2 (notMem_primesDividing_iff.1 off)
  have value : hζ.autToPow K τ = unit.unit ^ j :=
    Units.ext (by simp [hζ.coe_autToPow_eq (hτ.apply_eq_pow hζ off)])
  simp [residue, Finsupp.weight_single, unit, value]

/-! ### Dirichlet characters with given values -/

/-- For an element `g` of a finite abelian group, each root of unity whose order divides that of `g`
is the value at `g` of some character. -/
theorem _root_.CommGroup.exists_apply_eq {G : Type*} [CommGroup G] [Finite G] {g : G} {ξ : ℂˣ}
    (dvd : orderOf ξ ∣ orderOf g) : ∃ Θ : G →* ℂˣ, Θ g = ξ := by
  let g' : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  have generates : ∀ x, x ∈ Subgroup.zpowers g' := fun ⟨_, k, rfl⟩ => ⟨k, rfl⟩
  obtain ⟨Θ, restricts⟩ := MonoidHom.domRestrict_surjective ℂ _
    (monoidHomOfForallMemZpowers generates (g' := ξ) (by simpa [g'] using dvd))
  exact ⟨Θ, by simpa using congr($restricts g')⟩

/-- A number `b > 1` has the order `k` modulo `b ^ k - 1`. -/
theorem _root_.ZMod.orderOf_natCast_pow_sub_one {b : ℕ} (one_lt : 1 < b) (k : ℕ) :
    orderOf (b : ZMod (b ^ k - 1)) = k :=
  Nat.dvd_right_iff_eq.1 fun i => by
    rw [orderOf_dvd_iff_pow_eq_one, ← Nat.pow_sub_one_dvd_pow_sub_one_iff one_lt,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_pred (by positivity), sub_eq_zero, Nat.cast_pow]

omit [NeZero m] in
variable (K) in
/-- Let `ζ` be a primitive root of unity of order `m = b ^ (2 n) - 1`, and `ξ` an `n`-th root of
unity. Then `b` is prime to `m`, and some character that satisfies the reciprocity law outside `m`
has the value `ξ ^ k` at each automorphism that raises `ζ` to the power `b ^ k`. -/
theorem exists_isReciprocalOutside_apply_eq_pow (hζ : IsPrimitiveRoot ζ m) {b n : ℕ} [NeZero n]
    (one_lt : 1 < b) (m_eq : m = b ^ (2 * n) - 1) {ξ : ℂˣ} (root : ξ ^ n = 1) :
    b.Coprime m ∧ ∃ θ : Gal(L/K) →* ℂˣ, IsReciprocalOutside L (primesDividing K m) θ ∧
      ∀ σ (k : ℕ), σ ζ = ζ ^ b ^ k → θ σ = ξ ^ k := by
  have : NeZero m := ⟨by grind [Nat.one_lt_pow (NeZero.ne (2 * n)) one_lt]⟩
  have coprime : b.Coprime m := .of_dvd_left (dvd_pow_self b (NeZero.ne (2 * n)))
    (by simp [m_eq, Nat.one_le_pow _ _ one_lt.pos])
  -- The class `u` of `b` has the order `2 n`, so its square has the order `n`.
  let u := ZMod.unitOfCoprime b coprime
  have order : orderOf u = 2 * n := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, m_eq, ZMod.orderOf_natCast_pow_sub_one one_lt]
  have order_sq : orderOf (u ^ 2) = n := by simp [orderOf_pow', order]
  -- So the square of some Dirichlet character `Θ` sends `b` to `ξ`. A square is even.
  obtain ⟨Θ, rfl : Θ (u ^ 2) = ξ⟩ :=
    CommGroup.exists_apply_eq ((orderOf_dvd_of_pow_eq_one root).trans order_sq.symm.dvd)
  have even : (Θ ^ 2) (-1) = 1 := by simp [← map_pow]
  refine ⟨coprime, _, isReciprocalOutside_comp_autToPow K hζ even, fun σ k moves => ?_⟩
  have character : hζ.autToPow K σ = u ^ k := Units.ext (by simp [hζ.coe_autToPow_eq moves, u])
  simp [character, pow_right_comm]

/-- **A character with a given value at Frobenius.** Let `τ` be a Frobenius element at `𝔭` and `ξ`
an `n`-th root of unity, and let `L` hold the roots of unity of order `N 𝔭 ^ (2 n) - 1`. Some
character that satisfies the reciprocity law outside a set that avoids `𝔭` sends `τ` to `ξ`. -/
theorem IsFrobeniusPowAt.exists_isReciprocalOutside {𝔭} (hτ : IsFrobeniusPowAt L τ 𝔭 1) {n : ℕ}
    [NeZero n] (roots : HasEnoughRootsOfUnity L (Ideal.absNorm 𝔭.asIdeal ^ (2 * n) - 1)) {ξ : ℂˣ}
    (root : ξ ^ n = 1) :
    ∃ S, ∃ θ : Gal(L/K) →* ℂˣ, IsReciprocalOutside (K := K) L S θ ∧ 𝔭 ∉ S ∧ θ τ = ξ := by
  -- The element `τ` raises a root of unity of this order to the power `N 𝔭`.
  obtain ⟨ζ, hζ⟩ := roots.prim
  obtain ⟨coprime, θ, law, value⟩ :=
    exists_isReciprocalOutside_apply_eq_pow K hζ (HeightOneSpectrum.one_lt_absNorm 𝔭) rfl root
  have prime_to : 𝔭 ∉ primesDividing K _ := notMem_primesDividing_iff.2 coprime
  exact ⟨_, θ, law, prime_to, by simpa using value τ 1 (hτ.apply_eq_pow hζ prime_to)⟩

/-! ### A character independent of a given field -/

open IsGaloisGroup

variable (K L) in
/-- Some finite extension of `L` is Galois over `K` and holds the `m`-th roots of unity. -/
theorem exists_isGalois_hasEnoughRootsOfUnity (m : ℕ) [NeZero m] :
    ∃ (M : IntermediateField L (AlgebraicClosure L)) (_ : NumberField M),
      IsGalois K M ∧ HasEnoughRootsOfUnity M m := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure L) m
  obtain ⟨M, _, _, mem⟩ := exists_isGalois_mem K ζ
  exact ⟨M, ‹_›, ‹_›, ⟨⟨ζ, mem⟩, hζ.of_map_of_injective M.val.injective⟩, inferInstance⟩

variable [IsGalois K L]

/-- Let `L ⊆ M` be Galois extensions of `K`, let `m` be prime to the discriminant of `L` over `ℚ`,
and let `ζ` and `η` be primitive `m`-th roots of unity in `M`. Then each automorphism `τ` of `L / K`
extends to an automorphism of `M / K` that sends `ζ` to `η`. -/
theorem exists_restrictHom_eq_and_apply_eq {M : Type} [Field M] [NumberField M] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] [IsGalois K M] {ζ η : M} (hζ : IsPrimitiveRoot ζ m)
    (hη : IsPrimitiveRoot η m) (coprime : m.Coprime (discr L).natAbs) (τ : Gal(L/K)) :
    ∃ σ : Gal(M/K), restrictHom _ _ K L M σ = τ ∧ σ ζ = η := by
  -- Correct any extension `σ` by an automorphism `ι` over `L` that sends `ζ` to `σ⁻¹ η`. These
  -- roots are conjugate over `L`, since the cyclotomic polynomial is irreducible there.
  obtain ⟨σ, rfl⟩ := restrictHom_surjective Gal(M/K) _ K L M τ
  have conj : IsConjRoot L (σ⁻¹ η) ζ :=
    (hη.map_of_injective σ⁻¹.injective).isConjRoot_of_irreducible hζ
      (irreducible_cyclotomic_of_coprime_discr coprime)
  have := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨ι, moves : ι ζ = σ⁻¹ η⟩ := conj.exists_algEquiv
  have fixes : restrictHom Gal(M/K) Gal(L/K) K L M (ι.restrictScalars K) = 1 :=
    fixingSubgroup_le_ker_restrictHom K M _ L _ fun ⟨_, x, rfl⟩ => ι.commutes x
  exact ⟨σ * ι.restrictScalars K, by simp [fixes], by simp [moves]⟩

variable (K L) in
/-- **A character independent of `L`.** Let `L / K` be Galois. For `n ≠ 0`, some Galois extension
`M` of `K` above `L` has a character `θ` that satisfies the reciprocity law and is independent of
`L`: each automorphism `τ` of `L` extends to some `σ` at which `θ` is any given `n`-th root of unity
`ξ`. -/
theorem exists_isReciprocalOutside_independent (n : ℕ) [NeZero n] :
    ∃ (M : IntermediateField L (AlgebraicClosure L)) (_ : NumberField M) (_ : IsGalois K M)
      (S : Set (HeightOneSpectrum (𝓞 K))) (θ : Gal(M/K) →* ℂˣ), IsReciprocalOutside M S θ ∧
      ∀ (τ : Gal(L/K)) ξ, ξ ^ n = 1 → ∃ σ, restrictHom _ _ K L M σ = τ ∧ θ σ = ξ := by
  -- Take a multiple `b > 1` of the discriminant, a root of unity `ζ` of order `m = b ^ (2 n) - 1`
  -- and the character `θ` that belongs to a primitive `n`-th root of unity `ω`.
  let b := 2 * (discr L).natAbs
  have one_lt : 1 < b := by grind [discr_ne_zero L]
  let m := b ^ (2 * n) - 1
  have : NeZero m := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (NeZero.ne _) one_lt)⟩
  obtain ⟨M, _, _, ⟨ζ, hζ⟩, -⟩ := exists_isGalois_hasEnoughRootsOfUnity K L m
  obtain ⟨ω, hω⟩ : ∃ ω : ℂˣ, IsPrimitiveRoot ω n :=
    ⟨_, (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).isUnit_unit (NeZero.ne n)⟩
  obtain ⟨coprime, θ, law, value⟩ :=
    exists_isReciprocalOutside_apply_eq_pow K hζ one_lt rfl hω.pow_eq_one
  refine ⟨M, ‹_›, ‹_›, _, θ, law, fun τ ξ root => ?_⟩
  -- For `ξ = ω ^ k` extend `τ` so that it raises `ζ` to the power `b ^ k`.
  obtain ⟨k, -, rfl⟩ := hω.eq_pow_of_mem_rootsOfUnity root
  obtain ⟨σ, extension, moves⟩ := exists_restrictHom_eq_and_apply_eq hζ
    (hζ.pow_of_coprime _ (coprime.pow_left k)) coprime.coprime_mul_left.symm τ
  exact ⟨σ, extension, value σ k moves⟩

end NumberField

import Lib.Combinatorics.CardBound
import Lib.Field.Adjoin
import Lib.Height.Absolute
import Lib.NumberField.Discriminant.Bounds
import Lib.NumberField.Galois.Inertia

/-!
# Kummer theory

This file treats the extensions of a field `K` by `l`-th roots. An automorphism `σ` over `K`
multiplies such a root `θ` by the root of unity `σ θ / θ`. For roots in a Galois extension these
ratios determine `θ ^ l` up to an `l`-th power. They form a character with values in `ℂˣ` if `K`
holds a primitive `l`-th root of unity and the extension embeds in `ℂ` (`exists_kummerChar`). A
separable extension of degree `n` contains `l`-th roots of at most `l ^ n` nonzero elements that
are distinct modulo `l`-th powers (`cardLE_setOf_mem_of_pow_eq`); it has at most `2 ^ n`
intermediate fields (`cardLE_Iic`).

Now let `K` be a number field. If it is unramified outside `N`, and `l` divides the orders of
`θ ^ l` at the primes not dividing `N`, then `K(θ)` is unramified outside `l N`
(`IsUnramifiedOutside.adjoin_of_pow_eq`). The ideal classes `c` with `c ^ l = 1` give such elements,
pairwise distinct modulo `l`-th powers: take a generator of `I ^ l` for an ideal `I` in `c`
(`exists_torsion_classGroup_representatives`). These facts are used to count number fields and
torsion classes, and in class field theory.

Reference: Lang, Algebraic Number Theory, 2nd ed., 1994; Milne, Class Field Theory (notes v4.03,
2020), VII Thm A.3.
-/

open Module IsDedekindDomain IntermediateField

/-! ### Roots and subfields in a finite extension -/

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {l : ℕ}

/-- Adjoining to `K` an `l`-th root of an element of `K` gives an extension of degree at most
`l`. -/
theorem IntermediateField.finrank_adjoin_le_of_pow_eq (hl : 0 < l) {z : K} {θ : E}
    (pow_eq : θ ^ l = algebraMap K E z) : finrank K K⟮θ⟯ ≤ l := by
  have monic := Polynomial.monic_X_pow_sub_C z hl.ne'
  have root : Polynomial.aeval θ (.X ^ l - .C z : Polynomial K) = 0 := by simp [pow_eq]
  rw [adjoin.finrank ⟨_, monic, root⟩]
  simpa using Polynomial.natDegree_le_natDegree (minpoly.min K θ monic root)

/-- A finite extension `L / K` inside a Galois extension has finitely many intermediate fields, at
most `2 ^ [L : K]`. Each of them is determined by the set of embeddings of `L` that fix it. -/
theorem IntermediateField.cardLE_Iic [IsGalois K E] (L : IntermediateField K E)
    [FiniteDimensional K L] : (Set.Iic L).CardLE (2 ^ finrank K L) := by
  let fixing (F : IntermediateField K E) := {σ : L →ₐ[K] E | ∀ x : L, x.1 ∈ F → σ x = x}
  have le {F F'} (hF : F ≤ L) (subset : fixing F' ⊆ fixing F) : F ≤ F' := by
    -- An automorphism `g` that fixes `F'` restricts to an embedding of `L` that fixes `F`.
    rw [← InfiniteGalois.fixedField_fixingSubgroup F']
    intro x hx g
    have mem : g.1.toAlgHom.comp L.val ∈ fixing F' := fun y hy ↦ g.2 ⟨y, hy⟩
    exact subset mem ⟨x, hF hx⟩ hx
  refine Set.CardLE.of_injOn (f := fixing) ⟨Set.finite_univ, ?_⟩ (Set.mapsTo_univ ..)
    fun F hF F' hF' eq ↦ (le hF eq.ge).antisymm (le hF' eq.le)
  simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (card_algHom_le_finrank K L E)

/-- Let `s` and `t` be `l`-th roots of `a` and `b ≠ 0` in a Galois extension of `K`. If every
automorphism multiplies them by the same factor, then `a` and `b` differ by an `l`-th power. -/
theorem IsGalois.exists_eq_mul_pow_of_forall_div_eq [IsGalois K E] [NeZero l] {a b : K} {s t : E}
    (hs : s ^ l = algebraMap K E a) (ht : t ^ l = algebraMap K E b) (hb : b ≠ 0)
    (same : ∀ σ : Gal(E/K), σ s / s = σ t / t) : ∃ y, a = b * y ^ l := by
  -- The Galois group fixes `s / t`.
  have ne : t ≠ 0 := ne_zero_pow (NeZero.ne l) (by simpa [ht])
  have fixed (σ : Gal(E/K)) : σ (s / t) = s / t :=
    eq_of_div_eq_one (by simp [div_div_div_comm (σ s), same, ne])
  obtain ⟨y, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fixed
  exact ⟨y, (algebraMap K E).injective (by simp [eq, ← hs, ← ht, ← mul_pow, mul_div_cancel₀, ne])⟩

/-- **The Kummer character** of a root `t` of `u`. If `K` contains a primitive `l`-th root of unity,
each automorphism `σ` over `K` multiplies `t` by an `l`-th root of unity `ψ σ`, read here in a
complex embedding `φ`. This `ψ` is a character, and its kernel is the stabiliser of `t`. -/
theorem NumberField.exists_kummerChar [NeZero l] {u : Kˣ} {t : E} (root : t ^ l = algebraMap K E u)
    {ζ : K} (hζ : IsPrimitiveRoot ζ l) (φ : E →+* ℂ) :
    ∃ ψ : Gal(E/K) →* ℂˣ, ψ ^ l = 1 ∧ (∀ σ, (ψ σ : ℂ) = φ (σ t / t)) ∧ ∀ σ, ψ σ = 1 ↔ σ t = t := by
  -- The quotients `σ t / t` are powers of `ζ`, so all automorphisms fix them.
  have ne : t ≠ 0 := fun zero => by simpa [zero, NeZero.ne l] using root.symm
  have power (σ : Gal(E/K)) : (σ t / t) ^ l = 1 := by simp [div_pow, ← map_pow σ, root]
  have fixed (σ τ : Gal(E/K)) : σ (τ t / t) = τ t / t := by
    obtain ⟨i, -, eq⟩ :=
      (hζ.map_of_injective (algebraMap K E).injective).eq_pow_of_pow_eq_one (power τ)
    simp [← eq]
  let ψ : Gal(E/K) →* ℂ :=
    { toFun σ := φ (σ t / t)
      map_one' := by simp [ne]
      map_mul' σ τ := by
        -- The cocycle identity is `σ τ t / t = σ t / t * σ (τ t / t)`, and the last `σ` drops out.
        rw [← fixed σ τ]
        simp [field, ne] }
  have order (σ) : ψ σ ^ l = 1 := by simpa [ψ] using congr(φ $(power σ))
  refine ⟨ψ.toHomUnits, MonoidHom.ext fun σ => Units.ext (order σ), fun _ => rfl, fun σ => ?_⟩
  simp [ψ, Units.ext_iff, div_eq_one_iff_eq, ne, φ.injective.eq_iff]

/-- Let the `z i` be nonzero elements of `K`, pairwise distinct modulo `l`-th powers, and let `θ i`
be an `l`-th root of `z i` in a Galois extension `E`. A finite extension `L / K` inside `E` contains
`θ i` for at most `l ^ [L : K]` indices `i`. -/
theorem IntermediateField.cardLE_setOf_mem_of_pow_eq [IsGalois K E] (L : IntermediateField K E)
    [FiniteDimensional K L] (hl : 0 < l) {ι : Type*} {z : ι → K} {θ : ι → E} (hz : ∀ i, z i ≠ 0)
    (pow_eq : ∀ i, θ i ^ l = algebraMap K E (z i))
    (inj : ∀ i j (y : K), z i = z j * y ^ l → i = j) :
    {i | θ i ∈ L}.CardLE (l ^ finrank K L) := by
  -- The ratios `σ θ / θ` are `l`-th roots of unity and determine `θ` up to a factor in `K`.
  have : NeZero l := ⟨hl.ne'⟩
  have ratio_pow (i : {i | θ i ∈ L}) (σ : L →ₐ[K] E) : (σ ⟨θ i, i.2⟩ / θ i) ^ l = 1 := by
    have pow_eq' : (⟨θ i, i.2⟩ : L) ^ l = algebraMap K L (z i) := Subtype.ext (pow_eq i)
    rw [div_pow, ← map_pow, pow_eq', pow_eq, σ.commutes, div_self (by simpa using hz i)]
  let ratio (i) (σ : L →ₐ[K] E) : rootsOfUnity l E := rootsOfUnity.mkOfPowEq _ (ratio_pow i σ)
  have ratio_injective : Function.Injective ratio := fun i j hij ↦ by
    obtain ⟨y, hy⟩ := IsGalois.exists_eq_mul_pow_of_forall_div_eq (pow_eq i) (pow_eq j) (hz j)
      fun g ↦ congr((($hij (g.toAlgHom.comp L.val) : Eˣ) : E))
    exact Subtype.ext (inj i j y hy)
  refine ⟨.of_injective ratio ratio_injective, mod_cast ?_⟩
  grw [← Nat.card_coe_set_eq, Nat.card_le_card_of_injective ratio ratio_injective, Nat.card_fun]
  exact pow_le_pow (card_rootsOfUnity E l) hl (card_algHom_le_finrank K L E)

/-! ### Ramification and torsion classes -/

namespace NumberField

variable [NumberField K]

/-- **Kummer extensions with little ramification.** Let `K` be unramified outside `N`, and let
`θ ^ l = z ∈ K`, where `l > 0` divides the order of `z` at every prime that does not divide `N`.
Then `K(θ)` is a number field of degree at most `l [K : ℚ]` that is unramified outside `l N`. -/
theorem IsUnramifiedOutside.adjoin_of_pow_eq {N : ℕ}
    (hK : IsUnramifiedOutside ℚ K (primesDividing ℚ N)) {θ : E} {z : K}
    (pow_eq : θ ^ l = algebraMap K E z) (hl : 0 < l)
    (dvd_ord : ∀ v : HeightOneSpectrum (𝓞 K), ¬v.p ∣ N → (l : ℤ) ∣ v.ord z) :
    ∃ _ : NumberField K⟮θ⟯, finrank ℚ K⟮θ⟯ ≤ finrank ℚ K * l ∧
      IsUnramifiedOutside ℚ K⟮θ⟯ (primesDividing ℚ (l * N)) := by
  have := adjoin.finiteDimensional (IsIntegral.of_pow hl (pow_eq ▸ isIntegral_algebraMap))
  have : NumberField K⟮θ⟯ := .of_module_finite K _
  refine ⟨this, ?degree, fun w hw ↦ ?unramified⟩
  case degree => grw [← finrank_mul_finrank ℚ K K⟮θ⟯, finrank_adjoin_le_of_pow_eq hl pow_eq]
  case unramified =>
    have not_dvd : ¬w.p ∣ l * N := by simpa using hw
    have off : ¬(w.under (𝓞 K)).p ∣ N := by simpa using mt (·.mul_left l) not_dvd
    have relative : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
      w.ramificationIdx_eq_one_of_dvd_ord (adjoin_preimage_val_eq_top K {θ})
        (mt (·.mul_right N) not_dvd)
        fun t (eq : t.1 = θ) ↦ ⟨z, dvd_ord _ off, Subtype.ext (by simp [eq, pow_eq])⟩
    rw [(w.under (𝓞 K)).asIdeal.ramificationIdx_tower, relative, hK _ (by simpa using off)]

variable (K) in
open FractionalIdeal nonZeroDivisors in
/-- To the ideal classes `c` with `c ^ l = 1` one can attach nonzero elements `z c` of `K`, pairwise
distinct modulo `l`-th powers, whose orders at all primes are divisible by `l`. -/
theorem exists_torsion_classGroup_representatives (hl : 0 < l) :
    ∃ z : {c : ClassGroup (𝓞 K) // c ^ l = 1} → K, (∀ c, z c ≠ 0) ∧
      (∀ c (v : HeightOneSpectrum (𝓞 K)), (l : ℤ) ∣ v.ord (z c)) ∧
      ∀ c c' (y : K), z c = z c' * y ^ l → c = c' := by
  -- Take an ideal `I` in the class and a generator `z` of `I ^ l`.
  choose I mk_eq using fun c : {c : ClassGroup (𝓞 K) // c ^ l = 1} ↦ ClassGroup.mk0_surjective c.1
  have principal (c) : ∃ z ≠ (0 : K), spanSingleton (𝓞 K)⁰ z = I c ^ l := by
    simpa [coeIdeal_pow] using (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring K (I := 1)
      (J := I c ^ l)).1 (by simp [mk_eq, c.2])
  choose z z_ne pow_eq using principal
  refine ⟨z, z_ne, fun c v ↦ ?_, fun c c' y hy ↦ ?_⟩
  · simp [v.ord_eq_count, pow_eq, count_pow]
  · -- If `z = z' y ^ l`, then `I` and `y I'` have the same `l`-th power, so they are equal.
    have eq : spanSingleton (𝓞 K)⁰ y * I c' = I c :=
      pow_left_injective hl.ne' (by simp [mul_pow, ← pow_eq, hy, mul_comm])
    rw [Subtype.ext_iff, ← mk_eq, ← mk_eq, eq_comm,
      ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring K]
    exact ⟨y, fun zero ↦ z_ne c (by simp [hy, zero, hl.ne']), eq⟩

end NumberField

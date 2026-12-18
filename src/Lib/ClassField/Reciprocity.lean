import Lib.ClassField.UnramifiedReciprocity

/-!
# Artin's reciprocity law

This file proves Artin's reciprocity law for characters that may ramify at finite primes. Let
`L / K` be a Galois extension of number fields, and let `ψ` be a complex character of its group that
is even (trivial on all complex conjugations) and unramified outside a finite set `S` of primes. Let
`Φ` be its Artin symbol: the character of divisors that sends a prime outside `S` to `ψ` of its
Frobenius elements, and is trivial on `S`. For a suitable modulus `c`, `Φ` is trivial at the
divisor of each `x ≡ 1` modulo `c` at `S` (`exists_ray_le_ker`). This is the first half of the law
in the sources, that the Artin map admits a modulus, and only for moduli without real places.

The proof reduces to the unramified case (`Lib.ClassField.UnramifiedReciprocity`). Let `g` be the
minimal polynomial of a generator of `L`, and let `t` be close to zero at `S`. By Krasner's argument
the primes above `S` split in `L(β) / K(β)` for each root `β` of `g + t`. So the norms of the roots
have trivial symbol, and so has the constant term `g(0) + t`. Each `x` as above is the quotient of
`g(0) + (x - 1) g(0)` and `g(0)`. The existence theorem and `Lib.LFunction.Artin.Linear` use the
law.

Reference: Artin 1927; Milne, Class Field Theory (notes v4.03, 2020), V Thm 3.5.
-/

open IsDedekindDomain IsGaloisGroup IntermediateField Polynomial

/-- A subgroup of `Kˣ` contains the constant term of a monic polynomial if it contains the constant
terms of the minimal polynomials of all its roots. -/
theorem Polynomial.Monic.mem_of_forall_minpoly {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed F] {p : K[X]} (monic : p.Monic) {H : Subgroup Kˣ} {x : Kˣ} (hx : x = p.coeff 0)
    (mem : ∀ β : F, aeval β p = 0 → ∀ y : Kˣ, y = (minpoly K β).coeff 0 → y ∈ H) : x ∈ H := by
  -- The polynomial is a product of minimal polynomials `q` of roots.
  classical
  suffices image : ↑x ∈ H.toSubmonoid.map (Units.coeHom K) by simpa [Units.val_inj] using image
  rw [hx, ← leadingCoeff_mul_prod_normalizedFactors p, monic, C_1, one_mul,
    coeff_zero_multiset_prod]
  refine multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun q hq => ?_)
  obtain ⟨irreducible, q_monic, dvd⟩ := (Polynomial.mem_normalizedFactors_iff monic.ne_zero).1 hq
  obtain ⟨β, root⟩ := IsAlgClosed.exists_aeval_eq_zero F q irreducible.degree_pos.ne'
  obtain ⟨y, hy⟩ : IsUnit (q.coeff 0) := isUnit_of_dvd_unit (constantCoeff.map_dvd dvd) ⟨x, hx⟩
  refine ⟨y, mem β (aeval_eq_zero_of_dvd_aeval_eq_zero dvd root) y ?_, hy⟩
  rwa [← minpoly.eq_of_irreducible_of_monic irreducible root q_monic]

namespace NumberField

open Divisor

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {G : Type*}
  [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L] {ψ : G →* ℂˣ}
  {Φ : AddChar (Divisor K) ℂˣ} {S : Set (HeightOneSpectrum (𝓞 K))}
  (symbol : IsArtinSymbol L S ψ Φ) (even : IsEvenChar L ψ) (trivial : supportedOn S ≤ Φ.ker)
include symbol even trivial

/-- Let `ψ` be trivial on the elements of decomposition groups above `S` that fix `β ∈ L`. Then the
constant term of the minimal polynomial of `β`, which is its norm up to sign, has trivial Artin
symbol. -/
theorem IsArtinSymbol.principal_mem_ker_of_split {β : L} (split : ∀ P : HeightOneSpectrum (𝓞 L),
      P.under (𝓞 K) ∈ S → ∀ τ, τ • β = β → τ • P = P → ψ τ = 1) {x : Kˣ}
    (hx : x = (minpoly K β).coeff 0) : principal K (.ofMul x) ∈ Φ.ker := by
  -- On the group `Δ` of `E = K(β)` the character is unramified. Over `E` its symbol is that of the
  -- norm.
  let E := K⟮β⟯
  let b : E := AdjoinSimple.gen K β
  let Δ := fixingSubgroup G (E : Set L)
  have everywhere : IsArtinSymbol L ∅ (ψ.comp Δ.subtype) Φ :=
    (symbol.comp_subtype Δ).empty_of_split trivial fun P mem φ => split P mem φ (φ.2 b)
  have norm_eq : Algebra.norm K b = (-1) ^ (minpoly K β).natDegree * x := by
    simpa [hx, minpoly_gen] using
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis (.of_finite K β))
  have ne : b ≠ 0 := (Algebra.norm_ne_zero_iff (R := K)).1 (by simp [norm_eq])
  have principal_eq : principal K (.ofMul x) = norm K (principal E (.ofMul (.mk0 b ne))) := by
    ext v
    simp [norm_principal, norm_eq, HeightOneSpectrum.ord, Valuation.ord]
  rw [principal_eq]
  exact (everywhere.baseChange E).range_principal_le_ker (even.comp_subtype Δ) ⟨_, rfl⟩

/-- Reciprocity for the norms of the roots of a perturbed polynomial, by **Krasner's lemma**. Let
`g` be monic, with the roots `θ i` in `L`. Let `t ∈ K` be small at the primes above `S`: for each
`τ ≠ 1`, smaller than the product of the differences `τ (θ i) - θ i`. Then for each root `β` of
`g + t` the constant term of its minimal polynomial has trivial Artin symbol. -/
theorem IsArtinSymbol.principal_mem_ker_of_valuation_lt {ι : Type*} [Fintype ι] {θ : ι → L}
    {g : K[X]} (roots : g.map (algebraMap K L) = ∏ i, (X - C (θ i))) {t : K}
    (small : ∀ P : HeightOneSpectrum (𝓞 L), P.under (𝓞 K) ∈ S → ∀ τ ≠ (1 : G),
      P.valuation L (algebraMap K L t) < P.valuation L (∏ i, (τ • θ i - θ i)))
    (β : AlgebraicClosure L) (root : aeval β (g + C t) = 0) (x : Kˣ)
    (hx : x = (minpoly K β).coeff 0) : principal K (.ofMul x) ∈ Φ.ker := by
  -- View `ψ` on the group of a field `M` that holds `β`.
  obtain ⟨M, _, _, mem⟩ := exists_isGalois_mem K β
  lift β to M using mem
  let r := restrictHom Gal(M/K) G K L M
  have even_M : IsEvenChar M (ψ.comp r) := fun u φ fixes =>
    even _ ((map_restrictHom_stabilizer K M _ L G u).le ⟨φ, fixes, rfl⟩)
  rw [show minpoly K β.1 = minpoly K β from minpoly.algebraMap_eq M.val.injective β] at hx
  refine (symbol.comp_restrictHom M).principal_mem_ker_of_split even_M trivial
    (fun P mem τ fixes stable => ?_) hx
  -- If `τ` fixes `β` and a prime `P` above `S`, it moves the roots of `g` too little, so it fixes
  -- `L`.
  suffices one : r τ = 1 from (congrArg ψ one).trans ψ.map_one
  by_contra ne
  refine (small (P.under (𝓞 L)) (by rwa [P.under_under]) _ ne).not_ge
    ((P.valuation_algebraMap_le_iff _ _).1 ?_)
  have value : ∏ i, (β - algebraMap L M (θ i)) = -algebraMap K M t := by
    have zero : aeval β (g + C t) = 0 := (aeval_algebraMap_eq_zero_iff _ β _).1 root
    simpa [← aeval_map_algebraMap L β g, roots, add_eq_zero_iff_eq_neg] using zero
  calc P.valuation M (algebraMap L M (∏ i, (r τ • θ i - θ i)))
      ≤ P.valuation M (∏ i, (β - algebraMap L M (θ i))) := by
        simp only [r, map_prod, map_sub, algebraMap_restrictHom_smul]
        exact Finset.prod_le_prod fun i _ => valuation_smul_sub_le stable fixes _
    _ = _ := by rw [value, Valuation.map_neg, IsScalarTower.algebraMap_apply K L M]

omit symbol even trivial in
variable (L G) in
/-- **Artin's reciprocity law.** Let `S` be a set of primes dividing `d ≠ 0`. Some multiple `c ≠ 0`
of `d` has the following property. Let the even character `ψ` be unramified outside `S`, and let the
character `Φ` of divisors send each prime outside `S` to the value of `ψ` at its Frobenius elements,
and each prime of `S` to one. Then `Φ` is trivial at the divisor of each `x` such that `x` is a unit
and `c` divides `x - 1` locally at the primes of `S`. -/
theorem exists_ray_le_ker {d : ℕ} (hd : d ≠ 0) (subset : S ⊆ primesDividing K d) :
    ∃ c ≠ 0, d ∣ c ∧ ∀ ⦃ψ : G →* ℂˣ⦄ ⦃Φ⦄, IsArtinSymbol L S ψ Φ → IsEvenChar L ψ →
      supportedOn S ≤ Φ.ker → ray S c ≤ Φ.ker := by
  -- The generator `θ` of a normal basis is not zero and has distinct conjugates.
  have := Fintype.ofFinite G
  have := isGalois G K L
  let b := IsGalois.normalBasis K L
  let θ := b 1
  have distinct {σ τ : G} (eq : σ • θ = τ • θ) : σ = τ := (mulEquivAlgEquiv G K L).injective <|
    b.injective (by simpa [b, IsGalois.normalBasis_apply (mulEquivAlgEquiv G K L _)] using eq)
  -- So the constant term `a` of their polynomial `g` and the products `D τ` are not zero.
  obtain ⟨g, roots : g.map _ = ∏ σ : G, (X - C (σ • θ)), degree_eq, monic⟩ :=
    lifts_and_degree_eq_and_monic ((isInvariant (A := K)).charpoly_mem_lifts K L G θ)
      (MulSemiringAction.monic_charpoly G θ)
  have degree_pos : 0 < g.degree := by
    simp [degree_eq, MulSemiringAction.charpoly, degree_prod, Fintype.card_pos]
  obtain ⟨a, ha⟩ : IsUnit (g.coeff 0) := by
    rw [← isUnit_map_iff (algebraMap K L), ← coeff_map, roots, coeff_zero_prod]
    simp [Finset.prod_eq_zero_iff, smul_eq_zero_iff_eq, θ, b.ne_zero]
  let D (τ : G) := ∏ σ : G, (τ • σ • θ - σ • θ)
  have D_ne (τ) (ne : τ ≠ 1) : D τ ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => by
    rw [sub_ne_zero, smul_smul]
    exact mt distinct (by simpa)
  -- Let all `D τ` divide `k a`, and put `c = d |k|`. For `x ≡ 1` the number `x a` is the constant
  -- term of `g + t`, where `t = (x - 1) a` is smaller than `D τ` above `S`.
  obtain ⟨k, hk, integral⟩ :=
    exists_integral_multiples ℤ ℚ (Set.finite_range (algebraMap K L a / D ·)).toFinset
  let c := d * k.natAbs
  refine ⟨c, by simp [c, hd, hk], dvd_mul_right .., fun ψ Φ symbol even trivial => ?_⟩
  have mem (x) (hx : x ∈ congruentOne S c) : principal K (x + .ofMul a) ∈ Φ.ker := by
    let t : K := (x.toMul - 1) * a
    have small (P : HeightOneSpectrum (𝓞 L)) (above : P.under (𝓞 K) ∈ S) (τ) (ne : τ ≠ 1) :
        P.valuation L (algebraMap K L t) < P.valuation L (D τ) := by
      set w := P.valuation L
      calc w (algebraMap K L t) ≤ w (algebraMap K L (c * a)) :=
            (P.valuation_algebraMap_le_iff _ _).2 (by grw [map_mul, map_mul, (hx _ above).2])
        _ = w d * w (D τ) * w (k • (algebraMap K L a / D τ)) := by
            cases abs_choice k <;> simp [c, field, *]
        _ ≤ w d * w (D τ) :=
            mul_le_of_le_one_right' (w.le_one_of_isIntegral (integral _ (by simp)))
        _ < w (D τ) := mul_lt_of_lt_one_left (w.pos_iff.2 (D_ne τ ne))
            (valuation_lt_one_of_mem_primesDividing L (by simpa using subset above))
    -- So the norms of the roots of `g + t` have trivial symbol, and so has its constant term.
    have perturbed : (g + C t).Monic := monic.add_of_left (degree_C_le.trans_lt degree_pos)
    have constant : x.toMul * a = (g + C t).coeff 0 := by simp [← ha, t, sub_mul]
    exact perturbed.mem_of_forall_minpoly (H := (Φ.ker.comap (principal K)).toSubgroup') constant
      (symbol.principal_mem_ker_of_valuation_lt even trivial roots small)
  -- Divide `x a` by `a`.
  rintro _ ⟨x, hx, rfl⟩
  simpa using sub_mem (mem x hx) (mem 0 (zero_mem _))

end NumberField

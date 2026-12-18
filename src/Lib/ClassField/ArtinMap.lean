import Lib.LFunction.Artin.Completed
import Lib.LFunction.Hecke.Continuation

/-!
# Artin symbols and the second inequality

This file defines the Artin symbol of a Galois character and proves the analytic input of the
reciprocity law. Let `L / K` be a Galois extension of number fields with group `G`, and `ψ` a
complex character of `G`. Divisors are fractional ideals, written additively.
A *Frobenius element for* `j 𝔭` raises residues at some prime above `𝔭` to the power `N 𝔭 ^ j`
(`IsFrobeniusPowAt`); for `j = 0` it is an element of inertia. These elements lie in decomposition
groups, for which Krasner's inequality holds (`valuation_smul_sub_le`). The passage to an
intermediate field corresponds to the norm of divisors (`IsFrobeniusPowAt.exists_norm_eq`). An
*Artin symbol* of `ψ` outside a set `S` of primes is a homomorphism on divisors that sends `j 𝔭`,
for `𝔭 ∉ S`, to the value of `ψ` at these elements (`IsArtinSymbol`).

The primes that split in the field of `ψ`, the fixed field of its kernel, account for the simple
pole of its zeta function (`exists_tendsto_sub_one_mul_prod`). So Frobenius elements generate the
abelianisation of `G` (`IsArtinSymbol.unique`), and if the symbol of `ψ` is a ray class character
for a modulus without real places, then each ideal class character that is trivial on the primes of
degree one with a Frobenius element in `ker ψ` is the symbol of a power of `ψ`
(`IsReciprocalOutside.exists_isArtinSymbol_pow`). `Lib.ClassField.UnramifiedReciprocity` uses the
last result, and `Lib.ClassField.Existence` uses `IsArtinSymbol.unique`.

Reference: Neukirch, Algebraic Number Theory, 1999, ch. I §9 (Frobenius elements); Milne, Class
Field Theory (notes v4.03, 2020), V §3 (Artin map), VI Thm 3.4, 4.9 (second inequality).
-/

open IsDedekindDomain Filter FixedPoints

namespace NumberField

open Divisor

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {G : Type*}
  [Group G] [MulSemiringAction G L] {𝔭 : HeightOneSpectrum (𝓞 K)} {P : HeightOneSpectrum (𝓞 L)}
  {τ : G} {j : ℕ} {S : Set (HeightOneSpectrum (𝓞 K))} {ψ θ : G →* ℂˣ}
  {Φ χ : AddChar (Divisor K) ℂˣ}

/-! ### Frobenius elements and Artin symbols -/

variable (L) in
/-- `τ` is a `j`-th power of Frobenius at `𝔭`: it acts as `x ↦ x ^ N 𝔭 ^ j` modulo some prime of `L`
above `𝔭`. For `j = 1` it is a Frobenius element in the usual sense, and for `j = 0` an element of
inertia. In class field theory such a `τ` corresponds to the divisor `j 𝔭`. -/
def IsFrobeniusPowAt (τ : G) (𝔭 : HeightOneSpectrum (𝓞 K)) (j : ℕ) : Prop :=
  ∃ P : HeightOneSpectrum (𝓞 L), P.under (𝓞 K) = 𝔭 ∧ ActsAsPow τ (Ideal.absNorm 𝔭.asIdeal ^ j) P

/-- An element that acts as a positive power modulo `P` lies in the decomposition group of `P`. -/
theorem ActsAsPow.smul_eq {n : ℕ} (acts : ActsAsPow τ n P) (pos : 0 < n) : τ • P = P :=
  .symm <| inv_smul_eq_iff.1 <| HeightOneSpectrum.ext <| Ideal.ext fun x =>
    calc x ∈ (τ⁻¹ • P).asIdeal ↔ τ • x ∈ P.asIdeal := Ideal.mem_inv_pointwise_smul_iff
      _ ↔ x ^ n ∈ P.asIdeal := by
        simpa using (P.asIdeal.sub_mem_iff_left (x := τ • x) (acts x)).symm
      _ ↔ x ∈ P.asIdeal := P.isPrime.pow_mem_iff_mem n pos

/-- **Krasner's inequality.** An element `τ` of the decomposition group of `P` is an isometry at
`P`. So it moves each `y` by at most the distance from `y` to any number `β` that it fixes. -/
theorem valuation_smul_sub_le (stable : τ • P = P) {β : L} (fixes : τ • β = β) (y : L) :
    P.valuation L (τ • y - y) ≤ P.valuation L (β - y) := by
  have image : P.valuation L (β - τ • y) = P.valuation L (β - y) := by
    simpa [stable, smul_sub, fixes] using P.valuation_smul τ (β - y)
  simpa using (P.valuation L).map_sub_le le_rfl image.le

variable (L ψ S Φ) in
/-- `Φ` is an Artin symbol of `ψ` outside `S`: for `𝔭 ∉ S` the value of `ψ` at each Frobenius
element for `j 𝔭` is `Φ (j 𝔭)`. The case `j = 0` says that `ψ` is unramified outside `S`. On the
primes of `S` the values of `Φ` are arbitrary. -/
def IsArtinSymbol : Prop :=
  ∀ ⦃τ 𝔭⦄ ⦃j : ℕ⦄, 𝔭 ∉ S → IsFrobeniusPowAt L τ 𝔭 j → Φ (.single 𝔭 j) = ψ τ

variable (L ψ S) in
/-- The character `ψ` satisfies the reciprocity law outside `S`: it has an Artin symbol outside `S`
that is a ray class character for a modulus without real places (`IsRayClassChar`). The example is
an even Dirichlet character modulo `m`, composed with
the action on the roots of unity, outside the primes dividing `m`. -/
def IsReciprocalOutside : Prop := ∃ Φ, IsArtinSymbol L S ψ Φ ∧ IsRayClassChar S Φ

omit [NumberField L] in
/-- A symbol of `ψ` is a symbol of the restriction of `ψ` to a subgroup. -/
theorem IsArtinSymbol.comp_subtype (symbol : IsArtinSymbol L S ψ Φ) (H : Subgroup G) :
    IsArtinSymbol L S (ψ.comp H.subtype) Φ := fun τ => symbol (τ := τ)

/-- Let the primes of `S` split in the field of `ψ`, that is, let `ψ` be trivial on the
decomposition groups above `S`. Then a symbol outside `S` that is trivial on `S` is a symbol at all
primes. -/
theorem IsArtinSymbol.empty_of_split (symbol : IsArtinSymbol L S ψ Φ)
    (trivial : supportedOn S ≤ Φ.ker) (split : ∀ P : HeightOneSpectrum (𝓞 L),
      P.under (𝓞 K) ∈ S → MulAction.stabilizer G P ≤ ψ.ker) : IsArtinSymbol L ∅ ψ Φ := by
  rintro τ _ j - ⟨P, rfl, acts⟩
  by_cases mem : P.under (𝓞 K) ∈ S
  · have stable : τ • P = P := acts.smul_eq (pow_pos (HeightOneSpectrum.one_lt_absNorm _).pos j)
    exact (trivial (single_mem_supportedOn mem _)).trans (split P mem stable).symm
  · exact symbol mem ⟨P, rfl, acts⟩

omit [NumberField L] in
/-- The reciprocity law leaves out finitely many primes. -/
theorem IsReciprocalOutside.finite (law : IsReciprocalOutside L S ψ) : S.Finite :=
  have ⟨_, _, _, hm, subset, _⟩ := law
  (finite_setOf_p_dvd hm).subset subset

/-! ### Intermediate fields -/

section Tower

variable (E : Type*) [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

/-- Let a `j`-th power of Frobenius at `𝔭` lie in the Galois group of `L` over `E`. Then it is an
`i`-th power of Frobenius at some prime `w` of `E` above `𝔭`, and the norm of the divisor `i w` is
`j 𝔭`. -/
theorem IsFrobeniusPowAt.exists_norm_eq [IsGaloisGroup G E L] (hτ : IsFrobeniusPowAt L τ 𝔭 j) :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (i : ℕ), w.under (𝓞 K) = 𝔭 ∧
      norm K (.single w i) = .single 𝔭 j ∧
      IsFrobeniusPowAt L τ w i := by
  -- Take the prime `w` below that of `τ`. Its norm is `N 𝔭 ^ f`, so `j` is a multiple `f i`.
  obtain ⟨P, above, acts⟩ := hτ
  let w := P.under (𝓞 E)
  obtain rfl : w.under (𝓞 K) = 𝔭 := P.under_under.trans above
  have norm_eq := (w.under (𝓞 K)).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
  obtain ⟨i, rfl⟩ : w.asIdeal.inertiaDeg (𝓞 K) ∣ j := acts.dvd_of_pow_eq_absNorm norm_eq
  exact ⟨w, i, rfl, by simp [mul_comm], P, rfl, by rwa [pow_mul, norm_eq] at acts⟩

omit [NumberField L] [NumberField E] in
/-- A power of Frobenius restricts to a power of Frobenius on a Galois subextension. -/
theorem IsFrobeniusPowAt.restrictHom [Finite G] [IsGaloisGroup G K L] (Γ : Type*) [Group Γ]
    [Finite Γ] [MulSemiringAction Γ E] [IsGaloisGroup Γ K E] (hτ : IsFrobeniusPowAt L τ 𝔭 j) :
    IsFrobeniusPowAt E (IsGaloisGroup.restrictHom G Γ K E L τ) 𝔭 j := by
  obtain ⟨P, above, acts⟩ := hτ
  exact ⟨P.under (𝓞 E), P.under_under.trans above, acts.restrictHom K E Γ⟩

omit [NumberField L]

variable {E} in
/-- A `j`-th power of Frobenius at a prime `w` of `E` is, over the subfield `K`, a `j f`-th power of
Frobenius at the prime below `w`, where `f` is the residue degree of `w` over `K`. -/
theorem IsFrobeniusPowAt.under {w : HeightOneSpectrum (𝓞 E)} (hτ : IsFrobeniusPowAt L τ w j) :
    IsFrobeniusPowAt L τ (w.under (𝓞 K)) (j * w.asIdeal.inertiaDeg (𝓞 K)) := by
  obtain ⟨P, above, acts⟩ := hτ
  exact ⟨P, above ▸ P.under_under.symm, by rwa [pow_mul', Ideal.absNorm_pow_inertiaDeg _ w.asIdeal]⟩

/-- A symbol over `K`, composed with the norm, is a symbol over a larger field `E`. -/
theorem IsArtinSymbol.baseChange (symbol : IsArtinSymbol L S ψ Φ) :
    IsArtinSymbol L (primesLyingOver E S) ψ (Φ.compAddMonoidHom (norm K)) :=
  fun τ w j off hτ => by simpa using symbol off hτ.under

/-- The reciprocity law over `K` implies that over a larger field `E`. -/
theorem IsReciprocalOutside.baseChange (law : IsReciprocalOutside L S ψ) :
    IsReciprocalOutside L (primesLyingOver E S) ψ :=
  have ⟨_, symbol, m, hm, subset, ray_le⟩ := law
  ⟨_, symbol.baseChange E, m, hm, fun w above => by simpa using subset above,
    fun _ mem => ray_le (ray_le_comap_norm E mem)⟩

end Tower

/-! ### Galois extensions -/

variable [Finite G] [IsGaloisGroup G K L]

variable (L G 𝔭) in
/-- Every prime of `K` has a Frobenius element in the Galois group. -/
theorem exists_isFrobeniusPowAt : ∃ φ : G, IsFrobeniusPowAt L φ 𝔭 1 := by
  obtain ⟨P, under⟩ := under_surjective L 𝔭
  obtain ⟨φ, hφ⟩ := exists_actsAsPow G under
  exact ⟨φ, P, under, by rwa [pow_one]⟩

omit [NumberField L] in
/-- A symbol of `ψ` is also one of the character that `ψ` gives on the group of a larger field. -/
theorem IsArtinSymbol.comp_restrictHom (symbol : IsArtinSymbol L S ψ Φ) (M : Type*) [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M] :
    IsArtinSymbol M S (ψ.comp (IsGaloisGroup.restrictHom Gal(M/K) G K L M)) Φ :=
  fun _ _ _ off hτ => symbol off (hτ.restrictHom L G)

/-- The values of a symbol that is trivial on `S` are values of the character. -/
theorem IsArtinSymbol.apply_mem_range (symbol : IsArtinSymbol L S ψ Φ)
    (trivial : supportedOn S ≤ Φ.ker) (a : Divisor K) : Φ a ∈ ψ.range := by
  -- The divisors with a value in the image of `ψ` form a group that holds all primes.
  suffices all : ⊤ ≤ ψ.range.toAddSubgroup.comap Φ.toAddMonoidHom from all (AddSubgroup.mem_top a)
  rw [← isCompl_supportedOn.sup_eq_top]
  exact sup_le (trivial.trans (AddSubgroup.ker_le_comap ..)) <| supportedOn_le_iff.2
    fun 𝔭 off => (exists_isFrobeniusPowAt L G 𝔭).imp fun _ hφ => (symbol off hφ).symm

/-- A character that is unramified outside `S`, that is, trivial on the inertia groups of the primes
not above `S`, has an Artin symbol outside `S` that is trivial on the divisors supported on `S`. -/
theorem exists_isArtinSymbol (unramified : ∀ P : HeightOneSpectrum (𝓞 L),
    P.under (𝓞 K) ∉ S → P.asIdeal.inertia G ≤ ψ.ker) :
    ∃ Φ, IsArtinSymbol L S ψ Φ ∧ supportedOn S ≤ Φ.ker := by
  -- Send a prime `𝔭` to the value at the Frobenius element `φ (P 𝔭)` of some prime above it.
  classical
  choose P under using under_surjective (K := K) L
  let φ (Q : HeightOneSpectrum (𝓞 L)) := arithFrobAt (𝓞 K) G Q.asIdeal
  let value (𝔭) := if 𝔭 ∈ S then 1 else ψ (φ (P 𝔭))
  refine ⟨AddChar.toAddMonoidHomEquiv.symm (Finsupp.weight (.ofMul <| value ·)), ?_,
    supportedOn_le_iff.2 (by simp +contextual [value, Finsupp.weight_single])⟩
  -- The choice does not matter, as the elements `φ Q` above the same prime are conjugate.
  rintro τ _ j off ⟨Q, rfl, acts⟩
  have conjugate : IsConj (φ (P (Q.under (𝓞 K)))) (φ Q) :=
    isConj_arithFrobAt _ _ _ _ (congrArg HeightOneSpectrum.asIdeal (under (Q.under _)))
  -- Modulo `Q` both `τ` and `φ Q ^ j` act as the same power, so they differ by an element of
  -- inertia.
  have inertial : τ * (φ Q ^ j)⁻¹ ∈ Q.asIdeal.inertia G :=
    ((actsAsPow_arithFrobAt G _ rfl).pow j).mul_iff_mem_inertia.1 (by rwa [inv_mul_cancel_right])
  have same : ψ τ = ψ (φ Q) ^ j := by simpa [mul_inv_eq_one] using unramified Q off inertial
  simp [value, Finsupp.weight_single, off, same, isConj_iff_eq.1 (ψ.map_isConj conjugate)]

/-! ### The pole of the zeta function -/

open Finset LSeries Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators

/-- Give each prime power `𝔭 ^ j` of `K` a weight `t 𝔭 j`. For almost all `𝔭` of prime norm let
`t 𝔭 1` be the value of the class function `W` at all Frobenius elements. Then at all large prime
numbers von Mangoldt's function with these weights is that of `W`. -/
theorem eventually_weightedVonMangoldt_eq [Fintype G] {W : G → ℂ}
    (conj : IsClassFun W) {t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ}
    (value : ∀ᶠ 𝔭 in cofinite, (Ideal.absNorm 𝔭.asIdeal).Prime →
      ∀ τ, IsFrobeniusPowAt L τ 𝔭 1 → t 𝔭 1 = W τ) :
    ∀ᶠ q in atTop, q.Prime → weightedVonMangoldt t q = artinVonMangoldt L W q := by
  -- The weights of `W` are its means over the cosets of inertia of the powers of Frobenius.
  classical
  choose P under using under_surjective (K := K) L
  choose φ hφ using fun 𝔭 => exists_actsAsPow G (under 𝔭)
  rw [artinVonMangoldt_eq_weightedVonMangoldt conj under hφ, ← Nat.cofinite_eq_atTop]
  -- Almost all `q` are not norms of exceptions. A prime power of norm `q` is a prime `𝔭`, and `W`
  -- has the constant value `t 𝔭 1` on the coset.
  filter_upwards [eventually_comap.1 (comap_cofinite_le (Ideal.absNorm ·.asIdeal) value)]
    with q value prime
  refine sum_congr rfl fun ⟨𝔭, j, _⟩ mem => congrArg (· * _) ?_
  obtain ⟨rfl, rfl : j = 1⟩ := prime.pow_eq_iff.1 (mem_primePowersOfNorm.1 mem)
  have constant (ι : (P 𝔭).asIdeal.inertia G) : W (ι * φ 𝔭) = t 𝔭 1 :=
    (value 𝔭 rfl prime _ ⟨P 𝔭, under 𝔭, by simp [(hφ 𝔭).mul_iff_mem_inertia]⟩).symm
  -- So `t 𝔭 1` is the mean.
  simp [constant]

variable (K L ψ) in
/-- **The split primes carry a simple pole.** Let `ψ` have order `n`, and let `c 0, …, c (n - 1)` be
functions on the primes of `K`, bounded by one. Suppose that at almost all `𝔭` of prime norm they
add up to `n` if `ψ` is trivial at Frobenius, and to `0` if not. Then the product of their
L-functions has a simple pole at one: `x - 1` times it tends to a nonzero limit as `x ↓ 1`. -/
theorem exists_tendsto_sub_one_mul_prod (c : ℕ → HeightOneSpectrum (𝓞 K) → ℂ)
    (norm_le : ∀ i 𝔭, ‖c i 𝔭‖ ≤ 1)
    (value : ∀ᶠ 𝔭 in cofinite, (Ideal.absNorm 𝔭.asIdeal).Prime → ∀ τ, IsFrobeniusPowAt L τ 𝔭 1 →
      ∑ i ∈ range ψ.ker.index, c i 𝔭 = if ψ τ = 1 then ψ.ker.index else 0) :
    ∃ r ≠ 0, Tendsto (fun x : ℝ => (x - 1) *
      ∏ i ∈ range ψ.ker.index, ofLogDeriv (weightedVonMangoldt (c i · ^ ·)) x) (𝓝[>] 1) (𝓝 r) := by
  -- The coefficients of `-L' / L` for the product are the sums `a` of those for the factors.
  let a := ∑ i ∈ range ψ.ker.index, weightedVonMangoldt (c i · ^ ·)
  have bounded (i) : weightedVonMangoldt (c i · ^ ·) =O[⊤] ⇑Λ :=
    isBigO_weightedVonMangoldt fun 𝔭 j => by grw [norm_pow, norm_le, one_pow]
  -- At large primes they are those for the permutation character `W` of `G / ker ψ`.
  classical
  have := Fintype.ofFinite G
  let W := ψ.ker.inducedClassFun fun _ => 1
  have W_eq (τ) : W τ = if ψ τ = 1 then ψ.ker.index else 0 := by
    simpa using MonoidHom.inducedClassFun_ker 1 ψ τ
  have same : ∀ᶠ q in atTop, q.Prime → a q = artinVonMangoldt L W q := by
    simpa [a, weightedVonMangoldt, sum_mul, sum_comm (s := range _)] using
      eventually_weightedVonMangoldt_eq (t := (∑ i ∈ range ψ.ker.index, c i · ^ ·))
        (ψ.ker.inducedClassFun_conj _) (by simpa [← W_eq] using value)
  -- The L-function of `W` is the zeta function of the field `E` of `ψ`. So the product is `ζ_E`
  -- times the L-function of the difference `b`, which is continuous at `1`.
  let E : IntermediateField K L := intermediateField ψ.ker
  let b := a - artinVonMangoldt L W
  have small : b =O[⊤] ⇑Λ := .sub (.sum fun i _ => bounded i) (isBigO_artinVonMangoldt L W)
  have product (x : ℝ) (hx : 1 < x) : ofLogDeriv a x = dedekindZeta E x * ofLogDeriv b x := by
    rw [← artinLSeries_one E L (G := ψ.ker) hx, ← artinLSeries_inducedClassFun, artinLSeries,
      ← ofLogDeriv_add (isBigO_artinVonMangoldt L W) small hx, add_sub_cancel]
  have continuous : ContinuousWithinAt (fun x : ℝ => ofLogDeriv b x) (.Ioi 1) 1 :=
    continuousWithinAt_ofLogDeriv small (same.mono (by simp +contextual [b]))
  refine ⟨_, mul_ne_zero (mod_cast dedekindZeta_residue_ne_zero E) ofLogDeriv_ne_zero,
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT E).mul continuous).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [mul_assoc, ← product x hx, ofLogDeriv_sum (s := x) _ bounded hx]

/-- A character is determined by an Artin symbol outside a finite set of primes. In other words,
**Frobenius elements generate** the abelianisation of `G`. -/
theorem IsArtinSymbol.unique (finite : S.Finite) (hψ : IsArtinSymbol L S ψ Φ)
    (hθ : IsArtinSymbol L S θ Φ) : ψ = θ := by
  -- The primes outside `S` split in the field of `ψ / θ`. So `ζ_K ^ (k + 1)` has a simple pole,
  -- where `k + 1` is the order of `ψ / θ`.
  have same {τ 𝔭} (off : 𝔭 ∉ S) (hτ : IsFrobeniusPowAt L τ 𝔭 1) : ψ τ = θ τ :=
    (hψ off hτ).symm.trans (hθ off hτ)
  obtain ⟨r, -, pole⟩ := exists_tendsto_sub_one_mul_prod K L (ψ / θ) (fun _ _ => 1) (by simp)
    (finite.eventually_cofinite_notMem.mono fun 𝔭 off _ τ hτ => by simp [same off hτ])
  obtain ⟨k, index⟩ := Nat.exists_eq_add_one_of_ne_zero (ψ / θ).ker.index_ne_zero_of_finite
  replace pole : Tendsto (fun x : ℝ => (x - 1) * dedekindZeta K x ^ (k + 1)) (𝓝[>] 1) (𝓝 r) :=
    pole.congr' <| eventually_nhdsWithin_of_forall fun x hx => by
      simp [index, dedekindZeta_eq_ofLogDeriv_vonMangoldt K (s := x) hx, weightedVonMangoldt_one]
  -- Multiply by `(x - 1) ^ k`. The limit is a power of the residue of `ζ_K`, which is not zero.
  have factor : ContinuousWithinAt (fun x : ℝ => (x - 1 : ℂ) ^ k) (.Ioi 1) 1 := by fun_prop
  have limit : (1 - 1) ^ k * r = dedekindZeta_residue K ^ (k + 1) :=
    tendsto_nhds_unique (factor.tendsto.mul pole) <| by
      simpa only [mul_pow, pow_succ (_ - 1 : ℂ), mul_assoc]
        using (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).pow (k + 1)
  obtain rfl : k = 0 := by_contra fun ne =>
    dedekindZeta_residue_ne_zero K (by simpa [ne] using limit.symm)
  exact div_eq_one.1 (MonoidHom.ker_eq_top_iff.1 (Subgroup.index_eq_one.1 index))

/-- **A form of the second inequality**, for ideal class characters. Let `ψ` satisfy the reciprocity
law outside `S`, and let `χ` be a character of the ideal class group. If `χ` is trivial on each
prime of degree one with a Frobenius element in the kernel of `ψ`, then `χ` is an Artin symbol of a
power of `ψ` outside `S`. So the number of such `χ` is at most the order of `ψ`. -/
theorem IsReciprocalOutside.exists_isArtinSymbol_pow (law : IsReciprocalOutside L S ψ)
    (classes : (principal K).range ≤ χ.ker)
    (split : ∀ τ 𝔭, (Ideal.absNorm 𝔭.asIdeal).Prime → IsFrobeniusPowAt L τ 𝔭 1 → ψ τ = 1 →
      χ (.single 𝔭 1) = 1) :
    ∃ i : ℕ, IsArtinSymbol L S (ψ ^ i) χ := by
  -- Otherwise the L-functions of the characters `Φ ^ i / χ` are entire.
  classical
  by_contra! none
  have ⟨Φ, symbol, m, hm, subset, hΦ⟩ := law
  have ray (i : ℕ) : IsRayClassChar S (Φ ^ i / χ) := ⟨m, hm, subset, fun a ha => by
    simp [Φ.mem_ker.1 (hΦ ha), χ.mem_ker.1 (classes (AddSubgroup.map_le_range _ _ ha))]⟩
  have nontrivial (i : ℕ) : ¬ supportedOn Sᶜ ≤ (Φ ^ i / χ).ker := fun trivial =>
    none i fun τ 𝔭 j off hτ => .symm <| by
      simpa [symbol off hτ, div_eq_one] using trivial (single_mem_supportedOn off j)
  choose Ξ entire eq using fun i => exists_entire_completed_LSeries (ray i) (nontrivial i)
  -- Their values `c i 𝔭` at a prime form a geometric series, which starts at one if `𝔭` splits.
  let n := ψ.ker.index
  let c (i : ℕ) (𝔭) := divisorChar S (Φ ^ i / χ) (.single 𝔭 1)
  have orthogonality (𝔭) (off : 𝔭 ∉ S) (prime : (Ideal.absNorm 𝔭.asIdeal).Prime) (τ)
      (hτ : IsFrobeniusPowAt L τ 𝔭 1) : ∑ i ∈ range n, c i 𝔭 = if ψ τ = 1 then n else 0 := by
    have value (i) : c i 𝔭 = ψ τ ^ i / χ (.single 𝔭 1) := by
      simp [c, divisorChar_single, off, show Φ (.single 𝔭 1) = _ from symbol off hτ]
    simp +contextual [value, n, ← sum_div, ψ.sum_pow_apply, ite_div, split τ 𝔭 prime hτ]
  -- So `s - 1` times their product has a limit `r ≠ 0` at one. But it is entire and vanishes there.
  obtain ⟨r, ne, pole⟩ := exists_tendsto_sub_one_mul_prod K L ψ c
    (fun i _ => norm_divisorChar_le (ray i) _)
    (law.finite.eventually_cofinite_notMem.mono orthogonality)
  let f (s : ℂ) := (s - 1) * ∏ i ∈ range n, (dedekindGammaFactor K s)⁻¹ * Ξ i s
  have continuous : Continuous f := Differentiable.continuous (𝕜 := ℂ) (by fun_prop)
  have limit : r = f 1 := tendsto_nhds_unique_of_eventuallyEq pole
    (continuous.comp Complex.continuous_ofReal).continuousWithinAt <|
    eventually_nhdsWithin_of_forall fun x hx => by
      simp [f, n, c, eq _ x hx, dedekindGammaFactor_ne_zero_of_re_pos K (s := x) (one_pos.trans hx)]
  simp [f, ne] at limit

end NumberField

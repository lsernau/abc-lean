import Lib.Hermitian.Adele.Away
import Lib.Lie.Norm.Basic
import Lib.Lie.Automorphism.InnerGroup
import Lib.Lie.Padic.NearIdentity
import Lib.Hermitian.Datum.Faithful
import Lib.Hermitian.Adele.StrongApproximation
import Lib.Lie.Padic.Pairs

/-!
# Correspondences of the adelic group that keep a congruence subgroup

This file gives conditions under which a correspondence of an adelic group that keeps a congruence
subgroup is a conjugation. Let `G` be the adjoint group of a hermitian symmetric domain, without
compact rational factor (`IsFaithful`), `𝔤` its Lie algebra with a lattice, and `𝒜` the closure of
the group of automorphisms of `𝔤 ⊗ ℚ` that preserve the connected domain, in the automorphisms of
`𝔤 ⊗ 𝔸_f` (`adelicClosure`). An element `a ∈ 𝒜` has *level* `M` if `a ≡ 1` modulo `M`, and
*denominator* `N` if `N a` and `N a⁻¹` are integral. Let `M > 0` and let `Δ ≤ 𝒜 × 𝒜` be a subgroup
such that, for `(a, b) ∈ Δ`, `a` has level `M` if and only if `b` has.

Let commutators with the elements of denominator `N` detect the prime factor `l` in a level
(`DetectsLevel`), and let each `b` of denominator `N` be the second entry of a pair in `Δ`. By
induction on `j`, `b` has level `l ^ j` once `a` has level `d ^ j M`, for some `d`. If `a` is near
`1` and trivial at `l`, a power of it with exponent prime to `l` reaches that level. The case
`j = 1` gives `b` the level `l`, so that
`b ^ l ^ j` has level `l ^ j` anyway; so `b` is trivial at `l`. Hence near `1` the component of `b`
at `l` is a function of that of `a`. Its differential is an automorphism `u` of `𝔤 ⊗ ℚ_l` with
`b = u a u⁻¹` at `l` (`IsFaithful.exists_semiconj_localPart`). `IsFaithful.exists_semiconj` combines
all primes, if every `b` occurs, every factor `p > 0` is detected, and for one detecting `N` each
`b` of denominator `N` is paired with some `b c`, with `c` of level `M`.
`Lib.Automorphic.Tower.Conjugation` uses both to conjugate Shimura varieties by automorphisms of
`ℂ`.

Reference: a step towards Milne, Canonical models of (mixed) Shimura varieties and automorphic
vector bundles, 1990, II Theorem 4.2, §6; Serre, Lie Algebras and Lie Groups, 1965.
-/

/-- If coprime powers of `g` lie in a subgroup, then so does `g`. -/
theorem Subgroup.mem_of_pow_mem_of_coprime {G : Type*} [Group G] {H : Subgroup G} {g : G} {m k : ℕ}
    (coprime : m.Coprime k) (hm : g ^ m ∈ H) (hk : g ^ k ∈ H) : g ∈ H := by
  -- The two powers generate the same cyclic group as `g`.
  have sup := zpowers_zpow_sup g m k
  simpa [coprime.gcd_eq_one] using sup.ge.trans (sup_le (by simpa) (by simpa))

open Matrix FiniteAdele Padic
open scoped Matrix.Norms.Elementwise

namespace FiniteAdele

variable {n L : ℕ} {a : GL (Fin n) FiniteAdele} (ha : a ∈ congruenceSubgroup _ L)
include ha

open ProfiniteInt Polynomial in
/-- **Powers deepen a congruence.** If `a ≡ 1` modulo `L > 0`, then `a ^ L ^ j ≡ 1` modulo
`L ^ (j + 1)`. -/
theorem pow_pow_mem_congruenceSubgroup [NeZero L] (j : ℕ) :
    a ^ L ^ j ∈ congruenceSubgroup _ (L ^ (j + 1)) := by
  -- Write `a = 1 + L w`. The congruence holds for the polynomial `1 + L X`.
  obtain ⟨v, rfl, congr⟩ := mem_congruenceSubgroup_iff_exists_profinite.1 ha
  obtain ⟨w, v_eq⟩ : ∃ w, v.1 = 1 + L • w := (map_reduce_eq_one_iff L).1 congr
  obtain ⟨f, eq⟩ : (L ^ (j + 1) : ℤ[X]) ∣ (1 + L • X) ^ L ^ j - 1 ^ L ^ j :=
    dvd_sub_pow_of_dvd_sub (by simp) j
  rw [← map_pow, map_ofProfinite_mem_congruenceSubgroup_iff, map_reduce_eq_one_iff]
  exact ⟨aeval w f, by simpa [v_eq, sub_eq_iff_eq_add'] using congr(aeval w $eq)⟩

end FiniteAdele

namespace HermitianDatum

variable {n p M N l : ℕ} [Fact l.Prime] {D : HermitianDatum n}
  {Δ : Subgroup (D.adelicClosure × D.adelicClosure)}

/-! ### Levels -/

variable (D p N) in
/-- The denominator `N > 0` *detects the factor* `p` *of the level*: for each prime `l` and each
`L`, an automorphism `u` of `𝔤 ⊗ ℚ_l` is `1` modulo `L p` if its commutators with all `a ∈ 𝒜`
that have denominator `N` and are `1` away from `l` (`placeAt`) are `1` modulo `L`. For `PGL₂`,
conjugation by `diag (p, p⁻¹)` divides an off-diagonal entry of `u - 1` by `p²`. Iterating this
turns invariance under Hecke correspondences into a bound on the level. -/
def DetectsLevel : Prop :=
  0 < N ∧ ∀ (l : ℕ) [Fact l.Prime], ∀ L : ℕ, ∀ u ∈ D.autGroup ℚ_[l],
    (∀ g, placeAt l g ∈ D.adelicClosure → HasDenominator N (placeAt l g) →
      g⁻¹ * u * g * u⁻¹ ∈ padicCongruenceSubgroup l L) →
    u ∈ padicCongruenceSubgroup l (L * p)

/-- A denominator that detects a factor of the level detects its divisors. -/
theorem DetectsLevel.of_dvd (detects : D.DetectsLevel M N) (dvd : p ∣ M) : D.DetectsLevel p N :=
  ⟨detects.1, fun l _ L u aut stays ↦ (detects.2 l L u aut stays).imp_right
    (·.trans (Padic.norm_natCast_le_of_dvd (mul_dvd_mul_left L dvd)))⟩

/-- Let `N` detect the factor `p`. An automorphism `u` of `𝔤 ⊗ 𝔸_f` is `1` modulo `M p` if its
conjugates by all `a ∈ 𝒜` of denominator `N` are `1` modulo `M`. -/
theorem DetectsLevel.mem_congruenceSubgroup (detects : D.DetectsLevel p N) {u}
    (aut : u ∈ D.autGroup FiniteAdele) (conj : ∀ a : D.adelicClosure, HasDenominator N a.1 →
      a⁻¹ * u * a ∈ FiniteAdele.congruenceSubgroup _ M) :
    u ∈ FiniteAdele.congruenceSubgroup _ (M * p) :=
  mem_congruenceSubgroup_iff_localPart.2 fun l _ ↦ detects.2 l M _ (aut.map _) fun _ mem den ↦ by
    -- The commutator `a⁻¹ u a u⁻¹` is a quotient of the conjugates of `u` by `a` and by `1`.
    have commutator :=
      mul_mem (conj ⟨_, mem⟩ den) (inv_mem (conj 1 (hasDenominator_one detects.1)))
    simpa using mem_congruenceSubgroup_iff_localPart.1 commutator l

/-! ### Correspondences

For `(a, b) ∈ Δ`, the entry `a` has level `M` if and only if `b` has (`level`). In the section on
one prime `l`, the denominator `N` detects the factor `l` of the level (`detects`), and each `b` of
denominator `N` is the second entry of a pair in `Δ` (`onto`). -/

variable (faithful : D.IsFaithful) (pos : 0 < M)
  (level : ∀ p ∈ Δ, p.1 ∈ D.adelicClosure.level M ↔ p.2 ∈ D.adelicClosure.level M)
include pos level

/-- The first entries of the pairs `(a, b) ∈ Δ` with `b` of denominator `N > 0` have a common
denominator. -/
theorem exists_hasDenominator_fst (N_pos : 0 < N) :
    ∃ d > 0, ∀ p ∈ Δ, HasDenominator N p.2.1 → HasDenominator d p.1.1 := by
  -- The coset of `a` modulo the level `M` depends only on that of `b`, so it takes finitely many
  -- values.
  let coset (p : {p ∈ Δ | HasDenominator N p.2.1}) : _ ⧸ D.adelicClosure.level M := p.1.1
  have : Finite (Set.range coset) := Set.finite_of_encard_le_coe <|
    encard_range_le_of_hasDenominator N_pos pos (·.2.2) fun ⟨p, hp, _⟩ ⟨q, hq, _⟩ close ↦
      QuotientGroup.eq.2 ((level (p⁻¹ * q) (mul_mem (inv_mem hp) hq)).2 close)
  -- Take a common denominator of representatives of these cosets.
  obtain ⟨d, d_pos, den⟩ := exists_forall_hasDenominator fun c : Set.range coset ↦ c.1.out.1
  refine ⟨d, d_pos, fun ⟨a, b⟩ pair hb ↦ ?_⟩
  -- The representative of the coset of `a` is `a k` with `k` of level `M`.
  obtain ⟨k, eq⟩ := QuotientGroup.mk_out_eq_mul (D.adelicClosure.level M) a
  have den_mul : HasDenominator d (a * k).1 := eq ▸ den ⟨a, ⟨(a, b), pair, hb⟩, rfl⟩
  simpa using den_mul.mul_right_of_mem (inv_mem k.2)

section Prime

variable (detects : D.DetectsLevel l N) (onto : ∀ b, HasDenominator N b.1 → ∃ a, (a, b) ∈ Δ)
include detects onto

/-- **A correspondence depends at `l` only on the component at `l`.** There is a level `L > 0` such
that a pair `(a, b)` in the group `Δ`, with `a ≡ 1` modulo `L`, has `b_l = 1` if it has `a_l = 1`.
Here `a_l` and `b_l` are the components at the prime `l` (`localPart`). -/
theorem exists_localPart_snd_eq_one : ∃ L > 0, ∀ p ∈ Δ, p.1 ∈ D.adelicClosure.level L →
    localPart l p.1.1 = 1 → localPart l p.2.1 = 1 := by
  -- Conjugation by the pairs `(x, y)` with `y` of denominator `N` costs a factor `d²` of the level
  -- of `a`, and gains a factor `l` in that of `b`.
  have prime : l.Prime := Fact.out
  obtain ⟨d, d_pos, den⟩ := exists_hasDenominator_fst pos level detects.1
  have deep (j : ℕ) : ∀ p ∈ Δ, p.1 ∈ D.adelicClosure.level ((d ^ 2) ^ j * M) →
      p.2 ∈ D.adelicClosure.level (l ^ j) := by
    induction j with
    | zero =>
      exact fun p pair ha ↦
        Subgroup.level_anti (one_dvd M) ((level p pair).1 (by simpa using ha))
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      refine fun p pair ha ↦ detects.mem_congruenceSubgroup
        (adelicClosure_le_autGroup p.2.2) fun y hy ↦ ?_
      -- The pair `(x⁻¹ a x, y⁻¹ b y)` lies in `Δ`, and `x` has denominator `d`.
      obtain ⟨x, mem⟩ := onto y hy
      exact ih _ (mul_mem (mul_mem (inv_mem mem) pair) mem)
        ((den _ mem hy).inv.conj_mem_congruenceSubgroup_of_sq_mul ha)
  -- Write `d² M = l ^ e m` with `m` prime to `l`, and let `a` have level `m`.
  obtain ⟨e, m, not_dvd, eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := d ^ 2 * M) (by positivity) l prime.ne_one
  have : NeZero m := ⟨fun zero ↦ not_dvd (by simp [zero])⟩
  refine ⟨m, NeZero.pos m, fun ⟨a, b⟩ pair ha one ↦ ?_⟩
  -- The power `a ^ m ^ j` has level `m ^ (j + 1)`, hence `(d² M) ^ (j + 1)` as it is `1` at `l`.
  have a_pow (j) : a ^ m ^ j ∈ D.adelicClosure.level ((d ^ 2 * M) ^ (j + 1)) := by
    rw [eq, mul_pow, ← pow_mul]
    refine mem_congruenceSubgroup_pow_mul (pow_pow_mem_congruenceSubgroup ha j) (fun q _ dvd ↦ ?_) _
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Fact.out prime).1 dvd
    simp [one]
  -- So `b ^ m ^ j` has level `l ^ (j + 1)`. As `b` has level `l`, so has `b ^ l ^ j`.
  have m_pow (j) : b ^ m ^ j ∈ D.adelicClosure.level (l ^ (j + 1)) :=
    deep _ _ (pow_mem pair _) (Subgroup.level_anti ⟨M ^ j, by ring⟩ (a_pow j))
  have l_pow (j) : b ^ l ^ j ∈ D.adelicClosure.level (l ^ (j + 1)) :=
    pow_pow_mem_congruenceSubgroup (by simpa using! m_pow 0) j
  -- The exponents are coprime, so `b` itself has all levels `l ^ (j + 1)`.
  have level_b (j) : b ∈ D.adelicClosure.level (l ^ (j + 1)) := Subgroup.mem_of_pow_mem_of_coprime
    ((prime.coprime_iff_not_dvd.2 not_dvd).pow j j) (l_pow j) (m_pow j)
  exact eq_one_of_forall_mem_padicCongruenceSubgroup fun j ↦
    pow_succ' l j ▸ mem_congruenceSubgroup_iff_localPart.1 (level_b j) l

include faithful in
/-- **A correspondence is a conjugation at one prime.** Let `G` have no compact rational factor, let
`𝒜` be the adelic closure of the rational automorphisms of the domain, and `Δ` a group of pairs
`(a, b)` in `𝒜` such that `a ≡ 1`
modulo `M > 0` if and only if `b ≡ 1` modulo `M`. Let commutators with the `b` with `N b` and
`N b⁻¹` integral improve congruences by the prime factor `l` (`DetectsLevel l N`), and let each such
`b` be the second entry of a pair. Then there is an automorphism `u` of `𝔤 ⊗ ℚ_l` with
`u a_l = b_l u` for all `(a, b) ∈ Δ`, where `a_l` is the component of `a` at `l` (`localPart`). -/
theorem IsFaithful.exists_semiconj_localPart :
    ∃ u ∈ D.autGroup ℚ_[l], ∀ p ∈ Δ, u * localPart l p.1.1 = localPart l p.2.1 * u := by
  -- Near `1` the component of `b` at `l` is a function of that of `a`, and `u` is its differential.
  -- Pass to the closure `Γ` of `Δ`: it has the same properties, as the level `M` is closed and
  -- open.
  have clopen : IsClopen (D.adelicClosure.level M : Set D.adelicClosure) :=
    Subgroup.isClopen_level pos
  let Γ := Δ.topologicalClosure
  replace level : ∀ p ∈ Γ, p.1 ∈ D.adelicClosure.level M ↔ p.2 ∈ D.adelicClosure.level M :=
    closure_minimal (fun p ↦ level p) ((Homeomorph.refl _).isClosed_setOfPred_iff
      (clopen.preimage continuous_fst) (clopen.preimage continuous_snd))
  replace onto (b) (den : HasDenominator N b.1) : ∃ a, (a, b) ∈ Γ :=
    (onto b den).imp fun _ ↦ (Δ.le_topologicalClosure ·)
  -- Let `ρ₁`, `ρ₂` give the components at `l` of the two entries. The group `H` of pairs of level
  -- `M` is open and compact.
  let π := (localPart l).comp D.adelicClosure.subtype
  have hπ : Continuous fun a ↦ (π a).1 := continuous_localPart.comp continuous_subtype_val
  have aut (a) : π a ∈ D.autGroup ℚ_[l] := localPart_mem_autGroup a.2
  let ρ₁ := π.comp ((MonoidHom.fst ..).comp Γ.subtype)
  let ρ₂ := π.comp ((MonoidHom.snd ..).comp Γ.subtype)
  have hρ₁ : Continuous fun p ↦ (ρ₁ p).1 := hπ.comp continuous_subtype_val.fst
  have hρ₂ : Continuous fun p ↦ (ρ₂ p).1 := hπ.comp continuous_subtype_val.snd
  let H := ((D.adelicClosure.level M).prod (D.adelicClosure.level M)).subgroupOf Γ
  have isOpen : IsOpen (H : Set Γ) :=
    (clopen.isOpen.prod clopen.isOpen).preimage continuous_subtype_val
  have compact : IsCompact (H : Set Γ) :=
    Δ.isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((isCompact_level pos).prod (isCompact_level pos))
  -- By Borel density the logarithms of the level `M` span `𝔤`. The second entries in `H` fill it.
  have dense (y) : y ∈ (H.map ρ₂).padicLie (D.ad _) := by
    refine Subgroup.padicLie_mono ?_
      ((faithful.isSliceDirection_top base_mem_domain).le_padicLie pos (by simp))
    rintro _ ⟨b, ⟨limit, mem⟩, rfl⟩
    lift b to D.adelicClosure using topologicalClosure_map_le limit
    obtain ⟨a, pair : (a, b) ∈ Γ⟩ :=
      onto b ((hasDenominator_of_mem_congruenceSubgroup mem).of_dvd (one_dvd N) detects.1)
    exact ⟨⟨(a, b), pair⟩, ⟨(level _ pair).2 mem, mem⟩, rfl⟩
  -- Near `1`, a pair that is trivial in the first action is trivial in the second.
  have graph : ∀ᶠ p in nhds 1, ρ₁ p = 1 → ρ₂ p = 1 := by
    obtain ⟨L, L_pos, trivial⟩ := exists_localPart_snd_eq_one pos level detects onto
    have near : ∀ᶠ p : Γ in nhds 1, p.1.1 ∈ D.adelicClosure.level L :=
      continuous_subtype_val.fst.tendsto 1
        (D.adelicClosure.hasBasis_nhds_one_level.mem_of_mem L_pos)
    exact near.mono fun p ↦ trivial _ p.2
  obtain ⟨u, hu, conj : ∀ p, u * ρ₁ p = ρ₂ p * u⟩ :=
    D.exists_mem_autGroup_semiconj D.isKilling hρ₁ hρ₂ (fun p ↦ aut p.1.1) (fun p ↦ aut p.1.2)
      compact isOpen dense graph
  exact ⟨u, hu, fun p hp ↦ conj ⟨p, Δ.le_topologicalClosure hp⟩⟩

end Prime

include faithful in
/-- **A correspondence that preserves a congruence subgroup is the graph of a conjugation.** Let `G`
have no compact rational factor, let `𝒜` be the adelic closure of the rational automorphisms of the
domain, and `Δ` a group of pairs `(a, b)` in `𝒜` in which every `b` occurs, with `a ≡ 1` modulo
`M > 0` if and only if `b ≡ 1` modulo `M`. Let each factor `q > 0` be detected by some `N`: an
automorphism of `𝔤 ⊗ ℚ_l` is `1` modulo `L q` if its commutators with the `b` of denominator `N`
that are `1` away from `l` are `1` modulo `L` (`DetectsLevel q N`). For one `N`
that detects the factor `1` let `Δ` contain, for each `b` of denominator `N`, a pair `(b c, b)` with
`c ≡ 1` modulo `M`. Then there is an automorphism `u ≡ 1` modulo `M` of `𝔤 ⊗ 𝔸_f` with `u a = b u`
for all `(a, b) ∈ Δ`. -/
theorem IsFaithful.exists_semiconj (onto : ∀ b, ∃ a, (a, b) ∈ Δ)
    (detects : ∀ q > 0, ∃ N, D.DetectsLevel q N) (hN : D.DetectsLevel 1 N)
    (small : ∀ b : D.adelicClosure, HasDenominator N b.1 →
      ∃ c ∈ D.adelicClosure.level M, (b * c, b) ∈ Δ) :
    ∃ u ∈ D.adelicCongruenceSubgroup M, ∀ p ∈ Δ, u * p.1.1 = p.2.1 * u := by
  -- At each prime `l` an automorphism `v l` conjugates the first entries to the second. Glue these.
  choose N' hN' using detects
  choose v aut conj using fun (l : ℕ) (_ : Fact l.Prime) ↦
    faithful.exists_semiconj_localPart pos level (hN' l (NeZero.pos l)) fun b _ ↦ onto b
  -- For a pair `(b c, b)` the commutator of `b` and `v` is `c`, of level `M`. So `v` has level `M`.
  have level_v (l) (prime : Fact l.Prime) : v l prime ∈ padicCongruenceSubgroup l M := by
    rw [← inv_mem_iff, ← mul_one M]
    refine hN.2 l M _ (inv_mem (aut l prime)) fun g mem den ↦ ?_
    obtain ⟨c, hc, pair⟩ := small ⟨_, mem⟩ den
    have intertwines : v l prime * (g * localPart l c.1) = g * v l prime := by
      simpa using conj l prime _ pair
    have commutator : g⁻¹ * (v l prime)⁻¹ * g * v l prime = localPart l c.1 := by
      simp [mul_assoc, ← intertwines]
    rw [inv_inv, commutator]
    exact mem_congruenceSubgroup_iff_localPart.1 hc l
  -- The components are integral, so they come from an adelic matrix.
  obtain ⟨u, eq⟩ : ∃ u, ∀ l [prime : Fact l.Prime], localPart l u = v l prime :=
    ⟨ofLocalParts ⟨fun l ↦ v l _, .of_forall fun l ↦ level_v l _⟩, localPart_ofLocalParts⟩
  refine ⟨u, ⟨mem_autGroup_of_forall_localPart ?_, mem_congruenceSubgroup_iff_localPart.2 ?_⟩,
    fun p hp ↦ ext_localPart fun l prime ↦ by rw [map_mul, map_mul, eq, conj l prime p hp]⟩
  · simpa only [eq] using aut
  · simpa only [eq] using level_v

end HermitianDatum

import New.Period.GaloisImage.AdjointCover
import New.Period.GaloisImage.CompatibleSystem

/-!
# Regular Frobenius elements at small primes

This file gives the step Large orbits a small prime at which to reduce the point. It is an effective
variant of Serre's theorem on Frobenius tori, in which Frobenius is regular; that it generates a
torus of maximal rank is not proved. Let `𝔤` be the Lie algebra, quasi-split at every prime, of an
adjoint Shimura datum `D` with a lattice, and `T` a canonical tower of models with bounded data
(`IsBoundedQuasiSplit`). Galois acts on level structures at a point `y` by automorphisms `u` of
`𝔤 ⊗ ℤ̂` (*markings*), whose `l`-adic logarithms span the Galois Lie algebra `g_l`. *Small* means
polynomial in the degree and height of `y` (see below). Main result (`exists_isRegularFrobenius`,
used in `HodgeTate` and `Denominator`): `y` reduces at a small prime `p` with a Frobenius `u` such
that, for all `l ≠ p`, `log u` is regular semisimple in `g_l` and lies in the image of one rational
torus of small denominator. For an elliptic curve without complex multiplication, `p` is an ordinary
prime. The proof has three steps.
1. The degree of the minimal polynomial is largest on a coset of an open subgroup, which contains a
   power of some Frobenius (`SplitPrimes.FrobeniusDensity`). For `l = 2` this makes `p` small.
2. Each other `l` plays the part of `2` in a tower of deeper level, and the degree for `log u` is
   the same at all `l ≠ p` (`CompatibleSystem`). So `2` serves for all `l`.
3. Modulo `p` the point is isogenous to one that a rational torus of small denominator fixes
   (`ToralLift.Main`). This torus contains `log u`.

Reference: Serre's Frobenius tori: Pink, l-adic algebraic monodromy groups, cocharacters, and the
Mumford-Tate conjecture, 1998, Thm 3.7, Cor 3.8 (§3 uses only a strictly compatible system,
crystalline at almost all places); compatibility: Patrikis, Compatibility of canonical l-adic local
systems on Shimura varieties II, 2025, Thm 1.1, Cor 1.2.
-/

open Matrix IntermediateField Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

/-! ### Regular elements

Markings lie in the group `T.K`. The logarithm of `u` at `l` is `T.log l u ∈ 𝔤 ⊗ ℚ_l`, and a place
`w` over `l` reads it in `𝔤_ℂ` as `T.logAt w u`, in the complex span `T.galoisLieAlgebraAt w y` of
`g_l`. An element of this span is regular (`IsRegularIn`) if it is semisimple and its minimal
polynomial has the largest degree. `IsRegularFrobenius` says that this holds for `log u` at all
places off `p`, inside one rational torus.

Bounds are terms of fast-growing sequences (`GrowthScale`): `σ s` bounds the data of the tower
(`IsBoundedQuasiSplit`), and `τ s` the degree and height of `y`. A polynomial loss raises the
*index* `s` by a constant. On the scale `τ = σ.polySameDim d` of polynomials in a bound `d` for the
degree and height, *small*, that is at most `τ (s + c)`, means polynomial in `d` with an exponent
that depends on the tower. The numerals `c` only count the steps of the proofs and are
not sharp. The word *level* is kept for congruences: `T.K.level N` holds the markings that are `1`
modulo `N`. -/

namespace CongruenceTower

open Size
open scoped Norms.Elementwise

variable {T : D.CongruenceTower} {σ τ : GrowthScale} {s p l : ℕ} [Fact p.Prime] [Fact l.Prime]
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {v : PadicPlace p} {u : T.K} {I : Finset ℕ}

/-- Let `L` be a toral lift of `y` at the prime `p`. The point `y` reduces at some place over `p`
to a point over `𝔽_p` on whose level structures Frobenius acts as `u`, and at all `l ≠ p` the
element `log u` is regular (`IsRegularIn`) and lies in the torus of `L`. The model, which the
structure does not mention, is an elliptic curve without complex multiplication, an ordinary prime
`p` and the canonical lift `L` of the reduction. -/
structure ToralLift.IsRegularFrobenius (L : T.ToralLift y) (u : T.K) : Prop where
  /-- `y` lifts a point over `𝔽_p` whose Frobenius is `u` away from `p`. -/
  exists_hasReductionAt : ∃ v : PadicPlace L.p, T.HasReductionAt v y u
  isRegularIn : ∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), l ≠ L.p →
    D.IsRegularIn (T.galoisLieAlgebraAt w y) (T.logAt w u)
  logAt_mem : ∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), l ≠ L.p → T.logAt w u ∈ L.torusAt w

/-- **A coset of largest degree.** Let `y` be defined over `k`, so that `Aut(ℂ/k)` acts by
markings (`markingHom`), and let `l ^ 2` divide the level (`deep`). Then `Aut(ℂ/k)` has an open
normal subgroup `H`, which contains the kernel of the `l`-adic representation, with `[Aut(ℂ/k) : H]`
bounded in terms of `l` and `n`, and a coset `g H` such that each `φ` with a power in `g H` has a
logarithm whose minimal polynomial has the largest degree in `g_l`. The level makes a marking a
polynomial in its logarithm, so that the two have minimal polynomials of one degree. -/
theorem IsSmall.exists_coset_isMaxOn (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y)
    (deep : l ^ 2 ∣ T.M) :
    ∃ H ≥ ((T.padic l).comp hy.markingHom).ker, H.Normal ∧ IsOpen (H : Set Gal(ℂ/k)) ∧
      H.index ≤ l ^ (n + 1) ^ (2 * n ^ 2) ∧ ∃ g, ∀ φ (f : ℕ), g⁻¹ * φ ^ f ∈ H →
        IsMaxOn (minpolyDegree ∘ D.ad ℚ_[l]) (T.galoisLieAlgebra l y)
          (T.log l (hy.markingHom φ)) := by
  -- Let `μ` be the Galois action at `l`. On an open coset `g H` it has at least the largest
  -- degree in `g_l`, that of `a`.
  obtain ⟨a, ha, largest⟩ := D.exists_isMaxOn_minpolyDegree (T.galoisLieAlgebra l y)
  let μ := (T.padic l).comp hy.markingHom
  have lie : T.galoisLieAlgebra l y ≤ μ.range.padicLie (D.ad ℚ_[l]) :=
    hy.galoisLieAlgebra_eq_span.trans_le <|
      span_le.2 (Set.range_subset_iff.2 fun φ ↦ μ.range.mem_padicLie ⟨φ, rfl⟩ (hasPadicLog _))
  have integral φ : ∀ i j, ‖μ φ i j‖ ≤ 1 :=
    (matrixNorm_padicAbs_le_iff zero_le_one).1 (isBoundedWithInverse_padic l _).le
  obtain ⟨H, ker_le, normal, isOpen, index_le, g,
      large : ∀ φ, g⁻¹ * φ ∈ H → (D.ad ℚ_[l] a).minpolyDegree ≤ (μ φ).1.minpolyDegree⟩ :=
    μ.exists_coset_forall_le_minpolyDegree
      (FiniteAdele.continuous_localPart.comp (hT.continuous_markingHom hy)) integral (lie ha)
  refine ⟨H, ker_le, normal, isOpen, by simpa using index_le, g, fun φ f mem b hb ↦ ?_⟩
  -- The marking `u` of `φ` is `1` modulo `l ^ 2`, so it is a polynomial in its logarithm.
  set u := hy.markingHom φ
  have level : u ∈ T.K.level (l ^ 2) := Subgroup.level_anti deep u.2.2
  have polynomial : (μ φ).1 ∈ Algebra.adjoin ℚ_[l] {D.ad ℚ_[l] (T.log l u)} :=
    (hasPadicLog u).self_mem_adjoin (norm_padic_sub_one_lt level)
  calc (D.ad ℚ_[l] b).minpolyDegree ≤ (D.ad ℚ_[l] a).minpolyDegree := largest hb
    _ ≤ ((μ φ).1 ^ f).minpolyDegree := by simpa using large _ mem
    _ ≤ (D.ad ℚ_[l] (T.log l u)).minpolyDegree :=
        minpolyDegree_le_of_mem_adjoin (pow_mem polynomial f)

variable (hT : T.IsBoundedQuasiSplit σ τ s) (hy : T.DegreeHeightLE k y (τ s))
include hT hy

/-- **A Frobenius of largest degree at one prime `l`.** Let `σ s` bound the level and equations of
the quasi-split tower (`hT`) and `τ s` the degree and height of `y` (`hy`). Let the prime `l` be at
most each term of `σ`, as `l = 2` is. Outside any set `I` of at most `τ s` numbers there is a prime
`p ≤ τ (s + 10 ^ 10)` at which `y` reduces to an `𝔽_p`-point with a Frobenius `u` such that the
minimal polynomial of `ad (log u)` has the largest degree among those of the `ad a`, `a ∈ g_l`. The
offset `10 ^ 10` counts steps of the scale (`GrowthScale`) and is not sharp. -/
theorem exists_hasReductionAt_isMaxOn (le : ∀ t, l ≤ σ t) (few : I.card ≤ τ s) :
    ∃ p ≤ τ (s + 10 ^ 10), p ∉ I ∧ ∃ (_ : Fact p.Prime) (v : PadicPlace p) (u : T.K),
      T.HasReductionAt v y u ∧
        IsMaxOn (minpolyDegree ∘ D.ad ℚ_[l]) (T.galoisLieAlgebra l y) (T.log l u) := by
  -- The point is defined over `K = ℚ(S)` and reduces where `S` lies in `ℤ_p`, for a set `S` that is
  -- small at the index `r`. The density theorem raises the index by `20`; the `10 ^ 10` is a crude
  -- allowance for both.
  let r := s + 10 ^ 9 + 11
  obtain ⟨S, card_le : S.card ≤ τ.dim r, size : (S : Set ℂ) ⊆ smallPolyRoots (τ r) ∅,
    defined : T.IsDefinedOver (adjoin ℚ S) y, reduces⟩ := hT.exists_forall_hasReductionAt hy
  let K : IntermediateField ℚ ℂ := adjoin ℚ S
  -- The level is a multiple of a large factorial, so of `l ^ 2`.
  obtain ⟨t, -, -, -, factorial : (σ (t + 15000)).factorial ∣ T.M⟩ := hT.exists_factorial_dvd
  have deep : l ^ 2 ∣ T.M := (Nat.dvd_factorial (NeZero.pos _) (by small [le t])).trans factorial
  -- Take a coset `g H` of largest degree in `Aut(ℂ/K)`. The index of `H` is small, and `H` contains
  -- the kernel of the `l`-adic representation, so inertia outside a small mass.
  obtain ⟨H : Subgroup Gal(ℂ/K), ker_le, normal, isOpen,
      index_le : H.index ≤ l ^ (n + 1) ^ (2 * n ^ 2), g,
      largest : ∀ φ (f : ℕ), g⁻¹ * φ ^ f ∈ H → IsMaxOn _ _ (T.log l (defined.markingHom φ))⟩ :=
    hT.exists_coset_isMaxOn defined deep
  have index_small : H.index ≤ τ r := by
    grw [index_le, le s]
    small [hT.size_le s, hT.sizeLE_dim.dim_le, hT.dimAbsorbs_two_pow]
  have inertia : OutsideFewPlaces (τ r) (·.v.ring.inertia Gal(ℂ/K) ≤ H) :=
    ((outsideFewPlaces_unramified hT hy defined le).trans_le (mod_cast τ.mono (by omega))).mono
      fun _ contains ↦ contains.trans ker_le
  -- By a weak form of Frobenius's density theorem, at some place `w` over a small prime outside `I`
  -- a power of a Frobenius element `φ` lies in the coset.
  obtain ⟨w, w_le : w.l ≤ τ (r + 20), off : w.l ∉ I, padic : ∀ a ∈ S, a ∈ w.v.padicInt, φ, f,
      frobenius : w.v.IsFrobeniusPow 1 φ.toRingEquiv, mem : g⁻¹ * φ ^ f ∈ H⟩ :=
    PadicPlace.exists_isFrobenius_pow_mem_coset isOpen index_small inertia rfl card_le size g
      (few.trans (τ.mono (by omega)))
  -- Its marking is the Frobenius of the reduction.
  exact ⟨w.l, w_le.trans (τ.mono (by omega)), off, w.prime, w.v, defined.markingHom φ,
    reduces padic frobenius (defined.marking_markingHom φ), largest φ f mem⟩

omit hT hy in
/-- Let the tower be small (`IsSmall`: `𝔤` quasi-split at all primes, data of bounded size) and `y`
defined over a number field. At all large indices `t` the standing hypotheses hold with `τ = σ`.
This serves where sizes do not matter. -/
theorem IsSmall.eventually_isBoundedQuasiSplit (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y) :
    ∀ᶠ t in .atTop, T.IsBoundedQuasiSplit σ σ t ∧ T.DegreeHeightLE k y (σ t) := by
  filter_upwards [Filter.eventually_ge_atTop s, hy.eventually_degreeHeightLE_size σ] with t le small
  exact ⟨⟨hT.mono le, rfl⟩, small⟩

omit hT hy in
/-- **Independence of `l`.** The degree of Frobenius can be tested at `2`. Let the tower be small
and `y` defined over a number field. Let `y` reduce at the place `v` over `p` to an `𝔽_p`-point with
Frobenius `u`. If the minimal polynomial of `ad (log u)` at `2` has the largest degree among all
`ad b` with `b ∈ g_2`, then the same holds at every prime `l ≠ p`. -/
theorem HasReductionAt.isMaxOn_minpolyDegree_of_two (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y)
    (reduces : T.HasReductionAt v y u)
    (at_two : IsMaxOn (minpolyDegree ∘ D.ad ℚ_[2]) (T.galoisLieAlgebra 2 y) (T.log 2 u))
    (ne : l ≠ p) :
    IsMaxOn (minpolyDegree ∘ D.ad ℚ_[l]) (T.galoisLieAlgebra l y) (T.log l u) := by
  -- Pass to a tower `T'` whose scale starts above `l`. There some Frobenius element `u₁`, at a
  -- prime `p₁ ≠ l`, has the largest degree at `l`.
  obtain ⟨ρ, T', _, le : ∀ i, l ≤ ρ i, -, hT'⟩ := hT.exists_dvd_level (NeZero.pos l)
  obtain ⟨k', -, hy', same⟩ := hy.exists_of_congruenceTower T'
  obtain ⟨t, bounded, small⟩ := (hT'.eventually_isBoundedQuasiSplit hy').exists
  obtain ⟨p₁, -, off, _, v₁, u₁, reduces₁, largest⟩ :=
    exists_hasReductionAt_isMaxOn bounded small le (I := {l}) (ρ.one_le t)
  -- The degrees of `log u` and `log u₁` do not depend on the prime.
  intro b hb
  calc (D.ad ℚ_[l] b).minpolyDegree
    _ ≤ (D.ad ℚ_[l] (T'.log l u₁)).minpolyDegree := largest ((same l).ge hb)
    _ ≤ (D.ad ℚ_[2] (T'.log 2 u₁)).minpolyDegree :=
        reduces₁.minpolyDegree_log_le (Finset.notMem_singleton.1 off).symm reduces₁.ne
    _ ≤ (D.ad ℚ_[2] (T.log 2 u)).minpolyDegree :=
        at_two ((same 2).le (log_mem_galoisLieAlgebra reduces₁.mem_galoisImage))
    _ ≤ (D.ad ℚ_[l] (T.log l u)).minpolyDegree := reduces.minpolyDegree_log_le reduces.ne ne

/-- **Regular Frobenius elements at small primes**, an effective variant of Serre's theorem on
Frobenius tori, with regularity in place of maximal rank. Let `𝔤` be quasi-split at every prime, let
`σ s` bound the data of the canonical tower (`IsBoundedQuasiSplit`) and `τ s` the degree and height
of `y`, and let `I` be a set of at most `τ s` primes. At some prime `p` outside `I` the point
reduces with a Frobenius `u` such that, for all `l ≠ p`, `log u` is a regular element of `g_l` in
the torus of one lift `L` (`IsRegularFrobenius`). The size of `L`, which bounds `p` and the
denominator of the torus, is at most `τ (s + 10 ^ 10 + 2500)`, a polynomial in `d` on the scale
`τ = σ.polySameDim d`; the numerals count the steps for `p` and `L`. -/
theorem exists_isRegularFrobenius (few : I.card ≤ τ s) :
    ∃ (L : T.ToralLift y) (u : T.K),
      L.IsRegularFrobenius u ∧ L.p ∉ I ∧ L.size ≤ τ (s + 10 ^ 10 + 2500) := by
  -- Take a Frobenius element of largest degree at `2`, hence at all `l ≠ p`, and a small lift whose
  -- torus contains its logarithm.
  obtain ⟨p, p_le, off, prime, v, u, reduces : T.HasReductionAt v y u,
      at_two : IsMaxOn (minpolyDegree ∘ D.ad ℚ_[2]) (T.galoisLieAlgebra 2 y) (T.log 2 u)⟩ :=
    exists_hasReductionAt_isMaxOn hT hy σ.two_le few
  obtain ⟨L, size_le, rfl, log_mem⟩ := reduces.exists_logAt_mem_torusAt (hT.mono le_self_add) p_le
  refine ⟨L, u, ⟨⟨v, reduces⟩, fun l _ w ne ↦ ?_, log_mem⟩, off, size_le⟩
  exact {
    mem := logAt_mem_galoisLieAlgebraAt reduces.mem_galoisImage
    isMaxOn := LieLattice.isMaxOn_minpolyDegree_span w.ofPadic
      (reduces.isMaxOn_minpolyDegree_of_two hT.toIsSmall hy.toIsDefinedOver at_two ne)
    isSemisimple := L.isSemisimple _ (log_mem l w ne) }

/-- **Regular elements with one small denominator.** Let `σ s` bound the data of the quasi-split
tower (`hT`) and `τ s` the degree and height of `y` (`hy`). There is a positive
`q ≤ τ (s + 3 * 10 ^ 12)` such that at every place `w` over every prime `l` the Galois Lie algebra
has a regular element `X` (`IsRegularIn`) with this property: if `ad ν` is a polynomial in `ad X`
and diagonalisable with integer eigenvalues (`cocharacters`), the coordinates of `q ν` have absolute
value at most `1` at `w`. The folder `Denominator` bounds other denominators through `q`. The offset
is not sharp. -/
theorem exists_forall_isRegularIn : ∃ q ∈ Set.Icc 1 (τ (s + 3 * 10 ^ 12)),
    ∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), ∃ X, D.IsRegularIn (T.galoisLieAlgebraAt w y) X ∧
      ∀ ν ∈ D.cocharacters (D.polynomialsIn (D.ad ℂ X)), w.abs.supNorm ν ≤ (w.abs q)⁻¹ := by
  -- Of two regular Frobenius elements at different primes, one lies at a prime other than `l`.
  obtain ⟨L, u, first, -, size_le⟩ := exists_isRegularFrobenius hT hy (I := ∅) (by simp)
  obtain ⟨L', u', second, off, size_le'⟩ :=
    exists_isRegularFrobenius hT hy (I := {L.p}) (τ.one_le s)
  let q := L.size * L'.size
  have pos : 0 < q := mul_pos L.size_pos L'.size_pos
  have q_le : q ≤ τ (s + 3 * 10 ^ 12) := by
    norm_num only [q]
    small
  refine ⟨q, ⟨pos, q_le⟩, fun l _ w ↦ ?_⟩
  -- Take the one off `l`. Its size divides `q`.
  obtain ⟨L, u, frobenius, ne, dvd⟩ : ∃ (L : T.ToralLift y) (u : _),
      L.IsRegularFrobenius u ∧ l ≠ L.p ∧ L.size ∣ q := by
    obtain rfl | ne := eq_or_ne l L.p
    · exact ⟨L', u', second, (Finset.notMem_singleton.1 off).symm, dvd_mul_left ..⟩
    · exact ⟨L, u, first, ne, dvd_mul_right ..⟩
  exact ⟨_, frobenius.isRegularIn l w ne, fun ν hν ↦
    (L.supNorm_le_of_mem_torusAt (frobenius.logAt_mem l w ne) ν hν).trans
      (w.inv_abs_le_of_dvd dvd pos)⟩

omit hT hy in
/-- Regular Frobenius elements exist at arbitrarily large primes, without bounds. Let the tower be
small (`IsSmall`: `𝔤` quasi-split at all primes, data of bounded size), and let `y` be defined over
a number field. For each `B` there is a regular Frobenius element at a prime `p > B`. -/
theorem IsSmall.exists_lt_isRegularFrobenius (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y)
    (B : ℕ) :
    ∃ (L : T.ToralLift y) (u : T.K),
      L.IsRegularFrobenius u ∧ B < L.p := by
  -- At some index `t` the point is small and the numbers up to `B` are few.
  obtain ⟨t, ⟨bounded, small⟩, few⟩ :=
    ((hT.eventually_isBoundedQuasiSplit hy).and (σ.eventually_le (Finset.Iic B).card)).exists
  obtain ⟨L, u, regular, off : L.p ∉ Finset.Iic B, -⟩ :=
    exists_isRegularFrobenius bounded small (mod_cast few)
  exact ⟨L, u, regular, by simpa using off⟩

end CongruenceTower

end HermitianDatum

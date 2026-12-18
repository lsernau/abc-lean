import Lib.Cartier.Limit

/-!
# Internal rings and functions with bounded poles

This file defines rings of regular functions in the ultraproduct of the reductions `R`, modulo
almost all primes `p`, of a function field `Ω / k`; `K` and `L` are subfields of `Ω`. Elements of
the ultraproduct are called internal functions. For `S ⊆ Ω`, the internal ring `R.internalRing S`
consists of the classes of the polynomials of degree `O(p)` in finitely many members of `S`. Their
`Ω`-linear combinations are the functions with bounded poles on `S` (`R.boundedPoleRing S`).

By the chain rule, derivations preserve bounded poles (`extend_mem_boundedPoleRing`). The Cartier
operator divides degrees by `p`, so it maps the products of a fixed member of an internal ring with
almost all multipliers (`R.multipliers`, polynomials that absorb given denominators) into one space
of finite dimension over the ultraproduct of the constants (`exists_fg_eventually_cartier_mem`). In
such a space, linear conditions that each hold for almost all multipliers hold together for almost
all. The later files of this folder, `Lib.Cartier.Generation` and `Lib.Cartier.WeakPositivity` work
in these rings.

Reference: for internal rings compare van den Dries, Schmidt, Bounds in the theory of polynomial
rings over fields. A nonstandard approach, 1984; Schoutens, The Use of Ultraproducts in Commutative
Algebra, 2010, ch. 4.
-/

open Filter FunctionField Set Submodule Ultrafilter.Ultraproduct

/-- **In finite dimension, linear conditions that hold eventually hold eventually all at once.** Let
the vectors `v γ` lie eventually in a space of finite dimension. Then eventually `v γ` lies in all
subspaces that eventually contain these vectors. -/
theorem Submodule.FG.eventually_forall_mem {F M Γ : Type} [Field F] [AddCommGroup M] [Module F M]
    {U : Submodule F M} (fg : U.FG) {𝓕 : Filter Γ} {v : Γ → M} (mem : ∀ᶠ γ in 𝓕, v γ ∈ U) :
    ∀ᶠ γ in 𝓕, ∀ G : Submodule F M, (∀ᶠ γ' in 𝓕, v γ' ∈ G) → v γ ∈ G := by
  -- Inside `U` the intersection of these subspaces is that of a finite set `T` of them.
  have := Module.Finite.iff_fg.2 fg
  let part (G : {G : Submodule F M // ∀ᶠ γ in 𝓕, v γ ∈ G}) : Submodule F U := G.1.comap U.subtype
  obtain ⟨T, least : ∀ G, T.inf part ≤ part G⟩ := Finset.exists_inf_le part
  -- Eventually `v γ` lies in `U` and in the members of `T`.
  filter_upwards [mem, T.eventually_all.2 fun G _ ↦ G.2] with γ hU all G hG
  have inside : ⟨v γ, hU⟩ ∈ T.inf part := mem_finsetInf.2 all
  exact least ⟨G, hG⟩ inside

/-- If each member of `S` lies in the sets `S' i` eventually along a filter, then each polynomial in
`S` is eventually a polynomial in `S' i`. -/
theorem Algebra.eventually_mem_adjoin {k L ι : Type} [CommRing k] [CommRing L] [Algebra k L]
    {𝓕 : Filter ι} {S : Set L} {S' : ι → Set L} (h : ∀ b ∈ S, ∀ᶠ i in 𝓕, b ∈ S' i) {a : L}
    (ha : a ∈ adjoin k S) : ∀ᶠ i in 𝓕, a ∈ adjoin k (S' i) := by
  induction ha using adjoin_induction with
  | mem b hb => exact (h b hb).mono fun _ mem ↦ subset_adjoin mem
  | algebraMap => simp
  | add _ _ _ _ ha hb => filter_upwards [ha, hb] with _ using add_mem
  | mul _ _ _ _ ha hb => filter_upwards [ha, hb] with _ using mul_mem

namespace Cartier.Reduction

variable {k K L Ω : Type} [Field k] [Field K] [CommRing L] [Field Ω] [Algebra k Ω]
    [Algebra K Ω] [Algebra L Ω] (R : Reduction k Ω)

/-! ### Powers -/

/-- The Frobenius map from `L` to the ultraproduct: `a` goes to the class of the `p`-th powers of
its reductions. The comments write `a^p` for it. -/
noncomputable abbrev frob : L →+* R.Ultraproduct := Cartier.frob (algebraMap L _)

/-- The power with an exponent that depends on `p`: `a` goes to the class in the ultraproduct of the
`n p`-th powers of its reductions. -/
noncomputable def pow (n : Nat.Primes → ℕ) : L →* R.Ultraproduct where
  toFun a := primeUltrafilter.classOf fun p ↦ R.red p (algebraMap L Ω a) ^ n p
  map_one' := (classOf_eq_iff (b := 1)).2 (R.hom.map_one.mono (by simp +contextual))
  map_mul' a b :=
    classOf_eq_iff.2 ((R.hom.map_mul _ _).mono fun p eq ↦ by rw [map_mul, eq, mul_pow]; rfl)

theorem pow_apply (n : Nat.Primes → ℕ) (a : L) :
    R.pow n a = primeUltrafilter.classOf fun p ↦ R.red p (algebraMap L Ω a) ^ n p := rfl

theorem frob_eq_pow (a : L) : R.frob a = R.pow (fun p ↦ p) a := rfl

/-- If `r ≤ n p` for almost all `p`, then `a^n = a^r a^(n - r)`. -/
theorem pow_eq_pow_smul_pow (a : L) {n : Nat.Primes → ℕ} {r : ℕ}
    (le : ∀ᶠ p in primeUltrafilter, r ≤ n p) :
    R.pow n a = a ^ r • R.pow (n · - r) a := by
  rw [pow_apply, pow_apply, smul_classOf, classOf_eq_iff]
  filter_upwards [R.hom.map_pow (algebraMap L Ω a) r, le] with p eq le
  rw [map_pow, eq, pow_mul_pow_sub _ le]

/-- In the ultraproduct, `a^p = a a^(p - 1)`. -/
theorem frob_eq_smul_pow (a : L) : R.frob a = a • R.pow (· - 1) a := by
  rw [frob_eq_pow, R.pow_eq_pow_smul_pow a (.of_forall fun p ↦ p.2.one_le), pow_one]

/-- Derivations vanish on `p`-th powers. -/
@[simp] theorem extend_frob [Algebra k K] [IsScalarTower k K Ω] (δ : Derivation K Ω Ω) (a : L) :
    R.extend δ (R.frob a) = 0 := by
  rw [frob_eq_pow, pow_apply, extend_classOf]
  simp [Derivation.leibniz_pow, ← Pi.zero_def]

variable {R} in
/-- The `p`-th power of an element of `K` is the same whether it is formed in `K` or in `L`. -/
theorem frob_algebraMap [Algebra K L] [IsScalarTower K L Ω] (a : K) :
    R.frob (algebraMap K L a) = R.frob a :=
  congrArg (R.frob (L := Ω)) (IsScalarTower.algebraMap_apply K L Ω a).symm

/-! ### Regular functions and bounded poles -/

variable {R} {S S' : Set Ω} {x : R.Ultraproduct} {y : ∀ p, R.Λ p}

/-- If `y p` is a combination of the `g i p` with coefficients in `V p`, for almost all `p`, then
the class of `y` is a combination of the classes of the `g i`. -/
theorem exists_classOf_eq_sum {ι : Type} [Fintype ι] {V : ∀ p, Submodule (R.κ p) (R.Λ p)}
    {g : ι → ∀ p, R.Λ p}
    (hy : ∀ᶠ p in primeUltrafilter, y p ∈ V p * span (R.κ p) (range (g · p))) :
    ∃ r : ι → ∀ p, R.Λ p, (∀ i p, r i p ∈ V p) ∧ primeUltrafilter.classOf y =
      ∑ i, primeUltrafilter.classOf (g i) * primeUltrafilter.classOf (r i) := by
  obtain ⟨r, hr⟩ := skolem.1 (hy.mono fun p ↦ exists_sum_eq_of_mem_mul_span_range)
  refine ⟨fun i p ↦ r p i, fun i p ↦ (r p i).2, ?_⟩
  simpa [← map_mul, ← map_sum, classOf_eq_iff, eq_comm, mul_comm] using hr

variable (R S) in
/-- The internal ring `S°` of a set `S` of functions: the classes in the ultraproduct of the
polynomials of degree `O(p)` in the reductions of finitely many members of `S`. These are the
internal functions that count as regular where `S` is. For example, `a^p` lies in it for `a ∈ S`. -/
def internalRing : Subalgebra R.InternalConstants R.Ultraproduct where
  carrier := {x | ∃ y, primeUltrafilter.classOf y = x ∧ ∃ T ⊆ S, T.Finite ∧ ∃ N : ℕ,
    ∀ᶠ p : Nat.Primes in primeUltrafilter,
      y p ∈ affineForms (R.κ p) (R.red p '' T) ^ (N * p)}
  add_mem' := by
    rintro _ _ ⟨y, rfl, T, hT, finite, N, hy⟩ ⟨y', rfl, T', hT', finite', N', hy'⟩
    refine ⟨_, map_add .., _, union_subset hT hT', finite.union finite', N + N', ?_⟩
    filter_upwards [hy, hy'] with p hy hy'
    exact add_mem (affineForms_pow_mono (by grind) (by grind) hy)
      (affineForms_pow_mono (by grind) (by grind) hy')
  mul_mem' := by
    rintro _ _ ⟨y, rfl, T, hT, finite, N, hy⟩ ⟨y', rfl, T', hT', finite', N', hy'⟩
    refine ⟨_, map_mul .., _, union_subset hT hT', finite.union finite', N + N', ?_⟩
    filter_upwards [hy, hy'] with p hy hy'
    exact mul_mem_affineForms_pow (affineForms_pow_mono (by grind) le_rfl hy)
      (affineForms_pow_mono (by grind) le_rfl hy') (add_mul ..).ge
  algebraMap_mem' a := by
    obtain ⟨t, rfl⟩ := classOf_surjective _ a
    exact ⟨_, rfl, ∅, empty_subset S, finite_empty, 0, .of_forall (by simp)⟩

variable (R K) in
/-- The internal ring `K°` of a subfield `K` of `Ω`: the polynomials of degree `O(p)` in members of
`K`. -/
abbrev internalRingOf : Subalgebra R.InternalConstants R.Ultraproduct :=
  R.internalRing (range (algebraMap K Ω))

variable (R) in
/-- The span `W S°` of a subset `W` of `Ω` over the internal ring of `S`. It consists of the
polynomials of degree `O(p)` in `S` with coefficients in `W`. -/
noncomputable abbrev internalSpan (W S : Set Ω) : Submodule (R.internalRing S) R.Ultraproduct :=
  span _ (algebraMap Ω R.Ultraproduct '' W)

/-- For `a ∈ W` and `x ∈ S°` the product `a x` lies in `W S°`. -/
theorem smul_mem_internalSpan {W : Set Ω} {a : Ω} (ha : a ∈ W) (hx : x ∈ R.internalRing S) :
    a • x ∈ R.internalSpan W S := by
  rw [Algebra.smul_def, mul_comm]
  exact smul_mem _ (⟨x, hx⟩ : R.internalRing S) (subset_span ⟨a, ha, rfl⟩)

/-- A member of the internal ring of `S` lies in that of `S ∩ T`, for all large finite sets `T`. -/
theorem eventually_mem_internalRing_inter (hx : x ∈ R.internalRing S) :
    ∀ᶠ T : Finset Ω in atTop, x ∈ R.internalRing (S ∩ T) := by
  obtain ⟨y, rfl, U, subset, finite, hy⟩ := hx
  filter_upwards [finite.eventually_all.2 fun a _ ↦ eventually_finset_mem_atTop a] with T holds
  exact ⟨y, rfl, U, subset_inter subset holds, finite, hy⟩

/-- The powers of a member of `S` with exponents at most `p` lie in the internal ring of `S`. -/
theorem pow_mem_internalRing {a : L} (ha : algebraMap L Ω a ∈ S) {n : Nat.Primes → ℕ}
    (le : ∀ p, n p ≤ p) : R.pow n a ∈ R.internalRing S :=
  ⟨_, rfl, {algebraMap L Ω a}, by simpa, finite_singleton _, 1, .of_forall fun p ↦
    affineForms_pow_mono subset_rfl (by simp [le]) (pow_mem_affineForms_pow (by simp) (n p))⟩

/-- The `p`-th power of a member of `S` lies in the internal ring of `S`. -/
theorem frob_mem_internalRing {a : L} (ha : algebraMap L Ω a ∈ S) : R.frob a ∈ R.internalRing S :=
  R.frob_eq_pow a ▸ pow_mem_internalRing ha fun _ ↦ le_rfl

/-- For `zᵢ ∈ S` the monomial `∏ zᵢ^(p-1)` lies in the internal ring of `S`. -/
theorem prod_pow_pred_mem_internalRing {ι : Type} [Fintype ι] {z : ι → L}
    (hz : ∀ i, algebraMap L Ω (z i) ∈ S) : ∏ i, R.pow (· - 1) (z i) ∈ R.internalRing S :=
  prod_mem fun i _ ↦ pow_mem_internalRing (hz i) fun p ↦ Nat.sub_le p 1

/-- The internal ring of `S` is stable under multiplication by the members of `S`. -/
theorem smul_mem_internalRing {a : L} (ha : algebraMap L Ω a ∈ S) (hx : x ∈ R.internalRing S) :
    a • x ∈ R.internalRing S := by
  simpa [pow_apply, Algebra.smul_def, algebraMap_eq_classOf] using
    mul_mem (pow_mem_internalRing ha (n := 1) fun p ↦ p.2.one_le) hx

variable (R S) in
/-- The functions with bounded poles on `S`: the `Ω`-algebra generated by the internal ring of `S`.
Where `S` is regular, its members have poles of order bounded independently of `p`. For example, it
contains `b a^p` for `a ∈ S` and any `b ∈ Ω`. -/
noncomputable def boundedPoleRing : Subalgebra Ω R.Ultraproduct :=
  Algebra.adjoin Ω (R.internalRing S)

/-- A member of the internal ring of `S` has bounded poles on `S`. -/
theorem mem_boundedPoleRing_of_mem_internalRing (hx : x ∈ R.internalRing S) :
    x ∈ R.boundedPoleRing S :=
  Algebra.subset_adjoin hx

/-- A function with bounded poles on `S` is an `Ω`-linear combination of members of the internal
ring of `S`. -/
theorem mem_span_of_mem_boundedPoleRing (hx : x ∈ R.boundedPoleRing S) :
    x ∈ span Ω (R.internalRing S : Set R.Ultraproduct) :=
  (Algebra.adjoin_coe_eq_span Ω (R.internalRing S)).le hx

/-- Finitely many functions with bounded poles on `S` have bounded poles on a finite part of `S`. -/
theorem exists_finite_forall_mem_boundedPoleRing {ι : Type} [Finite ι] {x : ι → R.Ultraproduct}
    (hx : ∀ i, x i ∈ R.boundedPoleRing S) :
    ∃ T : Finset Ω, ↑T ⊆ S ∧ ∀ i, x i ∈ R.boundedPoleRing T := by
  have large (i) : ∀ᶠ T : Finset Ω in atTop, x i ∈ R.boundedPoleRing (S ∩ T) :=
    Algebra.eventually_mem_adjoin (fun _ ↦ eventually_mem_internalRing_inter) (hx i)
  obtain ⟨T, mem⟩ := (eventually_all.2 large).exists
  exact ⟨(toFinite (S ∩ T)).toFinset, by simp, by simpa using mem⟩

section Powers

variable {V : Submodule k Ω} {V' : ∀ p, Submodule (R.κ p) (R.Λ p)} {n : Nat.Primes → ℕ} {N : ℕ}

/-- **Powers of a space of polynomials.** Let a subspace `V` of `k[S]` reduce to the spaces `V' p`
modulo the primes (`Reduces`), and let `y p ∈ V' p ^ n p` with exponents `n p = O(p)`. Then the
class of `y` in the ultraproduct is a polynomial of degree `O(p)` in members of `S`
(`internalRing`). -/
theorem classOf_mem_internalRing (hV : R.hom.Reduces V V')
    (polynomial : V ≤ (Algebra.adjoin k S).toSubmodule) (le : ∀ p, n p ≤ N * p)
    (hy : ∀ᶠ p in primeUltrafilter, y p ∈ V' p ^ n p) :
    primeUltrafilter.classOf y ∈ R.internalRing S := by
  -- The generators `T` of `V` are polynomials of degree at most `e` in a finite part `T'` of `S`.
  -- So the degree is at most `e N p`.
  obtain ⟨T, finite, rfl, -⟩ := id hV
  have large (b) (hb : b ∈ S) : ∀ᶠ U : Finset Ω in atTop, b ∈ S ∩ U :=
    (eventually_finset_mem_atTop b).mono fun _ ↦ mem_inter hb
  obtain ⟨U, part⟩ := (finite.eventually_all.2 fun a ha ↦
    Algebra.eventually_mem_adjoin large (polynomial (subset_span ha))).exists
  let T' := S ∩ U
  obtain ⟨e, degree : ∀ a ∈ T, a ∈ affineForms k T' ^ e⟩ :=
    (finite.eventually_all.2 fun a ha ↦ eventually_mem_affineForms_pow (part a ha)).exists
  refine ⟨y, rfl, T', inter_subset_left, toFinite _, e * N, ?_⟩
  filter_upwards [hy, hV.le ((R.hom.reduces_affineForms (toFinite T')).pow e) (span_le.2 degree)]
    with p hy degree
  grw [degree, ← pow_mul] at hy
  exact affineForms_pow_mono subset_rfl (by grw [le, mul_assoc]) hy

/-- If `S ⊆ k[S']`, then the internal ring of `S` lies in that of `S'`. -/
theorem internalRing_mono (h : S ⊆ Algebra.adjoin k S') :
    R.internalRing S ≤ R.internalRing S' := by
  rintro _ ⟨y, rfl, T, subset, finite, N, hy⟩
  exact classOf_mem_internalRing (R.hom.reduces_affineForms finite)
    (span_le.2 (insert_subset (Subalgebra.one_mem _) (subset.trans h))) (fun _ ↦ le_rfl) hy

/-- **A power removes the poles of a product.** Let the space `V` reduce to the spaces `V' p` modulo
the primes (`Reduces`), let `a V ⊆ S`, and let `y p ∈ V' p ^ n p` with exponents `n p = O(p)`. Then
the class of the `a ^ n p * y p` is a polynomial of degree `O(p)` in members of `S`
(`internalRing`). -/
theorem pow_mul_mem_internalRing {a : Ω} (hV : R.hom.Reduces V V') (clears : ∀ b ∈ V, a * b ∈ S)
    (le : ∀ p, n p ≤ N * p) (hy : ∀ᶠ p in primeUltrafilter, y p ∈ V' p ^ n p) :
    R.pow n a * primeUltrafilter.classOf y ∈ R.internalRing S := by
  -- The product lies in the `n`-th power of the reduction of `a V`.
  have polynomial : (k ∙ a) * V ≤ (Algebra.adjoin k S).toSubmodule := fun _ mem ↦ by
    obtain ⟨b, hb, rfl⟩ := mem_span_singleton_mul.1 mem
    exact Algebra.subset_adjoin (clears b hb)
  refine classOf_mem_internalRing ((R.hom.reduces_span (finite_singleton a)).mul hV) polynomial le
    (hy.mono fun p hy ↦ ?_)
  rw [mul_pow]
  exact mul_mem_mul (pow_mem_pow _ (subset_span (by simp)) _) hy

end Powers

/-- A polynomial of degree `O(p)` in `S` with coefficients in any subset `W` of `Ω` has bounded
poles on `S`. -/
theorem mem_boundedPoleRing_of_mem_internalSpan {W : Set Ω}
    (hx : x ∈ R.internalSpan W S) : x ∈ R.boundedPoleRing S := by
  refine closure_induction (zero_mem _) (fun _ _ _ _ ↦ add_mem) ?_ hx
  rintro r _ ⟨a, -, rfl⟩
  exact mul_mem (Algebra.subset_adjoin r.2) (algebraMap_mem _ a)

/-- The functions with bounded poles on `S` form the span `Ω S°`. -/
theorem mem_boundedPoleRing_iff :
    x ∈ R.boundedPoleRing S ↔ x ∈ R.internalSpan univ S := by
  refine ⟨fun hx ↦ ?_, mem_boundedPoleRing_of_mem_internalSpan⟩
  obtain ⟨_, a, r, rfl⟩ := mem_span_set'.1 (mem_span_of_mem_boundedPoleRing hx)
  exact sum_mem fun i _ ↦ smul_mem_internalSpan trivial (r i).2

/-- Let `T ⊆ S` and `U ⊆ W` be finite. For almost all primes `p` let `y p` be a polynomial of degree
at most `N p` in `T` modulo `p`, with coefficients in the span of `U` modulo `p`. Then the class of
`y` is a polynomial of degree `O(p)` in `S` (`internalRing`) with coefficients in `W`. -/
theorem classOf_mem_internalSpan {W T U : Set Ω} (subset : T ⊆ S)
    (finite : T.Finite) (hW : U ⊆ W) (hU : U.Finite) {N : ℕ}
    (hy : ∀ᶠ p : Nat.Primes in primeUltrafilter,
      y p ∈ affineForms (R.κ p) (R.red p '' T) ^ (N * p) * span (R.κ p) (R.red p '' U)) :
    primeUltrafilter.classOf y ∈ R.internalSpan W S := by
  -- The class of `y` is `∑ u r u`, with polynomials `r u`.
  have := hU.fintype
  simp only [image_eq_range _ U] at hy
  obtain ⟨r, degree, sum : _ = ∑ u : U, u.1 • primeUltrafilter.classOf (r u)⟩ :=
    exists_classOf_eq_sum hy
  exact sum ▸ sum_mem fun u _ ↦ smul_mem_internalSpan (hW u.2)
    ⟨_, rfl, T, subset, finite, N, .of_forall (degree u)⟩

/-- If `S ⊆ k[S']`, then a function with bounded poles on `S` has bounded poles on `S'`. -/
theorem boundedPoleRing_mono (h : S ⊆ Algebra.adjoin k S') :
    R.boundedPoleRing S ≤ R.boundedPoleRing S' :=
  Algebra.adjoin_mono (internalRing_mono h)

/-- If `S ⊆ S'`, then a function with bounded poles on `S` has bounded poles on `S'`. -/
theorem boundedPoleRing_le_of_subset (h : S ⊆ S') : R.boundedPoleRing S ≤ R.boundedPoleRing S' :=
  boundedPoleRing_mono (h.trans Algebra.subset_adjoin)

/-! ### Multipliers -/

section Multipliers

variable {σ : Type} [Fintype σ] [Algebra k K] {t : σ → K}

variable (R t) in
/-- The filter of *almost all multipliers* in the functions `t`. A property holds for almost all
multipliers if, for some finitely many `s ∈ k(t)`, it holds for each `w` such that all `s w` are
classes of polynomials of degree at most `(#t + 1) p` in the reductions of `t`. So almost all
multipliers are such polynomials, and vanish to a given order on a given hypersurface. -/
def multipliers : Filter R.Ultraproduct :=
  ⨅ s : IntermediateField.adjoin k (range t),
    𝓟 {w | ∃ y, primeUltrafilter.classOf y = s • w ∧ ∀ᶠ p : Nat.Primes in primeUltrafilter,
      y p ∈ affineForms (R.κ p) (R.red p '' range (algebraMap K Ω ∘ t)) ^
        ((Fintype.card σ + 1) * p)}

/-- Let `s ∈ k(t)`. For almost all multipliers `w` in `t`, the product `s w` is the class of
polynomials of degree at most `(#t + 1) p` in the reductions of `t`. -/
theorem eventually_exists_mem_affineForms_pow (s : IntermediateField.adjoin k (range t)) :
    ∀ᶠ w in R.multipliers t, ∃ y, primeUltrafilter.classOf y = s • w ∧
      ∀ᶠ p : Nat.Primes in primeUltrafilter, y p ∈
        affineForms (R.κ p) (R.red p '' range (algebraMap K Ω ∘ t)) ^ ((Fintype.card σ + 1) * p) :=
  mem_iInf_of_mem s (mem_principal_self _)

variable (t) in
/-- Almost all multipliers in members of `K` lie in the internal ring of `K`. -/
theorem eventually_mem_internalRing : ∀ᶠ w in R.multipliers t, w ∈ R.internalRingOf K :=
  (eventually_exists_mem_affineForms_pow 1).mono fun _ ⟨y, eq, hy⟩ ↦
    ⟨y, by simpa using eq, _, range_comp_subset_range t _, finite_range _, _, hy⟩

/-- If the set `A` contains almost all multipliers in `t`, then for some `θ ≠ 0` in `K` it contains
`θ` times the class of any polynomials of degree at most `#t p` in the reductions of `t`. -/
theorem exists_forall_smul_classOf_mem [IsScalarTower k K Ω] {A} (hA : A ∈ R.multipliers t) :
    ∃ θ ≠ (0 : K), ∀ y, (∀ p : Nat.Primes,
      y p ∈ affineForms (R.κ p) (range (R.red p ∘ algebraMap K Ω ∘ t)) ^ (Fintype.card σ * p)) →
        θ • primeUltrafilter.classOf y ∈ A := by
  -- The set `A` contains each `w` for which the `s w` with `s` in a finite part `T` of `k(t)` have
  -- degree at most `(#t + 1) p`. Let `θ` be a common denominator of `T`.
  obtain ⟨T, finite, subset⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 hA
  obtain ⟨θ, -, ne, cleared : ∀ s ∈ T, θ * s ∈ Algebra.adjoin k (range t)⟩ :=
    IntermediateField.exists_mul_mem_algebraAdjoin finite
  refine ⟨θ, ne, fun y hy ↦ subset (mem_iInter₂.2 fun s hs ↦ ?_)⟩
  -- For `s ∈ T` the polynomial `a = θ s` has a fixed degree `e`, and `s θ y = a y`.
  set a : K := θ * s
  obtain ⟨e, fixed : a ∈ affineForms k (range t) ^ e⟩ :=
    (eventually_mem_affineForms_pow (cleared s hs)).exists
  have product : s • θ • primeUltrafilter.classOf y = a • primeUltrafilter.classOf y := by
    rw [smul_comm, mul_smul]
    rfl
  refine ⟨_, (product.trans (R.smul_classOf a y)).symm, ?_⟩
  have hom := R.hom.comp_algHom (IsScalarTower.toAlgHom k K Ω)
  filter_upwards [((hom.reduces_affineForms (finite_range t)).pow e).eventually_mem fixed,
    tendsto_coe_primeUltrafilter_atTop.eventually_ge_atTop e] with p fixed large
  have degree : e + Fintype.card σ * p ≤ (Fintype.card σ + 1) * p := by grind
  rw [← range_comp] at fixed ⊢
  exact mul_mem_affineForms_pow fixed (hy p) degree

end Multipliers

/-! ### The power `a ^ ((p - 1) / m)` -/

section Root

variable {m : ℕ} {a : Ω}

variable (R m) in
/-- The class of `a^((p - 1) / m)` in the ultraproduct. For `m > 0` almost all primes are `1` modulo
`m`, by the choice of `primeUltrafilter`, and it stands for the `(p - 1)`-th power of an `m`-th root
of `a`. -/
noncomputable abbrev powPredDiv : Ω →* R.Ultraproduct := R.pow fun p ↦ (p - 1) / m

/-- The power `a^((p - 1) / m)` of a nonzero function is nonzero. -/
theorem powPredDiv_ne_zero (ha : a ≠ 0) : R.powPredDiv m a ≠ 0 := (ha.isUnit.map _).ne_zero

/-- For `a ∈ S`, the power `a^((p - 1) / m)` lies in the internal ring of `S`. -/
theorem powPredDiv_mem_internalRing (ha : a ∈ S) : R.powPredDiv m a ∈ R.internalRing S :=
  pow_mem_internalRing ha fun _ ↦ (Nat.div_le_self ..).trans (Nat.sub_le ..)

variable (R) (hm : 0 < m)
include hm

/-- For `m > 0` one has `a^p = a (a^((p - 1) / m))^m`, since almost all primes are `1` modulo
`m`. -/
theorem frob_eq_smul_powPredDiv_pow (a : Ω) : R.frob a = a • R.powPredDiv m a ^ m := by
  rw [frob_eq_pow, pow_apply, pow_apply, ← map_pow, smul_classOf, classOf_eq_iff]
  filter_upwards [eventually_eq_mul_div_add_one hm] with p eq
  rw [Pi.pow_apply, ← pow_mul', ← pow_succ', ← eq]

/-- Each fixed power `a^e` divides `a^((p - 1) / m)` in the internal ring of a set `S ∋ a`. -/
theorem exists_powPredDiv_eq_pow_smul (ha : a ∈ S) (e : ℕ) :
    ∃ r ∈ R.internalRing S, R.powPredDiv m a = a ^ e • r := by
  have large : ∀ᶠ p : Nat.Primes in primeUltrafilter, e ≤ (p - 1) / m :=
    (tendsto_coe_primeUltrafilter_atTop.eventually_gt_atTop (e * m)).mono fun p lt ↦
      (Nat.le_div_iff_mul_le hm).2 (by omega)
  exact ⟨_, pow_mem_internalRing ha fun p ↦ by grw [Nat.sub_le, Nat.div_le_self, Nat.sub_le],
    R.pow_eq_pow_smul_pow a large⟩

end Root

/-! ### The chain rule -/

variable [Algebra k K] [IsScalarTower k K Ω] {δ : Derivation K Ω Ω}

variable {W W' : Set Ω}

/-- **The chain rule.** Let `x` be a polynomial of degree `O(p)` in `S` (`internalRing`), and extend
the derivation `δ` to the ultraproduct. Then `δx` is such a polynomial with coefficients in
`δ(S)`. -/
theorem extend_mem_internalSpan (hx : x ∈ R.internalRing S) :
    R.extend δ x ∈ R.internalSpan (δ '' S) S := by
  -- Let `x` have degree at most `N p` in `T`. The coefficients come from `δ(T)`.
  obtain ⟨y, rfl, T, subset, finite, N, hy⟩ := hx
  rw [extend_classOf]
  refine classOf_mem_internalSpan (N := N) subset finite (image_mono subset) (finite.image _) ?_
  filter_upwards [hy, finite.eventually_all.2 fun s _ ↦ R.reduce_red δ s] with p hy reduced
  -- Modulo `p` the derivation takes the affine forms in `T` into the span of `δ(T)`.
  have linear : affineForms (R.κ p) (R.red p '' T) ≤
      (span (R.κ p) (R.red p '' (δ '' T))).comap (R.reduce δ p).toLinearMap := by
    refine span_le.2 (insert_subset (by simp) ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact subset_span ⟨_, ⟨s, hs, rfl⟩, (reduced s hs).symm⟩
  -- Apply Leibniz's rule to the powers of the affine forms.
  exact (R.reduce δ p).apply_mem_pow_mul linear _
    (affineForms_pow_mono subset_rfl (Nat.le_succ _) hy)

/-- The polynomials of degree `O(p)` in members of `K` (`internalRing`) are constant along the
fibres of `Ω / K`: the extensions of the derivations over `K` vanish on them. -/
theorem mem_constants_of_mem_internalRing (hS : S ⊆ range (algebraMap K Ω))
    (hx : x ∈ R.internalRing S) : x ∈ R.constants K := fun δ ↦ by
  -- As `δ(S) = 0`, the coefficients of `δx` in the chain rule are zero.
  have vanishes (s) (hs : s ∈ S) : δ s = 0 := by
    obtain ⟨c, rfl⟩ := hS hs
    simp
  have zero : R.internalSpan (δ '' S) S = ⊥ := span_eq_bot.2 (by simp +contextual [vanishes])
  simpa [zero] using extend_mem_internalSpan (δ := δ) hx

/-- **The chain rule with coefficients.** If `W'` contains `W δ(S)` and `(δ + v) W`, then the
extension of `δ` plus `v` takes each polynomial of degree `O(p)` in `S` (`internalRing`) with
coefficients in `W` to one with coefficients in `W'`. -/
theorem extend_add_smul_mem_internalSpan {v : Ω}
    (hS : ∀ s ∈ S, ∀ a ∈ W, a * δ s ∈ W') (hW : ∀ a ∈ W, δ a + v * a ∈ W')
    (hx : x ∈ R.internalSpan W S) : R.extend δ x + v • x ∈ R.internalSpan W' S := by
  refine closure_induction (by simp) (fun _ _ _ _ left right ↦ ?_) ?_ hx
  · simpa [add_add_add_comm] using add_mem left right
  rintro r _ ⟨a, ha, rfl⟩
  have leibniz : R.extend δ (r • algebraMap Ω _ a) + v • r • algebraMap Ω _ a =
      algebraMap Ω _ a * R.extend δ r + (δ a + v * a) • r.1 := by
    simp [Algebra.smul_def]
    ring
  -- Multiplication by `a` takes `δ(S) S°`, which holds `δr`, into `W' S°`.
  have chain : R.internalSpan (δ '' S) S ≤
      (R.internalSpan W' S).comap (.mulLeft _ (algebraMap Ω _ a)) := by
    rw [span_le]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact subset_span ⟨_, hS s hs a ha, map_mul ..⟩
  exact leibniz ▸ add_mem (chain (extend_mem_internalSpan r.2))
    (smul_mem_internalSpan (hW a ha) r.2)

variable (δ) in
/-- Derivations preserve the functions with bounded poles on `S`. -/
theorem extend_mem_boundedPoleRing (hx : x ∈ R.boundedPoleRing S) :
    R.extend δ x ∈ R.boundedPoleRing S := by
  rw [mem_boundedPoleRing_iff] at hx ⊢
  simpa using extend_add_smul_mem_internalSpan (v := 0) (by simp) (by simp) hx

/-! ### The Cartier operator on the ultraproduct -/

variable {σ ι : Type} [Fintype σ] [Fintype ι] {z : σ → Ω}

variable (R) in
/-- The *Cartier operator* of the ultraproduct in the coordinates `z`, written `Φ_z`: the class of
the operators for the reductions of `z`. For algebraically independent `z` it takes
`∑ a_α^p z^α`, with all `αᵢ < p`, to the coefficient `a_α` for `α = (p - 1, …, p - 1)`. -/
noncomputable def cartier (z : σ → Ω) : R.Ultraproduct →+ R.Ultraproduct :=
  mapAddHom primeUltrafilter fun p ↦ cartierOperator p (R.red p ∘ z)

theorem cartier_classOf (y : ∀ p, R.Λ p) :
    R.cartier z (primeUltrafilter.classOf y) =
      primeUltrafilter.classOf fun p ↦ cartierOperator p (R.red p ∘ z) (y p) := rfl

/-- The Cartier operator is `p⁻¹`-linear: `Φ (a^p x) = a Φ x` for `a ∈ L`. -/
theorem cartier_frob_mul (a : L) (x : R.Ultraproduct) :
    R.cartier z (R.frob a * x) = a • R.cartier z x := by
  obtain ⟨y, rfl⟩ := classOf_surjective _ x
  simp only [frob_eq_pow, pow_apply, ← map_mul, cartier_classOf, smul_classOf,
    Pi.mul_apply, cartierOperator_pow_mul]

variable [CharZero k] [DecidableEq σ]

/-- For algebraically independent `z`, the Cartier operator for `z` takes `∏ zᵢ^(p-1)` to `1`. -/
theorem cartier_prod_pow (hz : AlgebraicIndependent k z) :
    R.cartier z (∏ i, R.pow (· - 1) (z i)) = 1 := by
  simp only [pow_apply, ← map_prod, cartier_classOf, ← map_one primeUltrafilter.classOf,
    classOf_eq_iff]
  filter_upwards [R.isPIndependent hz] with p independent
  simpa using independent.cartierOperator_pow_mul_prod_pow_sub_one 1

/-- The Cartier operator for a transcendence basis `z` vanishes on the partial derivatives
`∂x/∂zᵢ`, that is, on exact top forms. -/
theorem cartier_extend (hz : IsTranscendenceBasis k z) {i : σ}
    (dual : ∀ j, δ (z j) = if i = j then 1 else 0) (x : R.Ultraproduct) :
    R.cartier z (R.extend δ x) = 0 := by
  obtain ⟨y, rfl⟩ := classOf_surjective _ x
  rw [extend_classOf, cartier_classOf, classOf_eq_zero_iff]
  filter_upwards [R.isPIndependent hz.1, R.mem_pthField hz, R.reduce_dual dual]
    with p independent all dual
  exact independent.cartierOperator_derivation_eq_zero dual all _

section Subfield

variable {t : σ → K} (ht : IsTranscendenceBasis k t)
  (hx : x ∈ R.internalRingOf K)
include ht hx

/-- **A polynomial of degree `O(p)` is a sum `∑ a_α^p t^α`, with `αᵢ < p`, whose coefficients `a_α`
are bounded independently of `p`.** Let `t` be a transcendence basis of `K`. A member of the
internal ring of `K` is the class of such sums `y p`, with the `a_α` in the span of the reductions
of one finite subset `U` of `K`. -/
theorem exists_mem_pthExpansions :
    ∃ y, primeUltrafilter.classOf y = x ∧ ∃ U : Finset K, ∀ᶠ p : Nat.Primes in primeUltrafilter,
      y p ∈ pthExpansions p (span (R.κ p) (R.red p '' (algebraMap K Ω '' U)))
        (R.red p ∘ algebraMap K Ω ∘ t) := by
  -- The function has degree at most `N p` in a finite set `T`. Divide this degree by `p`: all
  -- polynomials of this degree are such sums, for one finite set of members `U` of `K`.
  obtain ⟨y, rfl, T, inside, hT, N, hy⟩ := hx
  have := R.fg.tower_bot K
  obtain ⟨_, subset, finite, divides⟩ := R.hom.exists_finite_affineForms_pow_le
    (IsScalarTower.toAlgHom k K Ω) ht.span_range_kaehlerDifferential_eq_top hT inside N
  obtain ⟨U, -, hU, rfl⟩ := finite.exists_subset_finite_image_eq (subset.trans_eq image_univ.symm)
  lift U to Finset K using hU
  exact ⟨y, rfl, U, (divides.and hy).mono fun _ ⟨le, mem⟩ ↦ le mem⟩

/-- **The Cartier images of almost all multiples of a function lie in a space of finite dimension.**
Let `Φ` be the Cartier operator of the ultraproduct for a transcendence basis `t` of `K / k`, and
let `x` be a polynomial of degree `O(p)` in members of `K` (`internalRing`). Let `u` be a finite
family in a subfield of `K`. The images `Φ (x w)`, for almost all multipliers `w` in `u`
(`multipliers`), lie in one space of finite dimension over the ultraproduct of the constants. It
consists of combinations of members of `K` (`constantSpan`). -/
theorem exists_fg_eventually_cartier_mem {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [Algebra E Ω] [IsScalarTower E K Ω] (u : ι → E) :
    ∃ V ≤ R.constantSpan (range (algebraMap K Ω)), V.FG ∧
      ∀ᶠ w in R.multipliers u, R.cartier (algebraMap K Ω ∘ t) (x * w) ∈ V := by
  -- Let `x` have degree `n p` in `T`. The products have degree `(n + #u + 1) p` in `T` and `u`, so
  -- they are sums `∑ a_α^p t^α` with the `a_α` in the span of one finite set `U`.
  obtain ⟨y, rfl, T, inside, hT, n, hy⟩ := hx
  have := R.fg.tower_bot K
  let N := n + (Fintype.card ι + 1)
  let H (p) := affineForms (R.κ p) (R.red p '' (T ∪ range (algebraMap E Ω ∘ u)))
  obtain ⟨U, subset, finite, divides : ∀ᶠ p : Nat.Primes in primeUltrafilter, H p ^ (N * p) ≤
      pthExpansions p (span _ (R.red p '' U)) (R.red p ∘ algebraMap K Ω ∘ t)⟩ :=
    R.hom.exists_finite_affineForms_pow_le (IsScalarTower.toAlgHom k K Ω)
      ht.span_range_kaehlerDifferential_eq_top (hT.union (finite_range (algebraMap E Ω ∘ u)))
      (union_subset inside (by simp [range_subset_iff, IsScalarTower.algebraMap_apply E K Ω])) N
  refine ⟨R.constantSpan U, span_mono (image_mono subset), fg_span (finite.image _), ?_⟩
  filter_upwards [eventually_exists_mem_affineForms_pow 1] with multiplier ⟨w, eq, hw⟩
  obtain rfl : primeUltrafilter.classOf w = multiplier := by rwa [one_smul] at eq
  have degree : ∀ᶠ p : Nat.Primes in primeUltrafilter, y p * w p ∈ H p ^ (N * p) := by
    filter_upwards [hy, hw] with p hy hw
    exact mul_mem_affineForms_pow (affineForms_pow_mono (by grind) le_rfl hy)
      (affineForms_pow_mono (by grind) le_rfl hw) (add_mul ..).ge
  -- Modulo `p` the image of this product is one of its coefficients, which lie in the span of `U`.
  rw [← map_mul, cartier_classOf]
  refine R.hom.classOf_mem_span finite ?_
  filter_upwards [R.isPIndependent ht.1.algebraMap_comp, divides, degree]
    with p independent divides degree
  simpa using independent.cartierOperator_mul_monomial_mem (divides degree) 0

omit [DecidableEq σ] in
/-- **From almost all multipliers to all polynomials.** Let `t` be a transcendence
basis of `K`, and `Φ` the Cartier operator for any coordinates `z`. If a space `G` over `K` contains
`Φ (g w)` for almost all multipliers `w` in `t` (`multipliers`), then it contains `Φ (g x)` for each
polynomial `x` of degree `O(p)` in members of `K`. -/
theorem cartier_mul_mem_of_eventually {z : ι → Ω} {g} {G : Submodule K R.Ultraproduct}
    (almost : ∀ᶠ w in R.multipliers t, R.cartier z (g * w) ∈ G) :
    R.cartier z (g * x) ∈ G := by
  -- The hypothesis holds for `s` times the polynomials `H` of degree at most `#t p`.
  classical
  let H (p : Nat.Primes) :=
    affineForms (R.κ p) (range (R.red p ∘ algebraMap K Ω ∘ t)) ^ (Fintype.card σ * p)
  let Φ (w) := R.cartier z (g * w)
  obtain ⟨s, s_ne, holds : ∀ r, (∀ p, r p ∈ H p) → Φ (s • primeUltrafilter.classOf r) ∈ G⟩ :=
    exists_forall_smul_classOf_mem almost
  -- Expand `x / s`. Modulo `p` the `p`-th powers of the span of `U` are spanned by the `b^p`.
  obtain ⟨y, quotient : primeUltrafilter.classOf y = s⁻¹ • x, U, expansion⟩ :=
    exists_mem_pthExpansions ht (smul_mem_internalRing (mem_range_self _) hx)
  have combination : ∀ᶠ p : Nat.Primes in primeUltrafilter,
      y p ∈ H p * span (R.κ p) (range fun b : U ↦ R.red p (algebraMap K Ω b) ^ (p : ℕ)) := by
    filter_upwards [expansion] with p hy
    grw [pthExpansions_le mem_range_self, map_span, image_image, image_image, image_eq_range,
      mul_comm] at hy
    exact hy
  -- So `x / s = ∑ b^p r b` with `r b` in `H`. The operator takes `b^p` out as `b`.
  obtain ⟨r, degree, sum : _ = ∑ b : U, R.frob b.1 * primeUltrafilter.classOf (r b)⟩ :=
    exists_classOf_eq_sum combination
  have expand : Φ x = ∑ b : U, b.1 • Φ (s • primeUltrafilter.classOf (r b)) := by
    rw [← smul_inv_smul₀ s_ne x, ← quotient, sum]
    simp only [Φ, Finset.smul_sum, Finset.mul_sum, ← mul_smul_comm, mul_left_comm g, map_sum,
      cartier_frob_mul]
  exact mem_of_eq_of_mem expand (sum_mem fun b _ ↦ smul_mem _ _ (holds (r b) (degree b)))

/-- The Cartier operator detects nonzero functions. Let `Φ` be the Cartier operator for a
transcendence basis `t` of `K`. Let `x ≠ 0` be a polynomial of degree `O(p)` in members of `K`
(`internalRing`). Each set that contains almost all multipliers in `t` (`multipliers`) has a member
`w` with `Φ (x w) ≠ 0`. -/
theorem frequently_cartier_mul_ne_zero (ne : x ≠ 0) :
    ∃ᶠ w in R.multipliers t, R.cartier (algebraMap K Ω ∘ t) (x * w) ≠ 0 := by
  -- Otherwise `Φ (x w) = 0` for all polynomials `w`. But a monomial `w = t^γ` with `γᵢ < p`
  -- extracts a nonzero coefficient of `x`.
  intro almost
  obtain ⟨y, rfl, U, expansion⟩ := exists_mem_pthExpansions ht hx
  set z := algebraMap K Ω ∘ t
  have coefficient : ∀ᶠ p : Nat.Primes in primeUltrafilter, ∃ γ : σ → Fin p,
      cartierOperator p (R.red p ∘ z) (y p * ∏ i, R.red p (z i) ^ (γ i : ℕ)) ≠ 0 := by
    filter_upwards [R.isPIndependent ht.1.algebraMap_comp, expansion,
      classOf_ne_zero_iff.1 ne] with p independent mem
    exact independent.exists_cartierOperator_mul_ne_zero (mem_pthField_of_mem_pthExpansions mem)
  obtain ⟨γ, hγ⟩ := skolem.1 coefficient
  have monomial : ∏ i, R.pow (γ · i) (z i) ∈ R.internalRingOf K :=
    prod_mem fun i _ ↦ pow_mem_internalRing (mem_range_self _) fun p ↦ (γ p i).2.le
  have zero : R.cartier z (primeUltrafilter.classOf y * ∏ i, R.pow (γ · i) (z i)) = 0 :=
    cartier_mul_mem_of_eventually (G := ⊥) ht monomial (by simpa using almost)
  simp only [pow_apply, ← map_prod, ← map_mul, cartier_classOf] at zero
  exact classOf_ne_zero_iff.2 hγ (by simpa using zero)

/-- **Further coordinates.** Let `t` be a transcendence basis of `K`, and `y` further coordinates of
`Ω`. On the internal ring of `K` one has `Φ_(t,y) (x ∏ yⱼ^(p-1)) = Φ_t x`. -/
theorem cartier_sumElim_mul_prod_pow [DecidableEq ι] {y : ι → L}
    (hy : AlgebraicIndependent k (Sum.elim (algebraMap K Ω ∘ t) (algebraMap L Ω ∘ y))) :
    R.cartier (Sum.elim (algebraMap K Ω ∘ t) (algebraMap L Ω ∘ y)) (x * ∏ j, R.pow (· - 1) (y j)) =
      R.cartier (algebraMap K Ω ∘ t) x := by
  -- Modulo `p` both sides are the last coefficient of `x = ∑ a_α^p t^α`.
  obtain ⟨x, rfl, U, expansion⟩ := exists_mem_pthExpansions ht hx
  simp only [pow_apply, ← map_prod, ← map_mul, cartier_classOf, classOf_eq_iff]
  filter_upwards [R.isPIndependent hy, expansion, R.isPIndependent ht.1.algebraMap_comp]
    with p both mem independent
  rw [Sum.comp_elim] at both ⊢
  simpa using independent.cartierOperator_sumElim (mem_pthField_of_mem_pthExpansions mem) both

end Subfield

end Cartier.Reduction

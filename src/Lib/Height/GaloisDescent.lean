import Lib.Elimination.Root.Family
import Lib.Field.LinearDisjointness.Basic
import Lib.Height.Roots
import Lib.LinearAlgebra.BaseChange.Basic
import Lib.NumberField.Galois.Inertia
import Lib.NumberField.Approximation.Covering
import Lib.NumberField.Ideal.Conductor
import Lib.NumberField.Place.Degree
import Lib.Valuation.Congruence

/-!
# Galois descent with heights

This file proves an effective complement to Hilbert's Theorem 90: if a space over `L` has small
generators and good reduction, then a given `K`-form of it has small generators too. Here `L` is
Galois over a number field `K` of discriminant `D`. For a finite set `S` of primes of `K`, heights
are compared with `cond S = 1 + log |D| + ∑ log N v`, the sum over `v ∈ S`.

The form for vectors (`Size.exists_basis_descent_of_inertia_fixes`) assumes that `Lⁿ` is spanned by
vectors with small conjugates that the inertia groups outside `S` fix. Such a vector is defined over
a field of bounded degree and ramification, and one takes its traces against a basis of that field
of height `O(cond S)`. For functions let `N` be a `K`-subspace of a field `R` that is linearly
disjoint from `L`. Suppose that `L ⊗ N` has small generators, and that at the primes outside `S` all
small functions are integral and the generators are integral combinations of integral functions in
`R`. Then inertia fixes them modulo the prime, so it fixes them, and `N` has a small basis
(`Field.IsDisjointCompositum.exists_descent_of_integral_span`). The effective Shafarevich theorems
use both forms to descend their models, after they enlarge `S` so that small numbers are integral
(`Size.exists_cond_le_forall_smallPolyRoots_subset`).

Bounds are terms `σ s` of a fast-growing sequence (`GrowthScale`), whose index `s` is the *level*. A
*small root* of size `g` over a set solves a nonzero equation over it, given by an integer
polynomial of degree at most `g` whose absolute coefficients sum to at most `2 ^ g`
(`smallPolyRoots`). The *low numbers* of level `s` are those of `K` with height at most `([K : ℚ] +
2) ^ σ s * cond S`. The three results named above assume a scale with `σ s ≤ σ.dim (s + 1)`
(`GrowthScale.Absorbs`).

Reference: Speiser, *Zahlentheoretische Sätze aus der Gruppentheorie*, 1919 (see Gille, Szamuely,
Example 2.3.4, Lemma 2.3.8); Bombieri, Gubler, *Heights in Diophantine Geometry*, 2006.
-/

open Module IsDedekindDomain IntermediateField NumberField Set Submodule Size

variable {K L E ι μ : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
  [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E] [Fintype ι]
  {S : Finset (HeightOneSpectrum (𝓞 K))} {σ : GrowthScale} {s : ℕ} {Λ : (ι → L) →ₗ[L] μ → E}

/-! ### Congruences -/

/-- Let a valuation ring contain all small roots of size `σ (s + 12)` over `W`. Then two small roots
of size `σ s` over `W` that are congruent modulo its maximal ideal are equal. The twelve levels are
the cost of inverting their difference. -/
theorem Size.eq_of_valuation_sub_lt_one {O : ValuationSubring E} {W : Set E}
    {a b : E} (integral : smallPolyRoots (σ (s + 12)) W ⊆ O) (ha : a ∈ smallPolyRoots (σ s) W)
    (hb : b ∈ smallPolyRoots (σ s) W) (congruent : O.valuation (a - b) < 1) : a = b :=
  have inverse : (a - b)⁻¹ ∈ O := integral (inv_mem_smallPolyRoots (sub_mem_smallPolyRoots ha hb))
  sub_eq_zero.1 ((O.mem_nonunits_iff_or.1 congruent).resolve_right (not_not.2 inverse))

/-- Let an automorphism `α` of `E` fix a subset `A` of a valuation ring `V` pointwise, and the
members of `O ⊆ L` modulo the maximal ideal of `V`. Then it fixes the span of `A` over `O` modulo
that ideal. -/
theorem ValuationSubring.valuation_map_sub_lt_one_of_mem_span {V : ValuationSubring E}
    {O : ValuationSubring L} {α : E ≃+* E} {A : Set E} (fixes : ∀ f ∈ A, f ∈ V ∧ α f = f)
    (inert : ∀ a ∈ O, V.valuation (α (algebraMap L E a) - algebraMap L E a) < 1) {x : E}
    (hx : x ∈ span O A) : V.valuation (α x - x) < 1 := by
  obtain ⟨n, a, f, rfl⟩ := mem_span_set'.1 hx
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine V.valuation.map_sum_lt one_ne_zero fun i _ ↦ ?_
  obtain ⟨mem, fixed⟩ := fixes _ (f i).2
  calc V.valuation (α ((a i : L) • f i) - (a i : L) • f i)
    _ = V.valuation (f i * (α (algebraMap L E (a i)) - algebraMap L E (a i))) := by
        rw [Algebra.smul_def, map_mul, fixed, ← sub_mul, mul_comm]
    _ < 1 := V.valuation_mul_lt_one mem (inert _ (a i).2)

/-! ### Descent by traces -/

omit [NumberField K] [IsGalois K L] in
/-- **Speiser's argument for Hilbert's Theorem 90.** Let `A` span a finite extension `F` of `K`, and
attach a vector `v φ` over `L` to each embedding `φ` of `F` in `L`. If a subspace `U` contains the
sums `∑ φ, φ a • v φ` for all `a ∈ A`, then it contains each `v φ`. -/
theorem Submodule.mem_of_sum_algHom_smul_mem {F M : Type} [Field F] [Algebra K F]
    [FiniteDimensional K F] [AddCommGroup M] [Module L M] {U : Submodule L M}
    {A : Set F} (top : span K A = ⊤) {v : (F →ₐ[K] L) → M}
    (mem : ∀ a ∈ A, ∑ φ, φ a • v φ ∈ U) (φ : F →ₐ[K] L) : v φ ∈ U := by
  -- Let the form `ℓ` kill `U`. Then `∑ φ, ℓ (v φ) • φ` vanishes on `A`, hence on `F`.
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun ℓ hℓ ↦ ?_
  have relation : ∑ φ : F →ₐ[K] L, ℓ (v φ) • φ.toLinearMap = 0 :=
    LinearMap.ext_on top fun a ha ↦ by
      simpa [mul_comm] using (mem_dualAnnihilator ℓ).1 hℓ _ (mem a ha)
  -- By Dedekind's theorem the embeddings are linearly independent over `L`.
  exact Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap K F L) _ relation φ

omit [IsGalois K L] in
/-- **An extension with little ramification has a small basis.** Let `L / K` have degree at most
`σ s` and be unramified outside `S`. Then `L` is spanned over `K` by small roots of size `σ (s + 2)`
over the numbers of `K` of height at most `([K : ℚ] + 2) ^ σ (s + 30) * cond S`. -/
theorem Size.span_smallPolyRoots_lowNumbersOfLevel_eq_top [NumberField L]
    (degree : finrank K L ≤ σ s) (unramified : IsUnramifiedOutside K L S) :
    span K (smallPolyRoots (σ (s + 2)) (algebraMap K L '' lowNumbersOfLevel S σ (s + 30))) = ⊤ := by
  -- The discriminant of `L` is small: ramification costs `6 [L : ℚ]`, Minkowski's theorem
  -- `8 [L : ℚ]`.
  have discr_le : logDegreeRootDiscr L ≤ cond S + 14 * finrank ℚ L := by
    grw [unramified.logDegreeRootDiscr_le S.finite_toSet,
      ← truncatedCount_add_log_rootDiscr_le_cond]
  -- It bounds the heights of a basis `b` of `L` over `ℚ`, which spans `L` over `K`.
  obtain ⟨b, b_le⟩ := exists_basis_absLogHeight₁_le L
  refine eq_top_mono (span_mono (range_subset_iff.2 fun i ↦ ?_))
    (span_eq_top_of_span_eq_top ℚ K _ b.span_eq)
  -- The number `b i` is a small root over numbers of comparable height. These are low.
  refine mem_smallPolyRoots_numbersOfHeightLE degree ?_
  have one_le : 1 ≤ cond S := one_le_cond
  have height_le : absLogHeight₁ (b i) + 1 ≤ (14 * finrank ℚ L + 2) * cond S := by
    grw [b_le, discr_le]
    linarith [le_mul_of_one_le_right (finrank ℚ L).cast_nonneg one_le]
  calc σ s * (absLogHeight₁ (b i) + 1) ≤ σ s * (14 * (finrank ℚ K * σ s) + 2) * cond S := by
        grw [height_le, ← finrank_mul_finrank ℚ K L, degree, mul_assoc, Nat.cast_mul]
    _ ≤ σ.exp (finrank ℚ K + 2) (s + 30) * cond S := by
        -- Both `σ s` and `[K : ℚ]` are small on the scale `σ.exp ([K : ℚ] + 2)`.
        refine mul_cond_le_mul_cond ?_
        small [σ.le_dim_pow s (finrank ℚ K), σ.le_pow 0 (finrank ℚ K)]

/-! ### Descent of vectors and of functions -/

variable (hσ : σ.Absorbs id)
include hσ

omit [IsGalois K L] in
/-- **Small roots over low numbers are integral outside a set of small conductor.** Let `C ⊆ K`
consist of at most `σ s` numbers of height `O(cond S)`. Then there is a set of primes `S' ⊇ S` with
`cond S' = O(cond S)` such that each valuation ring of `L` above a prime outside `S'` contains all
roots of equations over `C` of degree and logarithmic height at most `σ s` (`smallPolyRoots`). -/
theorem Size.exists_cond_le_forall_smallPolyRoots_subset {C : Set K} [Finite C]
    (low : C ⊆ lowNumbersOfLevel S σ s) (card : C.ncard ≤ σ s) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 K)), cond S' ≤ σ.exp (finrank ℚ K + 2) (s + 18) * cond S ∧
      ∀ l ∉ S', l ∉ S ∧ ∀ O : ValuationSubring L, O.LiesOver l.valuationRing →
        smallPolyRoots (σ s) (algebraMap K L '' C) ⊆ O := by
  -- The small roots `P` over `C` in `K` are few and low, so they are integral outside a small `S'`.
  let P := smallPolyRoots (σ (s + 3)) C
  obtain ⟨_, few⟩ : ∃ _ : Fintype P, Fintype.card P ≤ σ (s + 10) :=
    card_le_of_subset_smallPolyRoots hσ C.toFinite (by small) subset_rfl
  have P_low (a : P) : a.1 ∈ lowNumbersOfLevel S σ (s + 15) :=
    mem_lowNumbersOfLevel_of_mem_smallPolyRoots low a.2
  obtain ⟨S', cond_le, outside : ∀ l ∉ S', l ∉ S ∧ ∀ a : P, l.valuation K a ≤ 1⟩ :=
    exists_cond_le_forall_valuation_le_one (by small) P_low
  refine ⟨S', cond_le, fun l hl ↦ ⟨(outside l hl).1, fun O above ↦ ?_⟩⟩
  have integral {a} (ha : a ∈ P) : algebraMap K L a ∈ O := above.ge ((outside l hl).2 ⟨a, ha⟩)
  -- It is enough that each nonzero coefficient `a` of a small equation over `C` is a unit of `O`.
  refine smallPolyRoots_subset_valuationSubring fun _ hb ne ↦ ?_
  obtain ⟨a, ha : a ∈ smallPolyValues (σ s) C, rfl⟩ := (image_smallPolyValues _).ge hb
  -- It lies in `P`, and so does its inverse.
  have root : a ∈ smallPolyRoots (σ (s + 1)) C := mem_smallPolyRoots_of_mem_smallPolyValues ha
  have a_mem : algebraMap K L a ∈ O := integral (by small)
  have inv_mem : (algebraMap K L a)⁻¹ ∈ O := by simpa using integral (inv_mem_smallPolyRoots root)
  exact O.valuation_eq_one_iff_isUnitIn.2 ⟨ne, a_mem, inv_mem⟩

omit [NumberField K] [Algebra K E] [IsScalarTower K L E] [Fintype ι] in
/-- **A vector with small conjugates has small degree.** Let `Λ` embed `Lⁿ` in `Eᵐ`, and let it map
all conjugates of `c` to tuples of roots of equations of degree and logarithmic height at most `σ s`
(`smallPolyRoots`) over a finite set `G` with `#G, m ≤ σ s`. Then `[K(c) : K] ≤ σ (s + 10)`. -/
theorem Size.finrank_adjoin_le_of_conjugates_mem_smallPolyRoots [Fintype μ] {G : Set E} [Finite G]
    (few : G.ncard ≤ σ s) (short : Fintype.card μ ≤ σ s) (injective : Function.Injective Λ)
    {c : ι → L} (small : ∀ (g : Gal(L/K)) m, Λ (g ∘ c) m ∈ smallPolyRoots (σ s) G) :
    FiniteDimensional K (adjoin K (range c)) ∧ finrank K (adjoin K (range c)) ≤ σ (s + 10) := by
  -- The degree is the number of conjugates, and `Λ` embeds these in the few tuples of small roots.
  classical
  let P := smallPolyRoots (σ s) G
  obtain ⟨_, count⟩ : ∃ _ : Fintype P, Fintype.card P ≤ σ (s + 7) :=
    card_le_of_subset_smallPolyRoots hσ G.toFinite few subset_rfl
  let tuples := Fintype.piFinset fun _ : μ ↦ P.toFinset
  have conjugates (g : Gal(L/K)) : g ∘ c ∈ tuples.preimage Λ injective.injOn := by
    simpa [tuples] using small g
  refine (finrank_adjoin_le_card_of_forall_smul_mem K conjugates).imp_right fun degree ↦ ?_
  calc finrank K (adjoin K (range c))
    _ ≤ tuples.card :=
      degree.trans (Finset.card_le_card_of_injOn Λ (by simp [MapsTo]) injective.injOn)
    _ = Fintype.card P ^ Fintype.card μ := by simp [tuples]
    _ ≤ σ (s + 10) := by small

/-- **Galois descent with heights**, for a given `K`-form. Call an element of `E` a root of size `g`
over a set if it solves an equation over that set of degree and logarithmic height at most `g`
(`smallPolyRoots`); sizes are terms `σ s` of a fast-growing sequence. Let `Λ` embed `Lⁿ` in `Eᵐ`,
and let a set `W` span `Lⁿ`. Suppose that `Λ` maps all conjugates of each `c ∈ W` to tuples of roots
of size `σ s` over a finite set `G` with `#G, m ≤ σ s`, and that the inertia groups above the primes
outside `S` fix `W` pointwise. Then `Λ` maps a basis of `Kⁿ` to tuples of roots of size `σ (s + 50)`
over `G` and the numbers of `K` of height `O(1 + log |disc K| + ∑_{v ∈ S} log N v)`
(`lowNumbersOfLevel`). -/
theorem Size.exists_basis_descent_of_inertia_fixes [Fintype μ] {G : Set E} [Finite G]
    (few : G.ncard ≤ σ s) (short : Fintype.card μ ≤ σ s)
    (injective : Function.Injective Λ) {W : Set (ι → L)} (spans : span L W = ⊤)
    (small : ∀ c ∈ W, ∀ (g : Gal(L/K)) m, Λ (g ∘ c) m ∈ smallPolyRoots (σ s) G)
    (fixed : ∀ l ∉ S, ∀ O : ValuationSubring L, O.LiesOver l.valuationRing →
      ∀ g ∈ O.inertia Gal(L/K), ∀ c ∈ W, g ∘ c = c) :
    ∃ y : Basis ι K (ι → K), ∀ j m, Λ (algebraMap K L ∘ y j) m ∈ smallPolyRoots (σ (s + 50))
      (algebraMap K E '' lowNumbersOfLevel S σ (s + 40) ∪ G) := by
  -- It is enough that each `c ∈ W` is a combination over `L` of vectors of `Kⁿ` with small images.
  classical
  set G' := algebraMap K E '' lowNumbersOfLevel S σ (s + 40) ∪ G
  refine (Pi.basisFun K ι).exists_forall_mem_of_span_eq_top
    (s := {y | ∀ m, Λ (algebraMap K L ∘ y) m ∈ smallPolyRoots (σ (s + 50)) G'}) ?_
  rw [eq_top_iff, ← piBaseChange_le_piBaseChange_iff (L := L), piBaseChange_top, ← spans, span_le]
  intro c hc
  -- The field `F` of `c` has small degree.
  let F := adjoin K (range c)
  obtain ⟨_, degree : finrank K F ≤ σ (s + 10)⟩ :=
    finrank_adjoin_le_of_conjugates_mem_smallPolyRoots hσ few short injective (small c hc)
  have : NumberField F := .of_module_finite K F
  -- A prime `w` of `F` outside `S` is unramified, as the inertia group of a valuation ring `O` of
  -- `L` above `w` fixes the generators of `F`.
  have unramified : IsUnramifiedOutside K F S := fun w hw ↦ by
    obtain ⟨O, above⟩ := w.valuationRing.exists_liesOver (L := L)
    refine w.ramificationIdx_eq_one_of_inertia_fixes above (adjoin_preimage_val_eq_top K _) ?_
    rintro ⟨_, -⟩ ⟨i, rfl⟩ ⟨γ, inertial⟩
    exact congrFun (fixed _ hw O above.under γ inertial c hc) i
  -- So small numbers `a` span `F`, and `c` is a combination of the traces of the vectors `a • c`.
  let x (i) : F := ⟨c i, subset_adjoin K _ ⟨i, rfl⟩⟩
  refine mem_of_sum_algHom_smul_mem
    (span_smallPolyRoots_lowNumbersOfLevel_eq_top degree unramified) (v := (· ∘ x))
    (fun a a_small ↦ ?_) F.val
  -- The Galois group permutes the embeddings `φ` of `F`, so such a trace is a vector `y` of `Kⁿ`.
  have rational (i) : ∑ φ : F →ₐ[K] L, φ (a * x i) ∈ range (algebraMap K L) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun g ↦ by
      simpa using (AlgEquiv.refl.arrowCongr g).sum_comp (· (a * x i))
  choose y hy using rational
  have trace : algebraMap K L ∘ y = ∑ φ : F →ₐ[K] L, φ a • φ ∘ x := funext (by simp [hy])
  refine subset_span ⟨y, subset_span fun m ↦ ?_, trace⟩
  -- The image of `y` is a short sum of products of conjugates, which are small.
  have a_conjugate (φ : F →ₐ[K] L) : algebraMap L E (φ a) ∈ smallPolyRoots (σ (s + 12)) G' := by
    let ψ := (IsScalarTower.toAlgHom K L E).comp φ
    exact map_mem_smallPolyRoots ψ.injective (by simp [G', image_image]) a_small
  have c_conjugate (φ : F →ₐ[K] L) : Λ (φ ∘ x) m ∈ smallPolyRoots (σ (s + 12)) G' := by
    let g : Gal(L/K) := .ofBijective (φ.liftNormal L) (AlgHom.normal_bijective K L L _)
    rw [show φ ∘ x = g ∘ c from funext fun i ↦ (φ.liftNormal_commutes L (x i)).symm]
    exact smallPolyRoots_mono (σ.mono le_self_add) subset_union_right (small c hc g m)
  have card : Fintype.card (F →ₐ[K] L) ≤ σ (s + 10) := by
    grw [← Nat.card_eq_fintype_card, card_algHom_le_finrank, degree]
  simp only [trace, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Algebra.smul_def (A := E)]
  exact mem_smallPolyRoots_of_le (sum_mem_smallPolyRoots (by small) fun φ _ ↦
    mul_mem_smallPolyRoots (a_conjugate φ) (c_conjugate φ)) (by omega)

/-- **Descent of a space of functions**: if a space has small generators over `L` and good reduction
outside `S`, it has small generators over `K`. Think of `R` as the function field of a variety over
`K` and of the linearly disjoint compositum `E = L R` (`h`; `j` embeds `R`) as that over `L`. Let
`N ⊆ R` be a `K`-space. An element has *size* `g` over a set if it solves an equation over that set
of degree and logarithmic height at most `g` (`smallPolyRoots`); sizes are terms `σ s` of a
fast-growing sequence.

Let the span of `N` over `L` be that of a set `P` of elements of size `σ s` over a finite set
`B ⊆ R` with `#B ≤ σ s`. Good reduction means that each valuation ring `O` of `L` above a prime
outside `S` extends to a valuation ring `V` of `E` that contains the elements of size `σ (s + 12)`
over `B`, and that the members of `P` are combinations of elements of `V ∩ R` with coefficients in
`O`. Then at most `σ (s + 7)` elements span `N` over `K`, each of size `σ (s + 50)` over `B` and the
numbers of `K` of height at most `([K : ℚ] + 2) ^ σ (s + 40) * cond S` (`lowNumbersOfLevel`). -/
theorem Field.IsDisjointCompositum.exists_descent_of_integral_span {R : Type} [Field R]
    [Algebra K R] {j : R →ₐ[K] E} (h : IsDisjointCompositum (algebraMap K L) (j : R →+* E))
    {B : Set R} [Finite B] (size : B.ncard ≤ σ s) {N : Submodule K R} {P : Set E}
    (spans : span L P = span L (j '' N)) (small : P ⊆ smallPolyRoots (σ s) (j '' B))
    (integral : ∀ l ∉ S, ∀ O : ValuationSubring L, O.LiesOver l.valuationRing →
      ∃ V : ValuationSubring E, V.LiesOver O ∧
        smallPolyRoots (σ (s + 12)) (j '' B) ⊆ V ∧ P ⊆ span O (↑V ∩ range j)) :
    ∃ r ≤ σ (s + 7), ∃ u : Fin r → R, span K (range u) = N ∧
      ∀ q, u q ∈ smallPolyRoots (σ (s + 50))
        (algebraMap K R '' lowNumbersOfLevel S σ (s + 40) ∪ B) := by
  -- A basis `φ` of `N` stays independent over `L` and has the same span as `P`.
  set G := j '' B
  have few : G.ncard ≤ σ s := (ncard_image_le B.toFinite).trans size
  let φ := Free.chooseBasis K N
  have independent : LinearIndependent L (j ∘ N.subtype ∘ φ) :=
    h.linearIndependent (φ.linearIndependent.map' _ N.ker_subtype)
  have span_eq {κ : Type} (u : Basis κ K N) : span K (range (N.subtype ∘ u)) = N :=
    (N.span_range_subtype_eq_top_iff fun i ↦ (u i).2).1 u.span_eq
  have φ_spans : span L (range (j ∘ N.subtype ∘ φ)) = span L P := by
    rw [range_comp, ← span_image_span, span_eq φ, spans]
  -- The small roots in `P` are few, so the basis is short.
  obtain ⟨_, count⟩ : ∃ _ : Fintype P, Fintype.card P ≤ σ (s + 7) :=
    card_le_of_subset_smallPolyRoots hσ G.toFinite few small
  have φ_mem : range (j ∘ N.subtype ∘ φ) ⊆ span L P := subset_span.trans φ_spans.le
  have := independent.finite_of_le_span_finite _ _ φ_mem
  have := Fintype.ofFinite (Free.ChooseBasisIndex K N)
  have short : Fintype.card (Free.ChooseBasisIndex K N) ≤ σ (s + 7) :=
    (linearIndependent_le_span_aux' _ independent _ φ_mem).trans count
  -- The basis gives an isomorphism `Λ` from `Lⁿ` to the span of `P`. Let `W` correspond to `P`.
  let Λ := Fintype.linearCombination L (j ∘ N.subtype ∘ φ)
  have injective : Function.Injective Λ := independent.fintypeLinearCombination_injective
  have range_eq : Λ.range = span L P := (Fintype.range_linearCombination ..).trans φ_spans
  let W := Λ ⁻¹' P
  have W_spans : span L W = ⊤ := map_injective_of_injective injective <| by
    rw [map_span, image_preimage_eq_of_subset (subset_span.trans range_eq.ge), ← range_eq,
      Submodule.map_top]
  -- The automorphisms of `L` lift to `E / R`, so they permute the small roots.
  choose α (lifts : ∀ g c, α g (algebraMap L E c) = algebraMap L E (g c))
    (fixes : ∀ g a, α g (j a) = j a) using fun g : Gal(L/K) ↦
      h.exists_ringEquiv_extends g
  have conjugate (g : Gal(L/K)) (c) : Λ (g ∘ c) = α g (Λ c) := by
    simp [Λ, Fintype.linearCombination_apply, Algebra.smul_def, lifts, fixes]
  have conjugate_small (c) (hc : c ∈ W) (g : Gal(L/K)) : Λ (g ∘ c) ∈ smallPolyRoots (σ s) G :=
    conjugate g c ▸ map_mem_smallPolyRoots (φ := (α g : E →+* E)) (α g).injective
      (by simp [G, image_image, fixes]) (small hc)
  -- If `g` is in the inertia group, then `α g` fixes `V ∩ R` and the residues of `O`, and so the
  -- residue of `Λ c`. Congruent small roots are equal, so `g` fixes `c`.
  have fixed (l) (hl : l ∉ S) (O : ValuationSubring L) (above : O.LiesOver l.valuationRing) (g)
      (hg : g ∈ O.inertia Gal(L/K)) (c) (hc : c ∈ W) : g ∘ c = c := by
    obtain ⟨V, rfl, subset, combination⟩ := integral l hl O above
    have congruent : V.valuation (α g (Λ c) - Λ c) < 1 := by
      refine V.valuation_map_sub_lt_one_of_mem_span ?_ (fun a ha ↦ ?_) (combination hc)
      · rintro _ ⟨mem, b, rfl⟩
        exact ⟨mem, fixes g b⟩
      · simpa [lifts] using (V.valuation_comap_lt_one_iff _).1 (hg a ha)
    exact injective <| eq_of_valuation_sub_lt_one subset (conjugate_small c hc g) (small hc)
      (conjugate g c ▸ congruent)
  -- By descent, for `Λ` as a map to tuples of length one, some basis `y` of `Kⁿ` has small images.
  -- These are the members of `N` with the coefficients `y`.
  let Λ₁ := LinearMap.pi fun _ : Unit ↦ Λ
  have injective₁ : Function.Injective Λ₁ := fun _ _ eq ↦ injective (congrFun eq ())
  obtain ⟨y, hy : ∀ q m, Λ₁ (algebraMap K L ∘ y q) m ∈ smallPolyRoots (σ (s + 50))
      (algebraMap K E '' lowNumbersOfLevel S σ (s + 40) ∪ G)⟩ :=
    exists_basis_descent_of_inertia_fixes (μ := Unit) hσ few (σ.one_le s) injective₁ W_spans
      (small := fun c hc g _ ↦ conjugate_small c hc g) fixed
  let u := y.map φ.equivFun.symm
  have image (q) : j (u q) = Λ (algebraMap K L ∘ y q) := by
    simp [u, Λ, Fintype.linearCombination_apply]
  refine ⟨_, short, _, span_eq (u.reindex (Fintype.equivFin _)),
    fun q ↦ (map_mem_smallPolyRoots_iff (φ := (j : R →+* E)) j.injective).1 ?_⟩
  simpa [G, image, image_union, image_image] using! hy _ ()

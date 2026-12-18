import Lib.CommAlg.Generators
import Lib.CommAlg.Submodule.Pencil
import Lib.Curve.Divisor.Basic
import Lib.Field.LinearDisjointness.RegularExtension
import Lib.Valuation.Discrete.Dedekind

/-!
# Riemann–Roch without duality

This file proves the part of the Riemann–Roch theorem that needs no differentials. Let `K/k` be a
separably generated function field of one variable, `A` its space of repartitions (adeles) and
`A(D)` the subspace with poles bounded by `D`. The repartitions in `A(D) + K` are called
approximable (`D.approximable`); the quotient by them is `H¹(D)`, and its dimension `i(D)` is the
index of speciality.

The space `H¹(D)` vanishes if `L(D)` spans `K` over `k(t)` with `t` separating, by the Chinese
remainder theorem and division with remainder. So `ℓ(D) - i(D)`, the index of
`K → A / A(D)`, is finite and differs from `deg D` by a constant
(`Divisor.ell_sub_speciality_sub_deg_eq`). This gives the strong approximation theorem
(`strong_approximation`). Also the divisor of poles of a function `t` has degree
`[K : k(t)]` (`deg_poles_eq_finrank`), and principal divisors have degree zero. The theory of
residues and that of extensions of function fields build on this.

Reference: Stichtenoth, Algebraic Function Fields and Codes, 1993, ch. 1; Serre, Groupes algébriques
et corps de classes, 1959, ch. II.
-/

open IntermediateField IsDedekindDomain Module Polynomial WithZero

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
  {D E : Divisor k K} {t : K}

/-! ### Vanishing -/

omit [IsFunctionField k K] in
/-- **Division with remainder**: for every `r ∈ k(t)` there is a polynomial `q` such that `q(t) - r`
is regular at all poles of `t`. -/
theorem exists_valuation_aeval_sub_le_one (r : k⟮t⟯) :
    ∃ q : k[X], ∀ P : Place k K, 1 < P.1 t → P.1 (aeval t q - r) ≤ 1 := by
  obtain ⟨a, b, eq⟩ := (mem_adjoin_simple_iff k r.1).1 r.2
  obtain zero | ne := eq_or_ne (aeval t b) 0
  · exact ⟨0, by simp [eq, zero]⟩
  have b_ne : b ≠ 0 := ne_zero_of_map ne
  have remainder : aeval t (a / b) - r = -aeval t (a % b) / aeval t b := by
    simp [eq, EuclideanDomain.mod_eq_sub_mul_div, field]
  refine ⟨a / b, fun P pole ↦ ?_⟩
  obtain zero | ne := eq_or_ne (a % b) 0
  · simp [remainder, zero]
  rw [remainder, map_div₀, P.1.map_neg, P.valuation_aeval_of_one_lt pole b_ne,
    P.valuation_aeval_of_one_lt pole ne]
  exact div_le_one_of_le₀
    (pow_le_pow_right₀ pole.le (natDegree_le_natDegree (degree_mod_lt a b_ne).le)) zero_le

/-- **Chinese remainder theorem**: for a separating `t`, a repartition `α` and a divisor `D`, there
is a function `f` with `ord_P (f - α_P) ≥ -D(P)` at every place `P` where `t` is regular. -/
theorem IsSeparating.exists_valuation_sub_le (ht : IsSeparating k t) (α : repartitions k K)
    (D : Divisor k K) : ∃ f, ∀ P : Place k K, P.1 t ≤ 1 → P.1 (f - α.1 P) ≤ exp (D P) := by
  -- These places belong to the primes `p` of the integral closure of `k[t]`.
  obtain ⟨-, finite, separable⟩ := ht
  let π : HeightOneSpectrum (integralOver k {t}) → Place k K := Place.ofPrime
  have injective : π.Injective :=
    fun _ _ eq ↦ HeightOneSpectrum.valuation_injective K (congrArg Subtype.val eq)
  obtain ⟨f, hf⟩ : ∃ f, ∀ p, (π p).1 (f - α.1 (π p)) ≤ exp (D (π p)) :=
    HeightOneSpectrum.exists_valuation_sub_le (D.hasFiniteSupport.preimage injective.injOn)
      (injective.tendsto_cofinite.eventually α.2)
  refine ⟨f, fun P hP ↦ ?_⟩
  obtain ⟨p, rfl : π p = P⟩ := P.exists_ofPrime_eq hP
  exact hf p

namespace Divisor

open Repartition LinearMap

/-- The space `A(D) + K` of approximable repartitions: those that differ from a function by a
repartition with poles bounded by `D`. The quotient by it is `H¹(D)`, so `D.approximable = ⊤` says
that `H¹(D) = 0`. -/
def approximable (D : Divisor k K) : Submodule k (repartitions k K) :=
  D.boundedRepartitions ⊔ principal.range.restrictScalars k

/-- A repartition `α` lies in `A(D) + K` if and only if there is a function `f` with
`ord_P (f - α_P) ≥ -D(P)` at every place `P`. -/
theorem mem_approximable {α : repartitions k K} :
    α ∈ D.approximable ↔ ∃ f : K, ∀ P : Place k K, P.1 (f - α.1 P) ≤ exp (D P) := by
  -- Both sides say that `α` has the class of a function modulo `A(D)`.
  rw [approximable, ← Submodule.comap_map_mkQ]
  exact Set.exists_range_iff.trans (exists_congr fun f ↦ Submodule.Quotient.eq _)

theorem approximable_mono (le : D ≤ E) : D.approximable ≤ E.approximable :=
  sup_le_sup_right (boundedRepartitions_mono le) _

/-- Multiplication by a function in `L(E)` maps `A(D) + K` into `A(E + D) + K`. -/
theorem smul_mem_approximable {x : K} {α : repartitions k K} (hx : x ∈ E.sections)
    (hα : α ∈ D.approximable) :
    x • α ∈ (E + D).approximable := by
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Submodule.mem_sup.1 hα
  rw [smul_add]
  exact Submodule.add_mem_sup (smul_mem_boundedRepartitions hx hβ) (principal.range.smul_mem x hγ)

/-- If `t` is separating and `L(D)` spans `K` over `k(t)`, then `H¹(D) = 0`: every repartition lies
in `A(D) + K`. -/
theorem approximable_eq_top_of_span_eq_top (ht : IsSeparating k t)
    (spans : Submodule.span k⟮t⟯ (D.sections : Set K) = ⊤) : D.approximable = ⊤ := by
  -- Approximate by `f` where `t` is regular, and by `g` where `1 / t` is regular.
  refine Submodule.eq_top_iff'.2 fun α ↦ mem_approximable.2 ?_
  obtain ⟨f, hf⟩ := ht.exists_valuation_sub_le α D
  obtain ⟨g, hg⟩ := ht.inv.exists_valuation_sub_le α D
  -- Write `g - f = ∑ r i b i` with `b i ∈ L(D)`, and correct `f` by the polynomial parts `q i`.
  obtain ⟨n, r, b, eq⟩ := Submodule.mem_span_set'.1 (spans.ge trivial : g - f ∈ _)
  choose q hq using fun i ↦ exists_valuation_aeval_sub_le_one (r i)
  let p := ∑ i, aeval t (q i) * b i
  refine ⟨f + p, fun P ↦ ?_⟩
  have bound {c : Fin n → K} (regular : ∀ i, P.1 (c i) ≤ 1) :
      P.1 (∑ i, c i * b i) ≤ exp (D P) :=
    P.1.map_sum_le fun i _ ↦ by grw [map_mul, regular, (b i).2 P, one_mul]
  obtain finite | pole := le_or_gt (P.1 t) 1
  · have small : P.1 p ≤ exp (D P) := bound fun i ↦ P.valuation_aeval_le_one finite (q i)
    simpa [sub_add_eq_add_sub] using P.1.map_add_le (hf P finite) small
  · have close : P.1 (p - (g - f)) ≤ exp (D P) := by
      simpa [p, ← eq, smul_def, sub_mul] using bound fun i ↦ hq i P pole
    convert P.1.map_add_le (hg P ((P.ring.mem_or_inv_mem t).resolve_left pole.not_ge)) close using 2
    ring

/-- For a transcendental `t`, the space `L(D)` spans `K` over `k(t)` if `D` is large. -/
theorem eventually_span_sections_eq_top (ht : Transcendental k t) :
    ∀ᶠ D : Divisor k K in Filter.atTop, Submodule.span k⟮t⟯ (D.sections : Set K) = ⊤ := by
  have := finiteDimensional_adjoin ht
  let b := finBasis k⟮t⟯ K
  filter_upwards [Filter.eventually_all.2 fun i ↦ eventually_mem_sections (b i)] with D mem
  exact eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 mem)) b.span_eq

/-- There is a divisor `C` such that `H¹(D) = 0` for all `D ≥ C`. -/
theorem eventually_approximable_eq_top : ∀ᶠ D : Divisor k K in Filter.atTop,
    D.approximable = ⊤ :=
  have ⟨_, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  (eventually_span_sections_eq_top ht.1).mono fun _ ↦ approximable_eq_top_of_span_eq_top ht

/-! ### The index -/

/-- The space `H¹(D)` is finite-dimensional. -/
instance (D : Divisor k K) : FiniteDimensional k (repartitions k K ⧸ D.approximable) := by
  -- It is the image of `A(E) / A(D)` if `H¹(E) = 0`.
  obtain ⟨E, top⟩ := (eventually_approximable_eq_top (k := k) (K := K)).exists
  have onto : (polarParts D E).map
    (Submodule.factor (le_sup_left : D.boundedRepartitions ≤ D.approximable)) = ⊤ := by
    rw [← Submodule.map_comp, Submodule.factor_comp_mk, Submodule.map_mkQ_eq_top, eq_top_iff, ← top]
    exact sup_le le_sup_right (le_sup_of_le_left le_sup_right)
  exact (LinearEquiv.ofTop _ onto).finiteDimensional

/-- The index of speciality `i(D)`: the dimension over `k` of `H¹(D) = A / (A(D) + K)`. -/
def speciality (D : Divisor k K) : ℕ := finrank k (repartitions k K ⧸ D.approximable)

/-- The index of speciality is zero if and only if every repartition lies in `A(D) + K`. -/
theorem speciality_eq_zero_iff : D.speciality = 0 ↔ D.approximable = ⊤ :=
  finrank_zero_iff.trans Submodule.Quotient.subsingleton_iff

/-- The image of `K → A / A(D)` consists of the classes of approximable repartitions, so the
cokernel is `H¹(D)`. -/
theorem range_polarPart (D : Divisor k K) :
    range D.polarPart = D.approximable.map D.boundedRepartitions.mkQ := by
  rw [approximable, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  exact range_comp ..

/-- The map `K → A / A(D)` has the kernel `L(D)` and the cokernel `H¹(D)`, so its index is
`ℓ(D) - i(D)`. -/
theorem index_polarPart (D : Divisor k K) : D.polarPart.index = D.ell - D.speciality := by
  rw [index_eq_finrank_sub, ker_polarPart, range_polarPart,
    (Submodule.quotientQuotientEquivQuotient _ _ le_sup_left).finrank_eq, ell, speciality]

/-- **Riemann–Roch without duality**: `ℓ(D) - i(D) - deg D` does not depend on the divisor `D`. -/
theorem ell_sub_speciality_sub_deg_eq (D E : Divisor k K) :
    (D.ell : ℤ) - D.speciality - D.deg = E.ell - E.speciality - E.deg := by
  wlog le : D ≤ E generalizing D E
  · rw [this D _ le_sup_left, this E _ le_sup_right]
  -- Compose `K → A / A(D)` with the projection `q` onto `A / A(E)`, whose kernel is `A(E) / A(D)`.
  let q := Submodule.factor (boundedRepartitions_mono le)
  have ker_eq : ker q = polarParts D E := Submodule.ker_mapQ ..
  have onto : Function.Surjective q := Submodule.factor_surjective _
  have : FiniteDimensional k (_ ⧸ range D.polarPart) := D.range_polarPart ▸
    (Submodule.quotientQuotientEquivQuotient _ _ le_sup_left).symm.finiteDimensional
  have : FiniteDimensional k (ker D.polarPart) := D.ker_polarPart ▸ inferInstance
  have : FiniteDimensional k (ker q) := ker_eq ▸ inferInstance
  have : FiniteDimensional k (_ ⧸ range q) := range_eq_top.2 onto ▸ inferInstance
  have additive : E.polarPart.index = q.index + D.polarPart.index := index_comp q D.polarPart
  rw [index_polarPart, index_polarPart, index_of_surjective onto, ker_eq, finrank_polarParts le,
    map_sub] at additive
  omega

/-- If `D ≤ E`, then `ℓ(E)` exceeds `ℓ(D)` by at most `deg (E - D)`. -/
theorem ell_le_ell_add_deg_sub (le : D ≤ E) : (E.ell : ℤ) ≤ D.ell + (E - D).deg := by
  have anti : E.speciality ≤ D.speciality :=
    finrank_le_finrank_of_surjective (Submodule.factor_surjective (approximable_mono le))
  grind [D.ell_sub_speciality_sub_deg_eq E]

/-- If `k` is algebraically closed in `K` and `D` is effective, then `ℓ(D) ≤ deg D + 1`. -/
theorem ell_le_deg_add_one [IsIntegrallyClosedIn k K] (hD : 0 ≤ D) : (D.ell : ℤ) ≤ D.deg + 1 := by
  simpa [add_comm] using ell_le_ell_add_deg_sub hD

/-- Let `t` be transcendental with the divisor of poles `(t)_∞`, and let `H¹(D) = 0`. Then the span
of `L((t)_∞ + D)` over `k(t)` has the dimension `deg (t)_∞`. -/
theorem finrank_span_sections (ht : Transcendental k t) (top : D.approximable = ⊤) :
    ((poles k t + D).sections : Set K).finrank k⟮t⟯ = (poles k t).deg := by
  -- Both are `ℓ((t)_∞ + D) - ℓ(D)`. Let `U = L((t)_∞ + D)`. The elements of the `k[t]`-module
  -- generated by `U` that `t` multiplies into `U` (`U.colonBy t`) are the functions in `L(D)`.
  let U := (poles k t + D).sections
  have le : D ≤ poles k t + D := le_add_of_nonneg_left (poles_nonneg t)
  have divide_le (f) (hf : f ∈ U.colonBy t) (P : Place k K) : P.1 f ≤ exp (D P) := by
    have bound : max (P.1 t) 1 * P.1 f ≤ exp (poles k t P + D P) :=
      P.1.max_mul_le_of_mem_colonBy hf fun _ hg ↦ hg P
    rwa [exp_add, exp_poles, mul_le_mul_iff_right₀ (lt_max_of_lt_right one_pos)] at bound
  have divide_eq : U.colonBy t = D.sections :=
    le_antisymm divide_le fun f hf ↦
      ⟨Submodule.subset_span (sections_mono le hf), mul_mem_sections (mem_sections_poles t) hf⟩
  have riemann : ((poles k t + D).ell : ℤ) = D.ell + (poles k t).deg := by
    grind [speciality_eq_zero_iff, eq_top_mono (approximable_mono le) top,
      D.ell_sub_speciality_sub_deg_eq (poles k t + D)]
  rw [ell, ← U.finrank_colonBy_add ht, divide_eq, Nat.cast_add, ell] at riemann
  exact add_left_cancel riemann

end Divisor

/-! ### Strong approximation -/

/-- For a divisor `E` and a place `Q` there is an integer `m` with `H¹(E + m Q) = 0`, that is,
every repartition lies in `A(E + m Q) + K`. -/
theorem Divisor.exists_approximable_add_single_eq_top (E : Divisor k K) (Q : Place k K) :
    ∃ m, (E + .single Q m).approximable = ⊤ := by
  -- Let `H¹(C) = 0`. If `D = E + m Q` has a degree above `2 deg C`, there is a function `f ≠ 0` in
  -- `L(D - C)`. Multiplication by `f` maps `H¹(C)` onto `H¹(D)`.
  obtain ⟨C, top⟩ := (eventually_approximable_eq_top (k := k) (K := K)).exists
  obtain ⟨m, large⟩ := E.exists_lt_deg_add_single Q (2 * C.deg)
  refine ⟨m, Submodule.eq_top_iff'.2 fun α ↦ ?_⟩
  set D := E + .single Q m
  have riemann : ((D - C).ell : ℤ) - (D - C).speciality - (D.deg - C.deg) = C.ell - C.deg := by
    simpa [speciality_eq_zero_iff.2 top] using (D - C).ell_sub_speciality_sub_deg_eq C
  obtain ⟨f, mem, ne⟩ := (D - C).sections.ne_bot_iff.1 (mt ell_eq_zero_iff.2 (by omega))
  simpa [ne] using smul_mem_approximable mem (α := f⁻¹ • α) (top.ge trivial)

/-- **Strong approximation**: for a repartition `α`, a divisor `D` and a place `Q`, there is a
function `f` with `ord_P (f - α_P) ≥ -D(P)` at every place `P ≠ Q`. -/
theorem strong_approximation (α : repartitions k K) (D : Divisor k K) (Q : Place k K) :
    ∃ f, ∀ P ≠ Q, P.1 (f - α.1 P) ≤ exp (D P) := by
  obtain ⟨m, top⟩ := D.exists_approximable_add_single_eq_top Q
  obtain ⟨f, close⟩ := Divisor.mem_approximable.1 (top.ge trivial : α ∈ _)
  exact ⟨f, fun P ne ↦ by simpa [ne] using close P⟩

/-- Let `S` be a finite set of places and `Q ∉ S`. There is a function with prescribed orders `n P`
at the places of `S`, which is regular off `Q` if `0 ≤ n P` at all places `P`, in `S` or not. -/
theorem exists_valuation_eq {S : Set (Place k K)} (hS : S.Finite) {Q : Place k K} (hQ : Q ∉ S)
    (n : Place k K → ℤ) : ∃ f, (0 ≤ n → f ∈ Q.affineRing) ∧ ∀ P ∈ S, P.1 f = exp (-n P) := by
  -- On `S` approximate functions `a P` of order `n P` up to the order `n P + 1`, and zero
  -- elsewhere.
  choose a size using fun P : Place k K ↦ P.2.1 (exp (-n P))
  obtain ⟨f, close : ∀ P ≠ Q, P.1 (f - S.indicator a P) ≤ exp (S.indicator (-n - 1) P)⟩ :=
    strong_approximation ⟨S.indicator a, hS.eventually_cofinite_notMem.mono (by simp +contextual)⟩
      (.ofSupportFinite _ (hS.subset Set.support_indicator_subset)) Q
  have order (P) (hP : P ∈ S) : P.1 f = exp (-n P) := (P.1.map_eq_of_sub_lt <| by
    simpa [hP, size, lt_exp_iff_le_exp_sub_one] using close P (by grind)).trans (size P)
  refine ⟨f, fun nonneg P ne ↦ ?_, order⟩
  by_cases hP : P ∈ S
  · simpa [order P hP, ← exp_zero] using nonneg P
  · simpa [hP] using close P ne

/-- There is a function with prescribed orders at finitely many places. -/
theorem exists_ord_eq {S : Set (Place k K)} (hS : S.Finite) (n : Place k K → ℤ) :
    ∃ f : K, ∀ P ∈ S, P.ord f = n P :=
  have ⟨f, _, order⟩ := exists_valuation_eq hS hS.exists_notMem.choose_spec n
  ⟨f, fun P hP ↦ by simpa using P.ord_eq_neg_of_valuation_eq_exp (order P hP)⟩

/-- For distinct places `P` and `Q` there is a function regular off `P` with a simple zero at
`Q`. -/
theorem Place.exists_mem_affineRing_ord_eq_one {P Q : Place k K} (hQ : Q ≠ P) :
    ∃ t ∈ P.affineRing, Q.ord t = 1 :=
  have ⟨t, regular, at_Q⟩ := exists_valuation_eq (Set.finite_singleton Q) hQ.symm 1
  ⟨t, regular zero_le_one, Q.ord_eq_neg_of_valuation_eq_exp (at_Q Q rfl)⟩

/-! ### The degree of a function -/

/-- A function that is algebraic over `k` has no poles. -/
theorem poles_eq_zero {f : K} (hf : IsAlgebraic k f) : poles k f = 0 :=
  Finsupp.ext fun P ↦ by simp [poles_apply, P.ord_eq_zero_of_isAlgebraic hf]

/-- A constant function has degree zero, since `finrank` is zero for an infinite extension. -/
theorem finrank_adjoin_eq_zero (ht : IsAlgebraic k t) : finrank k⟮t⟯ K = 0 :=
  finrank_of_not_finite fun finite ↦ by
    have := adjoin.finiteDimensional ht.isIntegral
    have : FiniteDimensional k K := .trans k k⟮t⟯ K
    simpa [trdeg_eq_zero] using IsFunctionField.trdeg_eq k K

/-- The divisor of poles of a function `t` has degree `[K : k(t)]`, the degree of `t`. If `t` is
algebraic, both sides are zero. -/
theorem deg_poles_eq_finrank (t : K) : (poles k t).deg = finrank k⟮t⟯ K := by
  by_cases ht : IsAlgebraic k t
  · simp [poles_eq_zero ht, finrank_adjoin_eq_zero ht]
  replace ht : Transcendental k t := ht
  -- For large `D` we have `H¹(D) = 0`, and the sections of `(t)_∞ + D` span `K`.
  obtain ⟨D, top, spans : Submodule.span k⟮t⟯ ((poles k t + D).sections : Set K) = ⊤⟩ :=
    (Divisor.eventually_approximable_eq_top.and <|
      (OrderIso.addLeft _).tendsto_atTop (Divisor.eventually_span_sections_eq_top ht)).exists
  rw [← Divisor.finrank_span_sections ht top, Set.finrank, spans, finrank_top]

/-- A nonconstant function has a divisor of poles of positive degree. -/
theorem deg_poles_pos {t : K} (ht : Transcendental k t) : 0 < (poles k t).deg := by
  have := finiteDimensional_adjoin ht
  simp [deg_poles_eq_finrank, finrank_pos]

/-- The degree of `f ^ n` is `n deg f`, as its poles are those of `f`, taken `n` times. -/
theorem finrank_adjoin_pow (f : K) (n : ℕ) : finrank k⟮f ^ n⟯ K = n * finrank k⟮f⟯ K := by
  have poles_pow : poles k (f ^ n) = n • poles k f :=
    Finsupp.ext fun P ↦ by simp [poles_apply, mul_max_of_nonneg]
  zify
  simp [← deg_poles_eq_finrank, poles_pow]

/-- The divisor of zeros `(div f)⁺` of a function `f` has degree `[K : k(f)]`, being the divisor of
poles of `1 / f`. -/
theorem deg_posPart_div (f : K) : (div k f)⁺.deg = finrank k⟮f⟯ K := by
  rw [← adjoin_simple_inv f, ← deg_poles_eq_finrank, poles, div_inv, negPart_neg]

/-- For a constant `a`, the divisor of zeros of `t - a` has degree `[K : k(t)]`. (Both sides are
zero if `t` is algebraic.) -/
theorem deg_posPart_div_sub_algebraMap (t : K) (a : k) :
    (div k (t - algebraMap k K a))⁺.deg = finrank k⟮t⟯ K := by
  rw [deg_posPart_div, adjoin_simple_sub_algebraMap]

/-- A principal divisor has degree zero, as its zeros and its poles both have degree
`[K : k(f)]`. -/
@[simp] theorem deg_div (f : K) : (div k f).deg = 0 := by
  rw [← posPart_sub_negPart (div k f), map_sub, deg_posPart_div, sub_eq_zero]
  exact (deg_poles_eq_finrank f).symm

/-- A member of `L(D)`, for an effective divisor `D`, has degree at most `deg D`. -/
theorem Divisor.finrank_le_deg {f : K} (hD : 0 ≤ D) (hf : f ∈ D.sections) :
    finrank k⟮f⟯ K ≤ D.deg :=
  (deg_poles_eq_finrank f).ge.trans (deg_mono (poles_le_of_mem_sections hD hf))

/-- A quotient `u = (q u) / q` of two members of `L(D)` has degree at most `deg D`, as its poles lie
among the zeros of the section `q`. -/
theorem Divisor.finrank_le_deg_of_mul_mem {q u : K} (ne : q ≠ 0) (hq : q ∈ D.sections)
    (mul_mem : q * u ∈ D.sections) : finrank k⟮u⟯ K ≤ D.deg := by
  have effective : 0 ≤ div k q + D := (mem_sections_iff_div_add_nonneg ne).1 hq
  simpa using finrank_le_deg effective ((mul_mem_sections_iff ne).1 mul_mem)

/-- A divisor with a nonzero section has nonnegative degree. -/
theorem Divisor.deg_nonneg_of_mem_sections {f : K} (hf : f ∈ D.sections) (ne : f ≠ 0) :
    0 ≤ D.deg := by
  simpa using deg_nonneg ((mem_sections_iff_div_add_nonneg ne).1 hf)

/-- If `deg D < 0`, then `L(D) = 0`. -/
theorem Divisor.sections_eq_bot_of_deg_neg (hD : D.deg < 0) : D.sections = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hf ↦ by_contra fun ne ↦
    hD.not_ge (deg_nonneg_of_mem_sections hf ne)

/-- If `deg D < 0`, then `ℓ(D) = 0`. -/
theorem Divisor.ell_eq_zero_of_deg_neg (hD : D.deg < 0) : D.ell = 0 :=
  Divisor.ell_eq_zero_iff.mpr (Divisor.sections_eq_bot_of_deg_neg hD)

namespace Place

variable (P : Place k K) (hP : P.deg = 1) {n : ℕ}
include hP

/-- A function whose only pole is one of order `n` at a place of degree one has degree `n`. -/
theorem finrank_adjoin_eq (regular : t ∈ P.affineRing) (pole : P.1 t = exp (n : ℤ)) :
    finrank k⟮t⟯ K = n := by
  have divisor : poles k t = .single P n := Finsupp.ext fun Q ↦ by
    obtain rfl | ne := eq_or_ne Q P
    · simp [poles_apply, Q.ord_eq_neg_of_valuation_eq_exp pole]
    · simpa [poles_apply, ne, valuation_le_one_iff] using regular Q ne
  simpa [divisor, hP] using (deg_poles_eq_finrank (k := k) t).symm

/-- If `t` has degree at most `n` and a pole of order at least `n` at a place `P` of degree one,
then `t` has no other pole. -/
theorem mem_affineRing_of_finrank_le (pole : P.ord t ≤ -n) (degree : finrank k⟮t⟯ K ≤ n) :
    t ∈ P.affineRing := fun Q ne ↦ by
  have divisor : .single P (n : ℤ) = poles k t := Divisor.eq_of_le_of_deg_le
    (Divisor.single_le (poles_nonneg t) (by grind [poles_apply]))
    (by simpa [hP, deg_poles_eq_finrank])
  simpa [← divisor, ne] using mem_sections_poles t Q

end Place

/-- The order of any zero or pole of a function is at most its degree. -/
theorem Place.abs_ord_le_finrank (P : Place k K) (f : K) : |P.ord f| ≤ finrank k⟮f⟯ K := by
  refine abs_le'.2 ⟨?_, ?_⟩
  · grw [← deg_posPart_div, ← Divisor.apply_le_deg (posPart_nonneg _) P, ← le_posPart (div k f) P,
      div_apply]
  · grw [← deg_poles_eq_finrank, ← Divisor.apply_le_deg (poles_nonneg f) P, poles_apply,
      ← le_max_left]

end Curve
